import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s24040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275305027) (lf 57349) (lf 57349)) (node (lf 128105521160329) (lf 864786792409727022) (lf 128105521160329) (lf 128105521160329)) (node (lf 2007189) (lf 74772696825864) (lf 2007189) (lf 2007189)) (node (lf 3227907) (lf 936852083834486844) (lf 3227907) (lf 3227907))) (node (node (lf 9731907717) (lf 136350381572192) (lf 9731907717) (lf 9731907717)) (node (lf 4094107669) (lf 891789698409218060) (lf 4094107669) (lf 4094107669)) (node (lf 7315693637) (lf 6936804515414115024916) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 1204243) (lf 79173159485456) (lf 1204243) (lf 1204243)) (node (lf 138001394393243) (lf 860285396503117862) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047094321) (lf 101162317971492) (lf 7047094321) (lf 7047094321)) (lf 3211625)) (node (node (lf 10478020867438799962124) (lf 1116988373152940060) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489704943750) (lf 14966161476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141303956283577) (lf 891813885987192880) (lf 141303956283577) (lf 141303956283577)) (lf 107212048400400))) (node (node (node (lf 1204363) (lf 878304194132918326) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 864793391358541882) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332287348761) (lf 945832893064970252) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408145) (lf 134148204101700) (lf 3408145) (lf 3408145))) (node (node (lf 13624270987) (lf 79173158895632) (lf 13624270987) (lf 13624270987)) (node (lf 93694038668630720082395158) (lf 1004400583371014164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577798375) (lf 9002947938064399990804) (lf 16577798375) (lf 16577798375)) (lf 3547567)) (node (node (lf 1220629) (lf 11275075608) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 101161445556272) (lf 8389107741) (lf 8389107741)) (node (lf 16577880243) (lf 108857557303332) (lf 16577880243) (lf 16577880243)) (lf 3309943)) (node (node (lf 1269903) (lf 927837192024866862) (lf 1269903) (lf 1269903)) (node (lf 15772278987) (lf 122609640243282) (lf 15772278987) (lf 15772278987)) (node (lf 16846250171) (lf 134148203774000) (lf 16846250171) (lf 16846250171)) (lf 113260637044760))) (node (node (node (lf 9463472261) (lf 107214866743354) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260750) (lf 122607492390962) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827023) (lf 936825693676273676) (lf 1827023) (lf 1827023)) (lf 3473695)) (node (node (lf 3154255887) (lf 92368641146896) (lf 3154255887) (lf 3154255887)) (node (lf 4362543159) (lf 105014500835364) (lf 4362543159) (lf 4362543159)) (node (lf 15638241449) (lf 1098969576328445988) (lf 15638241449) (lf 15638241449)) (lf 3260747)) (node (node (lf 14429642887) (lf 102261024309272) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288176160) (lf 122607492431922) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7986798647) (lf 1099005860212703268) (lf 7986798647) (lf 7986798647)) (lf 3383707)) (node (node (lf 6510092321) (lf 1116994973444538426) (lf 6510092321) (lf 6510092321)) (node (lf 114912858267791) (lf 747672307484622856) (lf 114912858267791) (lf 114912858267791)) (node (lf 909375) (lf 891810587452407858) (lf 909375) (lf 909375)) (lf 11274838044))) (node (node (node (lf 11208351879) (lf 113262784626766) (lf 11208351879) (lf 11208351879)) (node (lf 837769598262853778) (lf 936823495659749384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1925351) (lf 801722100888240148) (lf 1925351) (lf 1925351)) (lf 3244331)) (node (node (lf 26939175854089) (lf 7084387473004291375120) (lf 26939175854089) (lf 26939175854089)) (node (lf 136352328261814) (lf 111057050353700) (lf 136352328261814) (lf 136352328261814)) (node (lf 909391) (lf 134148203610148) (lf 909391) (lf 909391)) (lf 3391835)) (node (node (lf 84628054252200188107194376) (lf 136347764326424) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 178127595151426) (lf 122608163684412) (lf 178127595151426) (lf 178127595151426)) (node (lf 70926621122649) (lf 93463052156970) (lf 70926621122649) (lf 70926621122649)) (lf 878301992559493136)) (node (node (lf 10847144912192639614982) (lf 11275305056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712273) (lf 74772696662024) (lf 1712273) (lf 1712273)) (node (lf 2105473) (lf 891813885987291192) (lf 2105473) (lf 2105473)) (lf 102265857007674)))) (node (node (node (node (lf 90119) (lf 837765199141748782) (lf 90119) (lf 90119)) (node (lf 1044936279962468488) (lf 9150548926545760272430) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 65426915254355) (lf 74774039166984) (lf 65426915254355) (lf 65426915254355)) (node (lf 3326211) (lf 936857579513495620) (lf 3326211) (lf 3326211))) (node (node (lf 1138699) (lf 136352529088632) (lf 1138699) (lf 1138699)) (node (lf 7852204053) (lf 76972190007308) (lf 7852204053) (lf 7852204053)) (node (lf 6778560549) (lf 828743702544842772) (lf 6778560549) (lf 6778560549)) (lf 3359035)) (node (node (lf 5570256915) (lf 102258473926680) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150619963546) (lf 1004413778718703654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990771) (lf 103359999082532) (lf 1990771) (lf 1990771)) (lf 3244397)) (node (node (lf 270359) (lf 864793387331960860) (lf 270359) (lf 270359)) (node (lf 15638077577) (lf 936857580520210502) (lf 15638077577) (lf 15638077577)) (node (lf 9445854497302812360888) (lf 101162317971504) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 11274838040))) (node (node (node (lf 7158066364012550996100) (lf 927848737836482614) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12617859212) (lf 927847082797678656) (lf 12617859212) (lf 12617859212)) (node (lf 1549291054346977304) (lf 1098955282677268492) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3326229) (lf 127550597431384) (lf 3326229) (lf 3326229))) (node (node (lf 15944059559947) (lf 837748699420655632) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957927) (lf 81370236354580) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040911015) (lf 9003056024455457079316) (lf 16040911015) (lf 16040911015)) (lf 3260741)) (node (node (lf 10182728842672787832836) (lf 837765192095219736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516155) (lf 12818350128) (lf 516155) (lf 516155)) (node (lf 9224480056519836713138) (lf 945870276460675108) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3449251)) (node (node (lf 1826959) (lf 95668786921518) (lf 1826959) (lf 1826959)) (node (lf 1712331) (lf 14966161496) (lf 1712331) (lf 1712331)) (node (lf 68727329366077) (lf 6936804531906789441586) (lf 68727329366077) (lf 68727329366077)) (lf 13086965784))) (node (node (node (lf 1105927) (lf 927847087293972544) (lf 1105927) (lf 1105927)) (node (lf 4362477615) (lf 1004384089891045384) (lf 4362477615) (lf 4362477615)) (node (lf 843877) (lf 81367081975828) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 9731956871) (lf 6715398548333900709904) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136281) (lf 6375735332) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315742763) (lf 93464394285092) (lf 7315742763) (lf 7315742763)) (lf 3490127)) (node (node (lf 48929945346057) (lf 105559559241752) (lf 48929945346057) (lf 48929945346057)) (node (lf 869299194305118368) (lf 122607492595762) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16712130791) (lf 91264028901414) (lf 16712130791) (lf 16712130791)) (lf 3539327)) (node (node (lf 303139) (lf 105564391292992) (lf 303139) (lf 303139)) (node (lf 8781650092566125297806) (lf 846751500763168776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2105583) (lf 97863783186482) (lf 2105583) (lf 2105583)) (lf 107214597963804))) (node (node (node (lf 7305658333200028598407) (lf 1117005970372755534) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 1044940126038065160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990891) (lf 936830091722620948) (lf 1990891) (lf 1990891)) (lf 3408175)) (node (node (lf 44533509398541) (lf 7600923328666862616592) (lf 44533509398541) (lf 44533509398541)) (node (lf 32439015923739) (lf 6376063012) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040943791) (lf 936846584397053988) (lf 16040943791) (lf 16040943791)) (lf 3375457)) (node (node (lf 6107144219) (lf 105564391079964) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 111055641018431) (lf 1630279) (lf 1630279)) (node (lf 70926621024345) (lf 828755794488393770) (lf 70926621024345) (lf 70926621024345)) (lf 878307490117713936)) (node (node (lf 100616656707719) (lf 7896026214343152943150) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470404365078690807826) (lf 7305712368694143107080) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8658067521) (lf 101162318069816) (lf 8658067521) (lf 8658067521)) (lf 113262785265742)))) (node (node (node (node (lf 1106053) (lf 927848737299611694) (lf 1106053) (lf 1106053)) (node (lf 10994736881380318601250) (lf 1116988373153349678) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 65426781003799) (lf 666609713080860684) (lf 65426781003799) (lf 65426781003799)) (node (lf 3227913) (lf 114355115524164) (lf 3227913) (lf 3227913))) (node (node (lf 5033271307) (lf 819734300642705424) (lf 5033271307) (lf 5033271307)) (node (lf 7852040213) (lf 122605478903828) (lf 7852040213) (lf 7852040213)) (node (lf 7986815079) (lf 846758099712180244) (lf 7986815079) (lf 7986815079)) (lf 3522875)) (node (node (lf 12013707411) (lf 6442680344) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026781) (lf 1044926379995160614) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986896979) (lf 108856349327396) (lf 7986896979) (lf 7986896979)) (lf 3375473)) (node (node (lf 778263) (lf 113256140750876) (lf 778263) (lf 778263)) (node (lf 15570960520) (lf 122608834936902) (lf 15570960520) (lf 15570960520)) (node (lf 1153058410180968632) (lf 103361341259824) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 100066497314840))) (node (node (node (lf 2483101701) (lf 107214598307894) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349415) (lf 113256140849230) (lf 26941189349415) (lf 26941189349415)) (node (lf 12765696389844703002650) (lf 1044912086343614476) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3391773)) (node (node (lf 1206980094170578948) (lf 1116971880478375952) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 100617327796375) (lf 936830092729516052) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076870068535266164902) (lf 828753594659684388) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211591)) (node (node (lf 1677910023) (lf 95663954444312) (lf 1677910023) (lf 1677910023)) (node (lf 1564859) (lf 122609103093808) (lf 1564859) (lf 1564859)) (node (lf 13724936103172250681444) (lf 1098992666072973348) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3219847)) (node (node (lf 2214830097) (lf 100066833203254) (lf 2214830097) (lf 2214830097)) (node (lf 13960298636) (lf 6789032397843495747592) (lf 13960298636) (lf 13960298636)) (node (lf 14020102025499227553852) (lf 8560118010396182773810) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 136347495456792))) (node (node (node (lf 4764852231) (lf 105564055748672) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 1004400582565707784) (lf 1466419) (lf 1466419)) (node (lf 942183) (lf 81368424153108) (lf 942183) (lf 942183)) (lf 3326245)) (node (node (lf 13892706443) (lf 783705506039840784) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 105015708942372) (lf 66524816023577) (lf 66524816023577)) (node (lf 16846250187) (lf 4563796004) (lf 16846250187) (lf 16846250187)) (lf 3162451)) (node (node (lf 48932092846101) (lf 117653784674328) (lf 48932092846101) (lf 48932092846101)) (node (lf 1597507) (lf 122607895085112) (lf 1597507) (lf 1597507)) (node (lf 16577880247) (lf 801731997700866086) (lf 16577880247) (lf 16577880247)) (lf 89619861536784)) (node (node (lf 1368227) (lf 113260972736590) (lf 1368227) (lf 1368227)) (node (lf 6510223439) (lf 945830694041714696) (lf 6510223439) (lf 6510223439)) (node (lf 2056383) (lf 1044932977064869938) (lf 2056383) (lf 2056383)) (lf 117660831105052))) (node (node (node (lf 9739988966106397196292) (lf 117658683703382) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7852204083) (lf 666609717040283660) (lf 7852204083) (lf 7852204083)) (node (lf 1990819) (lf 6789203541226405904404) (lf 1990819) (lf 1990819)) (lf 3244337)) (node (node (lf 82209907429036952849072140) (lf 864770301614358544) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 94905178124558541550665770) (lf 127558314950692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1076488969238724782) (lf 1098976173398310948) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3490145)) (node (node (lf 6107389979) (lf 11275075612) (lf 6107389979) (lf 6107389979)) (node (lf 12027736546106338197510) (lf 122609505796164) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 113643749955258445950812216) (lf 97861098684464) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963877532305375248)) (node (node (lf 6715398561535624495238) (lf 819750798014988334) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309215443) (lf 9002812823478508863496) (lf 16309215443) (lf 16309215443)) (node (lf 1056865) (lf 101162318233656) (lf 1056865) (lf 1056865)) (lf 11275624544)))) (node (node (node (node (lf 1597573) (lf 107214061436974) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 9150449851752004452406) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553951382) (lf 801717702841630732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244301) (lf 7248478276) (lf 3244301) (lf 3244301))) (node (node (lf 10403029131) (lf 963849490866044944) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796951) (lf 81370236190740) (lf 31339772796951) (lf 31339772796951)) (node (lf 7986798663) (lf 81369766592532) (lf 7986798663) (lf 7986798663)) (lf 3440961)) (node (node (lf 12013756563) (lf 100066832859160) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 105014769516586) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846332147) (lf 127550328700964) (lf 16846332147) (lf 16846332147)) (lf 3539313)) (node (node (lf 1319055) (lf 136347764326428) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 1044949469739343952) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255332443) (lf 115454224400432) (lf 8255332443) (lf 8255332443)) (lf 102259078152216))) (node (node (node (lf 4630618117) (lf 864793393975787578) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 117656066457686) (lf 131403384971431) (lf 131403384971431)) (node (lf 778331) (lf 801717706734059532) (lf 778331) (lf 778331)) (lf 3522845)) (node (node (lf 9731940485) (lf 837761899331797008) (lf 9731940485) (lf 9731940485)) (node (lf 9076653869361651925142) (lf 1044916484390510612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16712016103) (lf 936839987327189028) (lf 16712016103) (lf 16712016103)) (lf 3342663)) (node (node (lf 5838921751) (lf 100062001020952) (lf 5838921751) (lf 5838921751)) (node (lf 35738222010417) (lf 7248535600) (lf 35738222010417) (lf 35738222010417)) (node (lf 2023543) (lf 127550328864804) (lf 2023543) (lf 2023543)) (lf 3441021)) (node (node (lf 4362346521) (lf 927843789094633530) (lf 4362346521) (lf 4362346521)) (node (lf 61028197556295) (lf 6567707497755597504520) (lf 61028197556295) (lf 61028197556295)) (node (lf 1007735) (lf 7674692309255023198258) (lf 1007735) (lf 1007735)) (lf 8322048024))) (node (node (node (lf 9597689991) (lf 1116998271643877440) (lf 9597689991) (lf 9597689991)) (node (lf 102816619585683) (lf 74773166587912) (lf 102816619585683) (lf 102816619585683)) (node (lf 1925349) (lf 81371108507668) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 7600842263877932630150) (lf 7084369458605781860368) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136901614297257) (lf 12818350116) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389501035) (lf 115454224236580) (lf 8389501035) (lf 8389501035)) (lf 3211609)) (node (node (lf 84628054144109948558278664) (lf 6443188248) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 680003) (lf 1044936275599810616) (lf 680003) (lf 680003)) (node (lf 9150697582724241866934) (lf 9002857875967457067046) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 92369916657680)) (node (node (lf 1368103) (lf 117659019477078) (lf 1368103) (lf 1368103)) (node (lf 1513262256791076880) (lf 1098953083654012936) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1958111) (lf 9003056040948131495986) (lf 1958111) (lf 1958111)) (lf 13087244316))) (node (node (node (lf 1188963496839159814) (lf 117660831416406) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3422855189) (lf 1004400582834143244) (lf 3422855189) (lf 3422855189)) (node (lf 7852597349) (lf 801722103438393364) (lf 7852597349) (lf 7852597349)) (lf 3391797)) (node (node (lf 720655664502898824) (lf 9150548910053085855760) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399648923) (lf 134153237332004) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315726417) (lf 936849882931986468) (lf 7315726417) (lf 7315726417)) (lf 3195235)) (node (node (lf 15944730714125) (lf 837765192095219740) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503843527) (lf 127550328922180) (lf 15503843527) (lf 15503843527)) (node (lf 136905775554793) (lf 97863783039024) (lf 136905775554793) (lf 136905775554793)) (lf 107212048171024)) (node (node (lf 8486322024707295297670) (lf 9150422825756193669166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089988771729391762) (lf 828737105475076104) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17249009856) (lf 1044938474622844988) (lf 17249009856) (lf 17249009856)) (lf 136350717116483))))) (node (node (node (node (node (lf 90117) (lf 13087604860) (lf 90117) (lf 90117)) (node (lf 101166412513416) (lf 9150449847353957941294) (lf 101166412513416) (lf 101166412513416)) (node (lf 16376283284) (lf 74774039003144) (lf 16376283284) (lf 16376283284)) (node (lf 3285391) (lf 9002947960054632546364) (lf 3285391) (lf 3285391))) (node (node (lf 11342520453) (lf 136352529055840) (lf 11342520453) (lf 11342520453)) (node (lf 7852236857) (lf 909804096918732812) (lf 7852236857) (lf 7852236857)) (node (lf 7315693605) (lf 828743699860488212) (lf 7315693605) (lf 7315693605)) (lf 3506487)) (node (node (lf 1812111379) (lf 1116971880747565072) (lf 1812111379) (lf 1812111379)) (node (lf 7010609527555859234970) (lf 1004400584578973734) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13577380159482921549904) (lf 1098979471933243428) (lf 13577380159482921549904) (lf 13577380159482921549904)) (lf 3309929)) (node (node (lf 10478020865789331144716) (lf 95665833492508) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15638077639) (lf 134153237332036) (lf 15638077639) (lf 15638077639)) (node (lf 136905641238713) (lf 936849882931986480) (lf 136905641238713) (lf 136905641238713)) (lf 13086457880))) (node (node (node (lf 1597579) (lf 864791194952532022) (lf 1597579) (lf 1597579)) (node (lf 12684976269) (lf 963872581281824826) (lf 12684976269) (lf 12684976269)) (node (lf 66526426882073) (lf 76971719819276) (lf 66526426882073) (lf 66526426882073)) (node (lf 3457297) (lf 1044949469739286608) (lf 3457297) (lf 3457297))) (node (node (lf 11476885643) (lf 92368640638992) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855654) (lf 860288693830090772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15638257863) (lf 1044916484390453268) (lf 15638257863) (lf 15638257863)) (lf 3178821)) (node (node (lf 1946329107) (lf 136350717116440) (lf 1946329107) (lf 1946329107)) (node (lf 12953559227) (lf 122607894986800) (lf 12953559227) (lf 12953559227)) (node (lf 16846315731) (lf 1044943972181000228) (lf 16846315731) (lf 16846315731)) (lf 3375481)) (node (node (lf 1237135) (lf 95668786642990) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 1099000918718709842) (lf 13893197963) (lf 13893197963)) (node (lf 138004951548090) (lf 1098992666072973360) (lf 138004951548090) (lf 138004951548090)) (lf 113262784528408))) (node (node (node (lf 10000343173) (lf 1116994973108994106) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 122607895044152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12987084341976450662432) (lf 76971720081420) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3490079)) (node (node (lf 5301739535) (lf 92368641196048) (lf 5301739535) (lf 5301739535)) (node (lf 3825655833) (lf 122606686879780) (lf 3825655833) (lf 3825655833)) (node (lf 16712016041) (lf 93461709930532) (lf 16712016041) (lf 16712016041)) (lf 3359055)) (node (node (lf 14429905047) (lf 1116994970222805016) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268019740704) (lf 1004411580500721714) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7986667575) (lf 134148204101668) (lf 7986667575) (lf 7986667575)) (lf 3408255)) (node (node (lf 12953329809) (lf 102265856688186) (lf 12953329809) (lf 12953329809)) (node (lf 113813078204559) (lf 74770012209160) (lf 113813078204559) (lf 113813078204559)) (node (lf 115457138689183988937637950) (lf 936846584397201458) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 13087604764))) (node (node (node (lf 13355835527) (lf 113260637192270) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376620322978) (lf 945830694914506760) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990887) (lf 828743699055116308) (lf 1990887) (lf 1990887)) (lf 3309867)) (node (node (lf 18143082815497) (lf 837748701971038224) (lf 18143082815497) (lf 18143082815497)) (node (lf 136351858475176) (lf 114355585286180) (lf 136351858475176) (lf 136351858475176)) (node (lf 909359) (lf 828760191729549348) (lf 909359) (lf 909359)) (lf 3490139)) (node (node (lf 1269787) (lf 95668786282524) (lf 1269787) (lf 1269787)) (node (lf 178125514752004) (lf 108864469516356) (lf 178125514752004) (lf 178125514752004)) (node (lf 66528306077785) (lf 936842186350526506) (lf 66528306077785) (lf 66528306077785)) (lf 837759150552727568)) (node (node (lf 100617059377319) (lf 136350717149304) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 1098953083654111240) (lf 1728595) (lf 1728595)) (node (lf 8658067577) (lf 936849882932084792) (lf 8658067577) (lf 8658067577)) (lf 107214867333178)))) (node (node (node (node (lf 155655) (lf 837765192699297838) (lf 155655) (lf 155655)) (node (lf 127555698237576) (lf 963865986091106350) (lf 127555698237576) (lf 127555698237576)) (node (lf 48934106587159) (lf 1098953083654438920) (lf 48934106587159) (lf 48934106587159)) (node (lf 3350935) (lf 108857557303364) (lf 3350935) (lf 3350935))) (node (node (lf 1006739467) (lf 79166716444688) (lf 1006739467) (lf 1006739467)) (node (lf 4093943829) (lf 1044912086343999500) (lf 4093943829) (lf 4093943829)) (node (lf 16443580645) (lf 9002839851673342902292) (lf 16443580645) (lf 16443580645)) (lf 3391803)) (node (node (lf 5570453523) (lf 105557411463192) (lf 5570453523) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 936839988334166054) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986913395) (lf 1044938474622779428) (lf 7986913395) (lf 7986913395)) (lf 3309933)) (node (node (lf 221207) (lf 102261024309276) (lf 221207) (lf 221207)) (node (lf 15570960582) (lf 945864779774967878) (lf 15570960582) (lf 15570960582)) (node (lf 1153058410315284664) (lf 1098979471933243440) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13087604760))) (node (node (node (lf 1089541) (lf 963870386754863158) (lf 1089541) (lf 1089541)) (node (lf 12617859212) (lf 963875879816708160) (lf 12617859212) (lf 12617859212)) (node (lf 1549304248486510616) (lf 828739301008605196) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3424537)) (node (node (lf 15944059559941) (lf 864770297587531792) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802102669491) (lf 122605479165972) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577781959) (lf 1098959680724369428) (lf 16577781959) (lf 16577781959)) (lf 3293509)) (node (node (lf 10000416900) (lf 864786790262095896) (lf 10000416900) (lf 10000416900)) (node (lf 516151) (lf 6375899184) (lf 516151) (lf 516151)) (node (lf 2007157) (lf 114355115524132) (lf 2007157) (lf 2007157)) (lf 3506553)) (node (node (lf 8191210140627507527822) (lf 837769597523804214) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027415693) (lf 134155384815704) (lf 14027415693) (lf 14027415693)) (node (lf 14020102025499227619436) (lf 828760192534904882) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 10939531288))) (node (node (node (lf 1543577607) (lf 927848738507571264) (lf 1543577607) (lf 1543577607)) (node (lf 3288719377) (lf 74773166325768) (lf 3288719377) (lf 3288719377)) (node (lf 876645) (lf 801722100888141844) (lf 876645) (lf 876645)) (lf 3227941)) (node (node (lf 11745239183) (lf 6862972500923845558288) (lf 11745239183) (lf 11745239183)) (node (lf 4362543129) (lf 14965669924) (lf 4362543129) (lf 4362543129)) (node (lf 7181262891) (lf 97859890708516) (lf 7181262891) (lf 7181262891)) (lf 3539279)) (node (node (lf 18143619751945) (lf 1116998268757737496) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231151800) (lf 1044940128856637490) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712130775) (lf 936839987327270950) (lf 16712130775) (lf 16712130775)) (lf 105564055560256)) (node (node (lf 319523) (lf 105564391342144) (lf 319523) (lf 319523)) (node (lf 8781650092566125265038) (lf 74771354386440) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2105567) (lf 1098976173398458418) (lf 2105567) (lf 2105567)) (lf 107214866432028))) (node (node (node (lf 1122313) (lf 113260637421646) (lf 1122313) (lf 1122313)) (node (lf 4094107699) (lf 1044909887320743944) (lf 4094107699) (lf 4094107699)) (node (lf 1925315) (lf 81369766428692) (lf 1925315) (lf 1925315)) (lf 3457327)) (node (node (lf 44533509398537) (lf 7896071233846752313360) (lf 44533509398537) (lf 44533509398537)) (node (lf 67623924949035) (lf 14965997604) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911055) (lf 97862440861732) (lf 16040911055) (lf 16040911055)) (lf 3408225)) (node (node (lf 3959644179) (lf 113260972589084) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 111063492804676) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500640313) (lf 828755795830571050) (lf 66527500640313) (lf 66527500640313)) (lf 927831143100301328)) (node (node (lf 127005875314855) (lf 819750795733286958) (lf 127005875314855) (lf 127005875314855)) (node (lf 12470512451469747699730) (lf 801715506368626696) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1056889) (lf 1098979471933341752) (lf 1056889) (lf 1056889)) (lf 117659019796566)))) (node (node (node (node (lf 1138821) (lf 963877534318641198) (lf 1138821) (lf 1138821)) (node (lf 10994736874783047434250) (lf 95665833902126) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116066455) (lf 666609713886167052) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 1044949469739221060) (lf 3293449) (lf 3293449))) (node (node (lf 2885902347) (lf 837748699420622864) (lf 2885902347) (lf 2885902347)) (node (lf 11363716799950966112292) (lf 860278798225293332) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 7047274567) (lf 8560136008302017871892) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 14161191059) (lf 136347495137304) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311931) (lf 122606687453222) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986896947) (lf 114354578554916) (lf 7986896947) (lf 7986896947)) (lf 3457393)) (node (node (lf 86441664369572614215221262) (lf 1117010363385823260) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 936859779543466058) (lf 1663051) (lf 1663051)) (node (lf 2056315) (lf 1098981670956531760) (lf 2056315) (lf 2056315)) (lf 107214597963800))) (node (node (node (lf 4630585349) (lf 1116992774085738550) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169870) (lf 1117005965339394126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12765696389844702937114) (lf 76973062094860) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3440925)) (node (node (lf 1206980094371930116) (lf 79173158928400) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 135801968418983) (lf 945837291984273428) (lf 135801968418983) (lf 135801968418983)) (node (lf 1908841) (lf 846767993437601828) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 3691192343) (lf 1116988373152940056) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 122609640030256) (lf 1564855) (lf 1564855)) (node (lf 16712114419) (lf 115454627168292) (lf 16712114419) (lf 16712114419)) (lf 3375485)) (node (node (lf 4362346525) (lf 1116992774421282870) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 630578719186059272) (lf 1695823) (lf 1695823)) (node (lf 14020102025498824900668) (lf 828760195219259442) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 136352529055768))) (node (node (node (lf 2617434119) (lf 107215269347392) (lf 2617434119) (lf 2617434119)) (node (lf 3959873587) (lf 1004403881100640264) (lf 3959873587) (lf 3959873587)) (node (lf 942115) (lf 936830091722522644) (lf 942115) (lf 942115)) (lf 3162407)) (node (node (lf 11745222791) (lf 783705506442493968) (lf 11745222791) (lf 11745222791)) (node (lf 11511308769138242404376) (lf 122607894986788) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16846250155) (lf 108856349163556) (lf 16846250155) (lf 16846250155)) (lf 3195219)) (node (node (lf 48930482233353) (lf 117654187327512) (lf 48930482233353) (lf 48930482233353)) (node (lf 565315) (lf 1004418177973239864) (lf 565315) (lf 565315)) (node (lf 16577781975) (lf 7674647266661679644710) (lf 16577781975) (lf 16577781975)) (lf 107212047581200)) (node (node (lf 1400995) (lf 117659019198550) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 74772696563720) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023663) (lf 97863783350322) (lf 2023663) (lf 2023663)) (lf 10939531292))) (node (node (node (lf 9739988966106397196292) (lf 117660831187030) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4094058533) (lf 76972189581324) (lf 4094058533) (lf 4094058533)) (node (lf 8929278100447367282850) (lf 6936777493816350752788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326257)) (node (node (lf 82209907429036952849072136) (lf 9150512881256066826256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 94905178124558541550665754) (lf 12818677796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449976937) (lf 846777889042399268) (lf 7449976937) (lf 7449976937)) (lf 3514795)) (node (node (lf 12550627475) (lf 136350717116444) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504384708614) (lf 122609640030276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 113643491687329514818043960) (lf 936846584397054000) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 89619862077456)) (node (node (lf 8486322024707362447522) (lf 7084387489496965791790) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430134419) (lf 828737102790721544) (lf 14430134419) (lf 14430134419)) (node (lf 1056833) (lf 1098979471933505592) (lf 1056833) (lf 1056833)) (lf 11275075651)))) (node (node (node (node (lf 1138823) (lf 1116999921649516590) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 963870382258569270) (lf 15772016811) (lf 15772016811)) (node (lf 1108007568553853078) (lf 828739301008506892) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293453) (lf 134148203937860) (lf 3293453) (lf 3293453))) (node (node (lf 11476770955) (lf 79170877194256) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 122605479002132) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986798631) (lf 1044916484390289428) (lf 7986798631) (lf 7986798631)) (lf 3473729)) (node (node (lf 14161240211) (lf 102265856147480) (lf 14161240211) (lf 14161240211)) (node (lf 4362575901) (lf 93465736896554) (lf 4362575901) (lf 4362575901)) (node (lf 16443662547) (lf 7248314404) (lf 16443662547) (lf 16443662547)) (lf 3277173)) (node (node (lf 1564833) (lf 819750800967778350) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 114356457824336) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255332411) (lf 5906137136) (lf 8255332411) (lf 8255332411)) (lf 107214866432024))) (node (node (node (lf 2483200005) (lf 927848738104918074) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971407) (lf 1117010363654537302) (lf 131403384971407) (lf 131403384971407)) (node (lf 778327) (lf 828739301813977100) (lf 778327) (lf 778327)) (lf 3359007)) (node (node (lf 1187981) (lf 864783497096069136) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 81371108990996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904835915945) (lf 91265370996772) (lf 136904835915945) (lf 136904835915945)) (lf 3162443)) (node (node (lf 12282159251) (lf 1116992771199516696) (lf 12282159251) (lf 12282159251)) (node (lf 96716463925156082222497824) (lf 134155384815664) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8121147479) (lf 7248478244) (lf 8121147479) (lf 8121147479)) (lf 3506557)) (node (node (lf 6509830169) (lf 963872586113663034) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929465358) (lf 666607516205088776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1007727) (lf 846774592386596914) (lf 1007727) (lf 1007727)) (lf 13087244312))) (node (node (node (lf 10134560903) (lf 1116999922857476160) (lf 10134560903) (lf 10134560903)) (node (lf 133603213631667) (lf 122604673859592) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990885) (lf 1098959680723779604) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 1187857) (lf 819734303461523472) (lf 1187857) (lf 1187857)) (node (lf 136902151184553) (lf 14965833764) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389501029) (lf 5905973284) (lf 8389501029) (lf 8389501029)) (lf 3277145)) (node (node (lf 84628054252200188107210772) (lf 8322236440) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1630403) (lf 105015977476156) (lf 1630403) (lf 1630403)) (node (lf 2039929) (lf 936839987327434790) (lf 2039929) (lf 2039929)) (lf 107213659176976)) (node (node (lf 30239724199943) (lf 11275075674) (lf 30239724199943) (lf 30239724199943)) (node (lf 1712335) (lf 801715503818473480) (lf 1712335) (lf 1712335)) (node (lf 1958079) (lf 1098976173398786098) (lf 1958079) (lf 1958079)) (lf 95668787241006))) (node (node (node (lf 1188963496839159812) (lf 10939531354) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7852154917) (lf 105012756250636) (lf 7852154917) (lf 7852154917)) (node (lf 7047258181) (lf 8560090972305744085012) (lf 7047258181) (lf 7047258181)) (lf 3424565)) (node (node (lf 936828446616682632) (lf 79171280388112) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 138001394393267) (lf 134148203995172) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315726385) (lf 945857082320945188) (lf 7315726385) (lf 7315726385)) (lf 3228003)) (node (node (lf 18143888187405) (lf 864786790262095900) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893165191) (lf 127558314950724) (lf 13893165191) (lf 13893165191)) (node (lf 136905775554745) (lf 1098976173398310960) (lf 136905775554745) (lf 136905775554745)) (lf 1116982327450206224)) (node (node (lf 101716168335497) (lf 837765196524503086) (lf 101716168335497) (lf 101716168335497)) (node (lf 2007251) (lf 9002839845076273135624) (lf 2007251) (lf 2007251)) (node (lf 3162371) (lf 103361341325372) (lf 3162371) (lf 3162371)) (lf 136352529449080))))) (node (node (node (node (node (lf 155653) (lf 819750800632234030) (lf 155653) (lf 155653)) (node (lf 127555698237606) (lf 864786794288775214) (lf 127555698237606) (lf 127555698237606)) (node (lf 1761367) (lf 1098953083654275080) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 1098981670956761148) (lf 3293443) (lf 3293443))) (node (node (lf 11342585993) (lf 10939760736) (lf 11342585993) (lf 11342585993)) (node (lf 3825508373) (lf 936825694683004940) (lf 3825508373) (lf 3825508373)) (node (lf 7852564549) (lf 7674674278363839266836) (lf 7852564549) (lf 7852564549)) (lf 3522871)) (node (node (lf 3422724115) (lf 11274518552) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 860290894061338662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13577380159482921353264) (lf 103358656905252) (lf 13577380159482921353264) (lf 13577380159482921353264)) (lf 3342697)) (node (node (lf 10478020867438799912972) (lf 100062001020956) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14027382921) (lf 134148203995204) (lf 14027382921) (lf 14027382921)) (node (lf 141303956185273) (lf 101160975794224) (lf 141303956185273) (lf 141303956185273)) (lf 11274575896))) (node (node (node (lf 1335443) (lf 878307492667850806) (lf 1335443) (lf 1335443)) (node (lf 1540266) (lf 9150548933142830039098) (lf 1540266) (lf 1540266)) (node (lf 66526963769369) (lf 1044912086343516172) (lf 66526963769369) (lf 66526963769369)) (node (lf 3490065) (lf 114356457766992) (lf 3490065) (lf 3490065))) (node (node (lf 13624500363) (lf 783705503086903312) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 828743701672427540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15638257831) (lf 81371108933652) (lf 15638257831) (lf 15638257831)) (lf 3195205)) (node (node (lf 1946361877) (lf 11275304984) (lf 1946361877) (lf 1946361877)) (node (lf 12886450362) (lf 122608163455024) (lf 12886450362) (lf 12886450362)) (node (lf 16846315699) (lf 108858899480612) (lf 16846315699) (lf 16846315699)) (lf 3408249)) (node (node (lf 1564823) (lf 95668786692142) (lf 1564823) (lf 1564823)) (node (lf 15772246155) (lf 127550328922200) (lf 15772246155) (lf 15772246155)) (node (lf 68727732084845) (lf 127550328864816) (lf 68727732084845) (lf 68727732084845)) (lf 117658683621400))) (node (node (node (lf 10000375941) (lf 1116999922454822970) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 630578720997998600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12987084341976450596896) (lf 1098955282677530636) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522847)) (node (node (lf 5301985295) (lf 1116985076229275664) (lf 5301985295) (lf 5301985295)) (node (lf 8120639543) (lf 4228251684) (lf 8120639543) (lf 8120639543)) (node (lf 1117020816129425576) (lf 828755793682972708) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408207)) (node (node (lf 963870385950048390) (lf 102262903357464) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557171361) (lf 1004417078058942514) (lf 106115557171361) (lf 106115557171361)) (node (lf 113038991888536552793096246) (lf 801731996492890150) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 3473791)) (node (node (lf 12886220944) (lf 927847087629516864) (lf 12886220944) (lf 12886220944)) (node (lf 8781650092566125297862) (lf 801715503818375176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105595) (lf 97862441009202) (lf 2105595) (lf 2105595)) (lf 95660598911004))) (node (node (node (lf 11208417415) (lf 113262784675918) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177395601554) (lf 1004418174752014344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892547) (lf 846758097833033748) (lf 1892547) (lf 1892547)) (lf 3326251)) (node (node (lf 26939175837705) (lf 9150422809263519252496) (lf 26939175837705) (lf 26939175837705)) (node (lf 136352328261800) (lf 122609505796132) (lf 136352328261800) (lf 136352328261800)) (node (lf 7449731119) (lf 846774590507466788) (lf 7449731119) (lf 7449731119)) (lf 3539291)) (node (node (lf 1946378259) (lf 100066832859164) (lf 1946378259) (lf 1946378259)) (node (lf 1459221259480481796) (lf 108858027065412) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528306077753) (lf 93464394334250) (lf 66528306077753) (lf 66528306077753)) (lf 878304191582781456)) (node (node (lf 96218610196615) (lf 6863008546213539004462) (lf 96218610196615) (lf 96218610196615)) (node (lf 63227757748243) (lf 6789203534629336137736) (lf 63227757748243) (lf 63227757748243)) (node (lf 1056893) (lf 101160975892536) (lf 1056893) (lf 1056893)) (lf 105564391891008)))) (node (node (node (node (lf 155659) (lf 864786796906020910) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 95663954804782) (lf 1400875) (lf 1400875)) (node (lf 65426915254343) (lf 9003056017858387312648) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178761) (lf 1098987168514752580) (lf 3178761) (lf 3178761))) (node (node (lf 1812045835) (lf 92368640606224) (lf 1812045835) (lf 1812045835)) (node (lf 7852236837) (lf 76973062479884) (lf 7852236837) (lf 7852236837)) (node (lf 16376463589) (lf 846758098370002964) (lf 16376463589) (lf 16376463589)) (lf 3440955)) (node (node (lf 10134659219) (lf 113254932381720) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 1004418176765280294) (lf 1548349) (lf 1548349)) (node (lf 7852679251) (lf 103361341259812) (lf 7852679251) (lf 7852679251)) (lf 3342701)) (node (node (lf 778267) (lf 102262903357468) (lf 778267) (lf 778267)) (node (lf 13960265864) (lf 1044943972181205062) (lf 13960265864) (lf 13960265864)) (node (lf 1121531563521933496) (lf 103358656905264) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 95668450738200))) (node (node (node (lf 872488965) (lf 963877534855512118) (lf 872488965) (lf 872488965)) (node (lf 1540236) (lf 9150548936441364922432) (lf 1540236) (lf 1540236)) (node (lf 67626072694859) (lf 76970377740300) (lf 67626072694859) (lf 67626072694859)) (lf 3490073)) (node (node (lf 1206973497100812292) (lf 927820693310242832) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107859607) (lf 891794096455729172) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577781927) (lf 91262686642212) (lf 16577781927) (lf 16577781927)) (lf 3342661)) (node (node (lf 1237015) (lf 963865983540641816) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 14965833776) (lf 516143) (lf 516143)) (node (lf 8389599349) (lf 1044949469739221028) (lf 8389599349) (lf 8389599349)) (lf 3539321)) (node (node (lf 1318945) (lf 864791195288076342) (lf 1318945) (lf 1318945)) (node (lf 1663117) (lf 127556167499880) (lf 1663117) (lf 1663117)) (node (lf 114852675792889672658419772) (lf 7674674294856513683506) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 13087014936))) (node (node (node (lf 2617319431) (lf 963875884313002048) (lf 2617319431) (lf 2617319431)) (node (lf 4362477585) (lf 122604673597448) (lf 4362477585) (lf 4362477585)) (node (lf 942181) (lf 828743699055018004) (lf 942181) (lf 942181)) (lf 3260709)) (node (node (lf 13892722831) (lf 7084333429808762830864) (lf 13892722831) (lf 13892722831)) (node (lf 8120705081) (lf 105015306240036) (lf 8120705081) (lf 8120705081)) (node (lf 16040943819) (lf 101158828245028) (lf 16040943819) (lf 16040943819)) (lf 3211601)) (node (node (lf 31337759285257) (lf 113256140750872) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151776) (lf 1099000916571226162) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712130743) (lf 1098969576328527910) (lf 16712130743) (lf 16712130743)) (lf 113260637044803)) (node (node (lf 352291) (lf 1116998271979421760) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 891787497707962376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056439) (lf 8560226096787239862322) (lf 2056439) (lf 2056439)) (lf 107215269134364))) (node (node (node (lf 13745036271623) (lf 113262784905294) (lf 13745036271623) (lf 13745036271623)) (node (lf 3825623077) (lf 74774039224328) (lf 3825623077) (lf 3825623077)) (node (lf 1925283) (lf 1044916484390125588) (lf 1925283) (lf 1925283)) (lf 3506479)) (node (node (lf 82208726765350394861289480) (lf 864770299735310352) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 67623924883483) (lf 127556167467044) (lf 67623924883483) (lf 67623924883483)) (node (lf 16040911023) (lf 1044932977064558628) (lf 16040911023) (lf 16040911023)) (lf 3440993)) (node (node (lf 6107127827) (lf 117659019165724) (lf 6107127827) (lf 6107127827)) (node (lf 12027736550504854511682) (lf 111057050353732) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 113643749955258445950943320) (lf 828760191729549360) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 927848735286345744)) (node (node (lf 100617059360903) (lf 819750796135940142) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668770955282) (lf 8560090965708674318344) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8658034785) (lf 9002947957855609290808) (lf 8658034785) (lf 8658034785)) (lf 117660831776854)))) (node (node (node (node (lf 1204357) (lf 95668451098670) (lf 1204357) (lf 1204357)) (node (lf 10994736881380117200906) (lf 1116988373421981742) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553951430) (lf 747674506507878412) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326217) (lf 114356457701444) (lf 3326217) (lf 3326217))) (node (node (lf 5033517067) (lf 864770297587499024) (lf 5033517067) (lf 5033517067)) (node (lf 11363716799950966112276) (lf 747678908379611156) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 7047274535) (lf 9002857866071852417044) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 12013723795) (lf 8321728536) (lf 12013723795) (lf 12013723795)) (node (lf 4094124061) (lf 1098983323579875366) (lf 4094124061) (lf 4094124061)) (node (lf 7718199347) (lf 115454224400420) (lf 7718199347) (lf 7718199347)) (lf 3482023)) (node (node (lf 1319067) (lf 136347495694364) (lf 1319067) (lf 1319067)) (node (lf 58829979639883) (lf 111057922941002) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389615707) (lf 108856349327408) (lf 8389615707) (lf 8389615707)) (lf 102258473984024))) (node (node (node (lf 1409392645) (lf 1116999922186387510) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122137102) (lf 113258019946574) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1826911) (lf 6789203536828359393292) (lf 1826911) (lf 1826911)) (lf 3473693)) (node (node (lf 9731940491) (lf 783718703803252752) (lf 9731940491) (lf 9731940491)) (node (lf 7010591510958326464662) (lf 1004418175557320724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8121032807) (lf 91264028819492) (lf 8121032807) (lf 8121032807)) (lf 3260743)) (node (node (lf 5838675991) (lf 95665833492504) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 14965997616) (lf 1564847) (lf 1564847)) (node (lf 16712114405) (lf 1044950569250865188) (lf 16712114405) (lf 16712114405)) (lf 3391869)) (node (node (lf 6509830173) (lf 100066833432630) (lf 6509830173) (lf 6509830173)) (node (lf 44535523139655) (lf 666607514057605128) (lf 44535523139655) (lf 44535523139655)) (node (lf 1056891) (lf 9002839868166017318962) (lf 1056891) (lf 1056891)) (lf 8321785880))) (node (node (node (lf 4764917767) (lf 105564055797824) (lf 4764917767) (lf 4764917767)) (node (lf 63225878437907) (lf 1004406080123928584) (lf 63225878437907) (lf 63225878437907)) (node (lf 106994141370981130044981282) (lf 81369766330388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559)) (node (node (lf 13892706439) (lf 9150368766067990708240) (lf 13892706439) (lf 13892706439)) (node (lf 106115288719529) (lf 105015977410596) (lf 106115288719529) (lf 106115288719529)) (node (lf 15772246187) (lf 111055640854564) (lf 15772246187) (lf 15772246187)) (lf 3277139)) (node (node (lf 48932092846089) (lf 1117010363385823256) (lf 48932092846089) (lf 48932092846089)) (node (lf 581699) (lf 122607895248952) (lf 581699) (lf 581699)) (node (lf 16577781943) (lf 828753595465138214) (lf 16577781943) (lf 16577781943)) (lf 89619861569552)) (node (node (lf 1466531) (lf 117659019247702) (lf 1466531) (lf 1466531)) (node (lf 5436465169) (lf 1044909887320260616) (lf 5436465169) (lf 5436465169)) (node (lf 2023647) (lf 1098976173398622258) (lf 2023647) (lf 2023647)) (lf 13087014940))) (node (node (node (lf 1188959098322862084) (lf 1117010366271782998) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4094058517) (lf 122604942032908) (lf 4094058517) (lf 4094058517)) (node (lf 1876069) (lf 801722102096216084) (lf 1876069) (lf 1876069)) (lf 3162419)) (node (node (lf 79724190736521) (lf 927820696397660176) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558541550600218) (lf 7248535588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449976881) (lf 101159633616932) (lf 7449976881) (lf 7449976881)) (lf 3539297)) (node (node (lf 12550627467) (lf 11275304988) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 14965997636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 113643749955258445145505848) (lf 97862440861744) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 107212048121872)) (node (node (lf 8486285992611741450374) (lf 7896044228741662457902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309182611) (lf 7674674271766769500168) (lf 16309182611) (lf 16309182611)) (node (lf 8657838145) (lf 1098979471933669432) (lf 8657838145) (lf 8657838145)) (lf 13087604832)))) (node (node (node (node (lf 1204359) (lf 95668451377198) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 1116992771199860790) (lf 12550758539) (lf 12550758539)) (node (lf 9076798001593970114710) (lf 891789696731217932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326221) (lf 127550597431364) (lf 3326221) (lf 3326221))) (node (node (lf 13624254603) (lf 79171279847440) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258023) (lf 860285395295158292) (lf 65424633258023) (lf 65424633258023)) (node (lf 6912794663) (lf 81371108769812) (lf 6912794663) (lf 6912794663)) (lf 3506497)) (node (node (lf 14161436819) (lf 105564391079960) (lf 14161436819) (lf 14161436819)) (node (lf 8389140541) (lf 122607492284464) (lf 8389140541) (lf 8389140541)) (node (lf 16443662515) (lf 134148203773988) (lf 16443662515) (lf 16443662515)) (lf 3309941)) (node (node (lf 1826977) (lf 837765199477293102) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 1044950569250971730) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255135803) (lf 127550328700976) (lf 8255135803) (lf 8255135803)) (lf 105564055535640))) (node (node (node (lf 4630683653) (lf 107214866694202) (lf 4630683653) (lf 4630683653)) (node (lf 855780147877691534) (lf 136347764326496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778319) (lf 7674674273965792755724) (lf 778319) (lf 778319)) (lf 3408159)) (node (node (lf 1155205) (lf 927833891879370768) (lf 1155205) (lf 1155205)) (node (lf 9076653868811560468630) (lf 122605479493652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257833) (lf 1044926379994693668) (lf 15638257833) (lf 15638257833)) (lf 3195211)) (node (node (lf 14429642899) (lf 100063880069144) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288241712) (lf 860288695843356722) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121147447) (lf 134148203937828) (lf 8121147447) (lf 8121147447)) (lf 3539325)) (node (node (lf 4362346513) (lf 102265856409658) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929432590) (lf 8559955857719852957704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1007711) (lf 8560136024794692288562) (lf 1007711) (lf 1007711)) (lf 11274575900))) (node (node (node (lf 11208302727) (lf 107215269625920) (lf 11208302727) (lf 11208302727)) (node (lf 133602945163411) (lf 891787499385962504) (lf 133602945163411) (lf 133602945163411)) (node (lf 1876163) (lf 747678905225494548) (lf 1876163) (lf 1876163)) (lf 3162411)) (node (node (lf 9346855575561) (lf 9150404794865009737744) (lf 9346855575561) (lf 9346855575561)) (node (lf 105565532897448) (lf 108858027065380) (lf 105565532897448) (lf 105565532897448)) (node (lf 1639378441399517284) (lf 127550328537124) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293529)) (node (node (lf 84628054252196339615170568) (lf 136347495694360) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1663171) (lf 122608163520572) (lf 1663171) (lf 1663171)) (node (lf 66528440393833) (lf 1098969576328691750) (lf 66528440393833) (lf 66528440393833)) (lf 878297594512916496)) (node (node (lf 10846928735012479320070) (lf 11275305050) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448465) (lf 828737101985349640) (lf 14027448465) (lf 14027448465)) (node (lf 1827007) (lf 846777889579302968) (lf 1827007) (lf 1827007)) (lf 107214062026798))) (node (node (node (lf 9731907719) (lf 13087015002) (lf 9731907719) (lf 9731907719)) (node (lf 7852154901) (lf 76972189843468) (lf 7852154901) (lf 7852154901)) (node (lf 7047258149) (lf 801722104780570644) (lf 7047258149) (lf 7047258149)) (lf 3359031)) (node (node (lf 936836693155233932) (lf 79173159436304) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399583387) (lf 134155384815652) (lf 103916399583387) (lf 103916399583387)) (node (lf 8657936465) (lf 101160975794212) (lf 8657936465) (lf 8657936465)) (lf 3342691)) (node (node (lf 85835946946058649289785356) (lf 927837185984806940) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15503909063) (lf 12818677828) (lf 15503909063) (lf 15503909063)) (node (lf 136905775456441) (lf 846777889042399280) (lf 136905775456441) (lf 136905775456441)) (lf 1116999919636250640)) (node (node (lf 128105521160359) (lf 7896071250339426730030) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728661) (lf 846751501300236296) (lf 1728661) (lf 1728661)) (node (lf 3187075) (lf 1098981670956597308) (lf 3187075) (lf 3187075)) (lf 11275304995))))) (node (node (node (node (node (lf 286725) (lf 837765192095219747) (lf 286725) (lf 286725)) (node (lf 127554691580040) (lf 963865984212058158) (lf 127554691580040) (lf 127554691580040)) (node (lf 48934106587207) (lf 9002902895471056437256) (lf 48934106587207) (lf 48934106587207)) (node (lf 3318163) (lf 1044938474891575356) (lf 3318163) (lf 3318163))) (node (node (lf 756683911430455428) (lf 13087244384) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7852204069) (lf 945832893937762316) (lf 7852204069) (lf 7852204069)) (node (lf 7852564517) (lf 8560117993903508357140) (lf 7852564517) (lf 7852564517)) (lf 3277113)) (node (node (lf 5570207763) (lf 95660598853656) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 122606687125542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13577380159482652917808) (lf 936852081955274788) (lf 13577380159482652917808) (lf 13577380159482652917808)) (lf 3178861)) (node (node (lf 270363) (lf 1116992771199516700) (lf 270363) (lf 270363)) (node (lf 15637995657) (lf 134155384815684) (lf 15637995657) (lf 15637995657)) (node (lf 1153058410315284712) (lf 1044936275599491120) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 11275624472))) (node (node (node (lf 1597587) (lf 927841589735833654) (lf 1597587) (lf 1597587)) (node (lf 1392780) (lf 1116994970223116346) (lf 1392780) (lf 1392780)) (node (lf 1549304248956297302) (lf 76973061996556) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3522833) (lf 1098992666073202768) (lf 3522833) (lf 3522833))) (node (node (lf 1155085) (lf 819734300642738192) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 105013293121556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040911047) (lf 1098959680724205588) (lf 16040911047) (lf 16040911047)) (lf 3227973)) (node (node (lf 1677893637) (lf 819750793317302296) (lf 1677893637) (lf 1677893637)) (node (lf 532543) (lf 4563918896) (lf 532543) (lf 532543)) (node (lf 16309182643) (lf 111056580591652) (lf 16309182643) (lf 16309182643)) (lf 3424633)) (node (node (lf 1826967) (lf 1116988376374771758) (lf 1826967) (lf 1826967)) (node (lf 1053955576127045770) (lf 7248535640) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926889558125) (lf 134148203937840) (lf 70926889558125) (lf 70926889558125)) (lf 117660831105048))) (node (node (node (lf 81373256810629) (lf 107214866972730) (lf 81373256810629) (lf 81373256810629)) (node (lf 35737416622097) (lf 666607518017028104) (lf 35737416622097) (lf 35737416622097)) (node (lf 106390194929471083827036192) (lf 1098955282677858316) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3178789)) (node (node (lf 9731956875) (lf 92368641425424) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023607) (lf 12818186276) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315742795) (lf 936842186350477348) (lf 7315742795) (lf 7315742795)) (lf 3457359)) (node (node (lf 13745439023113) (lf 963875879145439256) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197728441) (lf 1004418177570586674) (lf 141300197728441) (lf 141300197728441)) (node (lf 16712130803) (lf 828753594659766310) (lf 16712130803) (lf 16712130803)) (lf 3506559)) (node (node (lf 1335331) (lf 963875884648546368) (lf 1335331) (lf 1335331)) (node (lf 8191291231262545068174) (lf 828737101985251336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2105591) (lf 1044932977064706098) (lf 2105591) (lf 2105591)) (lf 95668450738204))) (node (node (node (lf 13356032135) (lf 1117005968225271886) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376418857106) (lf 122604674023432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1892515) (lf 81368424251412) (lf 1892515) (lf 1892515)) (lf 3359023)) (node (node (lf 44531361882121) (lf 837748703850086416) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 122609640030244) (lf 1531963) (lf 1531963)) (node (lf 16040943823) (lf 97861098684452) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 3959660571) (lf 102265856147484) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 122608834625604) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528305946681) (lf 7674647268860702900266) (lf 66528305946681) (lf 66528305946681)) (lf 864780748316999696)) (node (node (lf 127005338443943) (lf 7084369475098456277038) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512453668972421186) (lf 801715505026449416) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8658067553) (lf 1044936275599589432) (lf 8658067553) (lf 8658067553)) (lf 113260973285454)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307492130979886) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 1116988373153300526) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426915254295) (lf 1098953083654602760) (lf 65426915254295) (lf 65426915254295)) (node (lf 3211529) (lf 945870276460675140) (lf 3211529) (lf 3211529))) (node (node (lf 2885787659) (lf 783705503086870544) (lf 2885787659) (lf 2885787659)) (node (lf 7852236821) (lf 105013292859412) (lf 7852236821) (lf 7852236821)) (node (lf 1892455) (lf 7674692292762348781588) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 10403094675) (lf 117653515763736) (lf 10403094675) (lf 10403094675)) (node (lf 4362575931) (lf 122606687289382) (lf 4362575931) (lf 4362575931)) (node (lf 7852679219) (lf 1098981670956531748) (lf 7852679219) (lf 7852679219)) (lf 3285391)) (node (node (lf 188431) (lf 105561438289948) (lf 188431) (lf 188431)) (node (lf 15570878600) (lf 108858899685446) (lf 15570878600) (lf 15570878600)) (node (lf 1153058410315186360) (lf 1044938474622779440) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 107214061027352))) (node (node (node (lf 1409359877) (lf 100066497658934) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 1116998268757999680) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 76971719917580) (lf 50033349713947) (lf 50033349713947)) (lf 3375389)) (node (node (lf 1206980094371930122) (lf 79171279880208) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 135802102669479) (lf 1004411578487455764) (lf 135802102669479) (lf 135802102669479)) (node (lf 15503777959) (lf 801731996492808228) (lf 15503777959) (lf 15503777959)) (lf 3162439)) (node (node (lf 1677910035) (lf 95663551791128) (lf 1677910035) (lf 1677910035)) (node (lf 1581247) (lf 122608834625584) (lf 1581247) (lf 1581247)) (node (lf 8121131109) (lf 114356457701412) (lf 8121131109) (lf 8121131109)) (lf 3187075)) (node (node (lf 2214830105) (lf 963870387090407478) (lf 2214830105) (lf 2214830105)) (node (lf 1712269) (lf 134155384815724) (lf 1712269) (lf 1712269)) (node (lf 14020102025499227619388) (lf 828760193877082162) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 136350381572120))) (node (node (node (lf 4764803079) (lf 963877535526600768) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381430800) (lf 1004393985495842824) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 876647) (lf 846758097832935444) (lf 876647) (lf 876647)) (lf 3309861)) (node (node (lf 11745222795) (lf 7895990169053459496976) (lf 11745222795) (lf 11745222795)) (node (lf 8120639513) (lf 122607492284452) (lf 8120639513) (lf 8120639513)) (node (lf 16040943787) (lf 103358119936036) (lf 16040943787) (lf 16040943787)) (lf 3244369)) (node (node (lf 48929945329673) (lf 1117005965339246616) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231119008) (lf 105015709040696) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577880279) (lf 6936777503711955402790) (lf 16577880279) (lf 16577880279)) (lf 10939531331)) (node (node (lf 417827) (lf 105564391571520) (lf 417827) (lf 417827)) (node (lf 1712209) (lf 936823494652755976) (lf 1712209) (lf 1712209)) (node (lf 2056431) (lf 9002947954557074407474) (lf 2056431) (lf 2056431)) (lf 113262784528412))) (node (node (node (lf 13745036271621) (lf 117660831137878) (lf 13745036271621) (lf 13745036271621)) (node (lf 3825623061) (lf 1099000913752653832) (lf 3825623061) (lf 3825623061)) (node (lf 1990851) (lf 1098959680723877908) (lf 1990851) (lf 1990851)) (lf 3522863)) (node (node (lf 82209907356971112272592904) (lf 9150449830861283524624) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 94902964506261946789871642) (lf 127550328922148) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040714415) (lf 97863783039012) (lf 16040714415) (lf 16040714415)) (lf 3473761)) (node (node (lf 6107127819) (lf 11275026460) (lf 6107127819) (lf 6107127819)) (node (lf 12027664488512300269574) (lf 114355585286212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 113643749955258445950943288) (lf 846774590507466800) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 963859940119330832)) (node (node (lf 127005875364007) (lf 9150404811357684154414) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222074355730) (lf 801715507710803976) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8658034753) (lf 1044936275599753272) (lf 8658034753) (lf 8658034753)) (lf 11275075619)))) (node (node (node (node (lf 1335429) (lf 95668451147822) (lf 1335429) (lf 1335429)) (node (lf 12550791339) (lf 9150422830154240180278) (lf 12550791339) (lf 12550791339)) (node (lf 999917328870719638) (lf 76969035464716) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178765) (lf 1098992666072973380) (lf 3178765) (lf 3178765))) (node (node (lf 9597722763) (lf 927820693310210064) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 1004393986301149204) (lf 1499191) (lf 1499191)) (node (lf 7449927751) (lf 936830091722784788) (lf 7449927751) (lf 7449927751)) (lf 3408193)) (node (node (lf 14161207443) (lf 95668786282520) (lf 14161207443) (lf 14161207443)) (node (lf 8389107771) (lf 1099000915765919782) (lf 8389107771) (lf 8389107771)) (node (lf 16577896691) (lf 5906137124) (lf 16577896691) (lf 16577896691)) (lf 3506545)) (node (node (lf 1319063) (lf 8322285596) (lf 1319063) (lf 1319063)) (node (lf 50033081278475) (lf 945870277333106768) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389615675) (lf 114354578554928) (lf 8389615675) (lf 8389615675)) (lf 102265520603160))) (node (node (node (lf 2483134469) (lf 107214598537270) (lf 2483134469) (lf 2483134469)) (node (lf 96218744414351) (lf 117654187360342) (lf 96218744414351) (lf 96218744414351)) (node (lf 794719) (lf 801717704049704972) (lf 794719) (lf 794719)) (lf 3490077)) (node (node (lf 1155211) (lf 819747500822282256) (lf 1155211) (lf 1155211)) (node (lf 9076653869361651925158) (lf 122605479329812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1621361843598311524) (lf 891803990382395428) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3293511)) (node (node (lf 3691175955) (lf 864791188308672536) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 127550328922160) (lf 1581121) (lf 1581121)) (node (lf 136355885498596) (lf 115455969345572) (lf 136355885498596) (lf 136355885498596)) (lf 3416479)) (node (node (lf 2214797329) (lf 864793394311331898) (lf 2214797329) (lf 2214797329)) (node (lf 61028331806791) (lf 666607514862911496) (lf 61028331806791) (lf 61028331806791)) (node (lf 1056887) (lf 846774591044419634) (lf 1056887) (lf 1056887)) (lf 10939760664))) (node (node (node (lf 4765048839) (lf 107215269396544) (lf 4765048839) (lf 4765048839)) (node (lf 92487031319406406267060242) (lf 105012487815176) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1892581) (lf 1044916484390027284) (lf 1892581) (lf 1892581)) (lf 3227943)) (node (node (lf 13892968591) (lf 783705508321542160) (lf 13892968591) (lf 13892968591)) (node (lf 136902151184567) (lf 122608163455012) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126030764498567338) (lf 114354578391076) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178841)) (node (node (lf 84626873552489231146975240) (lf 117656066375704) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 614467) (lf 1044940129259290680) (lf 614467) (lf 614467)) (node (lf 16577650871) (lf 828753596807315494) (lf 16577650871) (lf 16577650871)) (lf 107212047613968)) (node (node (lf 1315106069256880132) (lf 1117010366607327318) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6510223377) (lf 74774038741000) (lf 6510223377) (lf 6510223377)) (node (lf 2023615) (lf 1044932977333436466) (lf 2023615) (lf 2023615)) (lf 136352529055772))) (node (node (node (lf 1188963496369373188) (lf 1117010368419266646) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7852236851) (lf 1004393985764278284) (lf 7852236851) (lf 7852236851)) (node (lf 7315726437) (lf 7674647256766074994708) (lf 7315726437) (lf 7315726437)) (lf 3375413)) (node (node (lf 88520417976457) (lf 963849491537641488) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399648939) (lf 14966161444) (lf 103916399648939) (lf 103916399648939)) (node (lf 8657936489) (lf 891813885987192868) (lf 8657936489) (lf 8657936489)) (lf 3162467)) (node (node (lf 102264984453258) (lf 819750793317302300) (lf 102264984453258) (lf 102264984453258)) (node (lf 14430101703) (lf 127556167467076) (lf 14430101703) (lf 14430101703)) (node (lf 113643749955257345633878072) (lf 1044932977064558640) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 89619862126608)) (node (node (lf 8486322021408760414342) (lf 837765194645454894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605092909203) (lf 8560117987306438590472) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018049) (lf 936852081955340348) (lf 17249018049) (lf 17249018049)) (lf 136350717116451)))) (node (node (node (node (lf 1597575) (lf 107214061666350) (lf 1597575) (lf 1597575)) (node (lf 15772115115) (lf 1116992771468492854) (lf 15772115115) (lf 15772115115)) (node (lf 66526963769431) (lf 936825693676011532) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375377) (lf 1099005860212703300) (lf 3375377) (lf 3375377))) (node (node (lf 11476787339) (lf 1116971880478343184) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 801722103908155412) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040927463) (lf 1098959680724041748) (lf 16040927463) (lf 16040927463)) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 117659019165720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311901) (lf 101159298072624) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577880275) (lf 936857579513495588) (lf 16577880275) (lf 16577880275)) (lf 3252619)) (node (node (lf 1269911) (lf 864786797241565230) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 115455969452114) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315707) (lf 7248314416) (lf 16846315707) (lf 16846315707)) (lf 107215269134360))) (node (node (node (lf 4630814725) (lf 102265520914490) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260774) (lf 122606687084582) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827031) (lf 9002839847275296391180) (lf 1827031) (lf 1827031)) (lf 3440927)) (node (node (lf 1171471) (lf 963862688898400272) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 1099000914557960212) (lf 1515577) (lf 1515577)) (node (lf 16712016101) (lf 91266713174052) (lf 16712016101) (lf 16712016101)) (lf 3244363)) (node (node (lf 12282159239) (lf 963872580610506776) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 105015306387506) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986896951) (lf 127550597431332) (lf 7986896951) (lf 7986896951)) (lf 3359103)) (node (node (lf 6509830161) (lf 102265856458810) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967751) (lf 9002677715489687502856) (lf 131405666967751) (lf 131405666967751)) (node (lf 974943) (lf 9002857882564526833714) (lf 974943) (lf 974943)) (lf 11275624476))) (node (node (node (lf 13355786375) (lf 963883583041880142) (lf 13355786375) (lf 13355786375)) (node (lf 133603213598867) (lf 909801897895477256) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876131) (lf 747678906567671828) (lf 1876131) (lf 1876131)) (lf 3195179)) (node (node (lf 26939175854093) (lf 819734305340571664) (lf 26939175854093) (lf 26939175854093)) (node (lf 1116998273120780456) (lf 122608834625572) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1957999) (lf 7248150564) (lf 1957999) (lf 1957999)) (lf 3359067)) (node (node (lf 84628054252200188107210760) (lf 8322285592) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1728707) (lf 1004418178241675324) (lf 1728707) (lf 1728707)) (node (lf 66528440295513) (lf 91266713583654) (lf 66528440295513) (lf 66528440295513)) (lf 819744752043212816)) (node (node (lf 10847144907794593103878) (lf 136350717116512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448465) (lf 74771354484744) (lf 14027448465) (lf 14027448465)) (node (lf 9445859000902036996286) (lf 9002857885863061717048) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 102265856147491))) (node (node (node (lf 11342520455) (lf 136352529055834) (lf 11342520455) (lf 11342520455)) (node (lf 4094107685) (lf 122604942295052) (lf 4094107685) (lf 4094107685)) (node (lf 7852630117) (lf 9002812830075578630164) (lf 7852630117) (lf 7852630117)) (lf 3408183)) (node (node (lf 936836693155217544) (lf 1116971880478933008) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001394393259) (lf 122606686961702) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315529777) (lf 1044936275599491108) (lf 7315529777) (lf 7315529777)) (lf 3178857)) (node (node (lf 10478020867438799962132) (lf 95663954444316) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14430036103) (lf 7248535620) (lf 14430036103) (lf 14430036103)) (node (lf 141303956283625) (lf 101159633616944) (lf 141303956283625) (lf 141303956283625)) (lf 89619862355984)) (node (node (lf 128104447402121) (lf 864786792007073838) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443400341) (lf 936823494653018120) (lf 16443400341) (lf 16443400341)) (node (lf 3219847) (lf 8560226102284798001212) (lf 3219847) (lf 3219847)) (lf 11275624572))))))
set_option maxRecDepth 524288 in
private def p24040 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a2fdc5fb001d18c60da8437088a1bac39b863102ce05fc39a85970b5e1ba43a0868904fa0bca177c32905dd0bce19482f285eb0ca417a4431887210c21dec43d07790e6e1ab839a873f0d5c1cf439986ae0e621f6c35907d9110e21b84429deb070477a4ee183a23b82774c1d31dd13aa62578ea89d7f06fc75f4e938bea3a4a355c4cb0d553b0e0e18ec29d5f149c7574e7586a639d2748c3291d213a261aa8e88847f0cd411f4245866a09121e6c44107990e9e1ae83a69c7f075471f43c788820f1a1e2c44107890f2e22083ca856f0ccc15b42bb86660aea15ec33305790c2e198830a860b0cc4182430386620c0a0fbc1d103ed07e60e881f884c30754130426583aa09921fcc35f07f107c60e881f0883b10fc20e441b887e106a20cc43f08310ad619982b485730ccc15c426983aa09a2131c1d504c5099e0ea82668443074c110438186b60e0220ac43f0829105e21f841686970cbc1a54349865e0d2277bc35b1ded39ce21f8e729d1b07547464e7b866639ea732c1d11cc93c260218ee302553c1e24585369e0b336c624814f17853c0e0ad8f018dda18ae394862a848307c40fb84a904813bfe1f080fa81a708f406980cb010d18f631e81929dfb00f41b34efb8916131477cc4630a6d1a0639486808e3b199c38e4e8380ba3a0a77bc067095e0e02067c0d3019e00a277ac4370bea110a779c16702fd3bc60da86f502fe18e63508638888f10dc2234eef8dda1c9e39487269ddb010c0434eeb86be100a774c35d09aa11ca183c331060d084e264808f08aa084c37e86658d261992773c019003e021a772cedf1dc13b8e00e80869dc301740fb4edf895a12a42ef4edd842e0c12501c24b14053b6e249804f096e01dc38186138dce184a0f9c1d1094a07ca76cc0c10469144e24d8513053a11540f0860b0df90c2619883089daf178c29685ae84870cd41214bdd97ba3b3276ac47b096d3b4e11f8ed189da13a42394ecf880e10aa766c1cd011e0852765c391071e0efc1c04ec9872238ec1c74bdd9cba185a5d8cbb117ba039c6154bb181d203ac5d84ec798c62f740a78d849c8717342e2858e8df717942d7436580720d92355c1cd012a0852333c6e70d55198635686298d2618a232bc46108c6168a311c4af1c8504de1eb81bf0be210dc271832d01820b9c37486ef0e821c5431d86670e7e188c3898ec5046a03c407985050a0e083424a804d011e00b42648477042a198c33086e70e3e181437d8657001e11540f081370a7e064c2e181630b260c22762c4e3065a092c06082329d87032c07e4ec18bd20cfa75fc4370be20f5c2224ebd83860d3275dc35306cb12041b246d588fe1b5275cce5d0c8d3ade1ad8441087e0e0275ac155029e320a759c57d0b0a177a33ac095042503fe397867481f703fc0cc80fa9d633ac424384831c413ac668d847f1a39389e7588e15090a389a758c47f0902385a757c11d07f10a9619582a48c1f183c3524e93864e3a4a756c03306c93aae1ad806301ae0e02754c2a91c853a9e0148e4704ba0ae2752c6951d471d043334ea18dd63a7e39b863083eb07440fa4e4383a2390a1a7c32f0bee0b5c1a74e9d865e0d3a74dc1c301fd3a660b484328793110406b83c89d2f10dc0e08e93088a3a5634e86f18de61bc2749c1c106853a462ce817105e53a3e25c85869d1b149c08e82649d17032c0e180f89cfb115473e84dc9d13127402b83729d0f072403a8e858c92183e398860e9d07019c1c74591875e0e422c6c5910b8e1632740c5fd0d45181e1b086ab0c0e39fe32781c886c30d4c1b04e7d8e0e1cbc37b436786a60d9a73bc36509ba1a9c384c71f0e11197673b865c9cf7155c0a182b89cf3039405646bb8d7639de39786a283af00e40e6848903ad39d6242803d06cd39ce2ab8143083139c60da8193088618ec3a086e89cdf064c37087370c7939b62bc857f0bbd39ae09a853b02be15d4734c62d0de61caa733c199032e090c2e982ba9ccb12940fe82ad00ca07da731c6530255397e26384dc8ca7043c08681aa800f125400384b71cbe194a1e4c4ef0791398619a82409c73075471c465b88820f22305c60b0cb51ade37386b68d5f1cbc35d45fd8bfa1aba003c007000212540ef4e5f8e5e1bfa72ec72f0cb9396e35886bc9cb3132472c46d58b521372301c6030da91c0625b85ff8bfe1c02358c5ff0d61396638384dc9caf179428346558e62195211ec3350479395632a87310cbd394e2f585709ca31cbc3294e4f8e3e1982726c495096d392e3778e498e2a188a0a0c13d028200a2723c13f027600a21a6c32f06993916060824701e5390e03381f69c831a243a0873286830c9c1a04e3f8222099250cce3d14320b3c1628936943338f450c82c3129538f616682c1059624ea71dc3db070138e6088851d04c938de15482e0839307240eb4dd79b6a375c71b8d0f04da36fa6dacdb5050609ac13f8cf09c0f381c141827f19c138de138828719c938c671887690496203a71acccf04f635ba6ebcdd71b6b36d413b828d19c536d668182731b6938ce124824d1195381e666828d1b15375e6798da904f6377a6c8cdd704d6363e6c884ff09f2363a6c8cd910a02381a6ebce331af214046eb4e3389fe13e46bb4e31849209343ae4e2f80c201940d54e2d8492093446a436386a60d8a715c1c1067d) (q (ReplayFast.packedGroup 6 0x28827d9c5950bce06d47af83211f653efe0df80c31f7e111a800c04d006601dc7ffc60f06c53ed62f38fb48193031c06480289ffb059c7fdc59705e53fe62aa82bc9ebb06fc1e98f5c9fef0b6c7f84ff58d021a327f9c48906cd16ce75685b29fe317dc74e4f3586323cd27f7c6850de93fb6212842114753fae0da81691e2f3c5c221411b8592046a7f4c2c9026614f41534fe789c21bda7f2c14308393d4e0dd8f529fc706ec0af4fe18a7615c208dc1331fb9045e08d811703553f7e20f890e9fbb17b40dd84251ea528ce0dc831d0bd20b2c19f48f391e60f5c1ea8a3291e723fc1e888f29fb713bc06b83ca8e3b12141b3871d0a613eae09c8faa9fb33ee46eb4fd78d161a5a7c4cf8906cd3f560de8ec50be63a8c34a83429fa7030c0d883d31ebe1a0e72580f081c304e42a181930d060a9206fc167065206c4070817d01be039431d862b02ad0386319862f0c56182407081569fa301340f04fad89de3eb27e7c23d1f9b068c15e4fcb824a06bc0bf4fc98b2a16c27e3c24b0a093f1612589809f8718b43414fa39f4605fa5f1c27b17c53f0609d82b49f7f0eec7dec6c70ddd3eee1298e909f6304e47d84fb9822209827dbc14308353ed62218fb39d5a16ba7d8c43b0652150c12982a50d0a1c827d7c0cf04853eb606b82429f57150c1524fa98dd2111231ac0f30c6a05fa7d3c2d51d3a171c2e48f969f4b1cf40c04fa38c6e1a3a79ac1670b2e3cd40c04fa18c5618ea7cfc47b06cd3e761c980a707613e6e10c8e609f330bd421986930d1d11562ff84549f2b078c11f823d0ba63e527cbc1e304863e560d182ba9f27141c0ec84b304093e460b582f29eb70c8c7ad4f8f875e08b27c6c32306993b7606b8edc9f1702b430e86ac9e87085402686050cc5048e0918f429f1312dc7c3c5ff0d493a6674c80869f0b14ac1f184029f071a4c0b485950326102c2184f8186f60f1a78ac1c11e293dce10e8f729eff0ddc1c54f7d8dc21baa7bdc34103023de631b869c9ebb030c0784f4f9e9e0d9a7adcf5d042e0d340ca81991eb53dde2e78f389eeb07b47b9c25900513d660b383191eb1190672486409ee31b843624f6f888e3c040b0470d8c3a1c327b6c54f0bbd148629085de9ed713941194f69896e3d9e2ff86489ecb17241214f63841a08a27b0c31f0bd20d027afc5e708893d7610b85c50b920c240d08f38826f092c09b4f5b9e72173c1844f598b2e0bd27abc3410b623d5638d86969e1f3c3c2824f53888e3c040af4f5183b2081a7a7c6510d593d36751861e9e97086c26b4f49867e3c340af4f479c8e0aea7a2c0c507793d0e0b2817e9e8302e405a80289e7f0f5c1268f149e2313847884f1b86823c6c0784f3d8b3e05cc12f830a9e77032c79cc2171cc13cde74f863c9e6b16c439ec6390e793cce04280fa9e63060431a80f09e5f08341134f2d894a07d2795c369096601ac1c74f2989c20eea793c1691e4b16542194f2386ee0f2c2e9841a9e4306d42224f1f8be60d0278ec0f31e37189434e4f198196398278bcea103013c562fa83411e273a542224f1181860eea38cc69f0e313c3e77284469e1b18b434e4f0b888a3b9637887169dbb13bc7304ed98d860ef231ace490c693b4e30186a89d8316542184ead8e361baa753cebf0ccb392c07946438cca190a74cc05900b606aa74bc1930df13a3e31387189d0f006c0434e7786ee106a738c0c301e539ae668848519c1399e2f384429c8b1a4437a4e3b823a149c1334e2b8b5e11fc2d84137866204da109c1cd04251d261998ea68e8f10dc738451386a639da120c1d10481072e0e585128e8b0cd4769474383a23b923a0c0311d0d1cfe2118e6a864f0c9c74b4737865a3b6239ac3351db91cc61938ec08e5f0d4c7564675899619d2394c4391d31066e0cd8e668e3f1524747471588fa07221a1c327068508ce1968232842307341084215839a0852379c1bd1c89111621b844486db0d541b6437386aa0dca153c32b054d07860e581e083bf072c0ef41dd8396077211ac32d04690e761ab839c85470cac15142a186560a82178c32905e1095e0e782568dcf0c9c715433f864e0cfa19ec32706790cee193833a8dc70d6c71d46a1807a0d8a1f5c35907d50dbe1aa836e86e30d541b8437586aa0dd21f3c35907cd0fbe1ac83ee87d30d641f44433887210ca1ddc43d077518fe350863e8d3f1a8434f46918d421a42342c6a10d0919be350866e8c4f1a8431341938de6064a31bc6f30c6d1b2637986c88d271bcc37146258de61892316c6f30c59003e349800e8ce71a4c33946518d26194230ec6930c39185634986148c0b1b9c30246dd8dce1b7230dc6e70c351c4e38a87128d8f1c54363466b8e2a19aa33dc7290cf51c6e39b87348dc31cdc370468b8e6e1a2a33cc7370cf11bde3a086f68c131d0430446df8e821b7a361c7410d851a263a086888cfb1d0433e470f8e1e1c6a36dc70f0db51a1e38786868d9f1c7c36746bf8e3e1afa338c71f0ce1186638f86188db31cc436c46cd8e621b32322c72f0c8917ee39785fa8da31cbc36845c38e8a170a390c7490b851bf63a185c28df31d1c2e146f78e7e170a2a2c7210a89115637c84548c8b1bdc22a46438dfa11520c9c6430325190632081928c7f19140c9463b8c7e064a304c63b0325003e304800e8c0b181400746018c02) (ReplayFast.packedGroup 6 0x5ec36986030d621aa41b983b980020d9a0bdcaff161a101c583847b096617745848a3f211e10d481e8a77165a00d40488367020e1a8c35683eb07d217f430e85110b3210bc1b9836d00aa01441dc8b13016205ec0c984f70df140f657f83690966427a2eecaff06d212cc1d4838a85bf2c5c2b18b0e8483172c0ce805d03f60aa481f82df08c6098c1a682a90bba06a412046b78d6e193a597c02f20792bfe59784fb15fd4246259838e972310fc220909094d329a43824b2f887e11045c84aff887e11045978ef715fd424e018871484830bdc120508fa1261124806908ea1570fe420150a99dee2c0a853c031009a40be8178076a14b01140955093887e110484950a38552098a84fc3af07152cc60ad8f0d067d2cb684f8b2d16622bc41d490a189f22b927c3cf871da912d635184b50c893b6e0168edaa13f2cb457b509d809a1d0284dc295213319ec3464b2d806e2bc423e90990d5a0d9c5965099806e29a45784b2d965a2bc476c864f0cce00dc23e836709f62e0284ac11102553b6601b871496773da40e44b3196622bc401c8b810072425a598caf116622cec23c8b8106ce1a942ff8ba9087e11042b18ed5203612545c84baf876a0dc259dcabd166210045d74b31957a2bc4598840109f62cea598caf11db2131c5984ed995e23b64598c4fb16613b6655e8af108ee0ff4048909706ce425435186ad0d4e13e427d84f300d61abc30e87091666412c1cf905501621b5421780c301c60e3c0bf83691db218ba84bc4fb16594256048847706ce1a8c35686a709f213ec357861d0e122ccc825839f20aa02c436a842f018618d60d88634a1271254249909195863bdc56f46418c8203ca55ecabd15e213ec54d508f887e110424a8493160e3bdc5b3508d9dee0e3a5c8cb131dee2e425bdc11104cd2bc65bd904f15e1414628e9050a11704944c9437180ae12741b850899dde15d2843c4251471421609a81bb0842179c78184429d6f017c75b508389020d82289c4810a2539fe30d8e7ea103029426a83a6a0ff044483ec51d04cd41ee3938574a0f310fc83150778906403283ac2bd05c141ce296895ca0e33a7450c4f6b818a3daa837cee5088919863308128a0db10a436cc6d90d4941ae2f883d71d7e3b9677285068c0318643004f559eaa16ba834c02d01ca419e817807aa0cb0f841c5506386be3aba830c47b20193d5e2f485951ead417e0e88204a0bb40c447c41df80ae077a82dc4a5207d416634582f297732ee413d827d17692ee65dc82911789415e17b82a904c13d9e7b381c8a0ab0244056505185ee099a825c091098e0e7281fc2a903ed3f4624a8fd0a077124c25b5021855209927f2c5571fc93dee1c0805f07212ece01b803117653d3e7698366959b413c5664aa7959a413c5534e5f8e5a15c2553cacd151e2cfc13c8aa6975b06cc7bd4af9821614541f64aed829e01da56ac489007e0d9a568c4c909b91cb634f872c959b2a3c5d6902115a22b3456a827715f22b640f98333065e0b842ad858320962bb424a8af395e63b5272dc44d06cd2a760268a9c975b2b34198832f04d60c9456a4a9d86ce183c03b460b8c161ab2547ca9d06620ccc1978fb904c614741928af9151e0a3c56a4b839ca2077a54ec251153a12242438b82953b403454e4b5786ce3b4c1f54b4b8042098254eca9d154e0a441288b82953b0cc41998fb89527013403b4a698ca21c52303c03f1e9e1c520f9ca93207629a454e81f308fa2d2c3038b3e969729a454e803f167d29a65a58a6916512d2e5a58a9d03e611f40e48a9d03e611f47a74b4b953a00c401f826d14ae2a4c81f8b4e94d307cc27d8b7c83e707cc5498a69207e2d5c54e826d169529a60f98bad03e62a7453480310906396c327866706ce2dda72dca9d09062cf601881c895e71c0c33383608e1b02c43868e5e958f396c1ce4aa3849609344954a9d83e62bb456384fb15e507ce5498333066a07cc0fe9055153a2b448288a8e953b41545498333066a07cc0fe903b153a2a8c13c8b3c953b0a1454e505586662a4c19a84a503f2414e00e801102552a76136903b15394146137903b159901d601983670c1e01d2827c03f0912181a321c4cb0c861aaa826c61500ed197632e8366a03f407c3814b4ba0762d2a825d04b08fa11ec56c504b96ee1224576463b8d0218ea824c1351fc2411e734815aa08b013c03b504381ca01d2820c4690a6d40fe0fd9016a07b013c0a68076a0770cc4199833504c609842319039803a07e25c1c33106662e0c5828b3ea06f023c056503589aa0294110445588aa12da819c6030d6940c6211842511ed23e647c889f084223fa817ce85039140b6257806703f140ae0aa8076a053124c1b65027812a132c1cf5025812202c2811c11d0a4e09a2797c0a71e5d2c1628e82629583023c0584a9395262b02580c4c91d992a4e5498b0104e62c14810c331065e0c9280fc66706cd4076249804f06e5406e2498ed4962b145408583ea95270cc419982631f721474549829116294066199832f05b9405e199833500ba07c27e3c4e31f8d405618e8730a0270ca42cb86f6a02319f434a500f8be606f41268f1aa01b00fc303500b83a6074411f500987ee1072290c5250a41401e2cb85b0a00b32146f6829119f13e6e01480cf1f35400e73082430436079c2394a218642))) (q (ReplayFast.packedGroup 6 0x7440ea82b6a2573bbc2b95129864244a2876c1af08861bb4375862b1d3e43b40ad51298a5a15c62b88442a24f127c2624fa39ffa0c640b38fa2994b0ddc33c4b0989d62c22651cca509f6328a598c1b9166144967d38fe49663049418d8b30a2470d7c1ad8414a24314cc2394fa783aa0d7c293847283370b547d381e30335447e261858e858f0b1c83d511d87e2100a88dc27d19d51c9629384028b6f074c0e890968aef050420d45738aee16dc2b9467987e210522dac3f11ce50a4e129853d052616d433b818b223516d614986770cf21a2439282f30b6a15ba88dc67d1bb115c637686eb0e4e1c6c2b885b91dad44665098a15219e27c288bc59502d216bc88ac73d02fd444e09989ac854b1a0415246018c0202c2888d0470ae1443e4f6825313ed443609290d2a21710942f68446854319f415051098042007406c42a18d120a8411882f0a1ff050c15e50eb824a0c8481f86ed0dd618ac74f8159031618a2869c32121d516ce2f6852d207e0c842d94f6f8376111c3758e9f024a3c0c7b7818b01ca05f2778cef1088926be0998135135d162616b85889fc706ec0db88c296a72d4c87f8fe31a812d565aa8d3118a609f467449d78842275a0c3c18721a53f8e13e829119d91cae09985eb02363f8c280862d8c5a1cac83d4bed97aa09ec5f651079c9203ba77ac31f1de944160998f52a20704cc6ec4f138bea3c4c37351018be2111a87fcb5318ad43f61e88630a1f7078c17050678062419a87cc22f03f143de1bb84f09f433e840ad50f5823206aa879c3d1023543c62d286f69cab077c72a867486eb12741ba4e69884a17b40af8e690ae143be8068de897072e0c32341df893a077a398c1b3063e1cc273fc6e10d2d2efe05283a6977300dc73f9036815f00dc73f80ae830f2ee45df827917e1060e0c181870309062601d81c882c314b481f8eef0add05760b0818902b943b60c5817e852b094414a4c3984f630e2875d03f1d420612874c52d024a3252873c5e70c61439677b8eab04793d262f78f48a1c7438c16782c51121438e46e82c3113d22f645e90e187a2230a86fc06503ed3d260dc8f48a1bb38ec15e50db87e600a286cc06703e9435e69c84fb1a75435633c867ea1a72ee45ec4fe98bde06e47f4472d867e1cb42ba50d185f2099a867c1bb084a14f409985ed088e1bb4866c62b0d021c9c6ec815b04fa15c2865c4fb1c29388e71184fb1c4943262f1852d0ae1431e0748c22a18b14f40998e96a18717b40dd8425088d4306698827119d1182e3058efca023430427f9010a18334fc2808d2ea02313ec6964fe99fd2404419f50bf8d4617f41b950bd81d601d25e5c02f17952a760198a9c9e073c0c22350bb82b6062c0be40f9834603e277acef51d2a1b9a85cc1c31d3942de24a8f88a16b013c03a50b3822e0fe2844d089088d42c630d9054816702cc223507b8a7a15d2059c6ed0a7a41ea057c0b3000602ba857ce810e5d42b67778446a12f032c11e5049847213c27c4c47b1f11190e1ab8642a02f108c8244f9ba0163e6a801ced12005038621d80e09edf06ec7b74f7583aa3dd278dc1bd1e351d2623787489d5f153c7574ba1837a2e827dfc3d31f7d18c618b86308e87405c3a14683837e1a0a848c03703913bf623d8efc9fab09347ea4f3f837e3cfa654c13f19512ece01f8bb2a013153c8044ffd86323ff27b0c1b31ec140fe0da8f5e86cb0d4c1b24675839a19d2373c5f50dcd40f60ca81a101f940c623d872e9f6f12141b34eaf88e211bc0a0802906fe106a068c3a301a20f1a752c5571f6d383624f84a10bbd376629e82a4877b11147de83bc9b8313341d34ca983d20aea5d4cba918f209cc62a4ba9851609d46754ba1848e0cec752873696ab2d5413c82911b9d2d56650827b18ed2d4e5a98dd9052231ea5a9c27b04f232a259ace0d04f63702599c52104cd1e9e22080cd03551e963d287a708e52c8e0d981bd0372222a2b4c41f0ad12c4e43a842111012c3e0e081b912b92c3612982949613139c2394683849603041eb86831d7d0c9e2fa83269607030c1ea84e10779290e270906a92a305a42ee4629836a05fa2eec1b5030115a62f68fe08abf0a4413e8ace885b00fc5ab43bb880e2c5216fc45d0a6d04a6259812902f7100455e412995fe0da4259817b02520e2a0bdc17b04832d2413c8aea82f705ec58185dd15fe11ec01e83670d4a17fc575828516aa09042ad901a820b041c0828b4682530f3c58685dd15fe11ec01e83670d521b6c584842b0ad210a43568629211e1a8c2fe8373001604a40da84450dd21b0c2b5855f00a201541b683fb160605ec21f843509c20eec5878b531486254421682de961f14ac21f81fb13a63ecc4ec4b0d87f62bfc2038b3309f62e82584cb09166a13ec5d44b098bba2bfc23d803d06ce1a942ff8b090846406a584c15102f62c0c2ee8aff08f600f41b386a90db62c2421385cb087e06744ea81fb010a2c8c74e9031049a28aa584c47b007a0d9c35285ff084a406a581caff06d2424253bc51d2041177684b8b80885f147429b43b78bda3faa0bdc17b161d0b7e0948ecf0ad205a40da81930c121be437483b7088905ee0bd843f06be3abc5818b0708f612cc21783670d4a17fc16f8abd04f22b0a16fd08f07fe0b7c76a442f807e2b0a0bdcb0708f62bfc8478b0d080e) (q (ReplayFast.packedGroup 6 0x17240b080971d3a06b4053916f1ba60ede12583d71302443450a4295849627ba059c5c902c2025c74e8197035a0d2c191830d014e45bc2e984c10e7e02cc87182b91c7623640be82cf1abd05f62f682cf11163c5c44940b3814e17241a583231d3a06b439f830d0166357c46988af11c6240409285eb02ce14b42cb817d202e19dc31988f711b619ec14a8e7a8167029c2e4834b061a0c8c74e81ad0e7e065c25985d301660ae471d842f11b20edc27f8d011bea14bc87743b78bda111c1db86ed0ae622ca46cce7311f10ede1db913111f902ce05385c906960c8c74e81ad0e7e065c25985d3016613fc1e88df111f2109473b8896816702cc44590cf114d02ce2f680b3084a22843188892816744c405988de8e7f374c47f88b111ca240c2f8910d09fe3cd204bd16f06f6025c2bac2cf1545096e2f6853b083e422204bd16f02c20dec2ba84b315462514212825b0e7e130424f85d311b232a40a18e7b224a13c489f84cf044a07142ed85d9012e036486848d9849a42ec125862d13cd15d68b788ef0ae9233e12488a48aeb45bc4a2916f154606ec1bd842511b213040b0849f0966029c87e8575119e39ec89284f111d2133c1e8822522160c3437686eb0c563a7c6f788aa8aeb2334212853b026a15d287ec4250bd6130424f84b321fa14ec4678e7b224a13c42678225061a1b9c34c8b310ae71c9c2968572a24b139c1bb9124a1fb109487e48d9a2de0dec464caa3128a17ac46488d90c5a22aa464c425119214f487ece5f166123be87e88ef059e225287ec2cb059a227a2d2c6f70b4a15b285dc24b12f541ee1258a0486eb015c1ba507791922362777c24b13cd38b62f383bc8167433c0594e2584921d9a464c249119137be0d78125217530261258a109663092446b4a038a5a45b24fec8cd114a17cc0928b310316454a2bac2490bd622ac89b857491f3417447c8d5f083e2262475c73f119f23ac4674945928a41da39fc24b13f9096e2f681bb0e7e14ec0758eef0ae90586604825b14060b54259916f1abe374c20f85ed098237bc12585ed057e241c49383d70a7a058449a4def8ea6222c3a888991bde32941918897112643f44504a03a2de2a8a4a2c24d128927f612689fc91d70924475437b9c4a38b4501425b981207f410082bf096645bc12d82d51abe374c1bd90758bda02cc0df84470dda1c9c83d824b124d02ce2f6888b112206d40594dd39266092c44f4aa395462254124888e928b092c500425ba2de38c42608c0903fa080415f8d5f128a41d42f6837b088e1bd434f825b044a0c3419f8895049624aa6afc93104962272604c5d31812448c100916f0bb617646e982d51bde0d146af4dd38ba6448c6e9507791a609244764e259c5a23ba652c5d3194a2c226f7c5c9044a0d3404d85d3032a065c1a28419044a3a346f74dd38bb617640e28d5f816e02f46af838d06ee0dfc8a7802901b2050408b84189abf174c1ed8383229e15da604c20122de302482e824b1413281c50884211411281e2128423140d30260fe83af1abe0dee27f8c0884b70b842e485db0bb2173c70685d303a6133c04d915f08e6096c6f7819f1ba501a61bd80689abf384471290771a55302660480eb1abd23ee47d824b141945c61298fa2a2df02148a050f584b20c92868c1ab21ea43428b6c1250b2e19da150c59705421c8a87ac5db0bb2045487a515d9c76100a8abc0a322bd453e233846d09e117be2f7833e9b9f373c1398d309b73341c6dc827b1c0524fe20f8957127e18c44874099a29e02648ae841f128e09244964099884a108c04c514fa29e251421091569c03129c1c04dff9c0213ec6ff516b98b245a613e8ceea2830f848a051678a3a09928b2c0cd078d458e13d8c7c8e5b17bc3964f1782ce3c5a6f7c5cf04460c1c8af4d5f9a7638642448d5e9ba337c427d8dee9947435c65182791ba142d624090b4a2c32f4c6049077180138a61f984189c47388c28084ff1c51357e6048d3b213a357a83ac1c1036a06ec4854e1b9c3609ec6e24dd383fa41d26e8cdd109f6374a8afc4cf044103e60cb80f8928b252c1248932927b24f44a28fbb12b545764a4824912611d2665487488aef448c2bb498d861e0c6c18e898ca2b704947d151478a3a451a8acc1d3044d455e50482491459026604c8a069d973b2c253838ea28302ec07d4185863645047bc8184a2ab120403a515383660c6c8a08f7902f9452e2ed85cf0bb217248a5515186160c928a7ca2f0492284204cc2491455025e2ed85d90132025c0d5514d84a63eaa8a5cedf03f1434e0da90d2a293044c09551479f4e100a86dc35f21b544d60cb9134a28b11ec03a5111824a06bc2f1852d222127ae4f889eb227b16540b4913c8ae314b42f685708e8f05a43a34e69826614f40dd852d219e03ac7345143a1b61062823c53b026a411c2ba5137835e44da866c1330a7a43327e7c1d303a207547e7514183660c6c19f467782662c3412982a10ced44fe231846909e144f60bf873d8e7a3b5a888c1330a7a444289dc197083104fe15c82b7027e07d289cc5e7024a43b27d0c1351f4144de0929046a26b068c07e4e5f85a228cc2968e5ea2670c5406f4eef9dde442a898c5e3036a44a2780cf01088544be1bb84149f870494129815b1f863762316c425037604cc2f590cf024a1404316815aa25b) (ReplayFast.packedGroup 6 0x5ae72e8093042a05ac2fd439f898e0e7a78bc31f1e7d3c4e2f884449e1f07047894f0d866615342ef42a78a72174c15381d9048538be71781f89ddf3bbc148827b18e93c2e2a9841a9ddf314413e8ce68a471484131451f8a46147c2ef4e41894a07da367c5e30b2e3d6472085ae8d4f1b3c35346e78a32145c2ef42f18582094c3738fd705e13b2e2a4854708e53b262a585869d5b152c749c3771cee068c1e54e6b8bee42e2223c5f1037e0f5c2234e6985a23a4a608cc1104fa306203dc54b083501e603d800100f1397e25585de933f267c12682491169267e4cf824b117539168058029019e01741214df5939a0934462424583a2091238cc1bd0e3137c60de83409bdf0f548074dd382863a947398c3d21b908a60538228825304a45784dd18be206d48374da992d2273c18c89b69b4b00bc1b344a9899e12a25dcc4891771063e0db818e9acb0b2488146798a9e19e26afc4e51e8934fe0198fb6996f120c8484c3d895e4362617c13d2011302621c8f82919323247644a2f91923b2a438c87116261eba438ca2f0f56108c4384a2f884a107c3d24a1b93be275421189208677127c278415f82be3c3419d49d7807a00fc62949bd82d2059c4de48fd826604d450d48e791fa28ba282c5f11e1614123f5c7eb1246107c48f47eb884a275a254c4a920910efe25383bf09e11c6678f871911cd1e1e3c387eb08421fc25fac04d009e32da5dcc48108f634fa598c47d0906122470e4a2b9cd6121c2448da0940717c483749fd98aa053467e49eb993205346f249e780762eea4c7c4811d61260e26784f092ef07040dc87aa8c5305a43144949985e369466d8d6508fa2ee21a1c5f3068523f65158423129123ee6cd904f19b5239e2f9850491bb17c478748d98e323c7a464c35b071d22ce1ad838c9153047420147218b2e059c390472d8b2a05a42184721a22a16c2348c1130a511a1681f8e451eb119fe25390f68cef2fec0728c3e8c6317b420f90ad0ad118b667e82791b5d176e2ed85d9099e08848ab809f035516fe194853d058a094c39086850d2216f66ec818b05e515c6126907a85431a3c07486370bb90a567568ed6841330f40728bf4835b015c0f04097a2de17242e9809704120b541a58e9d061a0c8c0d681970572094471d8295054216f46e942a185423f14125897f13060b3c152c4250ae10a86150824b059e04941528a1313ee14b484d8ffc854b0b3c2f5842507ae3dba150cc09049617c41eb89f90c62285214ac8d9052a374c44988a11abe14b42cb8fb4852b0a5445888b3115e0b3c2b84295852a17ac167812521da24047d188e2852b23948ad8902841345bc1048aa306f606dc126824b20f642ec1908125227a27fa104d16f15460dec059820906420edc4a24209919e22aa04bd16f012e0c34104832305420a5415285bd8bd619dc6af42a5854a06dc1258977024a27aa1dbc2cf084a44e2152c2c904960a944c18e6912fd0a9612582c9054a18b4092852d059227dc8878b0d21aa440a152c133059227ec092825302ce44cc88185bd20b219fa14acdd3052a092c09982c313f2260450a8253024a3ff4899868d0b7e0a92150c4df21c61cb415088911116224c45085eb065614f412985971ffa1a3434586810dfa06446ec42a18e5a438c15088a7076e236a150c72d21c60a84212890111c622bc50188d2854304cc396853d21c6232445288b31152432412982a0919344440d781331f86239a396cdd311ba22c4472873f12050826464916f15460dec2978097061a08242128944841306dc396820920f523268b78aa30a5e0dec16488c88e5b178c29e82c91cbe444485d42098a7a0b2439684b302660b247a48fe900d607641044097812e08b2297c52f20ed23e618a8317131d0826170820891ef0c8489e4185824a0612478c4231fc116ce10582ad040d15ce1458ca0831f06e40d788aa812f45bc04b8d5f0b6606dc8b78097031e092c4bf8573142516ce8b780970b66063a39fc1af0cf704948b845b39abe22bc48081af0ae704941908572831f302447f417d990236a413c8cf282c30b9c35540b3966223c204bc0b3012e029c8b785c90ba605842d9834b1d3a0c3419181ad032e082c39f82b900d638ec0be867b059e0f5c21285ed088e3f74377818f220d05f646c817d1ba116ce47b83d702c223dc15f82d511f202cc8b785b3083e174c125878f0f1a23f449645b3a0ea092c27d89070b6624d247cc0b307ae092c8678425037e17b44bb9129223123de0b0916f016623dc3a887530ba623ec47c88fd816e02f42bb814106fe450a47dc88b036a0afc2f69129114123de16a82bf037610942f683b7114e43343768442876f06ec21285ed225218b446f4161816645bc5518161059e06ec21283b682c345bc55181bb016610942f680a711de058239fc20b040a01748a5452f849a3bba1dbc24d0bda42ec894907a82c327f412488ab225223c2059d16f1ba602cc05381bb076d02ce8b780b3012e029c45881bb12061cfc190910d0646363a059d16f06f5025e05985c902c2025c74e81ad06960c348b7852f1abe3024125897f142604942b9d13d11f514be05985c902c2025c74e81ad06960c8c186852f0cf60b3c2b9467b8bda19de12583d7120e24a431889348ae712cc21285ed04960f5c8808f6f0dda15cc4c1452f8166)))) (q (q (ReplayFast.packedGroup 6 0x4f47144f6d827a37fe1f98e7693df0b0c4f74d8f9b1e37fa50dc3f308051fae3f58a1a9e77269c12588c48c0f3cec2808f3b1eda11ec1c284fb0c0e34ba7c3c4ab0a960e027bec47b06c13db679d8f6d070a140470a4f6d89f63cee1c38f3b070a3da470ece1309fe38727b4cb31201914be2978aa29e8b084c4994f3b870a0e1c8084f358a9a0af2772cc5704ea33b25d6c469175935ae0d182429aaf355c1188d6a87ef0d6c1be813d08320fdc2394ed999fe158c6814ebb8b8e44ea04dc22d01360892749ce3b1cf539de2a584189c7b05a42a24def97163b226ecc32b0a7a1be26dfc55721fd35ee6bd827918dd35967c3903098ff29ec68e4c73843e16841854bad84361d12587c31704a63eec7fa8faa87cb01348154359809e0d642fe85fb07ca4072346c68d1ded26267b48ed88d6b3d2435a494f84f60a341488c72927724ec13c828b1b7d24ee64a827318fd18ee099863b1ac91ec60b38319030115160da8f131efa10c22a0c8c7049a273a177c98d11f22622151cfd705dd0a8621f8f6c84270a844a58213049a227a109c2a11296084c06582431cc208344918f3b0546250a178cf5902ce150434242a18542227c178896112ba084c0658e61041a070c79d8943062e244c81f8f5902ce15061e7868f01fa18dc05385dc85e3244c374868904260a8444f80cb1cc208344b08f591eb6250a150c96112ba179c0df8f5b1286165c15086e90dd61a2474f871b12260c640b38ffd02fe09f42d742a18542248c0cd893a854325844ae8f5b12860c5c4898253207e059c1508ffc845318142a2421392ba08a44b0821309de253c1e8830d05e2252c19189430a7f439c489422989de253c1e885f10a7e111437786f51c921a7c2a08229129515064b082131ec2244a114c961042613bc4a783d10b923af4489889f161e08a47ae453f836a244a109c96109de253c1e889130426227c126894b1eb614fa109c213124514fe8738942842713bc4a783d112262c3c84b903f0dea1a7c375871b1d3e1ba40da85f1087a137c11787b103c624ec10989431eb62eb44a542138d12165c0b38f590632404c8038e2b0bba14fc2a08212961f083410b868512850bc64ae84ef129e0f4478a42a392ba07640f1893b04a60c3c58785f51c7a0bc419f85b90d321a041514bad866e286480a4b7d80863d125bbc32b026618fa5b5c5e902d22eb25adc0c31bdd2d3e13e8ce0967f01348a24b29852e0b8a58cc31703192b6616b854d0b1d2a3e12584e30be2111c1eb8ee494f73bbc6e58279193d295e244847d1bcd1c8e2308459098909160e982448d1b39cc31142118a9a0ae20efcb2903e629ec3918a57009a2a3c59f8b7d03be2c64264868d15b2120c01881c90c8e3974728821104a6077253dcb2916fa13ec5bb47239652077c3468331066a29ec1008723133929ee56c8a8f167e09b45a7472383be2a3c59f8b290d1a0ccc19a82531335077e56c8b2916b629ec5b580e514ae37645be81f3196e191c27d8e5116ee077c3914dd99652092c5b5cb5b14f60cd4198903516d62df456c8cb7006e2d8e858864e96b72b641118b6316b52e0e010801302552d8e5478273167d1c8e1c38b628d1b07cc1188b188a5f0b0c297467d9f161cba2dec407203916b64488253112506465c181c8831b0b14129853d0b2e178c29685bd0e461ccc2b785ad03221a34179818d0cf9064629685970bc6094c16285bd0e6616b429e87230ade1a046ec81910cfb13cc2df45bd8cfa1a242de4ba7832e3a725cfc54b08292e2e29a912096730cd427685de966f152c2fb858e813b027421e8439086e28c251bcfa50b5d027651b809d079e2cda51bc43b086e10e451b4b3787f621ea0c2c2cb030921ee1bb887a95eb0d7457a4b1b8b92171c749409d887a10e421d8437079e027451b8a310d9a21ee20b84150346174c1e5409d886e10e443d843d146210ec51b835f013a0f3c3668ca50796068c7858e770ba6153c1e28af5874211ca570c0cd07952b263288cb6953312842a7847294e713ec5954a63887a10e453146cd887a10e421d8437146e0ddc51841d7845e40b204ec09d1f8a2dfa04ecafb08ea027436681d687b30f641b34a6d8c061aa41b04a638d6617f435f86a30736000c1b346cd887610dc2b1836107b31b6421341d789f22e9a04ecafb013a2a640eb8a6d149600fc7e18a6307fa0a4452341d78d4a1b3435186af087a10dc0eb8f8307b2039c5648a73075a2b82564c47520192aee2648210950f0ff45434a9988ea1cbc5368a4b007e3aea0ebcaf51e6a03ac59c409d95f602740eb84ff166d1a9e02f838a83af11d421e843b0d4e012402f83610d4617f4368836f1fc22e2c1fe81d68d4f1a9c0eb80430982021a0ebc09d03ae13fc56441d7813a13fc1488a98813b11d457a803f1fd22b5435186ad0d5e19442fe8b9f201202741488aba813b117c22e843d0872010c089802901120e6c5ca809d014a2a340eb8b1aa01310f421d804900be0dbc5c746a781b611d43534fe986ce3b4c7f0c439087614341f346a7887a10dc1ec86a706c13f1627f8b2a9f8710e421d850d1d763b4c1f34fb58db61ad27c1c43d0872131c1cc4f6f887a10ec8144f498db610a25c2c4390876041c1f44afb95f62e127a2c11300513cfe027836e9e6b10f421b8ad50d4e0f6257dd04f15f5) (q (ReplayFast.packedGroup 6 0x58e0b1846f004e413c1348401193209e41428dc51bca099416c835086d704ac20143639b5e09ec6f9435186b6160c8328ee686730d441ee8d0906ba349c68b846f08ba336c69d84c70a2616a469e853721ae160c19c8cfc86a30d446648d1706c600e41118c2286c70d44664822319b60d746938c230122345c1b186ad0c3a02b480481630712435a1a8c35b1a420d7c699835d1a4e345c237802706a2073404a84cb076e198c35582e704ce33ac1ee810b06c61a8c35786d10bf60e741b58b1487bb345c0138019007a04ac62a43b79a2e199c1b084811a750ce61868339028a0d3e2fb834a85e3138c27088692172206a163ce8106cd058e17888fb06b60e3c26188b321ee0f6c1f084b3079e058c163877904962062163c2c7151e111c40d86ed0e4e0d3c29c853b2246204a1a7c56d0a5a207a163c4370eda1df43ae84e1065a0b1c87e86ed0dd21bbc39387130a0616943c042c78a7214ec891877082c70d6c1af801f049a1df43bc81c122021bb439382c70ec23f943b881630ea50bc61ad838f096622cc1e783e107b61fd43ad87e90be206fc8808a8f09c21bbc3ee8713003e093428342a78f9e3d8443641ad893a06b20b1c2d104b504e61ad835d0271051642e87cd10ae0a9c0a2885b0bc6209400f880f065a10dc0da816308861bc486386f8854f007c271880e82c710943cf4145828a007c407832d10ae10dc2f381b521a2213c42981690b2a058c6048717054e212c27286f90812103c7378430854f007c1ad835d07b645941c583c50ed212cc26f8e3107ae141a0b1d0d1109e007c407832d0e8e04d43cf4145803e203c1ad835d018203143b4884b02730f748b2401f8272007c85c884b10ae0f4409c90c9003f42e4013801906b60d7c0e18f5b0256007c1a683490bee0afc0a287cf0fae1e0c3ec87d507a2150c29681bb1fca18c43e8414583860d342e48f19041a11bc22e85f70a6e17847ad8163028a221c44190e90f59058e1908315108d05167ad8145108e21141db879a828b06d40e180cb2172059c178886d0f760f440928ef0803f009c7ad81c301960cd400f8465061a0a9c7fb834f1cd607dc15f90970486088c2e985d91d163b0c03583cf224605140d581630f861a043dd879b21ce1eb2340c1af024a3f2c3198e9f0c561bac0ab8f130ead150e3e587d916321f22153c46f08ba14dc134c019004e04ac7754139a19604e41538268883b253c49d42a78f86150c85c87cf07aa0a9c16d87d70f0643743ea42a78a8642e43e783d50faa3afc37686810faa0a9c7fb90ed0fad0a9e3ea81990f0604cc16190dd054e1f5c2fb911e84d304e486582690f26066c3c542699eb61f240cd87e308de009c7ad82670f9242240cd87fb0f920d6c1af8fe510060b3c18b85970bc614b476b87390e4e23c43e84139a196150c85c835b06be06c47ad813904d2200c3f68829104210f40618317024a0ca40b3859702fe18bc31b86090e7604b409a8ed7105a20d42a5841c8fdb11bc0138267036242e41ad835f1fca066c84487fb0fd21f8c3f682cf084610f4061832902ce04947d04803906e066c401426982723d6c2a190b9004e11bc14b8269107621b4423843d21b120ee0d88dd9107610f406183211e6e05a441e4f3782660cac79b8fca9bb306c433d41398a8642e409c80c30f4504e67ad854302721e4c0cd8ee70f36059c3dd83190b2e06c4237802708ba0064133812b21121ecc29b85e30a5a061c51b80e50eeb35ec6704139a17206347ad813902ce1e6a0c6c43d0f4504e67ad832b03621eec3cd83190272064c34790ee827311bc22e846b08ca0d6c1af812d02721e9420e854b031a1eca3b2c13508423d4a3abc35b06be04cc09a88311fca21ca2a1c7790eae06d485c876d09c217c41e884450dd61bc474f87750efa17dc85c876d087a0d6c1af8f5b0eca1d4c19481671bb21be429c90ff21360d343b081970a8610743b850ff861a3f2a6ecc5970f011dd62f88757036a42e43b683d1088a1bc4270843d0eea1d6c0cd8dd90ec11dd63ba85950f0143f68618752a1ef17ac2f88882a1df094c7fe50ed8f06437616490cea1b3094c3ec802700321eec0958133024a0b0c8998c60a1ab31248278c669ee317ec30680769e533ca47b88728a1a3152c891482586b60d7c29e853b104a3f9442750cb8ed242e442583d52193215c3e6885d207e1bac38d8e9f0642214c2ca86290df604842958eeaa17313bc85c50c78b2a214a85cc35b06ba035c1e650b19eba3d347b550ad851a33aa84dc2d70695422616b854d0572065c1a74ed38c463eb21f6ced307d941ee68e8deb050a327a83bc015002605da83ac24d139541be837828d127541be8378c5b04ee312a837c275051e33c282cc96712ea2c644b25049836a3bc2777c4d305fe088263fceef18fd41063ed82490fc926b616582c3135940ae461824b13493bd677a88a2a0530c841db5015922e092c44650119bce413c67f4ca7849a1d6263ccca718aa09ec63c5009a18e34aa803c5c50a513fd611c82269fd311648204fd79b7e04747394fc58436089268dc88d049a247268cc13d1ced2ee62e985c90b1d2cc65988bb91a3611dc68c4fbb864641fa7d5d0111662403470ece1d0a02432a2b2cd390aca34f27b4cde51ed233f27d2c3d721cd2b662fb8ad89f1726cc16189229c53) (ReplayFast.packedGroup 6 0x1e7400383cf0672402c2e98fcf10460afc0e981d1047a068c17084c3040e01ac1c2910500f615b212dc3392016174c7e781d303a208f40cc85c9000e0f3c74e8ff7057e096c175875e84b7074c0e88339047a06648058ff703aa173c0d0830b0ba63f3c0df825b0f2e1e443d78b190f6d096e0e981d1067208f40cc900b0b923a7415f8ff7000e07542e781a10616174c7e781a30be20f3c12d820700d60e1420d8299219e3f7409a882a8533001c1e788331626441212dc007079e12cc1c1841b04b620cc4218b1310ea44047f7914c84b7433c12d882a800f0ce400385b70a89001e14d8339000e07540e881d30b6e402c11e87590ba617242e781a103323f3c185875f05323a747fb82bf05d71d44867877a85331d9c3af831105823c3a0e0c59703820cac21b8167207e1ba478786890c120a64179400785360ce40ea81d103a6402c11e85cf03420c2c00382e98fc21efc87387fe800f0ce414d82e905d6402c2e98fcf03a6074411e81a30332172426f8007104617c474e8ff7057e1e4441990c3084a1ba47df86c316060da41768569083620aa2b4d0c30dda1c9c2128569026a09f40b642ed83aa07440e98d671caa354a003c33905360ba40ea900b0b9e074c0e8823d03420c2c2e98fcf05da20e408d82bf04a6354c674879d05c2433c2618dcd08fa125425b80071ecd046e0e8820320be01ac3ce811b09862162176c1d303a208f40cc8ff708e20754012845f002e04ac29b8b5485d7402c2e98fcf03a6074411e81990b9211bc42487e7104e3a747fb82bf0f42433c43342e98536093478a829d83a60c34112429b867211bc43187f109c210f40ea81d103a616dc805823d0eee15142e985c90b9e02fc0d081991f9e0c2c417883f06560a6c42a834d1fee0c343d58881036e17ac2df82531ace0bb431d429b865607540e881d3049a17cc0de8d731ac6352c17482eb05360a7474b456d90aa1e74210884c8a8b0ce423785450a07140c3bb4545867211bc2a1c3d707aa218a289cce919f209bc62943118ece1d8c18887548a070f443b5424583aa074c18183050342173c122446f81ae13bc12244438176456219cc7c70886203440e881502d20ce43c6446b814e4562221c443103911760e9822488871f1c3c681af08ba2014221867b1011117622e81d503a2119615b82b50b8e2e9a22ec2d50fb5110e3e384430646207422e87c70642205400f881688bb1f1c19081d5004a005c3c6812b024a253c6274443824a1e32206c25906150fbe25281ff1dc10e7624a847d096d0cf601e833c86bf174c2e4858686b71524258433d8cc20d9a178c5e91eaa0cf216fce351b250a9e0d981b10ecd05360a6815117c1058e00c85330a6a400a00cc01902c508ae3798f4d0e6d06362a682ba830b0494314416d83763c0a0a2c1bf0cc9009e18c8ef2804705b4760401f836a179c88b4019804e007c0c28019028a008a0c2c027003e00643d68423110605160a283af0a85051605d80188047107c0114139999a413c6bf402786be434400c846f004e117429b90a50805007e00c80bb027221cc00f88130032029c3418770827321e43e8846b08ca117423787a50372006405385e90309008e21087b280330d6c09c838b079e04e40c6835b07160e3c1f083db00d61de4432888700321f5406181b10046007c1268f1d1ec1008e0d885e501860bc421d8819004603cc30f8e491d461b0c34d82331abe3d84106840d028a08ac80983231081063600c835b08420e74221838f07c20f6c035818d037e3afc16f86ef0dea392434f80f3018603041f782a7003d110e1ad838a80472064011846b04920514205c22d044e0c8c110435d8be609242834139827200643d684231106130c3fa42f189c2138c43290b9103104e6259801906ba108409c818d037e3afc1eb86e905be0ec483584e314860bc41f790b90f9d0bc66e884e305e20fbc85c886087df0f6c40842f189c6137c2e085bb08760d6c1ae81690a8a102c30480bf079a21b440883ef003d0b7e126824b003e1e3a0c6c4210ea504e61ae83e10761006600c90d102721f5c3c184250fa904e61ad91230ba60d741af841703460f34281832b0a72434409c90f7031a220c43f886911120bc421b859507a21be43788f20831b06bc1ad835d079a0cac21282c910fa2194443843902d213842ca90c50dee031434a8513103104e61ae87ad0f661ea43d1818d0f7617b42ca83b1079e3c847f386e8803321cc09c8879061a11bc22e846b08ca1e9400c8eeb0a561f440dd85e7024a445c437413990f204e443b87d105be21ca09cc7d10272051443c846f08ba11ac232831f0f4a04945198f7908850ce618f8fcb1ef228ca09cc8791ec60ce44398771066e007c409855b0fa204e41e8903f0dd23a8c76242df90de0c8443c81b50ab60d7c16f8403024244f216fc46f05bd04e643b885f02720f6c2a1c35b071a0e2c2618ee687df0c7c2fa81b502d23bc422281210dd63bac38d852b07dd144e00f87310bde0c4479c88468a070d6c1af90d11fca1e4c41a8425106113962a6858a888721bc207c1b302d205fa1f7c5950bd216ba00cc027003204aa1eec54d056d0ede35d904a873b0d6c1e7838a86d710ec21c83ee867317dc75e416382c60ce21a8d04f04d337941368dc482c711bc013845d00320d7c0b1853706d5))) (q (ReplayFast.packedGroup 6 0x4448524107820e0faa09ec793027a105a122c48b0b0610ba107cc1b187e09ec61a41cb852231c2062c6171581024e0b48fca80a7014c3ac8053039603143bd877f0126075401280170a5a083a0e5c1cb00a603143bd845d053a0b543af83230efe2c643b141cb80a603143bd8093000e07440e98751059e072c6ab84250eed083e095877480a7001c125809300a609140498025002e04ac10783d70fa5083e14d820e848b0f6c0ea8d731b4609ec66b415f9b4209ec6b840c5818a0a74049815e841f0f5c3d5415f83aa009400b815f19c2332c13e812b1891057e0af81dba09e36820afc27b052204ac63040c582be0d5c06241cb83aa071e6c58ccd04f635b2049c0070126092c14e847108be1d6429b815f85b6083a062c7ff0eb2057c06287e482bf117419187f105ea1efa049c09300a6049e1ed810399ae413c6cb40ed837e03c204ec5f10a0d024e1ab809d08ba0c34003832d038e0744271839520be081c15f806b072e091416d81cb02be03041eb874f0f5620bc42a81330be637c47ea8ba10d321a740ed862b0c4a064c0ab80ed0126040c09281270c01057e1e7805308ba0c343bb87510ebe1d9c099815f08423dfc3b7439788e2117c29b439588e2117c261853686af1d641eb87f086832f0c5f18bda80a7140c0038053068211ac1ab81bf0182092c2f8843709c61b2c361866f0c4e1c44762823501e603c47e38507009a00b4264847709ba1c1c3858e5d1ca2184c30d8b011fa201dc560816716ed0d5e1a0846b10d6014c0df80070496138c7888b0308221414003849b072a0e5c1ab80c10496071c75f879f0d06290c374802d009e11dc24986df09ba39f4383859902d60d64218449b872e06fc060824b0be2138c76290b10cda3a8c37886250e223c840798fc70a0e00b423b870c882311ac1a0886b1e22014c003824b0be2138c24d866d0e2e3b147e3850708ee104224dc1bf0be21bc4222446b86821dfa208d0270d5e39621a0c05306821d543d490e70ec50d06029800708d61a0a17ad0e70fc10a9e12580c10f3d014e3e980530eed031600380c108ba0c34062405380a62214003824b0a8620fa14dc1d5024a08a66378c6104f63122062c46b201d014e44285e505ce001c271845d061a0cb4191829d054e014c3b587730ece10f406281690b2a3d5c1a08f2909b61a7434a86930d923a8c37b8ec11abe3dac24c822880a7001c06085e505ce138c22e830d0cc61d2c4248851053610f40b48f29072e014c58182f51f961e7217ac5e5000e138c22e830d065a18bc31b8ea30dbe1bdc39d8ec51d82126471582298a220bd2029c169000e030422e830d065a071c36286cb0d8e3a7c370871b0cde18fc2e1812303023b0476b823500a6126c14f80ab0a2210441144663800e03042f284e308ba0c340e38719201e37c426c80a901561a7434a86370c4a1b2475181230de63b1411a804d1d9a198c302835516061d323d4c77302d2117418683230ece1dfc2fa8f0f1f660a24824454388d606c400380c101e2188474f87b08a07150c28147a5897e12e423947a38be23c823d0cd0f04fa33923cfc3d7037e3a9a3cdc3d521c11e5e072803116c632da3c9c4151d4a153c13247918b2a0dcc1b78497076a1bf43708f248f1f12940e887208f1b134c239402f805e2bb2253c4a71cbd006600c8fae8f1700645d64783803237ba3c0c01916f91df600c8b8a8ef3006454c4771803239123b6c0191d951da600c8f468ec300647b9475d803232923adc01916111d5e00c8f9a8193006406447538032400a3a4c0191da11d1e00c8f748e8b00647a0473980321d12398c0191c8d050600c8140805300640144473803211ca395cc1118511c8600c8e6d09a62e2a35dcb4f19951aae238845f08da119c438415f8372057a340c1d503a23cd2237c45b08dd0cae164832a86bb138c1ae467b861a41ba332c31f16d50c4e2388312881b05cc20646618bee426a321c09d156118ee04e8b6e8c6302745304629813a2e622f7c09d1615170604e8ae28b7f027454245bb813a2e6a2d7c09d1725169604e8b968adb02745c440cf803208bc00380ce8ad317b449f454586321c82237c463228d106e16290cc867306d48754293858a0a4a195c4250e550c4e2a8874886230c8489c430f835e443217ac1cd0c85038619580e085db0c3c47c406981aa01a2175cedd21c90ba6238845f0b0614da14ec00704963894003429b8b2a214208dc2f302360bd2122c1d503a20b641ee420f8986417a0e5c97710aa06ec3ce41c185b60d3a08dc20f0395001e00381d503a6074419c823d0342402c2e7830b107e174c7e7882f0332046c42a87f11fee221458c888082370a7419c846f000e218c2db877708d62d6a003c33903a2074c84b80070672070408d87e5061a09143f083130ffd070608d81c1000e1f9214cc23d0b92066474e40078672046c00383cf1eb60ba212dcc5904de33ba0e0c5f50236001c1e7833903a2074c11e80bf194e0a6419c900b0ba63f3c0e981d1047a068405f80070b9e07043af411b823617c419c8007079e07440e9823d017e096c126829d053311ac78d425b83aa0ce480585cf03a6074411e81a10616174c7e780bf02360cdc003875f062207060ea81d306161d8c1e7877f03821d5208dc5f10672001c1e7900b0ba63f3c12d88230236) (q (ReplayFast.packedGroup 6 0x126424b843507a50e561b98499092e10d451f839507a7109c29885950bce1bdc3c88fa8872b10fc296908680e7101c21f8953121e01cc76783d30ac241220d4c105003e069c5a68a6f162e16f43a68af0833b041c02b85fd0d462b5435c8651020a2e1c52d84871679041e56d854300ae29341208ae7080e069c567810515fa157c00f8d3f0d4617f436886950b7a041c5618af11522414c3a6412994ea1d445964057833a04a4082801f035210c45488abd070e1d3c5578a9700ae1274555803f217e3fca0d4c241020a069c021812b212a04045a68acf168e2d042868487085906761208105034e06740219095169a2b3c5a48b4109ba00fc1c38eb715e2123c2b18f88833b04a455b810508d62af42038387155d04a608281210482100a082c01f07f6067408281a9048a2bc4094908f15ce2bac56d803d08f60d9c35186ad0d4a17f430a85ff0d2a2b7c1ca8eb708ae17621caca4d082200ba0d4c1a7159e04161ca8105025206a40ce904f14b629fc5ba8b81029e32dc7428700872b041409481a907f6413c53f8b7316ea0e5422b8eb717022d9c65b86b70d290e5682781a7168206a453f810515e211f4847842f0ab62622082c19d0076100400f83fb034e160c24582450a6e2d1c5a4870b020a14242448395070e13745ab4395803e1004122870b091206a40d38a7916920674528814f20d22c720d4c19d0802007c0d3843f08820ebc1ca8245035229445a4870b029e1b2c80090a8872b0ebc578904f170213e45b841a9833a00ec200801f07f6069c2c1848b070e091429b8b43168e2d2438581050a12101c2448b56833b100400f81a7157a0914550417b872a06740d48601051605ea300c1a9209e2d720d4c1a915ed1766217855b096d06a61ca81a915d60674094824115ce2bc456d847b02f600f41b386a30bfa1a5456f8385214106a61ca81a914aa29341458401149106a61ca819d035210045b08aeb05162af20d4c19d15e20e542088401157a00bc30a86ad20621b1456d419d872a007c0d3819d048a2b3a0cec3950802180400f83950b0617640d485cb087e06743f581fd069a090c04c8b2505162a6a300c39508022d841458ab6872b0e54300474f80ba1d321cac39516ba0e548278ad68e0300c45494395834e0a341478acf152204441ca8b2d214a29d21cac28d15b60a3c54881a7159e007c3a786a30bfa0e54561874d00221c023a7c1a7159e34fc2818a4c872b0a3457583950e0200443a8869515bd1d360fe905a8e030a341478a91034e4254567439584822b9c5d1828d16bd09061f183fb07fa11aa00fc01f0ebd069e0d38279024209441ca8af108620fec094824115ce1c643808a4d009a00bc30a86ad20622b6a380cadf211e3adc56d845708c600f423d83670a6e1a942ad8700872b09e4090825108620e541204599913a226420f889e872b2b6c01e83fb15ce2bdc24083670d461ab4368861507762b7c1c38751149a012401741a7834e2a448278aaa834f10040d3839515fa0ff45738aeb0e9a29d456d84850072414c3a8859915bd1d3657b847f07fa2b9c852801d15b61d4456f8a6d077516667a783ba872b09ec2008598834f069c13d84010729069e5968a7515e22b2c1d7850115c9007e00f8767034e2bf43a78b9107fa2b9c3a682bf0b9610fc2ea87590b16101c2b38503149a05544aa4503808642520d3c755003f1d3c094848b07f60afc0d3843f0baa140c15c801f050a2bac5738b9102a21dba00fc01f08022a4200fc43f08820afc2ea81a70a060aec77b83fb0a5609fc3b58401156e2ad4557840713aa27644e9801f12d91dae15f85d5034e140c15c874f02521d8e24584c3085d140e3a7812909160fec21f844108021d8c77b83ef0a062adc55a8a91155e2924136840702aa1dac55045038e9e04a4200876307de0afc24583fb087e0a141378aeb15ce2e4456785030edf101c3b5c42f0986247a3b1ca97050a2b0a3a7c2bf034e17540ec82bb0e9e1d9c1fd8763050a09b455e8ab7156a2a8428e8265003a2aac3a88489007e2abc16386948ec70afc2ea81a703b20aec3a7876707f62bac5738a9102a209bc567851d04ca00743b5848b0ea210bc56f855b0ec51dae3a78a9115b600f45758af1211e15ac7c447678ece2bf41448a908ecf0a141438abe8e9f0afc2ea84010b96162c15f85d5034e076415d82bf0e9d1d8e34a8fb51d9d1d7e569904f16a11d665d5828715d51d5614386008ea310fc220874a8e9b1d341388287159d1d363a68b4c8e9f172c0ce90708e9b09c41368afc8e97128c1c04719880e1a548198b148e1b08b4113821f06491c2e5a0827915551c1e021812a8de70b5c095801103ed1b2e24482790d9629445a2804f217a2c72370c0410176021a365caaf04f22d0a363c47b15e51b161458b5c8d33299c5278a650d2b101c744466fa09e2dca331d04f16cd189e21f87ea88d710fc218906308d62ad2300cafd0b33413c5c3455f8a1a143c5739079159d0e56578839515fa40345c3454396ea413c5754511897a11ca281c14f02a2294a26ecb47080e2d0a24dc2cf202d05b609a816c88d72e8c1488ae6886310c455f8a9104f62a82218c55f169a09e457e4411809a013c57f439793c214b44ef439588f211f457e40198e9200621abd16b0522458a17ac0411d310a7661e8ea48537) (ReplayFast.packedGroup 6 0x218601c8c1690bf1ea43b4485d802a3b8a42dcc3d095e0baa42cc859051609cc63d48599b7a09e4649481398da337413c8d7682db10840b641638b6e058a3c5c4590f1511be234846e8ea716dc3a947398b6e1ce2292c5251025215e0da8e668cfb0f5478844438886014a2dbc5b700a515a6041807f010a014c01441f383b207ca229c4250ad10d660d78f36848f00cc33e41cd88a60d620b5c1cd02d508ae123822a90ab155c6e946cf86321b3a3b0c1d50ec1214e6318ccd0522362a04accd3195a025466a485185160a34645484f80263a1a12fc17304bd025604a8cc2909b319c66882791ae1212e68684ff1a0d212613c8db6908f1fac47d484598d6336c1488da6908740d41d845cb88d2172a420cda119a20a44633474f8e9e401241fc3a7076120f66b68c6304f233323e5c1af0f9520ee165892090730ae48968730906f0ccc1f587a903a6454422e4835844e0884419c22705ee08b2418ccf9209e378a3b4d12d0ed11fee24b8418861325744a087fb12bd097e22e825f06110dfe3f5857708320dfc86d482f823206aa416d081044d20ae303838a9053208c4ca4827936227844ef8b19137d209616d83249047265c4c28b19131520865d48c911a1209e46dd481f942627b45088b1913ed20764f0832112e1206e8af801b2295097e10f825f060d0bb61768a20894311a426984a107d5206681682068283050420c4817931a36a240acde5209e33f2150c2a107d51aee09086ba90270bec131443185f61262064c333019107ce0f98430853b0a746df47e78fce272a408c9d9124a10844f0480f99ae31a41428d8282bf057c668480d866206aa404c407022e100a402cc5922d2350a1dac37f005102562658095076a2b1c5d742cd923a0b3449144a189421562401cc650522364a3ffcf0b03f11fee58c89388ef700f4624474f8ef61d3c1438ca08feb06dc457407981d601e23f8c1a31cca090a3f6c7a905791fa61618a1c8fa31f4416789ee8fa31f4449943f79d5e0fdc61747e7923a10844e347e58b42167c3d247e39d1a100a3f0c931140e28423eec4850912263c6a147ad8616167c3d647db8916121c29b41839d42060a3ecc487092e100a3ebc2390405162e2e985c90b151f562518f0a8fa7167c18547cf8b9a1f3a180c30120ed1f4616289268f9f135c3d447cd916e0b0c44647cb824a23da152c1bb05491f267498e728abf17dc2af47c7a0720992206c14f17f105d620681748f771ea41f54335866a08fc73080610f751f0e03081f684fb340c671827d18991e4e680879319111efe11b82bc8f7710c40fb47b7836a06c44614553855e0faa09ece8d02790a86150855308e51ece6e482791939194e63c8653223634f23d7cf3d06161eb62d084728f570cd42538eaa8f5315542a884728b3341742cc47a1845e001c27684e90efa0d7a268c4d107d51e760a08dff00511e4e13c8db28f2315ec2c083ea8f1f047c067478d813e03623bfc349069606647b246a1a1020ec2307c1d903e606ac398846a867b053c6d2833d0d5a002c30a802e80f3053c350860f00f11dee3a78c528eef013485e47759bbe0a44640425f84be11ca362c6c51c0503f60e180fc8ee72b546fd476f8512343a3b5c43103f11d9e08880288e4305a42ca8a368d771c8435d475f97ba40da3acc285051233823aac46904c51d460bb81aa8e9f0a141448d308e87089c17e822c8e430a446bd470b8282105a373c4f108691b2e3be82408d8b0a4464746b7886a099234cc4d1074d19be66d8c6b04f235d20bac1750051198e145828d18dd194e63c829104f23752328c651050a09b463b4651990a09e46d64627999a0a04624460b84f20a146d7460182ea05cc01445df805a39e22ecd0c31d2a39a22eac41d0f42313a2e5cee9076116f617b8e3a8b13019403081aa8ac30f4444e4527823a149c810447988f23932051c0a30355157e2a685888a87152c2c74523865e422422084350f1903262ab81431ba63f5c01480c902ea06aa290c5210a4605540a78c4c8a472f1c0a88bb48a4327f45e9401f803e3a6217ac01f05e9147e00f878e894f007c25344dd803e148a24ec01f1671126600f8b32892f007c28f4487803e1b9a235c01f1c5d110600f8f0c887f007c7064435803e148208bc01f022d10c600f8ede885b007c3a14427803e3aca208c01f1cd9101e00f865287d7007c2ef41ab803e06aa1e9c1670b2e28da1cac01f0a3e42ca120c76d0b1506a600f8e62834f007c2678720833b003400280ac82f701740ff8f2c82530c7c78741099d020d82083c3d713a104160b4904880e7116c26240578c1606b200fc01f04820414201401f803e069c090905300ae2b3c56f829b0251015e00f905300ae1d44331405780ae150c00f81050b9610fc2ea8af10b0e2bfc7a887ea803f0904083866f00ae150c083819d048201cc00f8af10b7a296a00fc19d0a861a541208057020e01cc00f81a70212414c5a0874d160d04260ce85430482015c0838073020a2e1c1488aaa80e70414201803f1fe61a8c3688695080e007c0d3812120a606a428683eb00160dcc8478af100e629443a6869880e7101c01f8ff30d461b4428683eb00160dcc8478af106de04241f386a90db61c3c35686150d2a12240bd830d003e069c0398153072a1d340fe8a4107a6156c31343d386e6))))) (q (q (q (ReplayFast.packedGroup 6 0xe141fd8179073a21d4770837f891e3b5207ec2e301fa20f4409856b1f150df616189b286e7014420183339d1a08a202ac28b00a90cbe3ac885280a323ec040805107120e147528ad90fd5070e197834506461d420bcccd319b20eec66540d190ba23c2028cf0900a202041c2838910ba03442c681c322ce20f407e822d061a05e412ec3fb173d070e2c68ea5045a21dc186883d01fa05e61e78178818f031c62441798fce3c5441d40fd8c16336a068c081070a014416e8ea50666217411388f110ee21e4040838900a2156c029877d091e119c426405584f235ba028c081070a0e241e7806b05ca0b345908b1f1afe30ac6c08d8906e60d9401c80090092014402a86ad010e18740218c63016202b40d881790c81032663382851afd0226667904f1b19020604483b10102034442780fd0386181c064825d107e116423484d50e7109761f7883f0e4617dc34c417ba02a0494451824b12c503261d0837e81130224040c3b1074e020412e82cd0972034406482bf10d20ec4416877d0d01032606883b1019220b2040c25d01a2020430382cd0ab605ec6898d2d183e347c178c47b203600e480f417ba09e384c7048c4108fa05ea12ec08110620b9412e913507620b7419980fd0afa16141d280d110d21b9c3038fdb0746220212ec0fd01a209741d8417b8926262207ec82b01a3020408140cba09e320a063c26f19950206065860701020ec406380d11fb6213c0e140cd89721b2a065c081018e034406583871fb6213c0e183b08197031c04083b107160f0c07e884f01962b6417840cb8716032c063c1070102022607e80c707623b0c0e1408182f644d41d980cd01120ec479180810c0e21a47ed8ae10716172426684eb06fa12fc365437d859a026440a408182f60ecc06691351e46036c04483b101021a041d086ab09720df2355c38b06f21df40e98787129102060bd83b3019a44d4791808100fa02241d882cd1b0a362435583a309f200a46c38efb0bb6071a340c58d0b1621ba1d9c82d07610e9e26a822686fb1df43c388fa86e3413c426417b8112041c064837d070e3f6c0bd83b306e20b3425c885d00a60ec41d08f090efa162c75688f086fb041c064808907620e2c1bc837700a60df445e858c86fb0b343f58d8486e335fc6668d811a8e0dc456a41c3844e135420540c98c0e3f6c4cf4089876202241be80c90bee070c07e80c7065e0e9a268c323206911d689f8486874f44d481e87a700fa11d42be83a5074d11d61c58f87074a20fa233c861209e3e2466e43a5899a13421bec0890192213c16b83b1020e0bc643883a10815032604480c905e20cbc89a903d03861e9c07e80c710d620aa178c0c90c0e0224427837d0e460bc41bfcfdb08150df641580c981120cbc06483870e460df481e9135038603f43d380c7107d0df61718ea500e621747848f0721550bc6427886a81a3033407e40c985c60224064838b01970ddc42340c9820e3b0c0e180fd018e0e2c040807d226a036c1d88c3d01923dec23384ab1ff200a412c903506fd022617282dd0a9a0ec40448387097e032c89a807d01021a0406840cb81120e1c16e8ea505ca160c065885d1e1223c2044c82b0111032e303899f1fb6041a044c8f7226a0b9404483b105ba0e8434088f9011223dc17282dd226a1a04040807d07620e8c01485db019608a2044c2e511ee0b7489a868101b60afc19983b1011214ac2c08475074a02944a4837d0fce1df4408838b094e0c742c982f086fb01ec1be878288eb1a641d8408985ba0b9447b91350d02020403e83b106be220c01480a51e321c1c044838b1dee3dec3928ff8811302941d2808901b601ec73b837d10aa0a747d382e7006a11d43af488385ba0b9447b91351eda0e2c77b88831ef523de1d882e5020e0e8402988f711f30e2c1bc877c91ef0d7c756838b10ba017c043804311e122060bd888081a30344373d135097216142a68699074a02943d286e702f63fd478c425d85ba0e1c1728585109e267c7ed869881a32b847ed80d10eb605ec014825d05791b9e19990970dce0af2478c72504511a6634c8dc1088100d601a803d0072304a3afc8f106ce30b46cf8d6109921d7a478c6ad0c3a02b461884f91865032e16e82e5226a02041c5854d076221b41af848d0196425415e40cb85ca0b742a684af1d5230f40658e611dd2221c29448bd87421df23acc75918920a1c63748b3851e3382454c277051a33a20aec15d03763c0244bca6907390b3616682cb059e2732444c2170649200e4018cce910f044c3834885a09e366a441cff90bb7044445440c9819207546df45618ac2225a1e2c3c7078a3f6c0cc81a30bb50cae1958f3a910320d415e487f9066099a43ec71919b121e626984cf0f2121de419907c8c17182c635487598ba09e46a24873a0321e42114c6bb04511eee19987ba90e33b4c7ed4861807e21822e5c46108b2172a392c72521550dce6c48c2b1b0a35fc6c38d81007212041b384930d4617f41b984050fd521be1c38ae08d4f1a9c043486d8b9a17142c343719d020dc2039c46300e521ae391883e90d316dc8204867909e21743b8899e86ff0dfc4a4479b92e21e6c4b9432ba02a40ac1958865916e092c4cd486392e6277c4f1868513811e6e4b5896521e62412083c8bd0f36041a1e5c75b079500d6616803518cd) (q (ReplayFast.packedGroup 6 0x81a474c7a1047d1a4611f8739047a174c2e780cf02221a4246ec7a1117b033c73042ef864222f2176c2ef131a0bb21e8c3d107ae23a245ec31712cd22ce1ea8a28915f325c8278c528ac315841ea894c8df3138c37c48ad878e14b447948a990d6413c43c488387a222b2440c4f10831214e4298db890fb0a2c1468c9e90f334146db827b1bf921d66fb904f1a0d21ce39882bc90e3171c437c5cd0ba60a82435c273051a21a68278dca90cf2f6413b8bc490ab100c74680d090a722a46e745f58bea214c13b90ac90a737541398d3c8beb38146dd827b1a11175e45783d5132113c62e685d30bae0a8224bc49709e234c41478c52835b17d408240a39a9206b46ca409f813e028a24cc1110931213e4d882c31241212e60080e51885211e1468dea907722ec4618ef5118d20be45d88a3063e231a416d04f1a01204e46282cf1119203e0d8889c901b06fc0da888a8ff7255c4af841f12c11f561ee82c08ef31f5423987790ff5202667382711a392016402828704e22f12402cbf104da2f623f3cdab19ea09ec6f547d38fa6088c183479b817a011a3bac01d0f350536763877502991f3e679904f1bb91d663ac8dac8f9b0f6c1d846c58e960e3233dce070cf61b146c9414d9b0a05346354209976208246c147af8f520aea168c88d118a0b4445d47a7a0c6100a2acc3eb094e15623cdc01b02ee16223c3c7a9056d1dd60aa8151176d1dc624584c48ebf1e9426784d308210df651e842314710b161be8923058a24621bec2cf06f90b064d682c08eb337b413d8cf88ea30f6c75644ad9ce6188c20a8417095a437a392c4e311b91b9e1388cca8d971dd467946c5850e333a33dce071af917561328e8d1a3115ce2e98fcc8a870a2c13a8ce889e30a342b944978d8a341a203ce3b01a10fe610d87a8878f0f1c48083d514690f1e1e883d711e90e5670d8d16866730dc13d8c448657388413d8dc885eb311c61c8c26834f161c24b87a482f7385c08ac27b1b8503de27184e112f903d607a828d04e6372a07acd1d04ee339a069ce730129034633d85d4816b2164685409589de380203ec947083e252a02dc37915e900d601a80bb1e12007e5538035003e02ec029401f806a007c02d80f701ea101c03e405b9e12007e01a80bb003e00d42a18389070e010442e808700b6017402c8095016a15fc2c1818d22ce03441a5822301a60454299848b0796041a08ac65102f6314a068c85d006a0104043805d00b6150c2c1818d22ce01644cf8d1b047a0ccc4d68223074205f204ac0350082021c02e805b10ba150c00f8389070e02d425c8583031a459c40785790afe1df40d383a506e2025205ac01f1df6150a00fc0350082007c07b808720a602d401a801f01ee21742a18387065612e425f8389032e01ec8558725038a11a42fb86cb068a045205ac0350a860cac00f80f7070e065c03d80d0803f00d405d803505ea01040d48543070e0cac01a8041010e016c03d805d003e217417a84b9016a0e2420183f920c605dc1d68469078e08a4199899f09e217dc1ca4333806a010410b80d2865700d402086e701ee021c829803500821b9c07b885d0a8601cc05a838700d60ccc8558ea50aee174c3b8832a8dcf00d402082f5035200d417a854300e602d41c380410666202403e801f215605dc2bb85c70ba63e3443340b5816a213a199c03500821b9c07b808720a600d407b885d0666150a383c3d70ac11b9e01a804105ea06a401a854305ea2024199c073070e0ccc201407d80fa1d12199d0ab1d4a0cca17ac1a101ea0bd2355c1730f5d1a9e27d8c568d3313ec64d468199a632b443e8cca8cdf174c3e74543806a02ec2a1464188ae3be22a1c5430069182e2e3834a8a870ebc01a80410d4d127666e84f919bd10b64598c48883b413c53d43b3859a04e208ac41d0cf6212a07ec115105d00d607e8f09006907be0f7892085832464160891c86b7049482441ef899a2412040c8790ef900d604083e106b602041c4885d006a0ecc2c68e43177214cc0f78ad90bee09942a18e9d085a0664121849d19461f3481590150496108416189e883df0ecc040838906b616345dc885d00a600d4303899f1a36089c43b821b0efa07bc4d6849d8f2613ec6438cff04f236c21d9c0810712217401a83b3093a182c3f588771945182e040838910ba213c01a8607079e01ac752867904ca08b41138fe90a6e0c8c106840b08ae209c7708fad10c61e6c26684251945133648d90e7124912761ad8081071200d44cf8d1b059a37d41138f69042e10943f586071d4a209a1d9c0810712217401a860707661fac3928652876719e4752826507390e8617783210a810d6e1d9808107420e2401a860706b6406442780530a6616042bd8227045a21e4191877d0816168c24e435b80a6267c16e87a110e607bc3be84d3044d07be0f7835a88cf11f459d43b381020e841c4835f203221741d985f71d921f6485543b3806a267c1d3c227111208b21d0c3a110ba21dc040803505c6181c75287eb0712328a1d0c081006a181c1718ea507122174392839d98fe2d4c82784fb10090dce6a48d710e32366208cc6a30da205e207ec3e1010100d604083e1006901468b3851d023204544068262806b2174383808110ba01441b991670cde00d41c48b31109a0d9c35285ff0d461b4440980fd0ab6) (ReplayFast.packedGroup 6 0x3cbc7ac430386060bb2275c4eb0ef919d602d898e8cbb251c646459f8902197433a425f88ba11cc110859f04bd251e8278c4e8e734074822842320750a0613f826b0502312a39ac2170e711be61268f608d4f31643538c488acb0cb437c4303842e0c0c0d08734801b00342b28cfc8677085c10f833a9217092c06080ec90b7251c51747a7890628a20c7ca5b031e242a0a0c4f1028104f609e87a6895b12b442d414b8296051c74b400f815201b400749ed89c608d24a3cd191ce609921fbc46907ed05c62ce817080071214001465b83a6196a40dc03307c9203e16c80348ba308e440d41b5836a203a030c06113d910c62e884308edf07dc23181d108ae1dbc0f8490f885e243a0bac5a102e9206640c820a88e3251c10543f788e20fda291c1d30a4524fe186893e94c3306c8278c3a86730ce4072830e8ae315c446245118982144252dc1af036206cc44a491b92360b8252bcb8303a902760798e8f0139295629a84bf0b19294e1488e1e94a3390c5dc84d6949f002403a4a4d809e1d02514c1551451292662d904f193d29061368662947f039c3a047c383460ae43e14a3d8bce05b2459c3491d760d2a3ffd02d0ffd22ae1d7838c8fd30c24305c2cf0fd1173645985cd0ba6135c278459b85aa182c41c42bd932222aa0b8c1711f3109562cd82551f2102e643982bd017203e244bc23b044d22064408bc719fe33d459f8cb09103295c8278bf3213a3552209c41307d521c6087812a85432fec13d8be4834b22040d282a0806f00dc44b4869a0fa0a0a272c5f705ae139239acf770e69105643884149007088c730466390d233c230cc56b0d8d02c60478e4f0c321c2458080b106322b42216c8030cc610b24c4c09b0ad1196e3a4915e879b0f3432d4577a186109489543b58aee22cc1da487d90fa2622286c20500690fb66ac8cb304f6353a006ced90ad6159c6a040038a1a003400183ed06cd28e6799803501f51b16362839091b301140218efe842b132410a47d58faa0b321aec58b224d092612488d906b917a6113809b043a0c922d8c5e90b611e0e25f8782946f094c58690991ff928d6100803483f707ec01a4a29806240ba02cc05901b112a615784a88aa73eb427785528b8f171c803476b87d60abc3b54a218cde0af24c4c9891a09260e5ea814f18ad078624a81e090eb413c43a48678972260c213435786ae376c6a1827919551f763ee8eb090b307440338028895312a41f5484990ce09cc1468bf08ca321246824231998e32e41188cd68a27194428940b590b23b9405a4a1f97de2f5c13d8c0e942f285c5e64a1d97da303250bcbe904f6301a3aac8330eaa20d2504c4f321e1266e4cd8fe31241203e0d7880e940f267412588b8916700841f98140827b3a9409e487989860e4235bc27318c116e60f18fac81eb03d443c43d187a20f5c45945ab8b7216aa02acc6500aa333a198c3310d6d1eae3d5824292172c8c48549fd8272031e426904f018d261e10982c3130e287450b90e7143d27be6f5827b1b55178e6058beb04f62f4a0f9c1f303f1097e010825f0441079e25e81e7040903be0db80ee8b57178c2d5491392223f7c48949ed846e1e324ccc5eb0bca2662066c76d019a163a423c27f108d27a61418b7b1bad0a9616782a48fa73f6414146ab8b3e1f4a218c5c50861009601286aa81ab03547c0478b8b6e1e2a3b3c085228107560ea8766823716e408d43f788b60fda291c5f70a451bce16d86f2936706c479844a1899e1282307c1d10c1d10c62e78430931b0a1c6ee4883850642546eb45d78bae0f5c44185d68fa31f4412590e28827104c0d548e183fa07ec1c8480d931a35320ddc1bb1019214613b8cca8edf1d2473046cb84962382147cd03209e37aa141c28f13660a0c3b78c4e85070a0c1408c5a851f1b2c4288d03051e3132278c5c709e1274e1c5839100be3bb21e6c383079926ce142827f050e32522bac57506f526b607e826093373f8c406499784723cb24c8c24d2175263e3ad865a931b31741488cac82eb05d4639498b8eae07e2385c1130e15248e4918cd2931332341488dfc92a70dec4a98aa282f705ec68943318662098210cc219019d261620f824b0b3124b61918262920736748278cdc90df326c13c8dc68957171c43784ab0dc50216042803491ff0d1c2fc48ed9352092c4634571916e22e458c88c6816715c405947398e723cf406748e581d64272453d04f066521d6602827b17cd1f8643a88a711fd107e3f08a09083e24ca1e2d0350789237e4c2878e87a30f44476406380c6036246dc94506f6109455141df959a077a458d05912e522be60280e51889229e458890321ce239243ac92d11b64374453902911bd150e457854310e9261639c83f5019f033c11e481985aa20624bbcced1a1609dc6a049019ac2413c66148e391fe236e48088db1632238a496c891113e224c58c88a0883f107c212892c92af3aac1214119a09e04624aacbdf209e2f0a4a9c42311d5253e05b80bd0051253662a904f19312526019803d1769091e0048246928f081c16c902c927f09d402a8cca927703946144927a09e057a491d04f1b29076e0ed8ce0923f305c8278c2c92370b9448cc1e3040d243e7f487ed05c11e3e11e81a103461e3a47cce8303f10f061c883c1071d23de10382e491eb12bc1c748f1a1f6))) (q (ReplayFast.packedGroup 6 0xfc4a4403b807a00ec5e544a79a2e34546888ce70e3232d2124cf15049224c2133c287148108461338210887f10fc253838e8b8701f41268598878b3f6c1e245c19186228c46388b90e9e215a2dfccad19b21c6466945bd8eea07da04ec1bf01390c7e18f8f148197032c626428d851a214222cceef10cd115e22b84590f05126e4518973120a25b44ba89990a5a06dc24d45bb8222415a0d8c1bf036224422d7cbbd177641845da45a590660c92206c1510819162601889e68adb24ec670456599b203946104509886a21fa244c285128d11ee73985bd1cf5113647d844d18462f4c68b8d3b1a42039485a444da09e300470c884b14de382a225c991119d11261868817087b267c21dc217044910e6092831b0cb910de71b88f68853133c1f542b38042096411042ab85560acc10143e9892618621f3d04f19bd0ee67258446800f08bc003874883e70814105805d03e501f6473807d084210945164005800a15920a5c00502950e6e0028a0886b300141ac4399800a2dda1bac0052025037e00280de86df001431e4193800a064a1b6c0050c110dae002863e858f00142e142a9800a1bf2123c0050ded042e085877b19a1042e01f803b18cd015602a893f0d6e3122043c1d51071021677b87aa8083142438e403984520aa4197400b8b1207da002c039000a413c57440058016001402083830b810106005810b15dd002e002810b010e002c53583830c61002e0058041029e0212085c08700160104123814f20c2292a043c08702161702123c00b008200f421d843720da3e7a043c0870082042c830862882170e140024087870e0016002808714ba15b40208add071241845c64087800a002c020803d087610dc0a784290db61aa41b38481171d01060028b650c760e1452c82c70016053c21d84371e921b02005c00b007311ec1d7863a801700e400583ff000a1b34556400b800a0dac3218aad070a0dac0028aad0c86002c1c18ab880170dac5238a7f1566010400581551549002e01c8439087640c43518e510da20fa40858101153e459c14b82a90015021621d843720da2b52020c43b086e10a421c843b0dae1b6c36886a91cb60f9a002c041000a16fc2fe86a3010a021c31490310c61021e0208005010e16fa002c041000a00e4123836d173a0ffc55c436d848e001401c836d0b4a0ffc321436d9ede021e042847b0756021a123c0850082091c53d8ba4848f02140208a7b15de021453d804109122b542d786a302a217f45ac837503f62c42042ca450083010404282c70d7a1ac41dc408588f601041d58085010f17f435180870d661afc21e843914c6112c1cc4087a1062e52042c47b00820eac21e84390876091c1b7836d0012000422483670d461abc1cd838914bd010623d843d087618ec2dd8481089a010404283610d4617f41ba836f0bde01240ff8086889b18ec3188481215e091a163c47b07562a0c5bf4005858e1b4c3588005077318ec7b78a7116f10b1e0028b8506d62aa2005cfd11529001621e843908760b1c1f483e7000a002a163c43d08761b4c30186b10d520db41b784490771002e005844d058e0dba23dc439086e10f451883db007211ec200864288f700e423d83fb0b4911ee23d86b5170a180c35483650b751ad631d847b0d721ad454846b996ca18ec35c8a4494e3091c53846b98d7229c61c48a588d7300b402782470d7218548218b2a948b2de435aca7316fd16fe7b7824714d511ee23d8a7106d7100401c410b8a2a042c1b5447b8b7e10ec21b8a8914fa00f435a8a8b08f60d9c53d86a915021b6c214814f070a291235aca890b7e0e241c18a450d6a2a0253dca7b1df91ad621d8437029e1ad41234a839f062db253fc033007a291a2d7c43d087610dc21486d70db617f43548a7e807316bc01c8afb075e0ea45468a7d15063e0c36086af0c061a8c73a8a711fc22a1a2d7c63b15f616ec23f80390b7e170401f83670d461abc7c183ad0b5d00e65428afb0b76170401c85a505220ff432140398c7600e47e14375887a10ec1ba4a9187062de2542c43d087210dc1ed8a3094ff0ee41b74a7b9d023dba123c43d08763cfa108c2c104220b32104ca79041204e45308a6d048e413c6f484ff1bc5091e67a8d010902091c8aa4a79870629d609c8a6114da039453a8cf519ee42d46804a75a09e37a46f08a6f89062932536cbf3209e2f1a534c1b10e4109f629681251491072e13e81cb149209e433141cb84f6072a533c2a90a4923c6478820a8827049432e41df83be104a04fc1df013d10560ef84148aa7077c2a944a983be12a23b5c1df0ed5219e0ef88668103077c04049ad83be26b2255c1df095512660ef84988ef3077c3bc455983be15623bac1df0ee903f60ef80fc874b077c1d2447583be11d20d3c1df034d12860ef84a08fb3077c3ec47db83be1f6a3c8c1df0f2116260ef85888a3f077c28f44a783be129a26ec1df09b906a60ef81a8890f077c243446b83be11aa21fc1df087d10d60ef8434822f077c08b442783be109a208c1df08210fae0ef83ea8357077c0d54a65810a3c22514c1df0472147a3afc1df03a61d7a4c7c26d050a31d24a3c28714911ec60ef809f0441086600982188e9f1bac74f86e90d12251c3d842198042086219cc74f160a144a0c1c251211103a609283210672215c0748182928f) (q (ReplayFast.packedGroup 6 0x1140098011045a089c09f80510b9607e40ab840108f60e342728391012a255c1ee80fb02860a844094157808a089c00880130086033406d813f00a2172c1d381f8827f01140668043002a118c2aa887f056e129447a4051879e0114113820d045a036c0668043002a004c0088051027e414443f82f708d207e40ab855f1d16266c07c85b514da1fac22085c082af014409f8045019a036c0ab8227045a0b3423d87eb1029055e0228015044e08b4828858c827f0144022822701b6033400b81570a9a04fc10d877d0b19055e0ab80db059a01440ab804301b611ac008888107ea07d20abc0cd1cf60f3c0228227041a08b406d832321121fac07c881480a30f3c0228227041a08b406d80cd00860054009801108f6055c0fc821706ba265c1ee805105f63a2c3b880f9028720540a1859881f3218c16781ee80a3004400980450086033406d801502ae07e41ae83dd044e265c10880f900a2346c16682cb0a3e0a8445d42118022004c0228043019a036c00a815703f20d741c180cd07ba0ae42a88045044e085c06d8043002a084453a43dd8022036c0228227132e085c00a8b7b0a1201cc2fb83a686bb0114113821701b603340218017002a29e41ee907d16f6116c3d7835d1ad50f7623287d483f307d42058835056a03e44cf4157844e11a410d887f03ea0f7439140db819a010c0228017002a004c101820b03c6130c2608097044e036c23485cb10fe0e0c73d844d07c2261206dc22d044e3bbc20585f90f75033602281f901b6089c02180cd02ae081c11685bb11b2100411682e1040e0c8c21183cf11c1108e3f0842301ca0ac427d8a1c88470bd445384fb18490eee457904f0ada2f620abc04501b6033411388d903fa055c7d682170f1608b418681f9057e010c00b8013024220fc1c18511079e113433c85990776114c1098421147628947d2899287770c2447e83bb082f265406f8a26877723f44118423058b037c511415781b60114066822d061a089c0fe84b303f2236415f80430056004c09080971dde1d54162821f0b960e0c47f8401079e0fac25087dd0a720ff420b812d089a055c0f8c8e30496207a0abc5f10376111437686e90c561c9c34483bb03e2055c4a1853f12c10eee212856f0a5a24f2162c0db008a07e4009840b05c107e606684c3008a089c02180cd03f211c41c741f9819a036c0228217104a08b206dc0cd008601140088203041612940fc80db058a03ec7458a1914f10b1606d8043019a082c022820921c60334021820b0022080c25281f9008a089c10b8209002a0984021804508020a86133880501ca15b40cbc2711831036e0668043054103360218045002e005409080db077608b4113830d0646083413082c50bee39ac74e8197019a07bc27384f5114612640a183ff1ced13d610684eb0266143c27a88c301be26fa287c9c301be231a27ac20d0d0a434c45c80e514d913ae4d889b50d0a26aa273c1ef109e0b0c4da89ab0d0a2592066c3cf14aa172c06642c5858a139c1e78bb11d3615c2273c2c5104e07bc43188b1084a437418889b48777011411680db05c60eec1a3804300220e441c784011d921c7c37144a781be270c4dd89bf084203a224cc97112da28f44ba43bb81b601141168323044e004c1dd8eef22be109c17143bb8022390400a80db008a08b41918261044e236415f80430056005c009812104363eb4171857d0b061f744cd810703de20fc1c187a5089a19e41fe8529102226bc2c981f10562055c31586ed1e26179427a89bf13623ec44ea41f183e2129c5fa836700ea1a8c07285650da230741dd8c1883e3413c4538b3501ca293206dc2dd0086011400883f5133e07c406d80fb058229e4440446b808a010c536844181ca29821fac045074d0bee2fb86612112110417d8498876f305c66a8cd1076e0d92182c21f06090fbe133875886930d7c27384ea85e714cc3ad841085632f5c8278c028543130c10542578b2e094c18b82f283ef165c39e8026807300e4406419f833e34fa0bec65d02fa0a141378ce483a3019c3a6419f8d5a185440d419d831a0b020b8c0bb147103f666f827b1af101e607e8cf507de2f1c66680cb19fa05c41c18079106105c62908cf5178e032c01d8cf71ffe411207ec01d1c82413c26180fd0916032c13c842f1b5503f61f7820901fa22aa07fc7070ac103f600e84a503f239042608a1b08060fd4755875280cb07fc01a4051832e03fc0ff81a300ca03f47328209214a068c0cb82b100a21f8a032c0ff03fe01947328208828704ec33b80e5186a09ec60d413b85422f1a032ce6500ca072c086813a80cb39940328015094a065c0d1819f0042183c0a18e9d06921724401414381fe130c0cf80651cca04340a1406581fe39940cf84c3214a01940a1cf070d560bb4192817c80cb399407f81d100ca429441e80cb0e8a130c0d18197033e129474e83490b92088c730846b02862614316413ba14a072a07fce6501fe129403281f705623cb40d18603039503fe25280350c3201940fb82b102760a5c7968e65034618246668bc7214a306c7fa8e61041a3404072802d1a06338c2878db519ea0d9435186ad01fe1b4430e9055033a095c0b883fd15f233ea30cc4a500ca07dc1588e650c12413c4f7460980ca3cb40d18603894a122c2628a290a6617be0038e60807b) (ReplayFast.packedGroup 6 0x10bc20080470a6e17a428b8872815b0024056439ba1c60f5c3f4439791e6175c07f8125059e032a1b4c787143100ee01d8c5086c7267c0814279977609e45f3435d8b96089a1a0c7e51c850cee091821e860b130c16d8b3686030c8420941b5836a06ec3fa42fd87aa39c215ec73b056f18dc34989511f3a3c9a157c4e90b1613b43be42ad8a8e14a20f6c011003607b43b442a188960af214ecf9707f23e52146c7d71f290906191915c8467350c8278e20839708f42b9823e803313c40a08e2907e200620c2c2970c45060633a83ca81f31d641f790c081bb072c06e828701f1035606a89db07ae230206ac3cf046606144b887b71186041c02989e10bca25c44f08169103a09041d883c901aa029c05b80bd134a06043908029065a0304317852b072e0db42728f6d11fa2482120c16907263c9c37286391f9624820c2c3cf020e0f5c45188c704820ec41c98f270dca18e419081851119090645188c70f6e17c405b80bd014e16540b4805306421c847f585dd0a5a18bc06986df0e5222341c9842101aa1e7445f423384660f3c1eb828d0726272c4b8824d0482276a146c3d7139625c44ed89e104cf1be473f8f2684830ec4053866513c108ce11983931176228c0d98241118108ce1e78233020d090645d88a3118e20bc2ca8f270dca1b7c34f87331e3e13fc2d842339176228c1d883c9014e267c46386651181087e39b8f43046506760ce82cc842319bc439420f80421c2a0fcc055048a10b20fac3a30f9900fe019803f178504d610f813483bf099c1b141d3851a38d2049c3210125074622f8456838f0f5c48541a58a9e0fda0cbc5a10609063e01f858882ef0114438417588ea11ca0a1c0150b9904fe27b839a826b11b40ba40fd84ce27ba00cc5b7003102060e9808081f309c41448c4a81bb2924331826f0395036e1078267032e30a2069c9df12e6278c06d89c11f4a034a06dc0db06461fdc3fc80dd134e1d9c00b88c481bb3d6c06dc973139a278c4ef8f1701a71d9c4624073a0a6004c52b402b8a561794259839b0a72161a00bc1371d7d004e022822d0086005c00a8013002210041fe822700560e341c8807301a6036c06e8eef10860c8c10f82e505c2130428887a90a510376009821b01ba0ddc41f40dd894600540098011070202547558fad0fe207f40e182e481b70e441c6883303a2036c1308fad1ce61b12069c073008600ac1c8838d008a089c1fe8401045a005c00a80130022161407187a501ba10d441980db01a60982071c4cf09a6109a06ec57d0b0a12fc2518017002a004c3d285290b9e1f9477783250fe21bcc3bc895680e7010c0158391008a089c1fe8401045a005c03985cb028501ce021802b071a0e44251804500a2089c200822d002a0044066887f10660984234847b031e0e02015c045044e0834200805100860f3c01580dd00e60e0c07c8833019901ce06e802b008a089c200822d00a2010c00a8013071e033443f88330b4a098423480730336088206ec02b07b601141fe8401045a01440218017002a004406e814308d221fc066402b87b6011411383fd080208b40288043002e0054009801111f600ac06e83830972116410b83a709ca1bcc0fa40dd8ab608b41c7848d10da0d7c7c383eb0bee16943868529068211cc24789031aca057a015c05111f60ea41ed8767079e0114113840114560ff411680430056005c00a8013002223fc09a848d071e0da40bb84ab034a085c09f88c9080a39cc7dc81db123e240c2b183410fc2057c07e80e301ba413c1ec83b70be213cc1de41a5844e3bbc06d83bf0f760694294855882ef0e3c113822d08c2133c10d821f09a61c34464878d02ee0d140ef4135808a08b447f805111f6089c1fe8401002a00441c181c708d2133c10d84d310fe1dac09a41c78706014447d83db008a0ff4200822d038e0b84171832303fa07d67dc8134838f08b447f8e73038e0c9416a87ea838f089c116832310660bfc17e833b05ca130441b418f808a0054009887f106620d403985b91f71050e25f87a5048217dc2d285c6827f195c21f4135924e1a0207cc20b01f204e207dc5330ebd03360e382670dce338205cc8b9049a26da028c045044e08b402880cd026a0b642a682d70086005c00983a70b4a3bbc14e899f01f60f7c05c8867211904d602880cd008a04fc09a82d5074d04d602882e500a20114066813f008604d42e982af0aae15544ab8142826b0144022822d068a04fc11380cd002a04d42e7843103560c040c741ab83461efa0c7c243055a06aa09ac051008a08b40668347027e089c10d80130aa60fac254883f079e014446c8045019a04fc1138217057e010c00a8013002204840c7813510ee36fc517418f8706050e75287eb089904d6113820d045a0c3424681ef1336218c32d85b50fd6126c2e083bb094e14b409a89d8827f01440228013045a089c777813f028623644cf840b068e10a20a1c04322820144022822d0026089c777813f012e0fac2f080cd05aa005406d80430242063c0a188f703d60334021801102af23241fe8e7282870b54551837b057e12cc0fe8dbf11d6254c823413f808a01440668043002e0abc2a8813f05aa081c3868510827f0114066812111b2155c113820d045a267c79d832311da14b450386cf0935036e43f84691069014606d80cd0086)))) (q (q (ReplayFast.packedGroup 6 0x1ea2083c767020d106622187a4882f1d9c6fa44158ece346a209c4430f011046221877c88171d9c2d643fd88861db21fcc767133d0fde3b388ee87eb1d9c47543f38ece2a8a1f8c76712890fbe221875c86f71d9c1bd43e58ece3f8a1f0c76721c50f7e221873081b31d9c06c41c58ece07121eec767119500a6221802887b31d9c45f43cd8ece22d21e5c767116d0efe3b388a287771d9c45d43b78ece224a1d1c44308e50e7e3b388d087031d9c452437d8ece235a1b4c76711990d563b388d286a31d9c450434d8ece230a194c767111d0bb63b388d485d71d9c44e42e98ece2262169c76711210b163b3889e85331d9c46342958ece222a140c767112909d63b388c083871d9c44d4171865205c20dac793036a070a130c1dd1bf6418468640e79792413c5fe40ad8062039c0568a3e84bf11f423b8d0c843b0a547af42198046185a0eecd0b209e37e20e6c86902f9069682780108323181c081417d82fa0a04065828b04ea338a0c4c48f0d8d06163aa8227043a2d2a0bdc12f026218120b8c1670325037e092831501bd0456208877080cf24ac092897a80a7053c6d286d90855013e3fd8fed06f9008e263849306aa11dc322804f06aa1abc2fd81cd00460e7a017c0710012177a008c2c504c2384408181910c0e2ffc017822f094600443b88d131c2e389c01881c901a6191c2b38e511bc6014c6ad804d16520772029c2c504c238440c884a300221dc470b8d1301a6159c6f18ea902290046017801102f63eb2008c55b058a0984017817100a600443a58067002605ec10c878b034a1e920bdc2c50ab6344c0c88261030a378c00d8ea902f5061608182610322181c5ff8e15090600c40e4864d0d0e193c3098e1102aa097c1f2824d1ab606141694067880a09847088e150206181c5ff8c97029e344c24181890c9e1b74215401180920b141308e111c2a040c3038bff0022385c00d8de30f4e344a008c10304c206443038bff00ce00bc008801d019e0b1425f87350092385423f8d130e82039462082231bee065440b4287802607520c8c19104c20b14017838717fe040c14c8de30036389c6898b3d0c9e184c0fe878b0432356c0b880530a221c0470881a5029e014464b4191805e08bc16282991bc607f46ad801b1c4e344c0818261070e2ffc018804d0322113c59e864b0e12385c70a84a305d61d040728c4104461b546fb402f820605c40178287133e0a66689829905890a1e689802f050e0a1413f826d1c2e325c6fb8fbb1b8500be7088de3058a0ba41008bff1a26040c00d8e27167a193c30981fd1ab601340178c97213a039462080130986191c3688171130a429484a840507e6370c58a8e0e85d3378c162801b1c4e385c689826102e2040c3038c3d17fe356c0188b3d009a193438782e91c22053c84e80e5049640ac0c88963084a1144869853085d3344c08182c50036389c130860717fe30f48538d5a858b38740814261871a00d41308de30716344c14cc28704da385c3b18dc284c30e34100838a84bf419c0aa8e1084b719f47de8ebe848b13ec0814221863a2492108d0231a3209820fcce330d9627ca0e1c25b1a0106d6142826d18f906561a7809f832a027c16b885483432c3c4b6409f9f1e027a0cac01b069d027e1a782d705b600d411682250136414c85280e31c823db425c84bf071a027c12f418199d609c469e4175853208fa03ac07507120e0c2264075803601d4442881502ea413c1428c9882eb0144827909504d101d666d838902ea0e0c5e98d211a2e34ec027803309020eac03a8d270496167c07d8cc882eb006c40a83890706006c245842f06a22f4c6908d3b1a2e00cc24083670d5a18545978401129905062178fe906d1027627180c107ae027206bc0d7079902ee29b82ed0a320c1a034c3db0301006e00d80690b06122c29b851d0802208204fcfad070101a62c1806905ca07f4170801b08ba122c04d822d017a1cc448740698036160c7838fe90a36145c034912f013619e41c181a5017a20fa034c58300363bec0fe8f070a32091404d8069060e06540d0834d0b92090c3b38095130a07e2034c58300363bec11281fd04023fa4320824504421d9c7d6859900d20e0c1c0905303f2150c27f80eb056101a6455822c80371d9c2c1848b0176190426281fd040214dc28d83470fb63fa417483450036068c04a879b00d2105433f8219028101a62c180bb091619041a284b305d20d1c3ed84c5040207f400d81a3012a0b5426f8323085e0c3415f852b00d2025c277823d2102088c1d883cf070605d4226406991f61664426904f20d601a204ac0130351006e16a85370a2e146c7f48323068a10bc18682bf0a56106400d8015003a027c11187b1112e13bc04a81a90d8a11341e7817506e21a020bac175036a114c1098421211506d618481251051027e00d80150a6e145c28d841905aa0c8c21782270802027a0bac1750376114c10984211e26264c51d874f144905d62cc830911fa06d420b88fd0bd6208c80b82c4813f1e3c1d78097020623ec2cc884d07ae413c034cf050611006e1a2801b00d2253c11340698446027c0148013008d006e7f48641068e10bc008801b20a601a40ba88df0476070a05dc583091610bc17082e503fa0e8c11180b7017602f402983ad04210e8e2c182e503fa28d4170848b22b2) (q (ReplayFast.packedGroup 6 0x6a20d0c043212a249a0cec3e71b3d063616a892c81cf2124073416599be333c2d48ce0820f0f3c1cb8879020d0286167881480c7028403140ed94da0594076416b816e17a20b2c165071200420b2cd7f09fe37a2076cd7f1bce13ec6f440cb8522032a070c4bb0a92163a062c4e301820cb40df910101c21c9454780ed0dd21bd4036806f1d463b1439b84c9011e05ec0b58165018905ee1cc836d1fa205ec32c41658182059c0b2821e81631324047802d00ee3dc430686111cba191405882550429061607f843508720f4209bc13708890276125809c81af13bc06b4015802a083a0c0c00b082d025e04b802082e70824105400f80de003a0adc31903ed051618c83d282770c341814133900a04ea08fc48b05e5021e1138087030903b61eb83b901d9045640a81df030103861eb8145088d037e60b8cdd19a20bc466940bd81360a1a042d04f193501ee00e86e28043008400580d308a2115c814844e8017002c1fc85f708ae01ec09281af010a0d2c2288323089e1794235854509fe439a042c00b07f2115c03d8125057e0b5c23f80bd0a560214186832308a228dc2354085810a100405ec00b07f2115c16b847f00f60454028812b212a043c06f819510da114418380bc81bf002c1fc805102563db422b82d708fe04cc15f807b035e0d14191809508d602fc12980df02ce03841ec411580160fe422b82d708fe01ec042832308a202f639f846a810b002c22b807b0602114203dc00b0043258c12583be8017002c113807b111208b4005c07b089201ec042811504460c9405e800b0036008429a85330f4223a446e85ef0f2205cc0d18a6707f6047a08ac00b010a006c0ee80cf89f60982042c07b0042002c0428403087a101a042c223017a0ebc201808506ae027e27f8b54810b149c08e80ce804302e40058035010a0e3c010809f095e0204256409f80f600d404284490f4208fc10b819c80430e3c03d835f013e1a34010823e813f01ec0108edc810b01ec04284ef074e0eb406b408580f60714005857d00f600d402882dd212a414c0d48e7303561d2c455822680f7002c042801b00f6173c274809f0806014484a82ad0831027e05c800b05ae3d6c811807b09de021400d809f020e2d5205cc0512291027e03d84e90016021404f82d71eb6106400d911d079e0c3415f81ef017204944b2896712de06844ba40b983de26bc22f8499137a05fc3198e9f0c561bac0ad8f13102226c48b889be80f717dc00582d7010a006c2be809f068a3d6c25c85bd0f16069c0058085013e08fc1068243017e00d42fb82d7003615f43f880b9071a0f3c03d8f5b061a0afc201812103de126427589bd06b102e631184a30f16255c0d38e76810b1e8401a838f001617dc16b86231f5a02142bd878b1eb60fac24385a2810b161c436835f0a960212010c2170365002e0ea8115001614d401085f715b208e2010c1150a6614d400380350016105405c82c10a9a07b40108521050a25340aa85ae8173105401a800b102a02e4065814f17ee13ec20640b9822a11ec0ea85330a6a001c028818d01720c5c19287ce84732ee42c7833504360ff20eac00b1c8506ce1d0819d864a08f20c6c21720a622f424d8111061504562c6800b80161e2c08a85f71d3a0664121849f0822162a08ac00b0f16045424f84110b16045620a800b047e090c1068217034606340ce88170172097c0d980df049a444a043c9ad04761372005c1d5001617dc0438a290472088c08a82af003a142406e42af8016021c11c84a51c8212fc291411585f6414c7204087801617dc74e8199055e3982005c00b094a07541928341055e0452005c3cb044e002c02880b7010e00742c588bc810f12940438e41050e0cfa005c3cb044e02dc25281d507960374113832505f2002c0cc858b1cc1002e06e800b017a1d1a1e5c88903ab065421e809b044a28a44f482831bae1f4c2a3805103da075219fc54d0f850a8e83a834c84bf0efc1268968847b077427d80e704be343459e864f0cce1dcc68641b3877e0eec1e581670be606cc19f82530545021e11e8e610ede174c043437b86f600d4261801b0a26125e245842e86f7064409e8b5486d7214c14d8496831f0cb4060836a8053047c014402180261d5c0108086807b08dc3a9403b807a063c01d427384e631d213ec3f3054202cc13e837a88872c9c8278ac486c71d9c1b14141888605021dac44307690e5e3b3839683f31d9c0fc44ab8ece170a1cdc76707350abe22182ae80c71d9c031434188860d02107c443041d07c63b381f08033110c00c40d58ece035214ec443053902e63b380b88693110c1a442f388860bca254c767221111263b38448887b1d9c21e4069888601a2253c76714b5128622187ec8937110c300447f8ece2192150c767054111ee3b385408287110c0a14475888621ca239c7670a5d01663b3805888db110c510446b8ece281a234c76711b50f463b383d088c71d9c4e940618ece0182230c7670fa1117e3b3899a88bb1d9c2ba40b38ece02ca22dc7670fc111663b3898488af1d9c80a44518ece23b2227c767205503fe3b380fe88971d9c45643a18ece0e82220c767107506ee3b381ba80b7110c02d443f88861eb2168c76705a10f1e3b383c6834f110c0d344358ece175a218c76710b910a6221885e884f1d9c2cc44238886) (ReplayFast.packedGroup 6 0x19ac0b8868b058e04b412b8ffb0a7224e412882d5057101be0d8802a80cf00ac03383230362029c015824b0366067401583d7031e13f44af89111282240c26190730289019e053802b038208941068ec50cda18940e3895f12ba24442f2852d064229a44ac400f8142003c048836907ae01bc4bd85f1061a019c08289fe801f01bc191800e80df024407d80e100de070404880e1045a028449580a106d20f5c053830f12f503860508a0501f607040748091814228044bf80fb001e0c8c0e080911262284c3e58a0c8123024450840a181ee028412681bd14260c740708f1e81ef028412683d7064e028416589351e2e241a050c35506fa0cdc0158a3304760e0478b869d0d2e18dc349871b01420e7a070c6970e361a74349863712fe2834050c40f024206ea007c00f01420382048c091020d038649a802b12623e9448340a18142284c07080e981ee041a070c0fb060a130c16d80a11416108456c8815058627c2050c0e100de028420f80e90f92207a074c0fb05aa207a050c06f142203ec40f82d50141038607d82db0bee03842618ad911f20812007c00f13f202444fb400f93f60f744fb83d7001e27cc0fc831d1e29003e4bc89f702120f741eb81bf0bca202c40387a30dda1bac3158e9f12523f2c0918125061e062c08f82c313ca4224039812713ea10840ac80e9001e0674356836518cd049e18280fa823f0f741eb80fb02da0c144fa4109864225e2083c06f1429024603780f7140a02cc04883d70bb224d207bc06f126a024403783d70bda06fc07d842521861bb407b82d5083627c207bc425014102461be806f80de0bb40159029070101be083898100de047c37686eb0e4e1c6c04884fb120e109429685ab021102461eb852d120e0b3c2bb406f8f8a047c377871301ee392437486df0d860f5c0df819d0206241c1ed897d05fa3d74581867d00de02440e840f787ae179c283812701ed047e1eb90c3120d041e1eb8ebf0dd63a7c083852d141e024c49941079f66283c814892e81f726941e683d712c603ec06989a90a5a3ecc4d140fb9352245c1e683d7036e00844b1831f207e06b437486ef21ce1b0c724899d038626841ed819480d3138472b4007898600d4261800b04aa0534261800b04aa0cbc2bf84bf000e06b41a583231fe206642998069020e07ba003c255005606f419b84c300160cbc2bc857f097212cc07d84110a6608941d2830d064a0d0408f8007020e092212ac4c30802002c03980cc848f0a3414e4245884611d2121c3f301660fc42398311054108fe072802a847b35a48278cc484770df418e8368847334141358ce6843300ac1268936817710bc05d42138302109420a41d1843240920e1ca4316063cac17e41bb8b2a1cb47c286fa800f12fc20c80071e9506b64e583bb07ae06b44b489cf0a5a3ecc4e441ad9392272c0d689c509c20eec06183d5123a06dc0c085f114861e7c79583bc835b272c06981ad138e0f6c0e841ad8776247421084470dd63a7c4b4891d0126273a07ec7e701fa20220cbc2850cb904a6528841081ff135c24683a280c70f0c031402b85d60a540158281063617cc0e1835101fe0f3c15b869d0e763d8427f8fc881ff0c6c0948fb3051206b2015c35105d608e47ad832909c60cb419181c3052a00ac1e780ff032a0b142ca8321057a3b5a0cac323032a07042fb8391071607441a48ad908c610c41bc87d9066242ac0cb84108057070c2ca81bb0be20a547908e3d0dd20f8c123823b058a084c2fb8a030a0a00ac7d9423b8a7a14ec1698e7305d108e617583b7052a0d4418c81c30b3a439c1e782b70d1e1cec74886fb1dae102c29584e50589085e12584e30cda1c5c7c98736827f0cb42238a8f0dda1ba409f87271ca508567ad802084270704005420f835229b20e8c751163607441f741f5816e07d20fbc4e3049641aa0d5c1af064606ac3e4850d03c6116471141ab83520e6c7d581a9020606741c2838916620ebc47d89231206124c2b581aa83db261c230400d865e16340d481ed001a435c353815104260b14125893283db12240d4c06b01da413c0d481f7071207b467f41f799f206a427f8ccc83db13ec66641a980d620b407641a58ab60b3c1844191802238746ce818f8a0206a2052c0a5085105ee5298c9a82130b3c729405f834a064402f837b0715017e0088d2f090234ac02f83670d4617f40bd81091a5905ee02e8387006a347c0ff83ff19721a54694405f82f634b41c3805f006905ee259817b0715017e0198bcf00fe275c6978481016e104c02f8d2882f700cc0c88bce82130914697405d82f634c40088485110e34a402e86e11a5e017c1c38d2d09f6335a02fcd2b1a3e0e2c0ff81091971017600888871a5234ac698848500ba017c65c8d1f0213042434a417b86f620ac08140b1809e0ddc1e3408f84ca38fc03c404b87ae17c479086ef0e26392437486891d461bd40b481bf065a138c060818f13da3b140e382a71f8e41ac0258495011e02ac23b817b0161077e053904f01bd07564b883d7077d071618f834d13a20f6c1b183c913b60e4c133411980360714491890307f6046428e822d1066169416a8262838b006c481819d09f206ce1d7810282330dcc08c8f7c835f067448184f9020506ae481891f096e1b1c3828ac919a106a627c819c834f0f7c15a41a3838a))) (q (q (ReplayFast.packedGroup 6 0x12bc42c8025064902160338401003a007c43a80670966100403c801f071e2ecc38a864f0cce081c00e83a7205a11c405c8e73206202641ca4079803a249a033c067003e00ec38a864f0cce0074818884d09f61eca033d04f003a007c13c404b803a007c2f1872f1c3500de435801d8046012c01b801b00ce007400f891908762c1201bc01d00d200da025c023003a0214033801f040607940f180911c72459c0258078812302f41414085803e01b6105802280cf0074033806982224294116406780ce0074034801b006d01a600e904f00d20a2c6338699193901a60ee808909f637ea033c023003a007c1058067069e125c141867b00a2220a033c01d003e082c10184a500d214743e382ab195202f4827806680d300748278847131a37f200ec073004601a4036801b0a3a007c1038a67214600741918436803b006c00f820714ee0074293851d10b61e42036c0690a3a007c036802280cf007c03383f3019101b6054820a80d3413c03480a1004621041d7806d0fba238400888e50109019e0338a6d180205445dd40859aba0a4462f406d803e2eec1488c0480d3413c24480cb20f5019e75a89ea803f01a42008067003e22a2034c01f00ce00b6827802c80cf019c200801f0096019c035820f003601a40ee828b010901a60348067003e012c035820f00da13ec8278c9c80db006c00f828b019d01a6827801f18ce0a2c6c6406780ce044403390a5003e08b2033c01f006f413c43e401fa09e007c034806d0122100451a81fb072a0cac01b83af032100de01b806704f613ec70f40678cc6158c6e3403780ce09ec6228e1f006e3572048c401124d01b6827801f00d6083c136806d1b9213ec6e3838900f713fc008406da09e35c2034c069003e107400d806d209e1ecc27d886e80db007c1b84069803e413c036401f8a06413c03480a300f6007c28e8023031a02dc2b4809121ea0b82048c023014601a403d801f016e15a408e807f0036203c2c0857b1a3214941f583491c02427a00fc01f012102a60038f06814701ec05080a31fd2008c419822710ee2c1415982d51111028e40788331609007e100801e80f701a4035820f050a122464e851d00f63c1c34c407b800e1a62034c069034201a48278111033a41fc82882e71ac201ec8528c2c80f7120c8488eb9160101a6827819d0906042c0e4864f0cce01bc034801b0a3a191c728807b004607ec0c682e1052e06441c280a280f7006c6ce851d0906072432485ff0ab6203c81d846709f2459c2ea8d95091e01ec0814069a09e01a2050c83322b902460bd84fb193a0a44119406f82160d9c420406d80d6263c076406980d603b41428c6680cf371c61b80371aa1012e13f8196805b00b41458650805b09cc32e40238096019c0348023005a01b404880d3084a01bc7ad82ef054901be007802100dd02462fb82d70a9a001c2c7406d8122002c036802d0bca008c03381d512ca259c08182c30b2e094c1ed896b09c23ec44b68211012735c48278cca812301b401188b080db01a47ad800f0646012c01685e50046019c1f283bf0f7a1f040ea81368097008c4b8402d804625d2013cf5b001d008e011802713860c5401180271386059c14c89e107ae17c41ad8066804f008c14c89e10ffa20040348f5b001e008402589dc8047019c011834d01aa40fc3758e9f012609d2011c0670046002c06990290016034c3e589da8047035403383e500d2008c016800f0122276c40e83e50fe6165401380c109c60cb43f785e5136602a4055806d014218bc388873302fe141c7e386fb1c56052c24884d90aba142c22a40a18182138c1968ea30dbe0db47628433025e132c10f406d87ca03cc31a861f0c42048436f871b0375009e06084e3065a179418c802701e6187c3108ea30d120dd41b6871b046a04c4050402786320304271832d0bca01b4013866d0d1e1cec0028235014338ac08d40278c6e064c0a38026812305a44ed402d80ce01a41f2802302060f6c4e880c31eb626fc18c816707ca00b4069812506b23e8c0c189b0805b3d6c4df83e5024a056a011d03f21ce1ba437786c30dbe3924048800f1eb6067408187df09b60f6c4dc8fd31486096c58182fd005a02a401184930dfe40a425b4091a07e1bbc3898e490dd23a8c2f284e303ee0a9c0e380c11d8a3f1c11a8477092a2c0432f86550bfe3f4425b82c90a7a109409f406980ce06b40dc8091014227841a689711ec21a7434d86250d921c4c06a81c516060bf47958068814306b416581ad03720d0c34e86f1035a06e42f980d5088902460d6800b049a0a8c10982d1088101be1df87c10f7a07540624067805624841eb8067002e24147ad84cc80cf06b41108415035a00ac49083d71e29005e033802b12420f5c00b832303dd005e033800f005624841eb87890f0a005c0f74067801e019c116800f0056092c0ce830d064601bc04883d702060f6c0508915121a242426d859707ae092c27180c10d0641ac1538e2d043a3b6a050c02b049602843da87b90096256a050c02b07ae092c27180c109b240fc87386e90dd61a0c15387950f323a8c74f80a901560cea048c06f0056092c27180c1065a257c48889410bca165c0b3809113da0764050868f0d1605c4154812d0a720a7c49c82d50575028612b8ffb1272094416a84648123059c2cb866d0cd2) (ReplayFast.packedGroup 6 0x21c16a802280530e7411440018052000401e84010b1900f60148401004600041af886d002600f4852829b02260ebc84f83ad055a0e44470805d0102016c1bc80ff0446063c0974081824604ec1118d8f05bd00f60008029007a0afc009812102e203840958f6d01d202cc84280d8807b000401182d90ab600f40b8405ba0a62e0c06281a2807b240c050891f10c2077c85b81d700cd00a600080810016016c053808b0416020c05b8569005203840a380b3029a153441c8259064a0c02014c0a700020204005805b012e14cc52a8029026200f47d583ab0251029e04b80010a66016c52a8081001600a40458227007a051c0f5870d0821025e000805b0b190206000855b00b600e60ce8b3112060284085802304163e7c35285ff09f240ec01c4053814223ec0fd8e8312aa2324202805280b700040538391071600d40fd880f010606bc060857b0a6a14cc02d805f012e088c04083790309025e000812301c205ac1da80970319016e11383b106ba016c5df40c1814e00041c881af101e0302053c001014e031c1d780010af6002c1e782bf044e0204077806b03f60e14258810901c203642f8876504ba03a2077c8f5040d031e00582d90183100c746839c814f00042ad8b311206028408583670d461a9472e85ff014e0304063822506fe0202063c22307560c9448081610089030605089030002156c11381890101029e86a84030d760ebc4198e3a8133031c045409781b21084074408581c200f202bc17d0ec2058c0e640018002015c096819d0002015c15f802903b20b34105890311f601ac2b583f70182138c27b84f90206085c11583850c4a252c05081df01dd015e00082bf005201561668037143100a610280228003022c17080010052100402a822d053602e42fa8e73095501561728029080212341708055214a088c14d810d075a0ebc470846c80ab00a4200848d0002089c00982e1170601cc82983df0e1a0c940b884a105fe025c2fc81448053000402a82e505c200a40fd89891fae12ac06740558002015c11180b705ca0b8401481fb0ad23f5c02a90f502f100a6014815a80af00040b8802981c204dc014814c80ab03840a68099005304944a64011810a004411f400182720b8414b89030052100447d81db0ac601540fd806708f21bfc3818e510cce07840008fb70141015617282e1040e07a40f581568053067448182e1052e435401481fb00ce028427c80570073040c1c2892280530b84172819d120611dc01c8159086e081c2d981d903d223ec02a895521aa067423b814f014213e419e84a7064a03c405380470bd21d0c1fd80288073240c01c81db11f6158c23c87030cce01ba045c139011613ec80840f180560304078861f1d4627b200bc22f002d063611782428013002411c400f848e003a02ec00900b9062e004862680c708bc031416580120592010c22f0041037e00480de807b00f40074183845e09f20bfc009093905d60ba800e81af035c007417b845e07c200cc019001d05e60e5800e82e30e9c007416d845e12a20b4cfc5001d059e00485be82c708bc159415f845e07ca0adc91b001d0566478800e82a30024353413b8276003a0a6c22f0541052e11787fe828f08bc2394059845e01620a2c22f0ed504fe0048230826f08bc234413183ce003a04cc22f013104be0048976825b08bc22e40b3845e02ca093c22f08b1048e474800e823f1a44007411d801205e208dc22f09a104263d0800e820f1dfc00741058012148207dc0090e5503de0b1800e81e71e2c00740ed9f5a003a04bc22f012d03a611783f481c308bc1f940d9845e0fc206ac19b001d034e0048292819f002486b40cb9f2a003a064ceab001d031611780d88187002466040bd80122f0205ac009197502be0048cec815b002465740ab801233d2054c237001d028e10d800e8143002466840918012345a046c0091849022e0048d00810b00245ea407d80122f1203dc009183101e60048c1480e3002460e4067801232b2025c009184d01160048cd4806f078c007403180123362017c009184100b60048bd0804b002465f8cef1a4a1c6469b401f801234e465e8ced1a6a1c64691401d857e0b846df84271faa01f2008c009130634e2004c023003e0024105904f0022009400e8de904da3722012c04500490046017826d209e007c5d9801d002200945f38dc9186e32dc016864e805f007c104402d8c36184c6d58c3702aa03940174025803a35c41368d7e802300741344009803a00940048011003622a2008c01d016a07742008036801300b4200803100120042018c01d003e21d2004c02d08021f7401881c90c9e199c3978009005a100400e815f008b0ebc03d4009805a10040048011a09e00741954009805a100400e801f10ea00b420080790fba413c00f8bb30392193c30d8613061a00741ca804501ca1e5c2ef80ad015e0024046808b002201c47e583a90292054c74f8b6906dd011600e8332805b00740168025003a413c437402d80361072012c0250966007c03384010b220cdc259801d003e2ecc03c8715071e192c40c8671045e093c27d82f501ca287a012c01d004a00b420088a8805b00740164025803e12cc103801d00ce10040428875016e011411184b30802123423e801d0062424c323864f0c9217f430986670bfe012c8188739166a)) (q (ReplayFast.packedGroup 6 0x12cc0018007000a002403581a900ca002c24b8465001a004c00b400d8002000c002800900ca0e241c38027020e05d411180108017000400480350982020c0328005000606a403580070966220c191800f002e004c0058465001a4572009c3e1013a182a007c0050006002401a808311060004032838902ea03b411186a08013002420080010012003c0018007000a122c29b8497020a05f401580170646035418483d706720e0c03a867908a6013c4898fa51285003e00180010012001c77d400980120014011801300060cdc00080070fba080c82980730256045409980fd019a043439786ad0ce6003c213824f1cf6052a007c0eb01ca03e41d780da8013000c002828304820372002c0010006001c00281a90012122c16681ff02810026001800503520004003800900860b3426081ff1432002c05b8503034d0036852829b1f81002e000838900060ec411384d501490026001800500020e1c09e80dc800b002400980050002000c003809b0016008c0068a1906263c1a006c001000a0024005848b045a05dc001800701761f3a005c0130006220a004c005044a000400182830916008c101800903160222004c17d020a14740424005801200040018007000a04b4011805504050016002800900a221c40018001004612f4260817304460a6c21f83248013001420080050002000c009813912aa02840ed88fb0066159c69f819f02aa1ab435480670c2a1b6c138842b01261014088904500ee248c024874b03ea2162002c009061a0004001800709660014295848b085e04140da841501c2080c00780551e8a086410780ab02e6034c240872f04461a8c11e8e5d1575001600080090006001c005820301ba041400280e105ee032c02a846f011d002e00180090002001c1668181051e14b423d40098002000c00380090982002c21789fc8017000c19740098002000c00383b2800b037408280e1080600dc8114003800228d400080150016000400d87dd000608b414d80e701ea001400481fd075e0dac3bb83ed018609dc05640098002006c001800b045a0a6c002802105c6414c05c8e73075a0ebc06b86c4800b074c0ed40038016004c000801b0fba00241a2802303fa130404a812b017e000c0028223075a0ebc0a1811f027e049c8b080910eee02d2002c0090646008c0058345012a02fc000801b002604ac0018113170601cc26084bd03fa0b54113800502361f340b64005844e028c07680190d4203241e7844d08b6001405e807d142e1c64016400581ca01ec03c802f0e3201c2001c00b002604ac089810100e600040fe801b0fba110c4aa819d11f602840ed809300ce059c0068031006605241a9872f039e01341c181530d4617ec08186d1000605bc058844b162a16540c985a701da1024002400b8012000400d800b085a034420188551c760b5410a4011844e0f14350400b80120c8c000801b080638ec114835700160ebc04f400b8002006c3ee8009064638ec63f81870e5e1ab430e822901f6039452785de8013000451a80010036004411280090ab6130c25c84bf0016038c05081db02ca00fc02083a2801300240088001044a083400d82e503fa007c039801d0be9007e00082e5098207f400480110136004c0b48069048a0b82008c00100220056261802280230024009800105ca07f4260807320a62e0c1708245026a0c92006c0a112aa2a7403340098002006c01187dd098212f426181fd00120b8400684031f4e060c079400d8fba00243298dbf0955002601d90d512aa01bc03388450d5a01340a7904c8003000400485f715b200a42c68e43001a3fdc0af803c801b00d40084009801a00440218001003e06a45c18a65212a04ac443810f16620054116834b0b3622cc00485c506c20c1c6c886a300be00943688385023a23ea00ac00d003e00040088a65008604ac10281a9064606ac1e78385002a00e4012804b006d00e648188fb01420fa44914025819e07b422981a4803f00342008073003e08b409783af031e214a00fc00d0802004401a848d00e62e0c443800105aa07ec15f806b02420c8c1a28095004a005c02c801f071621ec03183b100ba05fc093817b0be2057200fc1fb08020e141d7801e804b003402180ed023e088c00f83850d41007e00f8039004a033a01cc1db11f6158c06f401180da008c10380110b2208b2008c00d00020d1404a839107820ebc0308226801b00440008045008e00d400685f715b2390c0af400d808a004401a808300fe0814023800d0c823fa487c803900ae089201cc011008a000401a820500fe011c006864121f206a400b82cf06461f2401c804b824e033a023c011008a00340d48001004e00d406a8b05013206d40a884fb04de02ba022c01100d900f60cc80f680530b6c0114011807a008c00880b70ad200a402285da8053008c01e80110052011602283af1f5500f62c88011800208b4113801103f600f41d886a1023603b201ec001007a00a40118011008a07ec1c283fb003e328c012c4fb004901160fd88fb035e0e1408c4011800200f4014822d068a089c19180231fee190416a82070722011c74185d1131643e41e780a9022e0ea422d8045002213ec02580e505610046008808c808b2cc40ce90d5120602840498031008a014c77e8353039e145426384b4807b08b41a383450646) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24040 : (runProg 6 (evenMask 217) (s24040,get4 s24040 0) p24040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h26 h56 h76 h82 h86 h88 h90 h100 h102 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4251 u20 20) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1016,(R Z5460 u112 112),Z1016,Z1016⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R Z6843 u98 98) u108 108),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3321,(R Z7716 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u100 Z180 100),(R Z4714 u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u26 Z1300 26),Z6067,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u49 Z2547 49),Z7107,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3575⟩,⟨⟨Z406,(R (R Z4900 u112 112) u126 126),Z406,Z406⟩,⟨Z1483,Z6242,Z1483,Z1483⟩,⟨(R u56 Z2878 56),(R (R Z7236 u82 82) u118 118),(R u56 Z2878 56),(R u56 Z2878 56)⟩,Z3794⟩,⟨⟨(R Z695 u46 46),(R Z5100 u78 78),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1817,(R (R Z6564 u98 98) u118 118),Z1817,Z1817⟩,⟨Z3110,(R Z7503 u88 88),Z3110,Z3110⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4424,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,(R Z5662 u126 126),Z1075,Z1075⟩,⟨Z2249,(R Z6911 u82 82),Z2249,Z2249⟩,⟨Z3393,(R (R Z7768 u98 98) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4750 u76 76) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,Z6120,Z1362,Z1362⟩,⟨(R u113 Z2622 113),Z7157,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3620⟩,⟨⟨Z459,(R (R (R Z4933 u20 20) u76 76) u112 112),Z459,Z459⟩,⟨(R u26 Z1519 26),(R Z6355 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2953 113),(R (R Z7260 u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3856⟩,⟨⟨(R u79 Z748 79),(R Z5214 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1900 102),(R Z6668 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3165 127),(R (R Z7530 u88 88) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4500 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1179 u88 88),Z5902,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6994 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3464⟩,⟨⟨(R u15 Z308 15),(R (R Z4779 u20 20) u109 109),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1395 26),(R Z6170 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u100 Z2689 100),(R Z7187 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3666⟩,⟨⟨(R u79 Z556 79),(R (R Z4998 u76 76) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1630,(R Z6412 u98 98),Z1630,Z1630⟩,⟨(R u63 Z3036 63),(R Z7291 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3881⟩,⟨⟨(R u15 Z768 15),(R Z5256 u20 20),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2010,(R Z6748 u82 82),Z2010,Z2010⟩,⟨(R u63 Z3245 63),(R Z7588 u98 98),(R u63 Z3245 63),(R u63 Z3245 63)⟩,(R (R Z4123 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4632 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1282 u90 90),Z6003,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2530 113),(R Z7082 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3521⟩,⟨⟨Z359,Z4838,Z359,Z359⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6203 u82 82),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R Z7214 u82 82) u88 88),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,Z3735⟩,⟨⟨Z591,(R (R Z5056 u76 76) u126 126),Z591,Z591⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6516 u108 108),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z3083,(R (R Z7401 u88 88) u98 98),Z3083,Z3083⟩,Z4000⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5309 u20 20) u112 112) u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R (R Z6801 u88 88) u108 108),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3264,(R Z7643 u98 98),Z3264,Z3264⟩,(R Z4206 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4322,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1021 u88 88),Z5497,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2192,(R (R Z6876 u108 108) u118 118),Z2192,Z2192⟩,⟨Z3327,(R Z7734 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z194,(R Z4732 u126 126),Z194,Z194⟩,⟨(R u26 Z1304 26),(R Z6083 u108 108),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2551 49),(R Z7116 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3589⟩,⟨⟨(R u1 Z424 1),(R (R Z4909 u76 76) u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1497,Z6264,Z1497,Z1497⟩,⟨Z2912,(R (R Z7243 u82 82) u108 108),Z2912,Z2912⟩,Z3813⟩,⟨⟨(R u15 Z727 15),(R Z5127 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1863 100),Z6575,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z3119,(R (R Z7510 u88 88) u118 118),Z3119,Z3119⟩,(R (R Z4055 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4440,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5728 u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6916 u82 82),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3420,(R (R Z7846 u108 108) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z249,(R Z4756 u78 78),Z249,Z249⟩,⟨Z1369,(R Z6131 u98 98),Z1369,Z1369⟩,⟨(R u113 Z2633 113),Z7171,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3637⟩,⟨⟨(R Z481 u42 42),(R Z4954 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6362 u88 88) u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2961,(R Z7272 u82 82),Z2961,Z2961⟩,Z3861⟩,⟨⟨(R u79 Z755 79),(R (R Z5221 u20 20) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R Z6684 u108 108) u118 118),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z3195,Z7567,Z3195,Z3195⟩,(R (R Z4104 u76 76) u109 109)⟩⟩,⟨⟨⟨Z88,Z4522,Z88,Z88⟩,⟨(R u56 Z1191 56),Z5960,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u49 Z2509 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3489⟩,⟨⟨(R u79 Z331 79),Z4800,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1404,(R (R Z6179 u82 82) u88 88),Z1404,Z1404⟩,⟨(R u49 Z2707 49),(R (R Z7197 u82 82) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3686⟩,⟨⟨Z574,(R (R Z5008 u76 76) u112 112),Z574,Z574⟩,⟨(R Z1653 u88 88),(R Z6432 u108 108),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z3049 127),(R (R Z7310 u88 88) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5263 u20 20) u109 109),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2027,(R Z6753 u82 82),Z2027,Z2027⟩,⟨(R u127 Z3250 127),(R (R Z7595 u98 98) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z139,Z4644,Z139,Z139⟩,⟨Z1287,Z6018,Z1287,Z1287⟩,⟨(R u113 Z2534 113),(R Z7088 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3538⟩,⟨⟨Z369,Z4851,Z369,Z369⟩,⟨Z1464,(R (R Z6215 u82 82) u108 108),Z1464,Z1464⟩,⟨(R u127 Z2847 127),(R Z7220 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩,⟨⟨(R u15 Z622 15),(R (R Z5062 u20 20) u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R Z6537 u98 98),Z1765,Z1765⟩,⟨Z3088,(R Z7424 u98 98),Z3088,Z3088⟩,Z4008⟩,⟨⟨Z951,Z5437,Z951,Z951⟩,⟨(R Z2105 u42 42),Z6809,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3268 63),(R (R Z7650 u98 98) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4224 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4340,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1045 u22 22),(R Z5504 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2205,(R Z6884 u82 82),Z2205,Z2205⟩,⟨Z3353,(R (R Z7749 u98 98) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z201 1),(R Z4738 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1308 26),(R Z6104 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2596 49),(R Z7123 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3596⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,Z6283,Z1503,Z1503⟩,⟨(R u49 Z2926 49),(R (R Z7248 u82 82) u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3826⟩,⟨⟨(R u15 Z737 15),(R (R Z5168 u78 78) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R Z6596 u118 118),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R Z3123 u108 108),(R (R Z7520 u88 88) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4456 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1130,(R (R Z5828 u109 109) u112 112),Z1130,Z1130⟩,⟨(R Z2318 u46 46),(R Z6956 u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3452⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4766 u78 78),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1381,Z6143,Z1381,Z1381⟩,⟨Z2645,(R Z7176 u82 82),Z2645,Z2645⟩,Z3644⟩,⟨⟨(R u15 Z517 15),(R (R Z4962 u76 76) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6372 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2986 u42 42),(R Z7277 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3868⟩,⟨⟨(R u15 Z760 15),(R (R Z5243 u20 20) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6719,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R Z3201 u46 46),Z7575,(R Z3201 u46 46),(R Z3201 u46 46)⟩,(R Z4115 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4534 u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1235,Z5980,Z1235,Z1235⟩,⟨(R u49 Z2515 49),(R (R Z7043 u82 82) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3496⟩,⟨⟨(R u79 Z341 79),(R Z4808 u109 109),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,(R Z6186 u82 82),Z1413,Z1413⟩,⟨(R u113 Z2743 113),(R (R (R Z7205 u82 82) u88 88) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3697⟩,⟨⟨Z581,(R (R Z5042 u76 76) u109 109),Z581,Z581⟩,⟨Z1659,(R Z6456 u98 98),Z1659,Z1659⟩,⟨(R u127 Z3057 127),(R Z7322 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5288 u20 20) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u56 Z2038 56),(R Z6758 u82 82),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 Z3256 127),(R Z7624 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4678 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u26 Z1292 26),Z6031,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u113 Z2538 113),Z7095,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3547⟩,⟨⟨Z377,(R Z4858 u126 126),Z377,Z377⟩,⟨Z1469,(R Z6224 u82 82),Z1469,Z1469⟩,⟨(R Z2855 u120 120),(R Z7226 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3762⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5069 u20 20) u78 78) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u36 36),(R Z6544 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3094,(R (R Z7491 u88 88) u98 98),Z3094,Z3094⟩,Z4028⟩,⟨⟨Z964,(R Z5442 u126 126),Z964,Z964⟩,⟨(R u106 Z2112 106),Z6817,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R (R Z7680 u108 108) u118 118),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩,(R (R Z4238 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4356 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1052 86),Z5606,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2238 u108 108),(R Z6904 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3375,(R (R (R Z7761 u98 98) u108 108) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z225 65),(R Z4745 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1344,(R Z6115 u88 88),Z1344,Z1344⟩,⟨(R u49 Z2608 49),(R (R Z7132 u98 98) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3616⟩,⟨⟨(R u65 Z449 65),(R (R Z4924 u20 20) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,(R Z6310 u98 98),Z1510,Z1510⟩,⟨(R u113 Z2943 113),(R (R Z7254 u82 82) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3832⟩,⟨⟨(R u79 Z744 79),(R (R Z5192 u78 78) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),Z6643,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3136 63),(R (R Z7525 u88 88) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4075 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4470,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1168,(R (R Z5859 u112 112) u126 126),Z1168,Z1168⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6969 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3458⟩,⟨⟨(R u86 Z285 86),(R Z4772 u20 20),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1390,Z6159,Z1390,Z1390⟩,⟨(R u100 Z2681 100),(R Z7181 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3651⟩,⟨⟨(R u15 Z531 15),(R (R Z4987 u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1617,(R (R Z6395 u88 88) u118 118),Z1617,Z1617⟩,⟨Z3018,(R (R Z7284 u82 82) u108 108),Z3018,Z3018⟩,Z3876⟩,⟨⟨(R u15 Z764 15),(R Z5250 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1989,Z6735,Z1989,Z1989⟩,⟨(R u63 Z3237 63),Z7581,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4119 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4546,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1273,(R Z5991 u98 98),Z1273,Z1273⟩,⟨(R u113 Z2526 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3505⟩,⟨⟨Z349,Z4827,Z349,Z349⟩,⟨Z1429,(R (R Z6194 u82 82) u98 98),Z1429,Z1429⟩,⟨(R u56 Z2755 56),(R (R Z7209 u82 82) u88 88),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3726⟩,⟨⟨Z587,(R (R (R Z5047 u76 76) u109 109) u112 112),Z587,Z587⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6483,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3068,Z7352,Z3068,Z3068⟩,(R Z3982 u20 20)⟩,⟨⟨Z917,(R (R Z5302 u20 20) u126 126),Z917,Z917⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6763 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3260 127),Z7631,(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R Z4188 u78 78) u126 126)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4692 u126 126),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u26 Z1296 26),Z6052,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2543 49),(R Z7102 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3564⟩,⟨⟨(R Z400 u88 88),Z4892,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1479,(R Z6230 u82 82),Z1479,Z1479⟩,⟨(R u56 Z2871 56),(R Z7231 u82 82),(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3767⟩,⟨⟨Z676,(R Z5090 u78 78),Z676,Z676⟩,⟨(R u100 Z1797 100),(R Z6559 u98 98),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z3099,(R (R Z7499 u88 88) u118 118),Z3099,Z3099⟩,(R Z4036 u112 112)⟩,⟨⟨Z969,Z5452,Z969,Z969⟩,⟨(R Z2135 u109 109),(R Z6827 u118 118),(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u126 126),(R Z7694 u98 98),(R (R (R Z3316 u112 112) u120 120) u126 126),(R (R (R Z3316 u112 112) u120 120) u126 126)⟩,(R Z4247 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4252 u20 20) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5462,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z6846 u98 98) u118 118),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3324,Z7717,Z3324,Z3324⟩⟩,⟨⟨(R u100 Z183 100),(R Z4716 u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u26 Z1301 26),Z6071,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u49 Z2548 49),(R Z7108 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3578⟩,⟨⟨(R u1 Z411 1),(R Z4903 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1494,Z6244,Z1494,Z1494⟩,⟨(R u56 Z2880 56),(R Z7237 u82 82),(R u56 Z2880 56),(R u56 Z2880 56)⟩,Z3799⟩,⟨⟨(R Z696 u46 46),(R (R Z5101 u78 78) u126 126),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u100 Z1850 100),(R Z6566 u98 98),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z3112,(R Z7505 u88 88),Z3112,Z3112⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4426,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1110 86),(R Z5694 u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2252,(R (R Z6912 u82 82) u108 108),Z2252,Z2252⟩,⟨Z3395,(R Z7824 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4751 u20 20) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1363,Z6122,Z1363,Z1363⟩,⟨(R u113 Z2623 113),(R Z7164 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3632⟩,⟨⟨(R u26 Z465 26),(R (R Z4935 u20 20) u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u86 Z1528 86),(R Z6356 u88 88),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2955 113),(R Z7262 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3858⟩,⟨⟨(R u79 Z751 79),(R (R Z5217 u20 20) u109 109),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),Z6672,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z3175 u109 109) u126 126),(R Z7551 u88 88),(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1180 u88 88),Z5906,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2477 u46 46),(R (R Z6996 u98 98) u108 108),(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3465⟩,⟨⟨(R u15 Z309 15),(R (R Z4780 u20 20) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1397 26),(R Z6172 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u100 Z2693 100),(R (R Z7188 u82 82) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3680⟩,⟨⟨(R u79 Z557 79),(R Z5000 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1631,Z6416,Z1631,Z1631⟩,⟨(R u63 Z3037 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3882⟩,⟨⟨(R u79 Z792 79),(R (R Z5257 u20 20) u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2016,(R (R Z6750 u82 82) u88 88),Z2016,Z2016⟩,⟨(R u63 Z3247 63),(R Z7590 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4124 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4634 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1283 u90 90),Z6007,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2531 113),(R Z7083 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3524⟩,⟨⟨Z364,(R Z4845 u112 112),Z364,Z364⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6207 u82 82),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z7215 u82 82),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,Z3739⟩,⟨⟨Z618,(R (R Z5058 u20 20) u78 78),Z618,Z618⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6534 u98 98),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z3085,(R Z7404 u88 88),Z3085,Z3085⟩,Z4002⟩,⟨⟨Z948,(R (R Z5312 u20 20) u126 126),Z948,Z948⟩,⟨Z2083,(R Z6805 u88 88),Z2083,Z2083⟩,⟨(R u63 Z3265 63),(R Z7645 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4208 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5498 u126 126),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2193,(R Z6877 u108 108),Z2193,Z2193⟩,⟨Z3328,(R (R Z7736 u98 98) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4733 u76 76) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1305 26),Z6091,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u113 Z2569 113),Z7117,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3591⟩,⟨⟨(R u1 Z426 1),(R (R Z4910 u76 76) u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1499,Z6267,Z1499,Z1499⟩,⟨(R u49 Z2914 49),(R Z7245 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3816⟩,⟨⟨(R u15 Z731 15),(R (R Z5134 u78 78) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z6579,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R Z3120 u108 108),(R Z7511 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4056 u20 20) u76 76)⟩⟩,⟨⟨⟨Z35,Z4446,Z35,Z35⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5739 u112 112),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6947 u88 88),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3434⟩,⟨⟨Z258,(R Z4757 u78 78),Z258,Z258⟩,⟨Z1371,(R Z6132 u98 98),Z1371,Z1371⟩,⟨(R u113 Z2634 113),(R Z7172 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3639⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4955 u76 76),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6363 u88 88) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2965,(R (R Z7273 u82 82) u108 108),Z2965,Z2965⟩,Z3863⟩,⟨⟨(R u79 Z757 79),(R Z5235 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1954 102),(R Z6688 u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z3198 u46 46),(R Z7568 u98 98),(R Z3198 u46 46),(R Z3198 u46 46)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4524,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u56 Z1192 56),(R Z5963 u82 82),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u49 Z2510 49),(R Z7040 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3491⟩,⟨⟨(R u79 Z334 79),Z4801,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1406 26),(R (R Z6180 u82 82) u88 88),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2719 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3688⟩,⟨⟨Z576,(R Z5010 u76 76),Z576,Z576⟩,⟨(R Z1654 u88 88),Z6438,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z3050 127),(R Z7313 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3931⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5264 u20 20) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2028,(R (R Z6754 u82 82) u98 98),Z2028,Z2028⟩,⟨(R u127 Z3251 127),(R Z7596 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4646 u126 126),Z141,Z141⟩,⟨(R u26 Z1289 26),Z6019,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u113 Z2535 113),(R (R Z7090 u88 88) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3540⟩,⟨⟨Z372,Z4853,Z372,Z372⟩,⟨Z1465,(R (R Z6216 u82 82) u108 108),Z1465,Z1465⟩,⟨(R u127 Z2849 127),(R (R Z7222 u82 82) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩,⟨⟨(R u15 Z630 15),(R (R Z5065 u20 20) u78 78),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,(R Z6538 u98 98),Z1783,Z1783⟩,⟨Z3091,(R Z7429 u108 108),Z3091,Z3091⟩,Z4018⟩,⟨⟨Z952,(R Z5438 u109 109),Z952,Z952⟩,⟨(R Z2107 u42 42),(R Z6813 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7651 u98 98),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩,(R Z4230 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4348,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u22 22),(R (R Z5505 u112 112) u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2235,(R Z6887 u88 88),Z2235,Z2235⟩,⟨Z3357,(R Z7751 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z211 1),(R Z4739 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1310 26),Z6106,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u49 Z2597 49),Z7125,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3613⟩,⟨⟨(R u65 Z441 65),(R (R Z4919 u76 76) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1504,(R Z6288 u118 118),Z1504,Z1504⟩,⟨(R u49 Z2927 49),(R (R Z7250 u82 82) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3829⟩,⟨⟨(R u15 Z741 15),(R Z5181 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z6603,Z1871,Z1871⟩,⟨Z3124,(R Z7521 u88 88),Z3124,Z3124⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1153,(R Z5833 u112 112),Z1153,Z1153⟩,⟨(R Z2319 u46 46),(R (R Z6957 u88 88) u118 118),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3454⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4767 u78 78) u126 126),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1382,Z6147,Z1382,Z1382⟩,⟨Z2647,(R Z7177 u82 82),Z2647,Z2647⟩,Z3645⟩,⟨⟨(R u15 Z518 15),(R Z4964 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6380 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u106 Z2994 106),(R (R Z7278 u82 82) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3873⟩,⟨⟨(R u15 Z761 15),(R Z5245 u20 20),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R Z6721 u98 98),Z1977,Z1977⟩,⟨(R Z3203 u46 46),(R Z7576 u118 118),(R Z3203 u46 46),(R Z3203 u46 46)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4536 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1236 26),Z5984,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2522 49),(R Z7046 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3498⟩,⟨⟨(R u79 Z343 79),(R Z4809 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1419 u20 20),(R Z6188 u82 82),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2744 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3699⟩,⟨⟨Z583,(R (R Z5043 u76 76) u112 112),Z583,Z583⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6472,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z3061 127),Z7325,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5298 u20 20) u109 109),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,(R (R Z6759 u82 82) u108 108),Z2039,Z2039⟩,⟨(R u127 Z3257 127),(R (R Z7625 u108 108) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z4174 u78 78) u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4680 u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u26 Z1293 26),(R Z6035 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u113 Z2540 113),Z7096,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3551⟩,⟨⟨Z378,Z4881,Z378,Z378⟩,⟨Z1470,(R (R Z6226 u82 82) u118 118),Z1470,Z1470⟩,⟨(R u56 Z2860 56),(R Z7227 u82 82),(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3763⟩,⟨⟨(R u79 Z656 79),(R (R Z5071 u20 20) u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1789 u36 36),(R Z6548 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3095,(R Z7494 u88 88),Z3095,Z3095⟩,(R Z4030 u109 109)⟩,⟨⟨Z965,Z5443,Z965,Z965⟩,⟨(R u106 Z2113 106),(R Z6819 u98 98),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7681 u108 108),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩,(R (R Z4239 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4364,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1053 86),(R Z5639 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2240 u108 108),(R Z6905 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3378,(R (R Z7762 u98 98) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4746 u76 76) u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,(R Z6116 u88 88),Z1355,Z1355⟩,⟨(R u49 Z2609 49),(R Z7134 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3617⟩,⟨⟨(R u65 Z450 65),(R (R Z4925 u20 20) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1512 26),(R Z6343 u118 118),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2946 113),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3847⟩,⟨⟨(R u79 Z745 79),(R Z5209 u20 20),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),(R Z6647 u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3137 63),(R (R (R Z7526 u88 88) u98 98) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4484,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1171,(R Z5862 u126 126),Z1171,Z1171⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6972 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3460⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4773 u20 20),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1392,(R Z6163 u118 118),Z1392,Z1392⟩,⟨Z2682,(R (R Z7183 u82 82) u108 108),Z2682,Z2682⟩,Z3661⟩,⟨⟨(R u79 Z550 79),(R Z4989 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1627,(R Z6400 u88 88),Z1627,Z1627⟩,⟨(R u63 Z3024 63),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3878⟩,⟨⟨(R u15 Z765 15),(R Z5252 u20 20),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2001,(R Z6738 u98 98),Z2001,Z2001⟩,⟨(R u63 Z3238 63),(R Z7583 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4120 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4548,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1274,(R Z5992 u98 98),Z1274,Z1274⟩,⟨(R u113 Z2527 113),(R Z7052 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3506⟩,⟨⟨Z353,(R Z4834 u112 112),Z353,Z353⟩,⟨Z1438,(R (R Z6196 u82 82) u98 98),Z1438,Z1438⟩,⟨(R u56 Z2764 56),(R (R (R Z7210 u82 82) u88 88) u108 108),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3729⟩,⟨⟨Z588,(R (R (R Z5050 u76 76) u109 109) u126 126),Z588,Z588⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6494 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3071,(R Z7355 u98 98),Z3071,Z3071⟩,(R Z3984 u20 20)⟩,⟨⟨Z934,(R (R (R Z5303 u20 20) u109 109) u112 112),Z934,Z934⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z6793 u88 88),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u127 Z3261 127),(R Z7632 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4194 u20 20)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4694 u109 109) u112 112),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u26 Z1297 26),(R Z6062 u98 98),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2544 49),Z7104,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3566⟩,⟨⟨(R Z402 u88 88),(R (R Z4894 u109 109) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1480,(R Z6231 u82 82),Z1480,Z1480⟩,⟨(R u56 Z2872 56),(R Z7232 u82 82),(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3769⟩,⟨⟨Z682,(R Z5091 u78 78),Z682,Z682⟩,⟨(R u100 Z1798 100),(R Z6560 u98 98),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z3101,(R Z7500 u88 88),Z3101,Z3101⟩,Z4042⟩,⟨⟨Z1004,(R Z5453 u126 126),Z1004,Z1004⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6828,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3317,(R (R Z7695 u98 98) u118 118),Z3317,Z3317⟩,(R Z4248 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5463 u126 126),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2189,(R Z6847 u98 98),Z2189,Z2189⟩,⟨Z3325,(R Z7726 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4718 u112 112) u126 126),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u26 Z1302 26),Z6075,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2549 49),Z7111,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3579⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4904 u20 20) u76 76) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,Z6250,Z1495,Z1495⟩,⟨(R u56 Z2883 56),(R (R Z7238 u82 82) u98 98),(R u56 Z2883 56),(R u56 Z2883 56)⟩,Z3800⟩,⟨⟨(R Z697 u46 46),(R (R Z5123 u78 78) u112 112),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u100 Z1851 100),(R Z6567 u98 98),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z3115,(R (R Z7507 u88 88) u108 108),Z3115,Z3115⟩,(R (R Z4053 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4428,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5696,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2261,(R Z6914 u82 82),Z2261,Z2261⟩,⟨Z3397,(R (R Z7825 u108 108) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z239 65),(R Z4753 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1364,Z6123,Z1364,Z1364⟩,⟨(R u113 Z2624 113),(R (R Z7165 u108 108) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3633⟩,⟨⟨(R u26 Z471 26),(R (R (R Z4936 u20 20) u76 76) u126 126),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R Z6360 u88 88),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2956 113),(R (R Z7263 u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3859⟩,⟨⟨(R u79 Z752 79),(R (R Z5218 u20 20) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1907 102),(R Z6679 u108 108),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z3182,(R (R Z7558 u88 88) u108 108),Z3182,Z3182⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4508,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,Z5955,Z1181,Z1181⟩,⟨(R Z2478 u46 46),(R Z7000 u98 98),(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3467⟩,⟨⟨(R u15 Z320 15),(R Z4782 u20 20),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1398 26),(R (R Z6177 u82 82) u88 88),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2695 u120 120),(R Z7190 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3682⟩,⟨⟨(R Z562 u76 76),(R (R Z5001 u76 76) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1644,Z6424,Z1644,Z1644⟩,⟨Z3042,(R Z7307 u88 88),Z3042,Z3042⟩,Z3884⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z5260 u20 20),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z2024,(R Z6751 u82 82),Z2024,Z2024⟩,⟨(R u127 Z3248 127),(R (R Z7592 u98 98) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4129 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4636 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1285 u90 90),Z6008,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2532 113),(R Z7084 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3525⟩,⟨⟨Z365,Z4847,Z365,Z365⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6208 u82 82),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 Z2826 63),(R Z7216 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3741⟩,⟨⟨(R u15 Z619 15),(R (R Z5060 u20 20) u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6535 u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z3086,(R (R Z7406 u88 88) u108 108),Z3086,Z3086⟩,Z4004⟩,⟨⟨Z949,Z5431,Z949,Z949⟩,⟨Z2099,Z6806,Z2099,Z2099⟩,⟨(R u63 (R u56 Z3266 56) 63),(R (R Z7647 u98 98) u108 108),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩,(R Z4210 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4326,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z5499 u109 109) u112 112),Z1023,Z1023⟩,⟨Z2197,Z6882,Z2197,Z2197⟩,⟨Z3351,(R Z7740 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4734 u20 20) u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1306 26),(R Z6095 u118 118),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z7118 u98 98),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3593⟩,⟨⟨(R u65 Z434 65),(R (R Z4913 u76 76) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z6272,Z1500,Z1500⟩,⟨(R u49 Z2920 49),(R (R Z7246 u82 82) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3817⟩,⟨⟨(R u15 Z734 15),(R (R Z5137 u78 78) u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6591,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z7512 u88 88) u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4448,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5741,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2312,(R (R Z6949 u88 88) u98 98),Z2312,Z2312⟩,Z3437⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4760 u78 78),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1375,Z6135,Z1375,Z1375⟩,⟨(R u113 Z2635 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3641⟩,⟨⟨Z512,(R Z4960 u76 76),Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6364 u88 88) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u26 Z2978 26),(R Z7275 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3864⟩,⟨⟨Z758,(R Z5236 u20 20),Z758,Z758⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z6702 u118 118),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z3199,Z7571,Z3199,Z3199⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4530,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u56 Z1202 56),(R Z5964 u82 82),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u49 Z2511 49),(R Z7041 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3493⟩,⟨⟨(R u79 Z335 79),Z4802,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1407 26),(R Z6182 u82 82),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2738 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3690⟩,⟨⟨Z579,(R (R Z5032 u76 76) u112 112),Z579,Z579⟩,⟨(R Z1656 u88 88),Z6448,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z3051 127),(R Z7319 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3943⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5266 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R Z6755 u82 82),Z2029,Z2029⟩,⟨(R u127 Z3253 127),Z7615,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z146,(R Z4648 u126 126),Z146,Z146⟩,⟨(R u26 Z1290 26),(R Z6023 u118 118),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u113 Z2536 113),(R Z7092 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3542⟩,⟨⟨Z374,(R Z4855 u112 112),Z374,Z374⟩,⟨Z1467,(R Z6222 u82 82),Z1467,Z1467⟩,⟨(R u127 Z2850 127),(R Z7224 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩,⟨⟨(R u15 Z631 15),(R (R Z5067 u20 20) u78 78),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1786 u36 36),(R Z6539 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3092,(R Z7489 u88 88),Z3092,Z3092⟩,Z4020⟩,⟨⟨Z960,(R Z5439 u112 112),Z960,Z960⟩,⟨(R Z2108 u42 42),Z6815,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3270 63),Z7672,(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4232 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4350 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1048 u22 22),(R Z5508 u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2236 u108 108),(R Z6901 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3359,(R (R Z7752 u98 98) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z213 1),(R Z4740 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1311 26),Z6107,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u49 Z2598 49),Z7127,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3614⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1506 26),Z6290,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2932 49),(R (R Z7251 u82 82) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3830⟩,⟨⟨(R u79 Z742 79),(R (R Z5188 u78 78) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1885,(R Z6623 u118 118),Z1885,Z1885⟩,⟨(R u63 Z3127 63),(R (R Z7522 u88 88) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4073 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1154,(R (R Z5834 u112 112) u126 126),Z1154,Z1154⟩,⟨Z2401,Z6959,Z2401,Z2401⟩,Z3455⟩,⟨⟨(R u86 Z276 86),(R Z4769 u20 20),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1388,Z6148,Z1388,Z1388⟩,⟨(R u56 Z2652 56),(R (R Z7178 u82 82) u98 98),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3647⟩,⟨⟨(R u15 Z519 15),(R (R Z4965 u76 76) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6384 u88 88) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u106 Z3005 106),(R Z7280 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3874⟩,⟨⟨(R u15 Z762 15),(R (R Z5246 u20 20) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1978,(R Z6731 u82 82),Z1978,Z1978⟩,⟨(R u63 Z3232 63),Z7577,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4117 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4538 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1254,Z5988,Z1254,Z1254⟩,⟨(R u49 Z2524 49),(R (R Z7048 u82 82) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3500⟩,⟨⟨(R u79 Z344 79),Z4811,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1425,(R Z6190 u82 82),Z1425,Z1425⟩,⟨(R u113 Z2745 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩,⟨⟨Z585,(R Z5045 u76 76),Z585,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6476 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z3062 127),(R Z7333 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5299 u20 20) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u56 Z2040 56),(R Z6761 u82 82),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u127 Z3258 127),(R Z7626 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R Z4176 u78 78) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4686,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 Z1294 26),(R Z6036 u82 82),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2541,(R Z7097 u98 98),Z2541,Z2541⟩,Z3553⟩,⟨⟨Z380,(R Z4882 u126 126),Z380,Z380⟩,⟨Z1471,(R (R Z6227 u82 82) u118 118),Z1471,Z1471⟩,⟨(R u56 Z2863 56),(R (R Z7228 u82 82) u98 98),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3764⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5072 u20 20) u78 78) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1791,(R (R Z6552 u98 98) u108 108),Z1791,Z1791⟩,⟨Z3096,(R (R Z7496 u88 88) u108 108),Z3096,Z3096⟩,(R Z4032 u109 109)⟩,⟨⟨Z966,Z5448,Z966,Z966⟩,⟨(R u106 Z2119 106),Z6822,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3274 63),(R Z7687 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R (R Z4240 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4366 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1057 86),(R Z5648 u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2241,(R Z6908 u82 82),Z2241,Z2241⟩,⟨Z3380,(R (R Z7766 u98 98) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4747 u76 76) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,Z6118,Z1356,Z1356⟩,⟨(R u49 Z2610 49),(R (R Z7135 u98 98) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3618⟩,⟨⟨(R u65 Z452 65),(R (R Z4926 u20 20) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1513 26),(R Z6352 u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2947 113),(R (R Z7256 u82 82) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3848⟩,⟨⟨(R u79 Z746 79),(R Z5210 u20 20),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),Z6663,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3140 63),(R (R Z7528 u88 88) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4496 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1176 u88 88),(R (R Z5871 u112 112) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6975,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3462⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4776 u20 20),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1393,(R Z6164 u118 118),Z1393,Z1393⟩,⟨(R u100 Z2683 100),(R Z7185 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3663⟩,⟨⟨(R u79 Z551 79),(R (R Z4990 u76 76) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1628,Z6402,Z1628,Z1628⟩,⟨(R u63 Z3025 63),(R (R Z7286 u82 82) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3879⟩,⟨⟨(R u15 Z766 15),(R (R Z5253 u20 20) u109 109),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2002,Z6745,Z2002,Z2002⟩,⟨(R u63 Z3239 63),Z7585,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R Z4121 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4552 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1277,Z5995,Z1277,Z1277⟩,⟨(R u113 Z2528 113),(R Z7054 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3517⟩,⟨⟨Z354,Z4836,Z354,Z354⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6199 u82 82),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7212 u82 82) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3730⟩,⟨⟨Z589,(R (R Z5052 u76 76) u112 112),Z589,Z589⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6496 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3073,(R Z7361 u98 98),Z3073,Z3073⟩,Z3992⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5306 u20 20) u109 109) u126 126),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z2060 102),(R Z6794 u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3262 127),(R Z7633 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩,(R Z4196 u20 20)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4696 u109 109) u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u26 Z1298 26),(R Z6063 u98 98),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2545 49),(R Z7105 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3572⟩,⟨⟨(R Z403 u88 88),(R (R Z4897 u109 109) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1481,(R Z6232 u82 82),Z1481,Z1481⟩,⟨(R u56 Z2873 56),(R (R Z7233 u82 82) u108 108),(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3774⟩,⟨⟨Z692,(R Z5094 u78 78),Z692,Z692⟩,⟨(R u100 Z1799 100),(R (R Z6562 u98 98) u118 118),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z3106,(R Z7501 u88 88),Z3106,Z3106⟩,Z4044⟩,⟨⟨Z1005,Z5458,Z1005,Z1005⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z6829 u98 98),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3318,(R Z7696 u98 98),Z3318,Z3318⟩,(R (R Z4249 u20 20) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5495 u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2191,Z6855,Z2191,Z2191⟩,⟨Z3326,(R Z7730 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4720 u112 112) u126 126),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1303 26),Z6079,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u49 Z2550 49),Z7115,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3585⟩,⟨⟨(R u1 Z415 1),(R (R Z4906 u76 76) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,(R Z6256 u98 98),Z1496,Z1496⟩,⟨(R u56 Z2884 56),(R Z7241 u82 82),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3810⟩,⟨⟨(R u15 Z726 15),(R Z5125 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1854 100),(R Z6568 u98 98),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z3118 u108 108),(R Z7509 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4054 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4438,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5703 u112 112),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6915 u82 82) u118 118),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3399,(R Z7832 u118 118),Z3399,Z3399⟩⟩,⟨⟨Z247,(R Z4755 u78 78),Z247,Z247⟩,⟨Z1366,(R Z6130 u98 98),Z1366,Z1366⟩,⟨(R u113 Z2632 113),(R Z7166 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3635⟩,⟨⟨(R u26 Z473 26),(R Z4953 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6361 u88 88) u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2958 113),(R (R Z7267 u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3860⟩,⟨⟨(R u79 Z753 79),(R Z5220 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1923 u109 109),(R (R Z6683 u108 108) u118 118),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3188,(R (R Z7560 u88 88) u108 108),Z3188,Z3188⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4512 u126 126),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1190,Z5959,Z1190,Z1190⟩,⟨Z2479,(R Z7036 u118 118),Z2479,Z2479⟩,Z3488⟩,⟨⟨(R u79 Z328 79),(R (R Z4783 u20 20) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1401,(R (R Z6178 u82 82) u88 88),Z1401,Z1401⟩,⟨(R u49 Z2706 49),(R Z7195 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3684⟩,⟨⟨Z567,(R Z5006 u76 76),Z567,Z567⟩,⟨Z1645,Z6428,Z1645,Z1645⟩,⟨(R u127 Z3045 127),(R Z7308 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3885⟩,⟨⟨Z811,(R Z5262 u20 20),Z811,Z811⟩,⟨Z2025,(R Z6752 u82 82),Z2025,Z2025⟩,⟨(R u127 Z3249 127),(R Z7594 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1286 u90 90),(R Z6012 u108 108),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2533 113),(R (R Z7085 u88 88) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3536⟩,⟨⟨Z366,(R Z4848 u126 126),Z366,Z366⟩,⟨Z1447,(R Z6212 u82 82),Z1447,Z1447⟩,⟨(R u127 Z2846 127),(R (R Z7217 u82 82) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨(R u15 Z621 15),(R (R Z5061 u20 20) u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6536 u98 98),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z3087,Z7416,Z3087,Z3087⟩,Z4006⟩,⟨⟨Z950,Z5432,Z950,Z950⟩,⟨(R Z2104 u42 42),(R Z6808 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3267 63),(R Z7649 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4222 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4328,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R Z5501 u109 109),Z1038,Z1038⟩,⟨Z2199,(R Z6883 u118 118),Z2199,Z2199⟩,⟨Z3352,(R Z7748 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z200 1),(R Z4736 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1307 26),(R Z6102 u82 82),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2594,Z7121,Z2594,Z2594⟩,Z3595⟩,⟨⟨(R u65 Z437 65),(R (R Z4915 u76 76) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1501 26),(R Z6276 u108 108),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2921 49),(R Z7247 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3823⟩,⟨⟨(R u15 Z735 15),(R (R Z5147 u78 78) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6595 u118 118),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R Z3122 u108 108),(R Z7519 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4454 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z5748 u112 112),Z1129,Z1129⟩,⟨Z2313,(R (R Z6954 u88 88) u108 108),Z2313,Z2313⟩,Z3451⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4764 u78 78) u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1376,Z6136,Z1376,Z1376⟩,⟨(R u113 Z2636 113),(R Z7175 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3642⟩,⟨⟨(R u15 Z513 15),(R (R Z4961 u76 76) u109 109),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6368 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u26 Z2980 26),(R (R Z7276 u82 82) u118 118),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3866⟩,⟨⟨(R u15 Z759 15),(R Z5241 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z6712 u118 118),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R Z3200 u46 46),(R Z7573 u108 108),(R Z3200 u46 46),(R Z3200 u46 46)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4532,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5968,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u49 Z2514 49),(R Z7042 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3495⟩,⟨⟨(R u79 Z340 79),Z4807,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1410 26),(R Z6184 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2739 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3691⟩,⟨⟨Z580,(R Z5034 u76 76),Z580,Z580⟩,⟨(R Z1657 u88 88),(R Z6454 u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z3056 127),Z7321,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3959 u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5267 u20 20) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2030,(R Z6757 u82 82),Z2030,Z2030⟩,⟨(R u127 Z3254 127),Z7617,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨Z152,(R Z4676 u109 109),Z152,Z152⟩,⟨(R u26 Z1291 26),Z6028,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2537 113),(R Z7094 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3543⟩,⟨⟨Z375,Z4857,Z375,Z375⟩,⟨Z1468,(R Z6223 u82 82),Z1468,Z1468⟩,⟨(R u127 Z2852 127),(R (R Z7225 u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3761⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5068 u20 20) u78 78) u109 109),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1787 u36 36),(R Z6543 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3093,(R Z7490 u88 88),Z3093,Z3093⟩,Z4026⟩,⟨⟨Z961,Z5441,Z961,Z961⟩,⟨Z2109,(R Z6816 u118 118),Z2109,Z2109⟩,⟨(R u63 Z3271 63),(R Z7679 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z4237 u20 20) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4354 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1051 86),Z5596,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2237 u108 108),(R (R Z6903 u82 82) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3372,(R Z7753 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z221 65),(R Z4743 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z6108,Z1341,Z1341⟩,⟨(R u49 Z2606 49),(R Z7130 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3615⟩,⟨⟨(R u65 Z447 65),(R (R Z4922 u20 20) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1507 26),Z6292,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2940 113),(R (R (R Z7252 u82 82) u98 98) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3831⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5189 u78 78) u112 112) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1886,Z6631,Z1886,Z1886⟩,⟨(R u63 Z3128 63),(R (R Z7524 u88 88) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4468 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R (R Z5853 u109 109) u112 112),Z1167,Z1167⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6961 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3456⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4771 u20 20),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1389,(R Z6152 u108 108),Z1389,Z1389⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7179 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3649⟩,⟨⟨(R u15 Z524 15),(R Z4980 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1606,(R Z6391 u88 88),Z1606,Z1606⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z7281 u82 82) u118 118),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,Z3875⟩,⟨⟨(R u15 Z763 15),(R Z5247 u20 20),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1983,(R Z6734 u88 88),Z1983,Z1983⟩,⟨(R u63 Z3233 63),(R Z7578 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4118 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4540 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1261,(R Z5990 u98 98),Z1261,Z1261⟩,⟨(R u113 Z2525 113),(R Z7050 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3501⟩,⟨⟨(R u79 Z346 79),(R Z4812 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1427,(R Z6192 u82 82),Z1427,Z1427⟩,⟨(R Z2750 u118 118),(R (R Z7208 u82 82) u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3725⟩,⟨⟨Z586,(R (R Z5046 u76 76) u126 126),Z586,Z586⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6482,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z3063 127),(R Z7338 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3980 u78 78)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5301 u20 20),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u56 Z2050 56),(R (R Z6762 u82 82) u118 118),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 Z3259 127),(R Z7630 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4688,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u26 Z1295 26),Z6040,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u49 Z2542 49),Z7100,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3563⟩,⟨⟨Z390,(R Z4890 u112 112),Z390,Z390⟩,⟨Z1478,(R (R Z6228 u82 82) u118 118),Z1478,Z1478⟩,⟨(R u56 Z2870 56),(R Z7229 u82 82),(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3765⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R Z5089 u78 78),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R u100 Z1796 100),(R Z6558 u98 98),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z3097,(R Z7498 u88 88),Z3097,Z3097⟩,(R Z4034 u112 112)⟩,⟨⟨Z967,(R Z5450 u112 112),Z967,Z967⟩,⟨Z2125,Z6826,Z2125,Z2125⟩,⟨(R u127 Z3297 127),(R Z7690 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩,(R Z4245 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4368 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1058 86),(R Z5652 u126 126),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2248,(R Z6910 u82 82),Z2248,Z2248⟩,⟨Z3392,(R Z7767 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z232 65),(R Z4749 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1361,Z6119,Z1361,Z1361⟩,⟨(R u113 Z2621 113),(R Z7136 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3619⟩,⟨⟨Z455,(R (R Z4931 u20 20) u76 76),Z455,Z455⟩,⟨Z1516,(R Z6353 u88 88),Z1516,Z1516⟩,⟨(R u113 Z2952 113),(R Z7258 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3854⟩,⟨⟨(R u79 Z747 79),(R Z5211 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),(R Z6667 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3163 127),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4498 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1177 u88 88),Z5890,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6981,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3463⟩,⟨⟨Z300,(R Z4778 u20 20),Z300,Z300⟩,⟨Z1394,Z6168,Z1394,Z1394⟩,⟨(R u100 Z2687 100),(R (R Z7186 u82 82) u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3665⟩,⟨⟨(R u79 Z555 79),(R Z4996 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R Z6410 u98 98),Z1629,Z1629⟩,⟨(R u63 Z3031 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3880⟩,⟨⟨(R u15 Z767 15),(R (R Z5254 u20 20) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2009,Z6747,Z2009,Z2009⟩,⟨(R u63 Z3242 63),Z7587,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4122 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4628,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1280,Z5999,Z1280,Z1280⟩,⟨(R u113 Z2529 113),(R Z7058 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3519⟩,⟨⟨Z356,(R Z4837 u126 126),Z356,Z356⟩,⟨(R Z1442 u90 90),(R Z6200 u82 82),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2806,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2806,Z2806⟩,Z3733⟩,⟨⟨Z590,(R (R (R Z5053 u76 76) u112 112) u126 126),Z590,Z590⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6512,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3079,(R (R Z7390 u108 108) u118 118),Z3079,Z3079⟩,Z3998⟩,⟨⟨(R Z940 u20 20),(R (R Z5308 u20 20) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z2063 100),(R (R Z6796 u88 88) u98 98),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3263 127),Z7642,(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4205 u20 20)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4704 u109 109),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u26 Z1299 26),(R Z6064 u98 98),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u49 Z2546 49),Z7106,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3574⟩,⟨⟨(R Z405 u88 88),(R Z4899 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1482,(R Z6240 u88 88),Z1482,Z1482⟩,⟨(R u56 Z2875 56),(R Z7235 u82 82),(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z3793⟩,⟨⟨(R Z694 u46 46),(R (R Z5098 u78 78) u112 112),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u100 Z1800 100),(R (R Z6563 u98 98) u118 118),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z3108,(R (R Z7502 u88 88) u98 98),Z3108,Z3108⟩,(R Z4046 u126 126)⟩,⟨⟨Z1006,(R Z5459 u109 109),Z1006,Z1006⟩,⟨(R u106 Z2172 106),(R Z6841 u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3320,Z7715,Z3320,Z3320⟩,(R (R Z4250 u20 20) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24040 ok24040)
