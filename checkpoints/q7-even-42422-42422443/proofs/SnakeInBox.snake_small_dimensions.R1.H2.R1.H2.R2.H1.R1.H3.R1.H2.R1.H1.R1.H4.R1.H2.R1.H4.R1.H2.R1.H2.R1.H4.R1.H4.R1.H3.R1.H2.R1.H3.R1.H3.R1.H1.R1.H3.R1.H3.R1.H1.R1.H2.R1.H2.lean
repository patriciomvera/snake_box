import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 882786898073387028) (lf 57349)) (node (lf 1564833) (lf 117660831416406) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 837765193840148526) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855513644349823500462) (lf 107759119622212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13490004101) (lf 109962102702096) (lf 801734199140040746) (lf 13490004101)) (node (lf 7315234829) (lf 1117004867438575632) (lf 7315234829) (lf 7315234829)) (node (lf 184725470298128) (lf 112163071950912) (lf 184725470298128) (lf 184725470298128)) (node (lf 66527500640313) (lf 6936723444023752441864) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956877) (lf 107215269134380) (lf 7453331383668640809016) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 119860458373144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 8043744299713359953998) (lf 14564384969) (lf 14564384969)) (node (lf 8658067577) (lf 7453151215494289850380) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378251) (lf 105564055699520) (lf 1098981670956924988) (lf 1946378251)) (node (lf 68723839311901) (lf 112160656031772) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 909808494965243924) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 7969939272735994298380) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3178857) (lf 9002956945263654748180) (lf 1335435)) (node (lf 1319069) (lf 819734300642705424) (lf 1319069) (lf 1319069)) (node (lf 972888033719779464) (lf 1116988373153251374) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443662547) (lf 111057922941002) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 95668450738200) (lf 846770195682263082) (lf 13624369291)) (node (lf 96218744414351) (lf 95660598984728) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 13691846740) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812229816) (lf 9002812823478508863496) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161191059) (lf 837765199141748782) (lf 891813888537444408) (lf 14161191059)) (node (lf 3825655833) (lf 1117010363385823256) (lf 3825655833) (lf 3825655833)) (node (lf 1126020867820241050) (lf 8855419057754612645974) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227907) (lf 747674510937079820) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 113263121031246) (lf 972885278900027460) (lf 33537051025421)) (node (lf 1581247) (lf 109963377033260) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 1098969576328912934) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 7748380189865518874644) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3277173) (lf 6789203551122010554406) (lf 9463472261)) (node (lf 12282355879) (lf 702640712344371216) (lf 12282355879) (lf 12282355879)) (node (lf 129207314768011) (lf 1117004869988712502) (lf 129207314768011) (lf 129207314768011)) (node (lf 112434676557187077582389332) (lf 12818677864) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 112709673787525) (lf 131952334995480) (lf 6936804531906789441586) (lf 112709673787525)) (node (lf 7717969971) (lf 981880382318559256) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610133) (lf 13422788692) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727732084845) (lf 846751503716155400) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85771907383428) (lf 107214061666350) (lf 9003002001051137835064) (lf 85771907383428)) (node (lf 67623924883483) (lf 1080949679992438812) (lf 67623924883483) (lf 67623924883483)) (node (lf 778327) (lf 945860934235734024) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 7748434228663000907788) (lf 3490065) (lf 3490065))) (node (node (lf 121506572230797) (lf 13691805780) (lf 972888577434910794) (lf 121506572230797)) (node (lf 1597507) (lf 105561438289964) (lf 1597507) (lf 1597507)) (node (lf 7315742763) (lf 909824987639660594) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 6936777493816350752788) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 846767996390572070) (lf 11208351879)) (node (lf 10994736881380184383498) (lf 900825488254566416) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1695823) (lf 112162669297722) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 630578721870413832) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956875) (lf 927831143905607708) (lf 9002893911361545863218) (lf 9731956875)) (node (lf 417813) (lf 927847081589604376) (lf 417813) (lf 417813)) (node (lf 119311441748119) (lf 119860458373204) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007711) (lf 8117513223126915891208) (lf 1007711) (lf 1007711))) (node (node (lf 31337759301641) (lf 112163273785402) (lf 7969903270327254335548) (lf 31337759301641)) (node (lf 1548349) (lf 864776895999770652) (lf 1548349) (lf 1548349)) (node (lf 13060808272824844976194) (lf 909832137485139980) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3490079) (lf 7305757406889440149516) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615890572) (lf 113260637421646) (lf 1098999263142969436) (lf 8117414157133615890572)) (node (lf 112713432342661) (lf 963883575726948396) (lf 112713432342661) (lf 112713432342661)) (node (lf 13429788191944845590572) (lf 891817742196850748) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293521) (lf 9002839851673342902292) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155655) (lf 3539291) (lf 891794097059708948) (lf 155655)) (node (lf 1237135) (lf 1117012567442522202) (lf 1237135) (lf 1237135)) (node (lf 8486466157489772093634) (lf 112163609231406) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211049) (lf 1098986069003329604) (lf 7584211049) (lf 7584211049))) (node (node (lf 1812045835) (lf 89619862028304) (lf 7231952432688632627242) (lf 1812045835)) (node (lf 25841409253391) (lf 1116971880747565072) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834460741651) (lf 9150512907644345892928) (lf 47834460741651) (lf 47834460741651)) (node (lf 113643491687329514818043960) (lf 6936741458422261956616) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805715085) (lf 113260637044780) (lf 846777891995222072) (lf 10805715085)) (node (lf 135802102669491) (lf 113255335444504) (lf 135802102669491) (lf 135802102669491)) (node (lf 136354006221000) (lf 9150566958536455831630) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658034753) (lf 666609717644263436) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107389979) (lf 981891934036115520) (lf 891820485607211076) (lf 6107389979)) (node (lf 68723570745373) (lf 8855364982673246896156) (lf 68723570745373) (lf 68723570745373)) (node (lf 860261) (lf 972858889748545556) (lf 860261) (lf 860261)) (node (lf 3457327) (lf 972854492574449676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 9002983966861419020308) (lf 7158066364012550996100)) (node (lf 1400995) (lf 112159849906192) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 900825490804703286) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315731) (lf 115455969452114) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 105564055535640) (lf 7748524317148222898218) (lf 24740957921293)) (node (lf 1581231) (lf 13690568728) (lf 1581231) (lf 1581231)) (node (lf 48933972369429) (lf 136353133691000) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 7748461248061741924360) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 109964250431534) (lf 909828287046959160) (lf 14161240211)) (node (lf 66524279136281) (lf 131949717749784) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605909) (lf 1080981566635507798) (lf 68725718605909) (lf 68725718605909)) (node (lf 3318163) (lf 6936741460621285212172) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 119860189937731) (lf 107759388131396) (lf 51131384569877)) (node (lf 1581121) (lf 864793387331960876) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 909832139498405930) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 9002758786880050085908) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 801732000116785190) (lf 13221601413)) (node (lf 15503646887) (lf 112159850070032) (lf 15503646887) (lf 15503646887)) (node (lf 8634058123378647646346) (lf 100063880314934) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355885498596) (lf 134153237332076) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7526974222789667537028) (lf 13087244312) (lf 7969822200036403380274) (lf 7526974222789667537028)) (node (lf 133603213631667) (lf 109963377033240) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 117661166960726) (lf 64327135043605) (lf 64327135043605)) (node (lf 68726792364093) (lf 7969876220142187741192) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10470203524) (lf 109964250497078) (lf 7305793462074738245692) (lf 10470203524)) (node (lf 103916399648939) (lf 918829991964557340) (lf 103916399648939) (lf 103916399648939)) (node (lf 17248755873) (lf 74774039224328) (lf 17248755873) (lf 17248755873)) (node (lf 3490073) (lf 9002812825677532119052) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682645) (lf 131955087138928) (lf 1098989367538319434) (lf 121506840682645)) (node (lf 680003) (lf 117661166649388) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 105015306715186) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 801722104512135188) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 7969876236634862157862) (lf 13356032135)) (node (lf 837765199679471754) (lf 112163608985616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 109964048367680) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880247) (lf 6567707497755597504520) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 981874339434151964) (lf 7969939293626715226162) (lf 11745222795)) (node (lf 466965) (lf 1116998268757737496) (lf 466965) (lf 466965)) (node (lf 1108004270019068102) (lf 981902380201885782) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105595) (lf 9002983960264349253640) (lf 2105595) (lf 2105595))) (node (node (lf 48929945329673) (lf 107214866645050) (lf 9002920938456868274236) (lf 48929945329673)) (node (lf 68723839311931) (lf 112163609083932) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 105012756578316) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 9002857861673805905932) (lf 3227941) (lf 3227941))) (node (node (lf 778273) (lf 119859854393428) (lf 778273) (lf 778273)) (node (lf 918844288368394372) (lf 113258019799084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584210991) (lf 103361073111100) (lf 7584210991) (lf 7584210991)) (node (lf 3375445) (lf 7748479269057321205780) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 7969903248337021779988) (lf 1204357)) (node (lf 2214830105) (lf 1117024662070427760) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 1117002670428586030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242088) (lf 108864469827654) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 981891930814890000) (lf 8117396148228301717546) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 864776894657298456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 1116998268757901376) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775554745) (lf 765686710691774472) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1812111379) (lf 119857706909740) (lf 7748515317645549535288) (lf 1812111379)) (node (lf 135801968320663) (lf 1117005965339246616) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 1117005965608026190) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018049) (lf 6567788564747913576460) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698127515) (lf 1116999922857476160) (lf 9002920942854914785348) (lf 14698127515)) (node (lf 105565801365660) (lf 8043744272225569259548) (lf 105565801365660) (lf 105565801365660)) (node (lf 958565) (lf 105013293449236) (lf 958565) (lf 958565)) (node (lf 3359031) (lf 76973062553612) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73733) (lf 3244397) (lf 81371109064724) (lf 73733)) (node (lf 160535408902148) (lf 981863889643962384) (lf 160535408902148) (lf 160535408902148)) (node (lf 12175328519691862294538) (lf 8855301946572114755638) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727597867123) (lf 990910671653404760) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887652990688889487364) (lf 13691543576) (lf 9002956957358282653738) (lf 9887652990688889487364)) (node (lf 1581201) (lf 119852807585816) (lf 1581201) (lf 1581201)) (node (lf 64327135158341) (lf 981897981886939214) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 828737105475076104) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074131) (lf 95668451049518) (lf 945857084065988664) (lf 46730922074131)) (node (lf 66524816023577) (lf 837755296490553372) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567303803656110108) (lf 860264503768612872) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3227913) (lf 8117333081340843999244) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280084) (lf 131954818703472) (lf 909835983628353606) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 109964048203820) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 93465736896554) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 7231889370199221420052) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 7231952430489609371686) (lf 1006706695)) (node (lf 1515657) (lf 1116971880478507024) (lf 1515657) (lf 1515657)) (node (lf 121509793849485) (lf 864793391358541882) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147507) (lf 6272523563778688778248) (lf 8121147507) (lf 8121147507))) (node (node (lf 918820095555379332) (lf 819744752848519196) (lf 7231970451485188653106) (lf 918820095555379332)) (node (lf 1089973376620322978) (lf 963870381587218456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1761367) (lf 1117024662405972080) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 7748524298456525225992) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 107214598209590) (lf 882808888305942588) (lf 5838675991)) (node (lf 138001394393259) (lf 9150404801462079504412) (lf 138001394393259) (lf 138001394393259)) (node (lf 17181671584) (lf 666609717040283660) (lf 17181671584) (lf 17181671584)) (node (lf 3440925) (lf 7453313345080875483148) (lf 3440925) (lf 3440925))) (node (node (lf 121506572181645) (lf 113260637093966) (lf 9003002015344788996178) (lf 121506572181645)) (node (lf 1728707) (lf 13422788652) (lf 1728707) (lf 1728707)) (node (lf 62129722712109) (lf 882810542673657912) (lf 62129722712109) (lf 62129722712109)) (node (lf 3244363) (lf 7231952420594004721684) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13745036271621) (lf 734172510832263184) (lf 9002956955159259398182) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 981894679593959440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130855776895174) (lf 1117002671636545600) (lf 130855776895174) (lf 130855776895174)) (node (lf 9150697582724241866934) (lf 7748299118475156291592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892968591) (lf 89620667662364) (lf 972875383295377458) (lf 13892968591)) (node (lf 958525) (lf 117661166649368) (lf 958525) (lf 958525)) (node (lf 1108003719927611542) (lf 119860458651738) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056439) (lf 1098953083654602760) (lf 2056439) (lf 2056439))) (node (node (lf 84626873552489231146975240) (lf 102265521143866) (lf 972880880585080892) (lf 84626873552489231146975240)) (node (lf 33539064438813) (lf 1080973872201596956) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892547) (lf 860278798225293332) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 882782500026875916) (lf 3211559) (lf 3211559))) (node (node (lf 778267) (lf 136350381572180) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 136347495596076) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 1098981670956818492) (lf 16175194343) (lf 16175194343)) (node (lf 3408215) (lf 846758101054357524) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 7969939277134040809492) (lf 1204359)) (node (lf 4362346521) (lf 136352529088632) (lf 4362346521) (lf 4362346521)) (node (lf 119310502109321) (lf 927837186387722286) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852679219) (lf 990902975072010314) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 107212048400400) (lf 7231970447087142141994) (lf 13624254603)) (node (lf 16040452267) (lf 85767544340504) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 9150666030031676768320) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641107641) (lf 7231925392399170682888) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5570453523) (lf 136352529055788) (lf 882806689282687032) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 136347495596056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 1080983764853276756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 7305658327697637818380) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 13691846723) (lf 945863681135755332) (lf 14698111115)) (node (lf 532543) (lf 95663149137964) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 860285396503117862) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 6567788569145960087572) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 7231889380094826070054) (lf 4630618117)) (node (lf 1324087980348203014) (lf 702640709660016656) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 113813212455051) (lf 1080973873946427446) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389599349) (lf 120959097700444) (lf 8389599349) (lf 8389599349))) (node (node (lf 86321394720907) (lf 13086916632) (lf 9003001993354556440618) (lf 86321394720907)) (node (lf 131954281660560) (lf 109962840096792) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672078421) (lf 117661166649428) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846250203) (lf 7453331357280361742344) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190509573) (lf 981880387217866798) (lf 972878681830260792) (lf 46731190509573)) (node (lf 16711688377) (lf 927827290380140572) (lf 16711688377) (lf 16711688377)) (node (lf 121510733389981) (lf 860288693024784392) (lf 121510733389981) (lf 121510733389981)) (node (lf 3244301) (lf 6789203536828359393292) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 13423370364) (lf 9003002008747719229510) (lf 86322065875085)) (node (lf 17248559293) (lf 963875879145439276) (lf 17248559293) (lf 17248559293)) (node (lf 1621361844068098150) (lf 860290894866645042) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227973) (lf 765693307493105684) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 828753598149492774) (lf 9597689991)) (node (lf 58827026571307) (lf 7084369458605781860368) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713499443340) (lf 1117002671233892410) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986896951) (lf 7231754255613330292744) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154255887) (lf 864780749122306076) (lf 9002857882564526833714) (lf 3154255887)) (node (lf 466995) (lf 102260219002904) (lf 466995) (lf 466995)) (node (lf 103367511432038939215151126) (lf 981897982155374670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056887) (lf 909801898499457032) (lf 1056887) (lf 1056887))) (node (node (lf 12282159239) (lf 864793393975787578) (lf 891816087292264508) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 837755300919853084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 860290892316508172) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 828739304229896204) (lf 3359007) (lf 3359007))) (node (node (lf 8117288054694580748428) (lf 981897979403911246) (lf 118754504409176) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 131955086458924) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 105015709368376) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178833) (lf 7969822183543728963604) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188963496839159812) (lf 819744752043212816) (lf 1098969576328986662) (lf 1188963496839159812)) (node (lf 59927477723179) (lf 927853683088670736) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071970524325265550) (lf 963882483328925760) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528306077785) (lf 666607518889443336) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140973581) (lf 100060054863916) (lf 1098976173398753330) (lf 1140973581)) (node (lf 31339772796967) (lf 13422788632) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 963883575726997582) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023615) (lf 6789068428839538032652) (lf 2023615) (lf 2023615))) (node (node (lf 84628054252200188107210760) (lf 112163072270400) (lf 990895279363031100) (lf 84628054252200188107210760)) (node (lf 4362575901) (lf 112160655704092) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 846758100181942292) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 891789699281633292) (lf 3244331) (lf 3244331))) (node (node (lf 86441664369572614215221262) (lf 981902379597906006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 1117024657037197356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943791) (lf 945863680263340100) (lf 16040943791) (lf 16040943791)) (node (lf 3178841) (lf 7748515297854340235284) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 9002893894868871446548) (lf 90117)) (node (lf 1269911) (lf 1080983768276009050) (lf 1269911) (lf 1269911)) (node (lf 118210990497927) (lf 900825490267832366) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974385) (lf 107764958199876) (lf 1974385) (lf 1974385))) (node (node (lf 13490069641) (lf 109964250185744) (lf 801734199408476202) (lf 13490069641)) (node (lf 59927477723149) (lf 1080943082922999824) (lf 59927477723149) (lf 59927477723149)) (node (lf 22549495824) (lf 7896134310629814681664) (lf 22549495824) (lf 22549495824)) (node (lf 113643749955258445950943320) (lf 7969741112153366380552) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731956873) (lf 13423108140) (lf 7748479288848530505784) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 131955086458904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885015) (lf 9150548944137946316878) (lf 16711885015) (lf 16711885015)) (node (lf 8658067569) (lf 7748299120674179547148) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 107215269298240) (lf 7969885260326791331908) (lf 3959660571)) (node (lf 4094009373) (lf 927827290783072284) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 945860935041040404) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 945832894541742092) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3211625) (lf 8117540251321749930004) (lf 1597579)) (node (lf 1319057) (lf 837748699420622864) (lf 1319057) (lf 1319057)) (node (lf 118760746303624) (lf 95665833803822) (lf 118760746303624) (lf 118760746303624)) (node (lf 16443662515) (lf 1098989367538212938) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 100066497314840) (lf 9002857878166480322602) (lf 13624500363)) (node (lf 131403384971431) (lf 100059182366744) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076883) (lf 117661436018774) (lf 51133264076883) (lf 51133264076883)) (node (lf 1121531563521802424) (lf 6936804508817045258248) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013723795) (lf 878304193596047406) (lf 9002902921859335503928) (lf 12013723795)) (node (lf 8120639543) (lf 117656066375704) (lf 8120639543) (lf 8120639543)) (node (lf 1126020867820175514) (lf 9150566962934502342742) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3252619) (lf 747674511205515276) (lf 3252619) (lf 3252619))) (node (node (lf 51129505521677) (lf 13423108180) (lf 9002983993249698086980) (lf 51129505521677)) (node (lf 1564859) (lf 100061195714604) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 860285396771553322) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 7969741118750436147220) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 6936777503711955402790) (lf 10000343173)) (node (lf 11745419399) (lf 819734300642869264) (lf 11745419399) (lf 11745419399)) (node (lf 8634058124478226456770) (lf 9150512902146787754038) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136355885498596) (lf 7248609375) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 112710479126669) (lf 131948912074776) (lf 7231952437086679138354) (lf 112710479126669)) (node (lf 3959840787) (lf 1080959575597105176) (lf 3959840787) (lf 3959840787)) (node (lf 64327672045637) (lf 981902379933450326) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366109) (lf 846751503984590856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10470203538) (lf 837769597188259894) (lf 101162318364728) (lf 10470203538)) (node (lf 94905178124558541550665770) (lf 1116978477548273692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 972882532000006152) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 7969795157547918180364) (lf 3326229) (lf 3326229))) (node (node (lf 121508719730843) (lf 117661435977814) (lf 9002983996548232970314) (lf 121508719730843)) (node (lf 565315) (lf 13691846700) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 945860937054306354) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 7231925398996240449556) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 846767996659007526) (lf 13355835527)) (node (lf 102816082649227) (lf 918839886764048400) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302214727) (lf 1080966172667183162) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 9002641686692668473352) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956871) (lf 927848736091652124) (lf 9002902918560800620594) (lf 9731956871)) (node (lf 958515) (lf 105558753935384) (lf 958515) (lf 958515)) (node (lf 119311441649815) (lf 131955086458964) (lf 119311441649815) (lf 119311441649815)) (node (lf 974959) (lf 945830695518486536) (lf 974959) (lf 974959))) (node (node (lf 48929945346057) (lf 927843788759089210) (lf 8117477222917199183932) (lf 48929945346057)) (node (lf 4362575931) (lf 7896071240443822080028) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 990868890211549196) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 7969840193544191967244) (lf 3522847) (lf 3522847))) (node (node (lf 270363) (lf 113262784905294) (lf 134148204101736) (lf 270363)) (node (lf 125907571875973) (lf 981897974504865836) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429788193594314358828) (lf 909830485197799484) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3342673) (lf 7231970434992514236436) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 9518817189505810874372) (lf 3178845) (lf 891794097328144404) (lf 9518817189505810874372)) (node (lf 1564823) (lf 119857707188314) (lf 1564823) (lf 1564823)) (node (lf 7896134315035445444742) (lf 927851486078681134) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 70926084186217) (lf 909835989198389318) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885787659) (lf 107212048072720) (lf 7305739408983605051434) (lf 2885787659)) (node (lf 61026049810471) (lf 85764859985944) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618214931) (lf 927847084676726848) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445145505848) (lf 7231889363602151653384) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715081) (lf 10939433004) (lf 846777892263657528) (lf 10805715081)) (node (lf 101717107859607) (lf 963883575726948376) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 981897976786665550) (lf 1794139) (lf 1794139)) (node (lf 8657969217) (lf 666609717912698892) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 1080969474624847936) (lf 9002902928456405270596) (lf 10537361555)) (node (lf 106115557187741) (lf 9150512887853136592924) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 990873288258060308) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 9002983962463372509196) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3342697) (lf 990873288862040084) (lf 1089541)) (node (lf 1466531) (lf 927820693310210064) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 918839889314185270) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315699) (lf 1098993765584617535) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957888517) (lf 107215269134360) (lf 891806191956049962) (lf 24740957888517)) (node (lf 1433745) (lf 113254932512792) (lf 1433745) (lf 1433745)) (node (lf 51132995625029) (lf 13691846780) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615731) (lf 7969822176946659196936) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 112161864310830) (lf 9002920936257845018680) (lf 14161436819)) (node (lf 4362543129) (lf 136347764326424) (lf 4362543129) (lf 4362543129)) (node (lf 51133398294557) (lf 1117010363654537302) (lf 51133398294557) (lf 51133398294557)) (node (lf 3350935) (lf 7231889365801174908940) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569869) (lf 119860190797914) (lf 1098986069003403332) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 109963645501484) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 105014769811498) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 6567806583544469602324) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 801732000385220646) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 79170474704912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 9150666024534118629430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443654372) (lf 134148204101727) (lf 16443654372) (lf 16443654372))) (node (node (lf 918813498284261508) (lf 89620667007004) (lf 828760194950823986) (lf 918813498284261508)) (node (lf 133602945163411) (lf 112162400288792) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632900) (lf 1080983770759037018) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 114852675792889672658419804) (lf 882780300735184904) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 112163273752630) (lf 7748515319844572790844) (lf 1237015)) (node (lf 103916399648923) (lf 783712102706954268) (lf 103916399648923) (lf 103916399648923)) (node (lf 17181671640) (lf 1098983321566609416) (lf 17181671640) (lf 17181671640)) (node (lf 3522841) (lf 6936804511016068513804) (lf 3522841) (lf 3522841))) (node (node (lf 103914654638221) (lf 136353133387896) (lf 8117540285406610391122) (lf 103914654638221)) (node (lf 1614019) (lf 119860189937708) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 97863783407666) (lf 16846250155) (lf 16846250155)) (node (lf 3342663) (lf 801722104780570644) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 882796793409601574) (lf 7305658333200028598407)) (node (lf 1053944579064422562) (lf 927851484065415184) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 963880284305670208) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781975) (lf 6789068426640514777096) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 981891931620196380) (lf 945853785531105330) (lf 13892706443)) (node (lf 958521) (lf 13691846680) (lf 958521) (lf 958521)) (node (lf 972895731106496662) (lf 1117010369023246422) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105591) (lf 9003001974662858768392) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846101) (lf 981891933633462330) (lf 7969939299124273365052) (lf 48932092846101)) (node (lf 4094124077) (lf 927851484870721564) (lf 4094124077) (lf 4094124077)) (node (lf 1876131) (lf 76973062479884) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 7748515293456293724172) (lf 3309861) (lf 3309861))) (node (node (lf 221207) (lf 131952334995540) (lf 221207) (lf 221207)) (node (lf 8412634141899923931268) (lf 117653516222508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960527) (lf 103361341284412) (lf 7449960527) (lf 7449960527)) (node (lf 3391829) (lf 7969840197942238478356) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3293533) (lf 909808495569223700) (lf 1335429)) (node (lf 2214830097) (lf 131952335093872) (lf 2214830097) (lf 2214830097)) (node (lf 119310502125765) (lf 109962840735790) (lf 119310502125765) (lf 119310502125765)) (node (lf 17181843694) (lf 108858899685446) (lf 17181843694) (lf 17181843694))) (node (node (lf 9597722763) (lf 1080953530431176720) (lf 828755796904312874) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 109961631989784) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222074355730) (lf 105561438453824) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775325369) (lf 9002776794681489833992) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3422724115) (lf 119859854393388) (lf 7969876246530466807864) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 113258019799064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 981902372551442516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105585) (lf 6789149493632830849036) (lf 2105585) (lf 2105585))) (node (node (lf 12550627475) (lf 105564056027200) (lf 7969939303522319876164) (lf 12550627475)) (node (lf 105565801365660) (lf 1116978477817331740) (lf 105565801365660) (lf 105565801365660)) (node (lf 827461) (lf 81371108990996) (lf 827461) (lf 827461)) (node (lf 3408183) (lf 1098955282677825548) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3260781) (lf 1098959680724336660) (lf 4630585349)) (node (lf 1368103) (lf 1080943082922508304) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9150449851752004452406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121131123) (lf 118754235899992) (lf 8121131123) (lf 8121131123))) (node (node (lf 9887652997286160605194) (lf 13691805720) (lf 972870985248866346) (lf 9887652997286160605194)) (node (lf 1974465) (lf 131948911886360) (lf 1974465) (lf 1974465)) (node (lf 46734814781461) (lf 1080977173689270350) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 9002839845076273135624) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946361877) (lf 95663149309998) (lf 9002956965054864048184) (lf 1946361877)) (node (lf 12953526455) (lf 864776894657429532) (lf 12953526455) (lf 12953526455)) (node (lf 1567320846287716380) (lf 860268901815189512) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3293449) (lf 765688909446594572) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280076) (lf 136352864600131) (lf 9002920943954426413126) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 112163071459372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044900) (lf 1098983323848310826) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 7453250299084138692628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 7305739406784581795878) (lf 2617319431)) (node (lf 12349390984) (lf 900815592649768976) (lf 12349390984) (lf 12349390984)) (node (lf 121509793800333) (lf 112163609329722) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 6567671468958578475016) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 878301993364799516) (lf 7969840214434912895026) (lf 1171471)) (node (lf 1089971177395601554) (lf 1080963973643681816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106587207) (lf 131954818121840) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852565098911132447113276) (lf 7969885227341442498568) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838921751) (lf 1080963977066709046) (lf 9002893916859104002108) (lf 5838921751)) (node (lf 102816351084699) (lf 7084387479601361141788) (lf 102816351084699) (lf 102816351084699)) (node (lf 17181638816) (lf 860280996711710732) (lf 17181638816) (lf 17181638816)) (node (lf 3473693) (lf 7748461250260765179916) (lf 3473693) (lf 3473693))) (node (node (lf 121508719730837) (lf 113262784577614) (lf 1098993765584797778) (lf 121508719730837)) (node (lf 1613893) (lf 13690896428) (lf 1613893) (lf 1613893)) (node (lf 68726792478765) (lf 891817741928415288) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260747) (lf 7305739396888977145876) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188959098322862084) (lf 878287698908119056) (lf 972868786225610790) (lf 1188959098322862084)) (node (lf 4094009387) (lf 1080973871396290576) (lf 4094009387) (lf 4094009387)) (node (lf 113813011087502) (lf 109964048695360) (lf 113813011087502) (lf 113813011087502)) (node (lf 2039929) (lf 7969660047360073564168) (lf 2039929) (lf 2039929))) (node (node (lf 7600842263877932630150) (lf 107212853706780) (lf 9002983983354093436978) (lf 7600842263877932630150)) (node (lf 958485) (lf 119860189937688) (lf 958485) (lf 958485)) (node (lf 1777753) (lf 1117024662674407536) (lf 1777753) (lf 1777753)) (node (lf 2056431) (lf 6124985642184786214924) (lf 2056431) (lf 2056431))) (node (node (lf 84628054144109948558278664) (lf 107214866972730) (lf 972880880853516348) (lf 84628054144109948558278664)) (node (lf 68723570860077) (lf 1117002669220626460) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892515) (lf 860285395295158292) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 9002893890470824935436) (lf 3309863) (lf 3309863))) (node (node (lf 188431) (lf 136352529055828) (lf 188431) (lf 188431)) (node (lf 12027736550504854511682) (lf 8322187308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194319) (lf 891820491177246788) (lf 16175194319) (lf 16175194319)) (node (lf 3424599) (lf 9002857866071852417044) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 8117513229723985657876) (lf 1335431)) (node (lf 4362346513) (lf 702640708586242064) (lf 4362346513) (lf 4362346513)) (node (lf 118760746303684) (lf 963865983540953134) (lf 118760746303684) (lf 118760746303684)) (node (lf 7718199347) (lf 111063493050442) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 89620666875928) (lf 7969840210036866383914) (lf 11476787339)) (node (lf 11745419407) (lf 1080949679992307736) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 1080969472007602240) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303956054201) (lf 7969795155348894924808) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659219) (lf 10939760684) (lf 9002893914660080746552) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 8322187288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 1117024657037197396) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 13691846851) (lf 9002956971651933814852) (lf 14698373275)) (node (lf 516155) (lf 1080959575597105196) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 860290894061338662) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 6789149498030877360148) (lf 3391803) (lf 3391803)))) (node (node (node (lf 172037) (lf 3457393) (lf 765703203097755686) (lf 172037)) (node (lf 1324114369164197927) (lf 7084252365015470014480) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 129207314784459) (lf 1117002670965456950) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121131093) (lf 120953259155548) (lf 8121131093) (lf 8121131093))) (node (node (lf 112709673787531) (lf 117658683621400) (lf 93465736970282) (lf 112709673787531)) (node (lf 1466419) (lf 112161863352344) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 119860189937748) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846250171) (lf 7748479262460251439112) (lf 16846250171) (lf 16846250171))) (node (node (lf 5704491029) (lf 1080959579020197934) (lf 9002983986652628320312) (lf 5704491029)) (node (lf 136352328261814) (lf 85767544471580) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832738461) (lf 882810539452432392) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 6936777489418304241676) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 113263389204558) (lf 1098987168515063878) (lf 103914386186389)) (node (lf 12953526433) (lf 981890277923356716) (lf 12953526433) (lf 12953526433)) (node (lf 1621361844068098148) (lf 882810542271004722) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3260741) (lf 765693307761541140) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 7231970444888118886438) (lf 10134560903)) (node (lf 58827831877675) (lf 900819990696345616) (lf 58827831877675) (lf 58827831877675)) (node (lf 120960038027404) (lf 109963646042170) (lf 120960038027404) (lf 120960038027404)) (node (lf 7986798679) (lf 7305541231908302716936) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301739535) (lf 878307490923020316) (lf 7969876243231931924530) (lf 5301739535)) (node (lf 3825623061) (lf 1080966172666970136) (lf 3825623061) (lf 3825623061)) (node (lf 103367511432038939215052822) (lf 1117005970976735310) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056863) (lf 909801898767892488) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 878307492936286266) (lf 891816087560699964) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 900825489059872796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 846753702135431180) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 828739304498331660) (lf 3408159) (lf 3408159))) (node (node (lf 8117414157133615939732) (lf 981897981551394894) (lf 1098997064119681112) (lf 8117414157133615939732)) (node (lf 11953940565910645915652) (lf 136353133035564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110016824881924623630630956) (lf 101162318291000) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3211601) (lf 8117396136133673811988) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9731907719) (lf 837759150552727568) (lf 1098969576329019430) (lf 9731907719)) (node (lf 59926403964941) (lf 112159850397712) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583948817) (lf 981896881838440512) (lf 7583948817) (lf 7583948817)) (node (lf 66528306077753) (lf 9002677715489687502856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973577) (lf 102265520603180) (lf 1098976173398786098) (lf 1140973577)) (node (lf 30239992635415) (lf 113263388508184) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 981897974504915022) (lf 66526426865689) (lf 66526426865689)) (node (lf 1958079) (lf 6936642381429482881036) (lf 1958079) (lf 1958079))) (node (node (lf 84628054252200188107194376) (lf 112163273834560) (lf 9003002003250161090620) (lf 84628054252200188107194376)) (node (lf 8389140541) (lf 963882480913006620) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 882810540257738772) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 9002902897670079692812) (lf 3309867) (lf 3309867))) (node (node (lf 1319067) (lf 1080981569252753494) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 131949717749804) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911055) (lf 972885278027612228) (lf 16040911055) (lf 16040911055)) (node (lf 3211609) (lf 7969876226739257507860) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 7748524305053594992660) (lf 548869)) (node (lf 1269903) (lf 1080983770423492698) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 918839888777314350) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856946281) (lf 107759388057668) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900799099506311300) (lf 112161125957648) (lf 9002812842170206535722) (lf 900799099506311300)) (node (lf 11068532865973856059404) (lf 79173159387152) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 8043708263219759530048) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943288) (lf 747672312182259720) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88520417976457) (lf 13423370284) (lf 7969840217733447778360) (lf 88520417976457)) (node (lf 101717107957927) (lf 136353133035544) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043081) (lf 963883578277150798) (lf 136903762043081) (lf 136903762043081)) (node (lf 8658067521) (lf 7969660049559096819724) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 963877535526600768) (lf 8117459212916736180292) (lf 6107144219)) (node (lf 8389107757) (lf 7896134290838605381660) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 945837291984273428) (lf 7852597349) (lf 7852597349)) (node (lf 3408175) (lf 9002956940865608237068) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3228009) (lf 972858890352525332) (lf 1335443)) (node (lf 1581217) (lf 864770297587499024) (lf 1581217) (lf 1581217)) (node (lf 118760746287240) (lf 1116988373421981742) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577880275) (lf 972892974609006674) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 102265520603160) (lf 882798992432857130) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 105557411594264) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369477) (lf 119860459274330) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315055288) (lf 7231952413996934955016) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 7969903268128231079992) (lf 14161207443)) (node (lf 35737953558553) (lf 1080983764853276696) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020317460381850) (lf 981902374833176662) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3285391) (lf 9002758782482003574796) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 13423370324) (lf 990899677141106756) (lf 33537050976269)) (node (lf 1564855) (lf 1080963973643681836) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 882810541734133802) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 747678908983590932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 7231925408891845099558) (lf 13221568645)) (node (lf 15503581351) (lf 864770297587662864) (lf 15503581351) (lf 15503581351)) (node (lf 8043708269824413548682) (lf 1080963973643927606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355885498596) (lf 134153237332072) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 112710479093893) (lf 136352529055768) (lf 7305739413381651562546) (lf 112710479093893)) (node (lf 7718002739) (lf 95665833492504) (lf 7718002739) (lf 7718002739)) (node (lf 51132995510293) (lf 1080981571735781462) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366077) (lf 9002857859474782650376) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10000416900) (lf 864791194952532022) (lf 1098979471933636664) (lf 10000416900)) (node (lf 94905178124558541550665754) (lf 85770228826140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248788697) (lf 105012488110088) (lf 17248788697) (lf 17248788697)) (node (lf 3375385) (lf 801717706465624076) (lf 3375385) (lf 3375385))) (node (node (lf 88521223348365) (lf 119860459233370) (lf 9003002010946742485066) (lf 88521223348365)) (node (lf 581699) (lf 113263120072748) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 105015306682418) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 7305712375291212873748) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 9002857875967457067046) (lf 11208417415)) (node (lf 129205167055019) (lf 9150449830861283524624) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 112163609378880) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 6124985639985762959368) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745239183) (lf 107212853379100) (lf 909824988512075826) (lf 11745239183)) (node (lf 7852154901) (lf 963875879145439256) (lf 7852154901) (lf 7852154901)) (node (lf 135804116164807) (lf 136353133035604) (lf 135804116164807) (lf 135804116164807)) (node (lf 974943) (lf 9002956938666584981512) (lf 974943) (lf 974943))) (node (node (lf 18143619751945) (lf 927848738104918074) (lf 909830485801779260) (lf 18143619751945)) (node (lf 35738222026797) (lf 9150449837458353291292) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 105012756545548) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 846753702739410956) (lf 3178789) (lf 3178789))) (node (node (lf 270359) (lf 117660831105108) (lf 270359) (lf 270359)) (node (lf 125907840311429) (lf 1080977167783411756) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 990895278490615868) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 7305757411287486660628) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 9002902902068126203924) (lf 1106053)) (node (lf 1564815) (lf 119859854671962) (lf 1564815) (lf 1564815)) (node (lf 8486430125394151096454) (lf 109962840408110) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194665) (lf 945864786217418822) (lf 7584194665) (lf 7584194665))) (node (node (lf 5033271307) (lf 963859940119330832) (lf 7453313361573549899818) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 783712100156669976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222141603906) (lf 963875879145603136) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955257345633878072) (lf 7969759126551875895304) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 720655664502898824) (lf 13086916652) (lf 9002857885863061717048) (lf 720655664502898824)) (node (lf 100617327796375) (lf 981897974504865816) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 9150666037728258162766) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018097) (lf 9002677717688710758412) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 1080971125838446656) (lf 7748542345840383574084) (lf 10537361547)) (node (lf 105565801365660) (lf 1080949679992766492) (lf 105565801365660) (lf 105565801365660)) (node (lf 893029) (lf 105013293416468) (lf 893029) (lf 893029)) (node (lf 3375413) (lf 990868890815528972) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3178861) (lf 990873289130475540) (lf 872488965)) (node (lf 368645) (lf 79170474541072) (lf 368645) (lf 368645)) (node (lf 12175256455500754599946) (lf 7600923349557583544374) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16309182643) (lf 1098993770618060882) (lf 16309182643) (lf 16309182643))) (node (node (lf 80999653353768227677749252) (lf 13423108120) (lf 9002902914162754109482) (lf 80999653353768227677749252)) (node (lf 1974447) (lf 5637505048) (lf 1974447) (lf 1974447)) (node (lf 64327672045651) (lf 113263120121934) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615723) (lf 8117396129536604045320) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 112163273687086) (lf 7969939296925250109496) (lf 1220629)) (node (lf 8120705081) (lf 783712100156801052) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605853) (lf 1117024657305698416) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 7305676342096147333132) (lf 3178761) (lf 3178761))) (node (node (lf 85835946946058649289785356) (lf 131954818441328) (lf 1098986069003436100) (lf 85835946946058649289785356)) (node (lf 11806492703664705601592) (lf 112162668757036) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1108016365720617126) (lf 93465468461098) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473729) (lf 6789167512429386874900) (lf 3473729) (lf 3473729)))) (node (node (node (lf 882786900221427845) (lf 3539321) (lf 9002812839971183280166) (lf 882786900221427845)) (node (lf 1515687) (lf 963849490866208784) (lf 1515687) (lf 1515687)) (node (lf 121509793849541) (lf 900825491073138746) (lf 121509793849541) (lf 121509793849541)) (node (lf 16645005540) (lf 5460866824533992112136) (lf 16645005540) (lf 16645005540))) (node (node (lf 918820095555379338) (lf 85766403620892) (lf 828760195219259442) (lf 918820095555379338)) (node (lf 133603213598867) (lf 927841584031383576) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632852) (lf 1117012567778066522) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658419772) (lf 882780301003620360) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677910023) (lf 927841589735833654) (lf 7969876248729490063420) (lf 1677910023)) (node (lf 138001394393267) (lf 918834390011133980) (lf 138001394393267) (lf 138001394393267)) (node (lf 14765719712) (lf 1098953083654496264) (lf 14765719712) (lf 14765719712)) (node (lf 3375389) (lf 7231952416195958210572) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682637) (lf 136353133650040) (lf 972892975481421906) (lf 121506840682637)) (node (lf 1630403) (lf 131954818023468) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 1098983324385181746) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 9002812830075578630164) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 10939293740) (lf 882796793678037030) (lf 1122313)) (node (lf 1053937981793255562) (lf 109960827142160) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 981894682815184960) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781943) (lf 6936642379230459625480) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 1080953531236483100) (lf 9002956961756329164850) (lf 11745222791)) (node (lf 7852204053) (lf 113263120072728) (lf 7852204053) (lf 7852204053)) (node (lf 1108004270019068054) (lf 117661435396182) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105583) (lf 74774039298056) (lf 2105583) (lf 2105583))) (node (node (lf 31338296188937) (lf 1080966176089964602) (lf 945859283089244220) (lf 31338296188937)) (node (lf 4094124061) (lf 109961632448540) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 1098983321835044876) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 7969876222341210996748) (lf 3326245) (lf 3326245))) (node (node (lf 221199) (lf 131948912214083) (lf 221199) (lf 221199)) (node (lf 1026930679425286276) (lf 119852807913516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449731119) (lf 105015977803836) (lf 7449731119) (lf 7449731119)) (node (lf 3424597) (lf 8117414150532183326740) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3342685) (lf 909808495837659156) (lf 1597573)) (node (lf 4362346525) (lf 131954482577520) (lf 4362346525) (lf 4362346525)) (node (lf 110514274869385) (lf 927853685101936686) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990771) (lf 1098987173548294214) (lf 1990771) (lf 1990771))) (node (node (lf 10403029131) (lf 1116982327450206224) (lf 828755797172748330) (lf 10403029131)) (node (lf 11745452199) (lf 112160655245336) (lf 11745452199) (lf 11745452199)) (node (lf 133605361377491) (lf 8043744292016778559552) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283609) (lf 6789203534629336137736) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570207763) (lf 131952334995500) (lf 8117450199120411656248) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 119852807913496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 1080981565829988436) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248952513) (lf 6936723446222775697420) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111123) (lf 107215269625920) (lf 8117513256112264724548) (lf 14698111123)) (node (lf 12685099164) (lf 837765192095219756) (lf 12685099164) (lf 12685099164)) (node (lf 16443547845) (lf 1098983322371915796) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 1098955282677858316) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1098959680724369428) (lf 1409392645)) (node (lf 30239724199943) (lf 1116971880478343184) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416455883) (lf 112163609296950) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389566579) (lf 118754504335448) (lf 8389566579) (lf 8389566579))) (node (node (lf 9887652997285959254020) (lf 113260637044760) (lf 9002983978956046925866) (lf 9887652997285959254020)) (node (lf 1974417) (lf 136347495268376) (lf 1974417) (lf 1974417)) (node (lf 64327135158293) (lf 1117005970708299854) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 7231970428395444469768) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 107214061338670) (lf 8117540271112959230008) (lf 46731190542357)) (node (lf 136902151184567) (lf 109961632120860) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853197) (lf 860280996443275272) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 765688909715030028) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663780156267462668) (lf 136352865214584) (lf 945864780378947654) (lf 85837127663780156267462668)) (node (lf 12953559225) (lf 927847081589604396) (lf 12953559225) (lf 12953559225)) (node (lf 1621357445551800420) (lf 1098971775352168490) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178821) (lf 7969759133148945661972) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 7969822193439333613606) (lf 4764803079)) (node (lf 1400875) (lf 918829991159250960) (lf 1400875) (lf 1400875)) (node (lf 120960038027460) (lf 109963645714490) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121147479) (lf 6789032397843495747592) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 837759151358033948) (lf 846774593460338738) (lf 1140973579)) (node (lf 1089973376418857106) (lf 1116992771199516696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106488855) (lf 136352864632952) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792886373586534460) (lf 891787500258377736) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 100066497888310) (lf 7453376421863937851452) (lf 12282159251)) (node (lf 138001260109995) (lf 900822190524940316) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 860285394758287372) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 7969822179145682452492) (lf 3490077) (lf 3490077))) (node (node (lf 121508719730829) (lf 963883580894396494) (lf 1098993765584830546) (lf 121508719730829)) (node (lf 1459221260487139394) (lf 117661435084844) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 68727060930605) (lf 972882535221231672) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293515) (lf 7453313349478921994260) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1188963496369373188) (lf 89619861700624) (lf 990883184735125542) (lf 1188963496369373188)) (node (lf 3020251149) (lf 1117002668415320080) (lf 3020251149) (lf 3020251149)) (node (lf 130855776895118) (lf 927853686309896256) (lf 130855776895118) (lf 130855776895118)) (node (lf 66528440393833) (lf 8117233999950018412552) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1187857) (lf 95668450738220) (lf 9003001997752602951730) (lf 1187857)) (node (lf 11363716799950966112276) (lf 131954818023448) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 66526426882133) (lf 131955086557296) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056383) (lf 6272559594774731063308) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107210772) (lf 109964049014848) (lf 9002983988851651575868) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 109961632776220) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 860288693830090772) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 7453376395475658784780) (lf 3326247) (lf 3326247))) (node (node (lf 778263) (lf 10939760724) (lf 778263) (lf 778263)) (node (lf 12027664488512300269574) (lf 1080981565829988396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194287) (lf 909834889686761540) (lf 16175194287) (lf 16175194287)) (node (lf 3490135) (lf 7305793440084505690132) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 945837292588253204) (lf 1597575)) (node (lf 10805813393) (lf 79167790186512) (lf 10805813393) (lf 10805813393)) (node (lf 972888033719779464) (lf 981880382318870574) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577896691) (lf 111057654505546) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 107212852920344) (lf 8117414162626811232298) (lf 13624270987)) (node (lf 16040452263) (lf 1116978477548142616) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 1116998269026631744) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315284696) (lf 801715507442368520) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10403094675) (lf 13087244332) (lf 7969885253729721565240) (lf 10403094675)) (node (lf 1515577) (lf 981902372551442456) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 131949717749844) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195139) (lf 7969741114352389636108) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 113263120769102) (lf 8117540277710028996676) (lf 8043618171440365453450)) (node (lf 516151) (lf 837769590141796396) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 91266713640998) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 6936723450620822208532) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 765703203366191142) (lf 4630683653)) (node (lf 1324114368627269638) (lf 900805697044971536) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 120410282221707) (lf 109963377606710) (lf 120410282221707) (lf 120410282221707)) (node (lf 8389566565) (lf 120953527591004) (lf 8389566565) (lf 8389566565))) (node (node (lf 112710479093899) (lf 117660831105048) (lf 1098971775352242218) (lf 112710479093899)) (node (lf 3959873587) (lf 927837185984806936) (lf 3959873587) (lf 3959873587)) (node (lf 64327403610181) (lf 131954818023508) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846119099) (lf 7969840191345168711688) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980732527781374738436) (lf 1116988376039227438) (lf 990893080071340088) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 963856087935975452) (lf 1531963) (lf 1531963)) (node (lf 121510666272924) (lf 891817738707189768) (lf 121510666272924) (lf 121510666272924)) (node (lf 3326221) (lf 7231925394598193938444) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230805) (lf 113263389466702) (lf 8117513259410799607882) (lf 121506572230805)) (node (lf 17248559289) (lf 1080969471201902636) (lf 17248559289) (lf 17248559289)) (node (lf 1925227) (lf 891817741525762098) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 9002776801278559600660) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 7305757421183091310630) (lf 11208302727)) (node (lf 58827831894059) (lf 819734302656217104) (lf 58827831894059) (lf 58827831894059)) (node (lf 990904631520952460) (lf 112162668970042) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986667575) (lf 8117197971152999383048) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154239495) (lf 109964250284060) (lf 882803390479368242) (lf 3154239495)) (node (lf 7852204083) (lf 109964048203800) (lf 7852204083) (lf 7852204083)) (node (lf 119311441748167) (lf 113263388885070) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007735) (lf 9002920909869565952008) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 109964250529850) (lf 9002902924058358759484) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 918839887569354780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 882810539720867852) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 9002839847275296391180) (lf 3440927) (lf 3440927))) (node (node (lf 8117414157133615939724) (lf 1117005968225271886) (lf 1098997064119713880) (lf 8117414157133615939724)) (node (lf 11953940565910645915652) (lf 13691224108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429734148749317144620) (lf 1098979471933562936) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244369) (lf 828743702276407316) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13490004103) (lf 864780748316999696) (lf 6789203553321033809962) (lf 13490004103)) (node (lf 4094009357) (lf 963882480107700240) (lf 4094009357) (lf 4094009357)) (node (lf 22549495886) (lf 1080976073640771648) (lf 22549495886) (lf 22549495886)) (node (lf 66528305946681) (lf 6272640657369000624136) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140957193) (lf 102259078152236) (lf 7231970454783723536440) (lf 1140957193)) (node (lf 65424633258023) (lf 13690896408) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549304248486510676) (lf 1080977167783460942) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1153058960071049406) (lf 7231790286609372577804) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1269787) (lf 927847087293972544) (lf 103361341620284) (lf 1269787)) (node (lf 35738221912093) (lf 1080976071224852508) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 891817739512496148) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 909804097522712588) (lf 3326251) (lf 3326251))) (node (node (lf 1319063) (lf 1080981571400237142) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 136347764326444) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911023) (lf 990899676537126980) (lf 16040911023) (lf 16040911023)) (node (lf 3227993) (lf 8117450179329202356244) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 7969885233938512265236) (lf 90119)) (node (lf 1564827) (lf 1117012565295038554) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 864786791604420654) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211053) (lf 1098986074036666436) (lf 7584211053) (lf 7584211053))) (node (node (lf 1138699) (lf 927831143100301328) (lf 6936804527508742930474) (lf 1138699)) (node (lf 1433647) (lf 963849493416689680) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 8855365002464456196160) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950812216) (lf 6789167505832317108232) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731940489) (lf 13691805740) (lf 8117414170323392626744) (lf 9731940489)) (node (lf 101717107957911) (lf 13691224088) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885001) (lf 8855419053356566134862) (lf 16711885001) (lf 16711885001)) (node (lf 8658034801) (lf 8117234002149041668108) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 981890282822516800) (lf 891820485338775620) (lf 3959644179)) (node (lf 8389107741) (lf 8043708243428550230044) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 972882532805312532) (lf 7047258181) (lf 7047258181)) (node (lf 3440943) (lf 972854492306014220) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3260777) (lf 972858890620960788) (lf 1597587)) (node (lf 1368227) (lf 109960826650640) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 918836590779252790) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 115455701016658) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 107214866432024) (lf 882798992701292586) (lf 1155085)) (node (lf 8781505959233624260750) (lf 13422133272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610195) (lf 131955087179888) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410180837560) (lf 7453313342881852227592) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12013756563) (lf 878307492130979886) (lf 909828286778523704) (lf 12013756563)) (node (lf 66524816023607) (lf 1117024657037197336) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 9150666042126304673878) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 6789167508031340363788) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 117661167542358) (lf 9003002007648207601732) (lf 51129237020685)) (node (lf 1564847) (lf 1116992771199516716) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 891817740988891178) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 747678909252026388) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 7969795171841569341478) (lf 10000375941)) (node (lf 12282290311) (lf 109960826814480) (lf 12282290311) (lf 12282290311)) (node (lf 8634004080183119200394) (lf 1116992771199762486) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16645005554) (lf 134148204068959) (lf 16645005554) (lf 16645005554))) (node (node (lf 702640716170477700) (lf 10939760664) (lf 7748461271151486107698) (lf 702640716170477700)) (node (lf 102816619585683) (lf 864791188308672536) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 1117010368754810966) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 7748515291257270468616) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85771907383428) (lf 878307492667850806) (lf 1098979471933669432) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 900815593455075356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832836769) (lf 105012488142856) (lf 14832836769) (lf 14832836769)) (node (lf 3424537) (lf 801717706734059532) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638229) (lf 131955086876784) (lf 111057923014730) (lf 103914654638229)) (node (lf 614467) (lf 13422460972) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 97863514972210) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 7969795161945964691476) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 7748515307749944885286) (lf 13355901063)) (node (lf 129205167022219) (lf 864770301614358544) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644899552838074382) (lf 927851487286640704) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880279) (lf 6272559592575707807752) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 963877533110681628) (lf 9002920932959310135346) (lf 13892722831)) (node (lf 499769) (lf 1080969471201902616) (lf 499769) (lf 499769)) (node (lf 118211661586583) (lf 13691224148) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138689183988937637950) (lf 972852293551194120) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759285257) (lf 102265520816186) (lf 909830486070214716) (lf 31337759285257)) (node (lf 35738222026781) (lf 864776898684125212) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 76972794044428) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 846753703007846412) (lf 3195173) (lf 3195173))) (node (node (lf 270351) (lf 119857706909780) (lf 270351) (lf 270351)) (node (lf 1026932878649893058) (lf 1117005965339246636) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584211023) (lf 105015977771068) (lf 7584211023) (lf 7584211023)) (node (lf 3277139) (lf 7453331363877431509012) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 7748542319452104507412) (lf 1138821)) (node (lf 855771900466610318) (lf 1117024659922944112) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8486466154191170060422) (lf 1080973873409556526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8657969257) (lf 108864469794886) (lf 8657969257) (lf 8657969257))) (node (node (lf 2885902347) (lf 981874338628845584) (lf 7969822195638356869162) (lf 2885902347)) (node (lf 11142328850567594852390) (lf 819740897712504856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 1080969471202066496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554777) (lf 765686710423339016) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 117658683621420) (lf 7305793459875714990136) (lf 1204243)) (node (lf 135801968418983) (lf 1080977167783411736) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072694811) (lf 1080977168588996686) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105593) (lf 6272640659568023879692) (lf 2105593) (lf 2105593))) (node (node (lf 12550643867) (lf 1116998271643877440) (lf 8117477227315245695044) (lf 12550643867)) (node (lf 12886450362) (lf 1116978477548601372) (lf 12886450362) (lf 12886450362)) (node (lf 7852564549) (lf 81370840555540) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 990868891083964428) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3195245) (lf 9003001981259928535060) (lf 1409359877)) (node (lf 827437) (lf 963849490866044944) (lf 827437) (lf 827437)) (node (lf 12175328513094792527882) (lf 864791189650931766) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007157) (lf 1098993765584724050) (lf 2007157) (lf 2007157))) (node (node (lf 9887580933094851559428) (lf 13423370264) (lf 9002920928561263624234) (lf 9887580933094851559428)) (node (lf 16174669969) (lf 117653515894808) (lf 16174669969) (lf 16174669969)) (node (lf 51132995624981) (lf 963883583377424462) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 828737105206640648) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944596496403) (lf 927837191689322542) (lf 8117513249515194957880) (lf 15944596496403)) (node (lf 8120639513) (lf 819740897712635932) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 134153237332063) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 7969759128750899150860) (lf 3211529) (lf 3211529))) (node (node (lf 85837127537679366701088780) (lf 131954818023491) (lf 7748542346939895201862) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 102262903357484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642343) (lf 105014769844266) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506497) (lf 6936741465019331723284) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3187075) (lf 6936804525309719674918) (lf 1105927)) (node (lf 1368201) (lf 981863889644126224) (lf 1368201) (lf 1368201)) (node (lf 112713566560397) (lf 918839889582620730) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 6124949611188743929864) (lf 2023543) (lf 2023543))) (node (node (lf 918820095354028164) (lf 783715955829489692) (lf 9002839868166017318962) (lf 918820095354028164)) (node (lf 837769598262853778) (lf 100061195714584) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400518164) (lf 119860190216282) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672658288700) (lf 9002893888271801679880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 927848737836482614) (lf 882808888037507132) (lf 3691192343)) (node (lf 103916399583387) (lf 819740899725983772) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752254075040) (lf 860268902083624972) (lf 140752254075040) (lf 140752254075040)) (node (lf 3391773) (lf 7305739392490930634764) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 13691805820) (lf 9002984000946279481426) (lf 103914386137229)) (node (lf 1663171) (lf 136352864600108) (lf 1663171) (lf 1663171)) (node (lf 1126030764498567338) (lf 860290895269298232) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195211) (lf 6936804515414115024916) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13745036271623) (lf 89619861536784) (lf 9002893904764476096550) (lf 13745036271623)) (node (lf 1053944578863022218) (lf 963880281084444688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 1080973874617516096) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577650871) (lf 7231790284410349322248) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 1116999920441557020) (lf 972875383026942002) (lf 13892706439)) (node (lf 499733) (lf 13422460952) (lf 499733) (lf 499733)) (node (lf 1108004270018969750) (lf 1117012568046501978) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2105535) (lf 1098953083654569992) (lf 2105535) (lf 2105535))) (node (node (lf 48932092846089) (lf 1116994973108994106) (lf 9002956967253887303740) (lf 48932092846089)) (node (lf 8389107771) (lf 981894680399265820) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 1098955282677751820) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 882782499758440460) (lf 3162407) (lf 3162407))) (node (node (lf 516123) (lf 131954482479188) (lf 516123) (lf 516123)) (node (lf 1026932878448541828) (lf 131948912214060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194347) (lf 103361341546556) (lf 16175194347) (lf 16175194347)) (node (lf 3359063) (lf 846758100785922068) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 9002920916466635718676) (lf 1138823)) (node (lf 2214797329) (lf 136350381604984) (lf 2214797329) (lf 2214797329)) (node (lf 119310502125705) (lf 112161863663662) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852679251) (lf 1098987168514957382) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 89619862355984) (lf 9002839863767970807850) (lf 11476770955)) (node (lf 11745452175) (lf 927827290380009496) (lf 11745452175) (lf 11745452175)) (node (lf 120410953375891) (lf 9150548936441364922432) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956283577) (lf 6936777487219280986120) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570256915) (lf 136350381572140) (lf 882806689014251576) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 131948912214040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 117656066375764) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105537) (lf 7231871351402665394188) (lf 2105537) (lf 2105537))) (node (node (lf 12550627467) (lf 13691846819) (lf 945863680867319876) (lf 12550627467)) (node (lf 12886450332) (lf 109962840096812) (lf 12886450332) (lf 12886450332)) (node (lf 16376438980) (lf 1098959680724262932) (lf 16376438980) (lf 16376438980)) (node (lf 3522871) (lf 6272640663966070390804) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106501) (lf 3285391) (lf 6936741474914936373286) (lf 106501)) (node (lf 56628540203047) (lf 79173158895632) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509478091) (lf 927851486615552054) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867093) (lf 1098997064119607384) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887652997286160605188) (lf 113262784528408) (lf 990885383758381098) (lf 9887652997286160605188)) (node (lf 16174817425) (lf 8321859608) (lf 16174817425) (lf 16174817425)) (node (lf 51133264076869) (lf 113263120449614) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315707) (lf 7305757404690416893960) (lf 16846315707) (lf 16846315707))) (node (node (lf 5704458261) (lf 963865988708352046) (lf 972878681561825336) (lf 5704458261)) (node (lf 16711622839) (lf 112160655376412) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 860285394489851912) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 9002776796880513089548) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736230924) (lf 13423108220) (lf 9002956972751445442630) (lf 85837127663781805736230924)) (node (lf 12953559201) (lf 105558753935404) (lf 12953559201) (lf 12953559201)) (node (lf 1621361843598311524) (lf 860288695843356722) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195205) (lf 8117333085738890510356) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 828753597881057318) (lf 4765048839)) (node (lf 32438747504683) (lf 783705505637187600) (lf 32438747504683) (lf 32438747504683)) (node (lf 990904631520952460) (lf 1080973874214862906) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147447) (lf 6936606350433440595976) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973575) (lf 878304192388087836) (lf 846774593728774194) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 112162668757016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426780905495) (lf 113263388557390) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056891) (lf 7969903241739952013320) (lf 1056891) (lf 1056891))) (node (node (lf 14429642899) (lf 107214598537270) (lf 7969885255928744820796) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 918836589034422300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 801717705861644300) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 8117396131735627300876) (lf 3522845) (lf 3522845))) (node (node (lf 6936696433977169445004) (lf 963883583041880142) (lf 9003002018643323879512) (lf 6936696433977169445004)) (node (lf 1459212463387459588) (lf 119860458373164) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 68726792429613) (lf 105015709335608) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490127) (lf 7748461254658811691028) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188963496839159814) (lf 783715955024183312) (lf 91266713714726) (lf 1188963496839159814)) (node (lf 7315234859) (lf 109960827469840) (lf 7315234859) (lf 7315234859)) (node (lf 130855776862350) (lf 112163071623232) (lf 130855776862350) (lf 130855776862350)) (node (lf 66528440295513) (lf 666607518621007880) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9346855575561) (lf 100066497314860) (lf 97863783481394) (lf 9346855575561)) (node (lf 1499191) (lf 136352864600088) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 136353133068408) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023663) (lf 6567707499954620760076) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252196339615170568) (lf 109964250579008) (lf 990895279094595644) (lf 84628054252196339615170568)) (node (lf 4362575917) (lf 927853683893977116) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 860290892853379092) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 891789699013197836) (lf 3162411) (lf 3162411))) (node (node (lf 516111) (lf 13087244372) (lf 516111) (lf 516111)) (node (lf 12027736546106338197510) (lf 1080983764853276716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943823) (lf 909834883244310596) (lf 16040943823) (lf 16040943823)) (node (lf 3539287) (lf 7453367392674450538516) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 945837292856688660) (lf 1204363)) (node (lf 12953329821) (lf 783705503086870544) (lf 12953329821) (lf 12953329821)) (node (lf 110514207752328) (lf 1080959575597416494) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846332147) (lf 111063493083210) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 10939105304) (lf 846770195413827626) (lf 11476885643)) (node (lf 16040452239) (lf 85770228695064) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970752647314) (lf 113263389507662) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315284664) (lf 801715507710803976) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 891813888269008952) (lf 12013707411)) (node (lf 4362543159) (lf 1080981565829988376) (lf 4362543159) (lf 4362543159)) (node (lf 990912328639266970) (lf 136347764326484) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3219847) (lf 8117315066942334484492) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 113263120072771) (lf 972885278631592004) (lf 1286173)) (node (lf 516143) (lf 864791188308672556) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1098983323579875366) (lf 7047274535) (lf 7047274535)) (node (lf 3473723) (lf 7231871355800711905300) (lf 3473723) (lf 3473723)))) (node (node (node (lf 565253) (lf 3539313) (lf 9002776811174164250662) (lf 565253)) (node (lf 1324114369164140550) (lf 918820095554453520) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 129207314800843) (lf 963882482657837110) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389566549) (lf 1098999263142862940) (lf 8389566549) (lf 8389566549))) (node (node (lf 86321394720901) (lf 119859854393368) (lf 1098971775352274986) (lf 86321394720901)) (node (lf 3691405331) (lf 95663149137944) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 136352864600148) (lf 48933972254741) (lf 48933972254741)) (node (lf 1130536563082215610) (lf 8117414143935113560072) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 85771907383428) (lf 95668451377198) (lf 990893080339775544) (lf 85771907383428)) (node (lf 33539064487979) (lf 981870486713892892) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 909832137216704520) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 7453286323483111211020) (lf 3457297) (lf 3457297))) (node (node (lf 103914386186381) (lf 13691543636) (lf 9002956974950468698186) (lf 103914386186381)) (node (lf 9445602264933595545760) (lf 1116998268757737516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742795) (lf 909832140035276850) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 6789203541226405904404) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 7969840207837843128358) (lf 13355786375)) (node (lf 10994736874783114616842) (lf 9150404794865009737744) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 120960037978252) (lf 963882482926272570) (lf 120960037978252) (lf 120960037978252)) (node (lf 16712130803) (lf 630578721601978376) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 112163273539612) (lf 882803390747803698) (lf 5301985295)) (node (lf 499763) (lf 112163071459352) (lf 499763) (lf 499763)) (node (lf 135804250415315) (lf 117661435084884) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007727) (lf 7969939270536971042824) (lf 1007727) (lf 1007727))) (node (node (lf 963870385950048390) (lf 112162669617210) (lf 7748542341442337062972) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 7600923335263932383260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942147) (lf 891817738975625228) (lf 942147) (lf 942147)) (node (lf 3473695) (lf 7231970430594467725324) (lf 3473695) (lf 3473695))) (node (node (lf 8117414155484147122316) (lf 1117005970372755534) (lf 1098999263142936668) (lf 8117414155484147122316)) (node (lf 125907840344261) (lf 113255335444524) (lf 125907840344261) (lf 125907840344261)) (node (lf 13429788193594314407980) (lf 882810542942093372) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260753) (lf 828743702544842772) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9731907717) (lf 878307490117713936) (lf 6936777505910978658346) (lf 9731907717)) (node (lf 7315365933) (lf 981896878617214992) (lf 7315365933) (lf 7315365933)) (node (lf 22549217296) (lf 1117004870659801152) (lf 22549217296) (lf 22549217296)) (node (lf 70926621024313) (lf 6567788562548890320904) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10035172900632860393480) (lf 105564055535660) (lf 7305757431078695960632) (lf 10035172900632860393480)) (node (lf 93694038668630720082395158) (lf 117661435084824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248486494232) (lf 113258019848270) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 2105473) (lf 7305577262904345001996) (lf 2105473) (lf 2105473))) (node (node (lf 1946378259) (lf 927848738507571264) (lf 1098981670956892220) (lf 1946378259)) (node (lf 68723839311917) (lf 1117004868243882012) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 909832138022010900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 9002920912068589207564) (lf 3391789) (lf 3391789))) (node (node (lf 1319055) (lf 1117010368419266646) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 819750795330633774) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040714415) (lf 107764958167108) (lf 16040714415) (lf 16040714415)) (node (lf 3277145) (lf 882786897804951572) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p35033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4814014818b041d48e63d3878390c61e0a919c201041a04323a7c8570e9d03462e28600819b033400780d09063026422347cd81e248ca3bbc09908911cbe359818906891ca61d186bd0df91c8e316812b05a5078630e857f0cc219220efc1df03f6078238fc5a100ae0fe238dc2310c3301cc2edc76709cf214439743e9a26e0fa412983e91d5600c42c08729227248ec11887690e4620c439c87650e361ddc38f91250b7e48e489d8619211e0244130833d0bb61b0c3629135220a1f342738f548f9b012422981d501a20e4c11187170aa5176e2df860d0bb518661f48eab006216043949139247608c43b4872310621ce43b2871b0f9a1c7c89285bf078e48e489d856b0aca48f414a8f5504da023430c924f016a10c489a83df033e142c29e523b8ad6159413b92512476423a394d239227615ac2b391130e520bcc17882e31fb24414864811f05aa0d24847924d1eaa375602381cf027d1ca61f48eab222600c438f9125078e16043b587290f7a0f62353c7b510420f6c31d85b68d471a9c37586a28e3f37541f48eab247244ec2c085690aca49ac889913924f2111c92c8f5500921c7c118827f05e6033c88281cf1fb11c7e30685690aca375422384610ece1c7c3ed848124f703d4065525988c20a0411887670e3e1f6c92c5279889a113c89a8f550d860a0430682310aae49de9318768a4eb48fc2ec527381ea01ca92cc0fd242718342404dd587d23aac04c8f55005a028c8478275010e16043e0c2310edf1da439187390abd186636185e08abf00b4273c0fd01610fa691c913b0ad615a42b385631baa1f0400b801f010e0fa42ad855d0c2e186489690c924d6444c89c92510abe44940518099211e3d5401b92590eca1c6c3b7877704c2093c19e905505ae0bdc11f8057223a105420784e709ca0c622afc7c12272494491c913b07d2185c896855f0aba021c00f85810ad2159c24f850b0c1a10c490985dca4d70f4c91c859687d344e43e092390b0249442cb83e9078e16fc9278415223a18342ce85dd0ac220b4427881aa49f16fc92743e9a24a49c43e080991eaa00dc051908f0b8248e42cb9251002e003c2c085690ac6167c11887650e36206c2b083c5223a1054206843907d11f0691c913b0f8249aa938c24f20a949be306926d8b7e1772935c56b0ad20bcc1718fd92192010c08f8028a4cf010408380ca8f831f0401b8f5524d6499c882526ba4720bc489d434f869e083a934c7b924c7210c41847c18f82498a933c05b00b200346ea9266820b072c08280c6a4cf041c0639265839606fc1075263a47244ec2c0856b0aca44e4118827704fe0b8c931908e8f830064027805f223a1f0488991390eca1c6c40d87770ede017482a859d078a003491c913b0b0215ac2b3823f05ee499484785c104ee158430c90c905ae0cf4130808b01223d548928107089e032a3e0c76b0e521ef43b2871b0f8216741e29239227616042b4856707f20f6c26884b1093a44b2932c05f223a167402e90550eca1c6c3b7804f047a0a1c2b5856504d949862ce925b8c1a16d291cd25b0b2a444c01f85810462498489c856b0aca3754140827704fe3d54847910504da09bc14b834921920b847ec8047039e48e2931c26f220a0d2486452618b2a444c01f83c30b020f6489c92510b2a444c01f858124bf1ef4394925d8ed608c292dc76b0e521ef42ca9113007e0f0c2c083d8a4b3160411852578cde057418b52558f9a1c6c3b28230a4a71f3442787b4a49f44e492891370b02158c04383c70c1a493c2ee9213085d494613b8281211e025c7aa524f8046005c2308463081a4472926c03904ea164c118524b8af6159c924c45307dd491e31586bd05a94906337815d09d90fae02483ea90971d2440c884a82931e4443188448287052400881428bc7025c06345df879e49022abc5e30aae177a922d237027d490e2df85e0a48317340518446a47f15642da523d812e48ee14a826ca47304fc00f92370212031a91bc11d0236083a913c59f244e48d62db9221a4421dba919c5ff08e948c62ff8478a42f0f2c1f451f780ce00a23bac22b23ed00160028003242d1cae3958774a45f1dcc3e4c8170f9148469088776a45b213c3e6522b87960fba914c71b0f81489e00092258b3e08f2911c7c12443213c410520f8796483a90fc84f0eed487600f81468fcf1f0c3e747258e4a1f9a90dc005000248662ce83f690471c7c41147c38e3e1f0a90bc5bf085d48561e583ec8fab10bc3ea877aa4271f34908c84f10591dc64288770a41f16541f7520d823e051a3eac7290fa9482e427876e8ef3210c3bc52098b3e16da903c121028d1cfe41e873ea40b055c0ad8028a40705640aa8028a403064429041f783ee07b435883470da247fe3cc886310a50ec61cc83b0a3fb047c1694c3380f601fc014464d815203fa323c64d0ace191a563d1fd18660cbc1918ac6986747f4619832115d147f6196831f06562b528fdc227054209a28fcd1f9094612dc88851f9a22612ac89651f7823e188c16941c9837a072410751f383fe08140ee51f1860a0cea8f7d1f123e647ba8facf3b05c63da28f9c2eb05b243628f8c2e723e147be8f791f185e20b7c86751efa1820b8c88651eda212183488551eb80c2019410751e5809247928f4c047028d479e018803b006e39328f2c44f07dd) (ReplayFast.packedGroup 6 0x4c1632e815309b50b3635b8193059a0d7a981c7510e8e05d2980c74f0eb54bfe3ab885ea5fb062435983469e5f3cbc14090b2a5f70b1c18952f9a5b20ec297bc15102f14bd638283b09dd7088477552f38322148a978c5ab081d4bbe102810c8a27061429686af0a254bb63d2885ca5d710d42915277a4ee1782974c2230aa14b9e21c80a483ef1ac436881f710a61e0c148417183e605c2972c43525c7066c35e8522a5c304d40d852df87f611dc37b84eea5bb085496dc70b07614b663a087aea58f1e043d652ab8132033a41fc7b1107d4a6e38c87b48e931d243d7528583aa1542940c1850d5e49462438510a47b17b414952198e4a1eea72ec6af0a211df63be876090d7016402d820e90d3149c2a8486783f2207a432c5f30c25218e1fd84ee90af04ac31682d48d4f003400c81468b1f163c35342cb874a0b2a42ac0310e35214683392c68c9b084c326484f8a7e3972424c03325351f5604887d487df0f3c1f74843873e4aaa41ec39925090f761e183dc90330f0c928481784f64a02403c3c52431041602081048f6708a491e43b387320eca148c39f052110ce1e3843287e70f141f943f9878a0fe2181c39d06050a4e1cf8292851b0e7c146442f878e10ba17fc39d05fd0d0e1cd8342851f0e7c14743af87320eba1d6c39907590eae1cc83aa87b30f0c1ec43d587860f52247c3c9091d0fd61e283f487ef0f141fb448d87921232249c3c90925144e29f85128ebb1ecc3ae47b18f661ec23d1c7b30f451e5e3d987968e971ecc3a541f9903207e23aac8190ea91f5e40c87d68f4b2064403474190321d023a4c8190e911db63d2876c8e7b1e9439e47358f4a1cd2005c8170015204e40b88128fc3205c3f0473b902e1cea41dc83d10751e2641e87888f0320f43c047ed90921fb23c7c8490f1d1fce42487f29083215c42a480390ae200a3f5c8570fd51e6e42b879a8eff215c3bf481b90c6206a393c8630e4d200643188008fdf218c3f7479990c61e623c8c8630f2120de41b8840902320dc40847ff906e1ffa407c843101d1f7642187dc8fa3210c3e8473990861ce23fdc8510ff51f6e42887da8ec7213c3b14719909e1c623f2c84f0fc91b9e43586e690c32194373481f90d21b9a40ec8670dcd206e43086e68ac320742b04763903615823b0c81f0ac107e63b081f88ebf1d7c0fc475d8ec607e23acc75d03f11c9e3ac81f880171c9c00547218e42002a38ec71d00151c6638c800aa5af012c915434587360d121a3c39b068d144629f851089b3150426c44db8a82136a233c54308cd10b61e3842c88630f1c218442b878e10aa248c3c909214b3e11492ce87db0f2c1f652498796492295fc229257d4aee1e892baa527170c9494777879e1dda923c22b248d1cbe1cd872e90630f3c418471f878a1c7a925c04924950fae1e583ea854f0e9c1534269845209a2136c22904d909ae114826aa3cb0f3c8f243e787960f9a225c3cf089511161e7844488870f3c22151fd845647f218ac3a506290c661d2831886370e9418d449987a212621afc3a306bd0d661d1835886af0e8c1ab424b844e092a137c22904dd47ee04d91fa859f08ac16742d384560b4a250c3d10941126e1e8849a881f0f342074313874a0c4a18bc3a5062d0b5e11582d685a308ac16842d584560b52138c22904e110461e68410881b0f342064409879a1022205c3cd0815111e1e7844688930f3c224449f87a2127a1dfc3a1077d03b61e680eca54f08a4953472384561c8a92bc3a524ad4b56025920ea5a7074c0a1474790921d1a3adc75b03f14b462b786448feb20643fa479590921e52838c061041d3e867d09070a59f0a5c04d826c8b5316a434f40ed80d216ac20840e981da03a401443db87860f6a833d067094e130425e8ff8a0cf419c25a84b11ff5419e80c84c9232512761e8849c9f434b3c7d084c920cd4b3e25a84b11f3d4b3610a8367030606c2965c4b52329465e26484b5232d1d5e3d98756a59306c414181ae9cbb062435984870a210fb602283ec908f17c42f7857e8357212442341a9a59239740d481ab1c99397673a81a51cb94b267368e57034e3afa963d003234612a48cd52c5a05e469c25991d0893b18b424e52c38cd6100427750719f5241c4259906ea5833fcc8b784b322a51276095849ca57f0f3c2e6857ea57b011c2f15249809249221adc3a306b51df63d2877c87df11341f752bb8242127a95cc5a90b4a1bf295bc3d10242127295ac3d109394ace2ce80550b6e4ac603a92af90521cce40b8732a55b3dec2318f7ea317462c2319190a5570364149435d87460d72954c18f03b94a9e2e680a304dd4a9638086390d9d4a8e2c385b687af0f0c1eb52a18116098294fc7130aa54a765348b6901522f0a94dc58707b54a667438fad02d2423a94bc6f10dd21a9294ac7030d9d1f561e385c30faa4a4e048826087bb162c1ee47bd902e1ef23a1c7bf0f4a1d0a775c53b0aa13b8677084c7095e3b92770cee1096a3baa948c5650ace1afa947c13b03614a360738474a5170e8438b8225077d4a2638b8550a50f17a41cf80d905214a1638283aea5070f0c2c583d8a503022c2af527fa43e1d9293ec717044a154a93cc0e7021949ae2c8858d23590c061ce8300a4b3139c3db525180660f62927c3cd00c603c420842cb8052480c1658316a477)) (q (ReplayFast.packedGroup 6 0x385613b8e15046150ce0198e158ed61ef49414e0d8b3a01540188e0d1c063854a13c7650ed61d9c914873310464936403807308f616d270ac3a3074208c417082df1af6377c1c68281039e3572706c8191bb300c42ce8055074e0e843df87b70e6a208c03985b501ea180c15c4d9187460e8492682e105be35a46c894031bd9374e018859d00aa0e941d0872d104201d42db832f0ce60cec6ec4dc387460e9c6c3c5cd014609c26a0c7f5103d14966b8942507460e941d385250ac616042b285670b2a092c02780170032017413882d71a82361c70a8e451b9a39246d983c50b3a00c42e0827704621d94914876307f2186c26892b51c59361e1d183a505ae0e9c13882e31b7a37146d18dc9078a167401885c104ee08c43b292290ec60fe430b8dc29aff1da493185dc9a83352c69cc2e31a6d317e99385b48a4b35c42928c5f0df2509410584f309de0e941d3922b001a00440258045049634cc69e856f256a350426984a919bd317e2928d7118be09341f386ef0df2106469c8d7f0d3e4b541748d329aff0e941d08ac69a87170c2174c5f849e350a61fcb0514ff50cc62045259ae2509437d820d074a0e9c23b852524560034007824b0ada111a292cd71284a083437d8477187e134403686f50746081c1d283a724560034008804b0092092c919856f05ae4ad4a1385251afe361c70680fd14f6121c53f4c3f987e01b46b8942507461bec10683a5074e0e8491583e7001a003c008804b0092092c23b92330ada15bc22382d7284e35fc62f8505049a2b1c6e95433864a0ca463f4dd3841a1bec23b8dd31b0f03f42318a7898bf03f453e4c3f8df235c4a12820b09de2bfc61f922b19be012c09b8d86987f35c41d183a5074e30fc915800d0022092c2b782d6987f0e9437c8d71284a082c2778c3f0746317c57f81692456012c15e8d728e4b1c943e345db8bb608c2a18c54301be07e2a17ca21064e2892a16c2691b4550ae1358da2a85316447224dc389a24ad46e14d7f9afe0b846df54279a9e0b846aa400b80161daaa12c3a5074e508e2d58069049550862b680170495507e20a83eca83b005c064541b8eca1dac3b4922d0e76498c21780b108f61772a0cc76b282f1ef41ec43f38b3a0fcaa0ac5150eed504e02f840ea82302442e18430a81f02342af540d8b2a4922a05c6210c8550261d183a5025618b416b4d99809248aa64ccd99016130c664c83291861501e1d183a727ed50165df8325174d500e0e7838ca803188c1684d9b811602d26ccc7390ed135c66b88d9905be4fe46cd53ff8d320cea9fec1d123d14fee310864aa7f30e8c1d0838ea7ef025c13453f58ce60cea9f9c59d00aa0fe29f8c59507d94fbe2ce92a2a7db184c9f5c3a707420ae295bc4dd256d123e30d8119091d4fa602193e7824205129f2c5951b3f10641f64d7187460e94168937b0c4635c41798d9ea7c7188495d53bf89f24efa9f0c37b10794f7e1b7837b18994f763c887a68c4f18ac31353db8d621b429ecc71325d14f5e37584eea7ab088c94f53d3840614929e8c0c3043a07728fbc20f024a47da9e7c3f1083d4f360cd86bd0a411a8638786a0a79703840718028a7931c3c9e153c78c9a4b6696c83b2a513089494453c58cda0c6a9e1c2210a9d4f061118552a64b0e2412b9324a77f054432a84d8a77b1e6c43053bb8eda1d829dcc6c322ed0c0e194814f0cae0c0a9dbd3b7228619f48f153b78cf21a048a353b58baa1b529d9c15d09e14ec632a8686824b04a4092820ea75f48dc9d6c04302814a56357852925294eae10c837b0e0a0cac1d753a98746063c10753a78a6e15429d2c18f06b94e8e53a8cd108f632d29d0c1910876148a9cfc241054d4d3613685f726994e762ff80f108ed4b9e07592e6a5fb0d9412b92fca737071c91b5399a6f647ba9cbc04b02894e561a383b127271e6c3d4535da6ba0f62963d2c705094e4691c8290a71f188c324528f830a14ac947538d840a4b3c1ae53698d664da29c5c041018d4e069c08195059d4e26029823ea7031c8c9c082d0a70f172c1375385826608440d853838d5e1b42981d303036d4e063158520a6ff010c042537d82aa0c4a397c2bd0e5d4dee08f82cea6f30574277537790821e129bac3010f2e1b9a0fbc25703ed4dce1e883cf0a3d4da612b928726d20d1a9b8c43d0332148a9b6c43526d94dbe31f813b205d4db637486ed0a46081423a536ba5fe06ca9b4c79b0f094d9e3a38758a6cb4bfc3675363808e031a9b0c2050a454d7e4118560a6bb16dc9adc8230f6d4d661109320a6af010c4358028a6ab45d47f584c922994d4e0229216a6a31d1c9a7c7ab07654d362e68474a6971d3c0d95349823e4d1e0218144a68b064429b81dca68715942ba8648a6831bcc309533f826a06ba99ec2210a764c8299dc3b103664ce63aa87aea61f4c3c1ed533780da107a0c5c18b031a30ca99ac0bf24754c8e0c19322a667062c0c68028a6470dd4991533183220772997c621256d4cb639e88348c4f189c37e532b8bda0a42994c21f25514c9e4118766a5eb0e0497a532583064c8e3588346a6431c4c2a8531f8b2a485298ec70526370ec4368931990821ea298bc257068d4bae0c892eaa62b020c93c5313904620ba988c049242d4c3e3b687bea61b0ebc3a48178a617480c18c53098d7a1492983c13502e9) (q (ReplayFast.packedGroup 6 0x156c92d47718ee21c7293fc28105c20bbc7508ec505aa0cf41a4927f1d25497e18282d2801700ac00882e105de0ba492f90f922fe451418282d520f20d2402990bd001608c2987c28105c60bc47e48fef05aa0cf41a48fb924ff1704118927f2541497e17082d321f1495633793b29c5b1024208805f0849387e01b80311cb130be0238c2f028d383e7078d549c2348641ed4e0f85be4fe46ac4e0d8ee21d9a705c03f07ad37ce38483af1baf36f43434d73a7f235ca248c2152675046608c84909aef164c01f82308c37164c01f925f07b5124630d84909ae7096c6b98d769b7350c440f4d779b720b846bb4d7384b635ca6e9c16900e935ce16f82ef1ae537262e085e09b7f1a643234dbd8f6221326d7c33b0ce616da6d4c4512829369e3848687109a1ec41d94da38e120eca6c8c3a30742500a6c1c12127f935d6905823c84b7510c3b7825b1b1a0bcc6008e449ae3004400f80ca9ac317042ee4d478082021469fc017019534f6008801f019134d60088c2f803e033a613c329066230ba600c3a3074a500240bc2f31bad1dbe1d283a326f51856029807484b70e8c1d2937b0ede50241d183a504b6360c6a78615096250046ca46f5846601b41294615878600142cf83a507421854699805310921ed43db920b104608fc95183230ce60cec6ba4615807e00142cf83db0f6e208c37a425b8ede00fc1e180050b3e50241d183a5074e0bcc16782d1003e18542ba862304e236cc71684b3261e08c41ed87b50ec6096412d8c008edf0aec1d183a526f6375c1798d7a8deb16d430183a70742041c15c42c5850208c2002c005184e35c4a1e8dc8800b309c6b883a5074e1bd46e1800500da0174125856d1c1a0b142e08d46858b1dbc6138d71284a4c4c69a40058dea109c1628005050209dc6b040058dea0b140028dc30ede16246b8942504621d9c41192611a7a1d9c411876b0e761dbc2c48d71284a18349308daf102e369a162cdc3184e0b146b8844f1a7e09dc6a3d43d1b4534fe002876f0b1208c46c88df31a751bd66138d71284a1bd469ad43d1b791bd6613876f0b1235c4930882124521bd498985bf287a36fa37ac76f0b3a35c413b86f5284236a4698c0551c1d309e3b785891a7e34c470582310ece208c9308d35058a351c2278d711ba6309a705cd35058a351c2278d311a7e1dbc2c48d71284a38447058d5f8c1a16fc6a9c5dd286a20d26a3cd471a6234fc3b7858904621d9c41192611a6234fc3b785891ae2093c118876b0e761ccca128d3d1abe157c07e800700e5351e6988d3f0ede16246b894251ad238441278d531a8d36be3b785891ae25094a2a8d5e9aa7015438dc0fd0e3534c66b894211a62354c13a82811b5d354e6b894211aa609dc6b44d318ede34d46988d71284234fc2c482c5284a1bec37783a70742113c30982b901ea374c13b8da70b3a01543068de180e64abc2da4dd38ede16246b894251c22374c70f859d00aa118c91483f69a630b146b88de11a62113c37a8c269bc335c4a1082751bc11fde3ae87f7277d376634085b69a6b34fc6b88d351bb250dc6f9c76f1ae250946f9859d0b120154a1382309bb334d469f876f0b1208c46c8c76f0b12506269acd71049e34fc92a8d7128421dbc2c483d91b2234d413b8d469b231efc3b68d7128421dbc2c494251bb2369c13b8d90a4ab35c4a108da504ee380a698cd71049e34c269fcd71049e00160188037007e1dbc1628d71284a34ec6988d3d1a8e113c0028d3e9c1f118c1fb476f9ae2093c7208d710ede09dca2c476f9a8a516c3b7943b1bfd1dbe3f3876f28b635c4a128e0f1a8a00c4162844f1c36118ca298dab012209dc92a842ea8b71634720476f8ede3902a2cd4211b55515e231808d085d1dbe6b28d450502515c70d808d0ede0a042c680310461515e6b282810b1a35140188dc31b5608c4045876ea4371cec2af47e78b8216fc6d58dc31c35001623180050fce486a9f6c6fb0dde4fb26b0cd531b863582a2ac59d0b69514ea108d70a627160c2ce860d0b6a4c4c2ee54518fce10baa27c77b0e76366a926c0550b3a4932a26c6212569512e0e780cea89330a41948c70a88f15d41384df5811602346d28dc31be9511601983db24b201ca5cfc32906622e7aa10c3a3074a0e9c292c26b284209a2162c525058a510e2c485931bfd0b1629282c51ae151063ca8758a87f05449d89433909605d2a16c05500e9002e045800aa857003400c81449b6f19cc32342c5858a50f417182eb049a36da9f7c82327dd0b1616283a3074e375ca1e8dc9007e50b42b69433046209dca155433a866093c69b542d807e0e8c1d283a70496005c02e8d37286608c413b942ca87b0e8c1d283a71c0f0b44167856f0032092a6ebc3a3074a381ca008dba858b0b1412682d91bad50ee01f82310ed650e63de88189afb022c05842c59afa0b14a1bc24f1a750b161628c27849e351a162c2c5184e093c69f4e15904616d2613cdc3007e093c70a8d348ec3506411842c5807e0f0c61384270b7e1bd41628761286b1db41184c27a84a0e941d385990b3a092c02e8d3c8deb1bd41d186fb074a0e9c706856d0b9e092c00b8268858b0e8c1d282c50582309a706c3a3074e09dc1358de1849e34d26bed42507460e847068df31c2200fc1ec87bf0eda08c417082df050235f46f094031abd) (ReplayFast.packedGroup 6 0x18e45f8551f839e04fca8ec01f018d4c0e0998211260502de09b8b3a816702dc00180b2aa3700cc0399519a4b22062a8bc18f06b554562288830aa2706ac41c55118f7a53825d7c639065a44325d4cba906f60d8c5d74ba997520dbc5e0550f812e032aa86c1d1185d542e5ee8bad06d22ecaa84c0170109541e31f863b17f95416183812305a5065e1ae93a5032e033aa81c053284e5406a4c8072a9ff010406554fd80be1032a7dd41b07b153e690582f7047553de40d88450d0d53d604f826c85470a8c135458f8786163a9aec58726b94f1e10d93c6a87f13e4a1f42cb8af60b2a707c25b1c1d0f2601b83c8a76b1c0c9da528584424a129b7c52f26dd53ce083938a858b00dc16254198b3e5062930c58324c149be2c1926ea8630e7ca1852818a564a02a76c59329d9537613d94dca9930564a6454f186fa4b72a77c0310a15387e01f8e1ea74f08849d353a18a724e8297ac21525e94d161109344a5d714e4975484987862122a76c03f07b153aea7594ed12e20d9c47854ed86d20e0446a54eb92b2264c1ba88d8a9d308ac11494e7871e53961cb94e3831e0d7aa70c5871031537e024844f2555537604585c104bd536e28a8448a9b3074c0a354d7887203ac23953798cde4de2a6ac6570601534e29b9358a9a308842a654cf80ce102aa66c5c50895532e031820ea993091c18c54c785de0b7c7e354c5828a0762a61c21d01c6083a815c4c3099240aaa60d4c105c60b8480654c19f8a0bcc87154bfa97e43e41798fc8a97f0b8c1709032a97b189c16a54bb81ce083a45ec21902e922ee45d88bd0afd52e610a821b0432286a5c7ca9d026e2e3a5b0cb61027604cc5714b61952204dc5b054b7857a0bd2a5ac5f70afd4db629a843526da15440fd81ff0a461bcc23a54b3844a1c5c2a754b1812e09baa57c21f077d52b62ca8d98a957128c68954a9839e4af2a53c349062d4fbe1ed93ef0f6d52961a48394a947073c9b154a1839e050aa4fc7b9293b498c2ec549b83a2050aa4cd20b0e59525e0238144a92b014c2db92210479524e04b826ca9231cd43e5548f809248529afd35f0b695236a4283d4a9170caca44c1750e920ebaa43c01f001e0502a42d35b2545520e31d8d1ca903014c42a547f85720934153547d88c651ba92dc58324b551ee2cf85b4a8f30ed41cb54779a824efa398c731015d51d601b82308233143408c54738c4651c608f82d48e631cc4039546f80ae16841fb54158ace48aa390c7210fa25052a36c0a30b9a112aa35c62305a951a600b80c6a8cf15949155465a6321b32a31c349071d51861a4838ca8bf047c0a2545d8c46192a3a1c0df265504f63a1813c8ff71fec3db539181be17b49c847318e721cc2397c6b3277a1cbaa2dc70b0759516698c86cea8a7176c03c543d8f7e1cd43da9229249950de35e819b06b94c6e38286af26354bc603492f0a84b1c34352541ba6b616d2a0cc5871bb14cee09292b4a5df07ec97753278e1e4ba2987c057047949fe3cd8344a4bf09d4748525d85c60bcc7345213811a16fca0d51b38aea09ba7bfc73b24b93dee1a492a69e0f1c3434e87c18dee184a1e4c28107911df61da838e8e37141c94f455f8cf213f2285c5890461124e389861287f3173422443c98b064984005d327046100260248045009600ac008800f001a16042b3859507ca0f8c6508009096a002c778927f1cc5002e006800f002200ac00484b500160f247ca84b50b0215941fc82310ece208c2b1933b07f208c43b292290ed61ccc3b38823249a3dec20784d10ed2498c3f281150926142c224926f1efd0fe613b827f1e6e3da4137834905c23d221e4c00d001e00440158009096a15942c083c90abe08c43b587330e7603f403c8073000e0fe22afc00f04fa09d48c090bf04de0d2417090fa87f304d403780ac8793003400780110056002425484b5001604542c0856307920a0411887650ece48a4411871b0abe167402a93b307f21c6433984d1011a14248e1455f80560a04118876924c61dac3f0800d24de46cc20680fd0abd1c6e0158581050208c43b587e101fa159400784470abf1184909400b822a159c2c083c923c63e4c77782810015146604680b08013159c2c08009206240cc9878f08822f0f2408b80890e3100261e480091cf239ec72686170ef900262b385650b02158c28c87c10012160414082310ed61cec38d80070abd1c6e140871a801340d480a86171e0e112422387650ed6142c23092290fca1ccca04900b081e134424980fd001201ca3e0c7c1206a50642ac8f01206a3c1c3b388230eca482c92f93fd05ee0b4a92fd0350b6e3e9c33d925f1fbd50667838765245a185c04683c90ec61674805840d08c210ba783d4251e030b8c7e547c1811a0a043e045198aca16042b18f0b1e1a129ca0c84ad1e0a1d943b587690ece3c1c914873324c6208c28c924d1dfd146690594371a9e103420784e324de3c04224851908d6151c107543784ee3bd41368287052a50d677994278b3e014c11e54198ace160417882e304623bec77b827728323bd2a12c23104fa09d47f88fbb28330d2416a5415811a16fc217477d8ace160417182f105d639a47368e6b05a60b54182833d06923994733859f0b821df495054098b3a01541fb4d318b3a34c2950c5c104f64a829fec59f27114ece2ce85b6a677)))) (q (q (ReplayFast.packedGroup 6 0x59f60fe8209021959ee10c8215152510761e683cb0839595e35781850a5a14425a8c6f30326595c1af4a9d96a20c9454e47a38432085454e47938f2653523cbc39b0cae0c8c15e86e70f2e1e8cb3cd4d52cef07ac1a246899b7a1a22b3acdbd2a7159ce29e8550a913015c11f52e18a5e4b8293fc4f929111e4e93f8792ace34b0c2bf436d86da0dbc5b352ff870e4bfab37c6390e02086c19693e12cdb36f49d855c7ab8e54e251dc219042228eab35cfcf05c24302b15d657005141c637d962b20e2092ab34c1370c7e1332b33c32f15b95996095849e94cb5994532832f14495996195832d14691b0640d86c10d0555deabb8552aa8f195c1939546a85f01040424a5f94be50bc198832914b1297e5328a35064a297ab31c1fb0aa154a610881332a51598611085528bb7176c03a565f87fe01aaa0ec00d283959760fe8318acb714740ce40b18e7602c2b2cc3812a852a3e5488327151d595e37d958b8246562a1d7c70b075d595638483ae85ff053c17f56538b461042b28c62305a556860738472971f56845c755478e12551ab27c6551bad312e569832715cd30c66258c30ac570194b15564da3460b8c86d564b89f613e465c4af195de2bc427a8af6ac93168c204563d8ac658f2b23c01b002e0034123920300d559163848219287d5686ad0813b1631590ea6482ca8d1b50143464b5986c60de41bd8b58a9130544a4456418e121c2c668563f823e47a2b1ec5650c012ebe1bd8baeabfb15c4afe562b8df61bcc376962aac770254049820eac73012406356378df65874ae2834eac6b003400780f2ac67049c1a582ceac63018c206562f8b8e09b2b16c09f041d58ae95c824aac5306e406756278afa127ab12c00d002e033ab0ac3292c29588e1989622ac1358243a2562389f65812b10c4870fd54bfe357852d030a4bfab0fc3d1279a2832b0ec5c704d5586e3fa87aeac33054432a95df89f60cbcaef5433a8661a2ab0ac7012c29585e0998137169d585610884fb026a18dcb01530784224c1ab09c41908a90b960a7865705c95846115831aac1f0de49474e2d9c5a106ab06c215070220f4b05cdbd2bd158260c28726ac0f15bc2ba8600aacb0844ab283aeac0b04d410c83810a5e20f4ab2c7ab0f5e1d1c3aa9564a5ff06c497f92a4ac07053c32b95aeac0307f427655ff8c8a47baa7ac35929ea0d6a6ebc331275618e46eb55bd8a5e56f2afec5770c0157ee28393c0abf3080c1af55f7890a4efaafac22704560c52af9c5c729255596ab281748fd713ec9df84cd0fd61fc2af8c8530d9d57be2a092810d5e57b640188608c3300c430c94eea96b17eca5a55eb96820e045fd55e98e0218dc34355e78a764ba2af2c32b2911578e1c38b32abc32f3c55384fb178d522610c9488abbf04dc31d95aeabbb090419b957ea91304cc1bc948889cf00bc2b084e700e5056e27684e902b61032aedcbb1064a2e82a02c3d1079a13a25cfcb9f2809576611583d10c5a15faaebc917123215faaeac1c1019d574e05b8aad02762a2a346d20509dd1a2634686d90d115746006824aab9f0da435895cd8c6e1b3aae5c0f3041d572631f813b0999571e36e92a4a98b13bca6284e8ab8b026c13655c399aa18ec66055c18c7633daadfc6af030a56f636792ff036156ee0a8930cab731e6c3ad55b780da4f3aadac1ab1082568e31c95a2ab670cb41978aa4ab6304d40da55afa8661a1a397c53f0e5d56b6280929eab57057418d55a9826604dc5c640b7826602da397c39d0e5d569e19a869eab4b01549f99491a92201caad1c6cd0dba1a1aa99d533261d56860998b8eab3f07ec290559d890e1362acdccd109f632f2625c331064a312aa62c157093d063600f818d29895666101831aab2f053ca6a471d89ce1c72acac7491179564e32a84daab2303b420f552580aa5494a2a558fa46e057aac6c353041d514e0189452a6cf4d9c0ba558b824e083aac4c0e7012a0264a5d954108e5561e36486c5228156160cd8193093d560e01894ef00aa1862425c17910961a1aac0c82124164c3aabfc15d063155f628186a49aeb35d43b2557b80320212abcc031006e39823b0c03f0ec14c3e2d0930eaaef07f4277557583fa154aab9cfa305c2411aab8d02505c243baa9fc1272a7d55bea4c9426aadb08541c0883caad7200c3d45569806e3dfc6be40b3806e3dfc05955679cf20b8474f5543830a4dac9c14e7f85c239fa92ed25d1cf60b84750417b82f639da0dbd5430a4506d60da81e3036d3a7601d823082f70b8474e417782f607940bb556583d606c2ab1c2e31e8d55865758c65066232a2aafc1d5072d5576384930d84324c32aadc453242d54d604a9534aab3075422a555799c6175467355558baa3202aa9c5d5195555460cd835eaa9f014ca8d554d8b3e509caa5d2210b695526283833a86071c2410c8302aa8f0ebc6de868aaa8b18ec09b84fb2051520e31c9482aa87066c0c88394aa83019c271840eaa7f0d2c16a42e58e8e1e540d594d502ea0b94343553d8e5a01caa9dcfff205640caa9cc7010c721a1aa9bc657029e219aa34c00d28d154d60df80c6aa3f011ca8f55338ee61f2438f553182662cd2a97c4f925ed54b629d8396aa13003ca84430386064f741d7552b864e2a8aa94c17503d606b2a93c1d5019954969578072aa4719ec8ee552197e6) (ReplayFast.packedGroup 6 0x33ec68983fb0a02106a6a6c4b107b6486424646179c7a35ac7108da91c51123629f85410c2e1232697c09900512e2604b802884c32e241308ddc9a1f024c04c84749713343c5c44d218a8614fc2df842a97132e247234d0f9a1e09346d04d0f9c8e1f84414859f24b6392a1f9c5430a820fca130c26105d2365a686c4dd19711d86046842c84c3391c1308e230ec21f645c4c5431c961eee306847c8ec3150c29f922d085616fc725426184c238240258b891c961d843b382c50f7635ba5c4c2611c12012c2a1853f1c7e392c5c493ab2456159c723860d08fa1f649148d0d1c6e34bc67092bb094638ba686c5410832104c6a693f31c2d33f609080289713348421a8b88990f0f2c1ef96709713392c71f82611c12012c723860d1a5e13cc944812d0dca150c0f481f50db62e249ac8eeb190e2c3c3878d0d066256ba5c4d2070282047429086e90de6184c5c48cfd0a5e343a697c54b29a2153437492072b3d348671f82611c12012c29f85411a4238dc2a594d10a9a1bac90381fd1c5e13b4a554d2184c238242278e4b0096150c29f85411c8e18346908d011a0e140499e921d27bd348672582611c12391c306844f0a7e150421c8d2f1be23482697ce4b04c23824723860d1ade012c1e58d2f0a024854b8a856b1a9a5c2c2358407005202140859236ae1714fcb858ccaae2f1c4c2a557158a7e03f466593d914e15c4e65396fd993e37c638988648ec3150c3ed847d0c1a391a1fac7dd104909861fa8d4d0b261d846f880f501fa09846b751ff808e1eea6f8c5431be10fd6021854329da1ed43db922910461f6c23f80f507ea1504042824f04a2391c6d08ddd0e3e506470b84171c6d0fd62a18541009e017c1fa8e169be353b4b7e847e9b6b150c8ff47bb83a23caa130c593006614fc1ec87bb1022547c6f8838304e60e146da8533257a074471f4187a43e023c13081870e315c4634085ba886316fc218570f805a01cab86c3a50cca1bf21fcc0a307f15c0e0349702ae171c4c2f9855103fe11dab84c0130042032ab83d1eb04955c1617982e31f855c0e2d5840cae0319ac277538786a24e1aae1c62705a132feae1863f0c7232fa312c6290c4a1bf2b7fcce70c7233928ffd4ed2dfa11f21a3d1ff068d5bf63ee87b8adf7187c30e86fcacdb086c384966d07655be61098389015206ca365c6af0a521b2ab7bc21b2deb0dfc1d8523d81be48f2b79c1b12de31d3c3d483aa8cbf198432f857eaddf17a442156eda25a44ec2589112add7195427c868aadd30fec43196e7841211dab72c1510caa1c241d987ab0e8e1fcc0d588bd277e12d4343559382a213e4ac956dd857203c42ff96dc8e931d24b45450f87f64e7203cc5ed073e14fc3d587af0f4e1fcca18881b0a1e136203bc66309dd000603c800100ed5b8e38785070a95056e2b1856702b6531424f801908195b862d386fca7bf116c2258565242a117a1b1d3df06c55b7e11382a6adbb1f34b6dd2a7054d5b66031840aadaf086c1d8436398e60d8c62d56d58a52121c8e856d38dd63baa7d8d00104ee3ec297cc21b25f203fab68c3cf07961152b5dd6bb23555b3e29d94d0ad9b5b345d8837b17a15b361bb838518e55b2e481890500515b2635881e6acef084c1c480a92a854eae02592168f270dec3829459275507960f281e30f254e563d587a70f2a1e64b3b83008f0b093418d41e786ca095c38585e90f0a0a440f381ed27291e163c287830f361e9c1a381e325b55b1e3878552ad2f0f34b4b4a3b842e28eaaeec6652bb9565e19495968547171c15142c58b1a0b12afdc70f2bf555fe337957ea7431ae49d051f7879a47dab4bc5a30afd4aaeb6296969e5711449554a05850209dc79549fd93fa281424389eead8b09fcb62569597665a5459b56afad5e3e42b62c28104ee3ca29bcc3fb26f15b0e4289067097e1294810417982f21d241d556c1896a3daab5dd1d3096640ca797cf2f2d755ae6b5c968aad7f09dc849508d8b7e17048465565826a5592b5ecf5b04ea4252728c2811ca15aee85982751f115ae641f967e9a870394086477b8122350a058c0b10ef53f5e7e88fe109623f5ab5bc58923c55ad62c4858d0b2646a2772cee5099212cc8994ee5a23612d48884ec79d8e39bc73884b11cf53b1e76384c909663b92763cecf096a3b1ab59c58929015a7e1b3969ead6317dc3bb95a09ca309dc7284acd864e2b32b57c2752175497e92f8e609e5f09dc79740d188d20342b56d0a704e64542b55c27322e55aa6b5391a1235a129c8cc56a7ad4e129425e91d4ad4f477425891ccac5708acb1556658c5a5992b52c03b1cdd46268c4946f20d95a8e13b8e86ad4309dc8444bab99422bac27d8ca896ab2d545ad8bb106e231325cfcb9f15492d565aa837d06ce2eaa5aacb3506ca2d52b4fc183092130b61948c2caa572e7ca958ab4ad3b0a048a14a9d8652580a547ca8f15395a6e306969985023d92b4bcf6704ea4282b4ac36706fa2eb2344c7090d120ecab49c58d29012a3e1988a8e95a70c9c1988ad2ad23004c01080ceac97095c3a14cc784460432578caf12c9632fc27b8cc6ad1f406c2588ffcad1b164caa7568b8e160ecab44c5930ec15a1e193833115955a1610c8172ad07089c1295681844649e299fc211267d544ea898610907720ec308567f8e161842ab4c2752ad1)) (q (ReplayFast.packedGroup 6 0x123467d4d49897a3802686c0832cf9340621b857e8fbb389c25884b50fb9330e23884730dee08242784cb988e211cc37993608f9f066c98447c38a82330c3e185071a1a32e431f82608f87330c130853f0a821f3c66182610a821f0c9b68d008f87150c2a087c29a1b15046644d0199d633b431b8cde891b150c29f848c998709842808503197d1ad635a86b90afd32be2a085430a0e32ba407c3310dca07a40fa86db28651ff607384768fbb38046c787d9809648523e7cd230c76344a3e1ccf91a0618dc6824761a46e47a230bc53f0a82330a2afccbb199e18dc6664533802600940a044fd99ba18dc66d448d9a1218dc685442d8a8a1bf2215c60d1aad0fce3ed847c8007098400185851ab50f563068db4800709842c2855f0856381427e8e3507aa130c26484b11c7a364c714842d09ba384c1f9922900061ed471083d90072185a216c121093614546c1845887ab161470284fd1c6a0f543da92290fca0fcc2468e131c52137421685351b5110b629f85411a25000e2a1853f000510ae2158d6b0ec214cc71a843104c2150c2a08d9f1a9203f423f87d924521f949f9848d1c2638a42098d0c885714cc71a84310a82012421587cf0f86367c90a8d4908264fcc709442b8abe114c22785331c6a38842168db10a8614fc21585bd0a8614fc2a094b129264b8c3e68d010a0232c23b0c5331c6a157c21885430a7e15043b08d6b0092113c90a8e210826384c1f987c50fa210ac21685bd1b621ecc6ce9493050e54ca3b0c4310a6638d46cf8d490abe09842a180fd08fe1f64914922d07e61d847098e210826113490a8e3d0096131c6c945338abe10c413085430a6612e471e8453089a35ac71087610f9e1f0c3ed83f308fe353470945338abe10c413085430a7e14cc3fc87fd245248b43ee880f07e611fc70980f51a9a35ac024844f08a6388471e842d0a6236c40cf85e29a9b03f4a0f8d4899d31c3c2a547d39b16130471847bb8972131c6c4455f8abe10c413092d70fa5157e13085850a7e1504702855f007213f46788d4d07b238d47108e290f6a1eec9148e3d07e6145470984dd19d1157e70282610b0a157c01f8d4c8abf35ac2c28e2909fa38d43dd8e3d1c1213242af47bb8b0a13f429f852709860f543fd87bb092a338230bc4271c5238f430b85150aea4aec6b78d9299e300e43b0925307b110b62a1853f0859155e2f9928c8867041c6a344318b2e098421885810866155c678860d1aae0b8c17882f31ac6537c0e881d51af1358e6e08de31b020754b1f4cf18c1a355c6788e1905e20bcc6f28d8b039e537a6adc60d0a8611f43ed87e1105e20a42dd85b50c7215642ec4d578a8634846a8c47d0fb61f3a678c60d0a861b0c23e87db0fc220bc4149274905b1c3430948278e1a2056331869c9023156c2d947ff8832485a3f1c7c50fbf1f7423e47c78ffe209a2abc4330ace16043e38e350fbe155a3e3c6790f8e1ffc41382f31b260b8c17585b71b96376c2cf91fd060a36722abc5430a7e155c3f18d932622114c71e84c719764db4656455787be385c2ab47e38092050408f82e31b951f7e21982f31b26073c1788dee8fa70bcc6c947c78a6612e425384c11c7a38a42afcd831b25155e2a084190826352470980312b4914ce2a0855e8867159c2c0855708661834299853f0f8e14ec29b8ca48f8f35ac0cf8e3d0f8e14fc3b2876b2452204c1f985311c26131c25c84ad1b2638d495b8e288f8f00dc1788def05e60b8c6c98dcb023e0b541a48db104ea08c2299c4330c1a35ac2ab819f0a8614fc2998e1307e61f1c3e288110fba11fc07e8d49102a106471e8e35097214c2299c4330c1a35ac01b8557033e10546a480fd0a8611fc3f187350e7a5c3c00380ae8867155c2c085430a6611f43ec87e1245220a41f984331c26104c71a86790b7510ce2a1847d0fbe20440cf87d308660bc41798d5b03a6354240ac2f11bde0bcc0e98d928a671b142ab819f0b02150c29f847d0a761f7c40887d31c7a14cc31f85308fa714fc2198d630d8614ca362c5432e25155e2ab86c500960bcc6a846c585e635441718147023e355a2abc58108660bcc1718d930fa6372a219c5430c1a0a0423e87db0fc220bc41485dd0aae156431c85b28863165c13084311ace10cc36282f305c6363c6e387d380964832362ce430d8a1f4c71d480d882a485a3e9c2f305e2363c0e98de88d8b0a043618bdc8867359c721853f0866067c29d8e3b0d8614cc40a876d058910ce17981431b1d10c62cb8e430b0209842a1853f009210c4229844f1c7638743618d210fa61f3c91688110fb620b4299847f2486067c07a82770bc636b2218c5970092390c130853f0866067c3628e3b0d86203429980870132202c70e922d08611b1629f81d51bd21b1429b8cf0901b150c29f86c30a6620343ed927b08fd10ce2cb80491c86150c29f80cf010e026470e85bf08661f3c3ed8e1708fd38be20b937e9c4718347004e1781ea0332704c7fb0a023282216c0910859377604c80ca8f771ed43db92290fb60fcc3dd8e3d1c52384c2618e3509ba12646d4c5430a821fec22a843519f11eee2a187ba8ff7150466f40038f8a48a43e887b5085a000c1ec44fd8a8212f433c83d50ff613f26d0c50124f91d862a1853f0ec118ce31987629b2f07449b14d6f8992150c29f85411976) (q (ReplayFast.packedGroup 6 0x1fec277845f10c632b465b8c67196a588c5764863884a100c3e1480f80ee000c31786e10a8607c40f486db101d212e372800324fa01dc31786e10a8607c40f486db0a9a203e29a87fa8dcb2c2c03b85430dca218c2a646e5800601dc2a18b0b16d61094036927d16be15045c2862f0dca07a40fa86db03f62a5c407924113ce2a3c5c5884b09f62e0a407c541161601dc2a18b85092e203c431c53516ed203e0cc80770a862c2c5b5841b084a017c2b585690a961ba45bb85230f86117a30ed27d00ee000c31786e10a8607c40f486db0a82218a0cccb0b24fa01dc00186e10a8607c40f486db0a82066430e8c83101e2e12585c53729a1203e6828cf90c5e203a30ec0030c3a188430f927d00ee18bc370854303e207a436d84ed0406148429b85350fbb1fec5bb41998db607a40f885430dc2000c03b819924fa18bc321870f0a9614d43fd87dc90c733e46418d05101f10fc58547fb98ea337457d843f19ad1f7611080770a862dda3e9c5210dd2152a0ccd6c70c8506560cc81948f87010469747bb87aa1b323a7d36b0d9d10c6198838108625194b2a46c5acca4902350c251084910c6001862f0dca07a436d860d0861185e111854c8bef1b3c98c965480ef01dc387840489fb104c130407780ee13f22afd36d197501de2af855303fa07fc96f80770a7e32ec9b68ca08abf140403b853f19764db470444fd80ee14fc2a08d130ff601de03b867308091106193960c8857066c35e835a87ab217c3d883b080ef01dc29f85410856110493e854b2cc20f543a78d2487ab149c03b854126da325457f8077000618bc37081f103d21b6c2a083d50f262d8a1eac62f07aa0e041c48bb8888314fc2a085071a9a348a215c077088210aa234c2010aa111069b68541194510fe1c083d48857185c03bc07703fe10ac2a94431876636f4342407780ee10ae28184058c8e000a1eac52f26ca4b82130c59507cd082e128968080ef000c03b820b0dee0984310957509d9098637b85f7000653141fd846904c2165490a80132d2d09862f9853f04c20f547118cca841701dc001847508ee082c1fd840508560984309966124fa14fc5798c6d16de332c66781350c1a588c6c78ccd2576279a215c3cf0b2a48541f380131a0109867028e35097e12946c992bb1c51082eb7d8621041501de03b8475086a11dc1fd826108ee10141fd8475087e10d41e780030862265c2bf87bb0417187410584ec84c3000c2ca861304c210ac6fd8e010c1a152c28a8af513ce566a215c0030b2a0984362860d0a9638cc28a84a51c4d09867028e35094a12dc71485151c7901de1308077085610c628a854a80ef000c13086210dee50142fb85fb00ee15fa215c0030b2a10c41ea8df7085638021eac4411a420f5470e4441a45a1ed4a764431800616542c08e211c0a38d425f84b719e2364c71e8d831ad5098637b86a10abd01deaba86f710c64db44cb400384c210c400187c300ee11042a5853509fa352440744fd89fa1f0c2208553040207fc0fe80770a9614d45c88431138226fc3ee87bb0dee52d424a84ec8f771ad437e84750cce10fc2bf44fd80ee1f0c220854b0a6a150c66b87c3088201dc2a58535172209842a1881509f911065c880770f86000c21882610a861bac37494050f76340c6ab94d10a9a07ec0fe85230a424b0c27784950806356c58e84410a661f4a6adc9d10afe10ec66b4d5780ee1eec2a1853519ae01dc29a87bb0e1e09842a184fc9a071f0c3dd800304c2150c681880f1959340e3e187bb000610c41308543242a012c3e98cac8f771f0c5c887bb19db1bb437596e88fbb15bc2b984050fb91eee218807726da098400187c317221bb465087bb08e20fec1f3880e972301dc2a18541172233b43878d031a9b4db46754ced80ee1f0c2a585350a82337c3e180770a9614d4b30927d19da07c40f4854118f22dec57f838125ea4ce49704d49a5ae1f4a676c7c300ee152c29a8c958a8233b25c8c261172218dc03b85430a8234149b68cec8f771eec58e4b918a86150467c80770ff74db43fd47d39c6613046c747bb886a48ac02587bb0fa614545c884c1096a38925c8cd89094e36120cac1950051110624b84950a2a15fc220802900961eec3e94b1d963a12f425c84a71bfa14546fc4b1d9bf612c42618e250a2a38c2407cd491c651f76a5a847108ee10fc10497010afd1a86379846927a613b22afc4eb09d2082437b8476891b087493c40778f8614fc2a08077101e349203bc6a10f86000c21882610abe01dc4f3848d07f61f724f3d6c70cc658022afc7c30d4209844f384ed09d207f4b63853f1a9a0fec2af49e78f86150c29f86eb0dee154c0ff89e708ea33ea4f3c7c30d421bac2a981fd09d60f342a596610cd6198c333843104c214fc6a6853d13ce3402350c53f0a821a8469287c30a8214fc350880f84c21d3c3878d230c6e344a3a7d27d0a8214fc64a966117220e04407874f0f524bd2407c53f0a822c740f881e925c2344a350c7c31aae49f400182610a8614fc0f881e900ee0fec2728c8519f6353468596c70e1e1a84110854b161a0c745c38527026a0e04b794077a4fa150c29f8d5b03fa07fc11084ef00ee1bdc23b8cfb190a34245868b87026a13ec4074d5bad8e154c37586ed09de5b9c6a64d5784c214fc65d853f0c7e333a6a6c5430a7e) (ReplayFast.packedGroup 6 0x580a413c505104d376e88d82e9200537667f882f3230137461788d028a371bf428d8d129b97169c33794129b8f0da49ed40a18142112a6e0c5a70cc6504a6dec2232d8d36ee81482e31f8d36d6186958c9b6356a409d8a9a9b5b0744a684da9825649026bcc70f2cc1055e0ab8d789b4b188424f4d9d8dee1bb43524d938ece156470a4d91aa4647625cec7111739363e9aa8d8f1fc612f47f94d8f897e13048a94d8ba222129c88d4d89a00612e47fe4d8588fe3e042588f8a9b0709b41348d818b960d6a6bfc03907b12e26114805f079a01045c44d7b800e097a6bcc66309d935d6375831a9adf00f41ec4d6b81ce03842234d678b0e167ca7d4ae395322b8a6b1c85724ad35762f996528013485c00483e69ab71c3c28193c09aaf19bcad54d4da90a53826a4d44f254134ee2cf8dd89a5f16ac12692570495349695785b69a47172428b84489a43028c2e6826c9a27189424f4d0b8b2a192a684c515093d341e17182f105e63f02681cd0305c20bbc86c4d039fe60b7c7e64d01829e5104acb4cfd86ce4b7213cc2790bc248449494b598a5a550a5a9c5650aea192a1b6cb5906da2d4a67dc45325ad33e615e90c099e3189c16b4ceb82ba19bc120831a99bb48dc0a24cd986b61adc32545fb8446026494686ed0df617ecac493c0995f30c45934c95808633f2641c39d029e1d7258ac705030a14b42484ad98a0e49f254cca99163249f42838aee95332ab458d870119060ac45168ad91532175423d8afd16124db4642967716293216293928898c3161ca224c5f8ac615bc3254ad995b22c643888c5e95b32ab43398b1b0c8e18e41c28c85159e07941918ad9071631848864c8586662ab458d83850c721c0415882b3055228b458b8abf190a2b641c5928a990b175435882570d9a4ddc94341e586de0792641c2b3162d31861de8c5f9dd62bf25d6c269173f026cb164b9d866a2e5633286a497233f7c259911897173b947eb4b878bf6504a5c2d6ff0c7e57025c1d66524a92d8e20c935292f325ec4bc8028916722cc458802896bf0cb41958b0482ef05dc47ec21926a11e5e56f832118551cf6ac7820e837b09cc79a40af9616534405782210aa601fc375873d0dde06f45af82090f2d218e4318bdd06d22eb2431c37f06ca3182057cb0b29a214ec11085530dd601fc39e88630dde1bfc293927d27aa5b1c47e815d020e080c0a5806d01ea067c0eb8361015d1f4e3e98b9e815f2e0c0578b0d18ee2bf46708ce704324c6a057cb6318fe320463e8adf0baa13ec7c491a10b2602ba5b1cb6319e633bc5828cf70432175498d4b63ad0e0eb43d4884116c62c0c583863727692e0e5d98bdb17a62aa4a958b6389f64c3247ed40509da13bc02f88fd0252589c9994b5f89da2d7c2be92ba96bf5014276820f02424f2a591d70521c20b848014b1d8b26162488b4863a6a648ac20a856729891cf6041886288ff129425e8f84815f00e41ec87bf0f6e1cf43ed80af08fe021c0468461088a4702586d55717a52a5e54b84f509f62c8a54bcd1709f22c6a547ca8f152e33ac27b8b04952f13d427d8afe951f2bf466f84f919c928168ab846322c123f6081820e91f32ecc5ed83311551218e9ea94d10a7608842a986ef16165b1c431849b02060492431cca3195232845e18ca7194a13d4aa984872399212e11496de902f18e417a480f8e1a0cdc35247fba666075a161ca05214e09d47b8423d8ee208f215fd2a1243e1d94162425b8ff6096c01b8df5101e0afc00283a3074a4dec6dd82bd11f20b0c16c8dd104a237fc69d80530ee24ff212dc2bf07460e846ae825b1ae6501c6dd8da5067e500c6ef42bf857e1fee6bd82e1102d0afe425800507460e941d387fb172a23f411a88631bea00dc9bd8dbb057e1c643b294430461218e6ae825b1b76364416f8dde8ff70e8c1d087fb10c6377ca018d5c90c70a04701484b874a0e8c5ce880f8ff64fe46ef47fb84fe380a3f4c58d1afe0b123eec3a3074a0b3a3e9c3a92a551e76083942e8f2f48dc9a3478d81161c62370c0fd2ad107d6382832d107a1eacada87a88193113c02480c883e335d411841e586460af432b86b10e0218e4370878d108a214ca5b86850d9a160c0f2879d068a0d0c0f882770f2e18142cd81f48dcb088494f41f58076317c11841e58c721ac438082bd06461b8442986cd0d9e149c32b88450d0a54e4279939503ca20f43ca959729aa07d43cb860529665c5c57341e586460af40f246e18f221e64b3c46118d9a1b7c308461d8322088429b81da886314a44274405890e18fc29484cd109e20043f441e98db21b5c24384d90a22200c3f84199ac1205d2001c003080901de28092b48007000c03b8503195d000e0018199086210fc29a81e8887f16542a6854b03f61c3ca0587d283d3000c2188b0b24fa01dc31786e10a8607c40f486db0fb910c600180770dc2150c29f81f103d21b6c2188cd919f649f4642862f0a7610fc6854199a4fa01dc001862f0dc2150c29f81f103d21b6c0cc8c850862342c67d861d0a7610fe5c3843f1619187603b85430a7e3362218c54300ee14fc93e8c85000618bc37081e90db653442a58b0d170e1c3c3898d091a0e10c46854199a4fa01dc001862f0dc2150c0f881e90db606642b4856b0dca212c0fd81fd101e152c3e986eb0dd21c3c291861d092e))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc4e046cf90c2273c4e0870106ea18dc367885310be1e643d892f51c2e24b499289068e3b1c7403a49b5abda213a4bdc2192d15246638483312ac923be43083cd07a223ba455c707079a0f44455881f0caa195c71489c291df195432b89e4918b118c47748618af615a448c89cd08ae14d43218a0910c223144ff4457a7b2115a430c919139a4cf44f98995004e00540a088610a0226d2477c3cb079a40342588ff4918b24644e6933d11de27cc6fc89df090e25ec5028135118928161e683cf07a2403c231900492f724644e6933d12f524664e68e47140a286448c83891c8e286429a8a091c6a281450883cb079e24642ea8459014e2d6410888c49c8f5b444e6492387360e7c4914149a7620524a6a48738422085c4394e1d879a0f4432a8e1c9c873eac1718fbc9c7f0e2c4c14e3d876a3fca71dc3b5255538de31c89909c6b1c0c3808a109c47150429f89f8883b0e641cf841c9c430cc4ab648a7879e0f44453494f879a0f444a7925513ad1f561e683d102a2053c3ea4e1d8cae1f52708c3cd07a2195432b8e229b7317b46dc4e09842a1c2cb2c4dff87022c526c5cd8b097a12948994def81a637ba4cac9951bfe22bc27b89a49bff13cc4804995932a13cc48089a69aa745bc2529152940b23bc29d89cc895312a425f914a9167009c00e8023002a227429d88b2932b13cca0286eb079a0f44aba84ea9323425c13a8f5c836308540c281b0931b1abc38286ce856f0adcae5497f815212424bdc027002a050208cc03f0b2604624a3cd851ed9249e1408f5491b7251c1e583cd045a0b7c11782e1124e25fc46d8ffb200e25ec9f7902492ff0b840138015028a0f2c1e783d11ff6404480c90230a1a12ac4bf4927804e005449341199c2204624c4c6650629261670b89349307063c1ab497f879e0f444f493730a3a07ec374854e92f715ec2b4864b10c125de17882ef2051256e3e7853c928f15ec2b4864b004e00540a288611219249e0a28fea920b07fc2a9490187960f3420d480f806216346a9441d9c2e24a2028c41d004e007401183cb002a0f3402891831d9200c448096cb045e2414889880f06560cb4959919e920b0f341e89255134e0cdc19989b5035e22bc38482192c322692480c3cb0af6009c16990db05c610a48d148db804e0054a6c480f883a385c0d782b30562236c441448b839e031a1e0c665101d014620e890500a20acc0d78377079a0f3c6fc89a1140a266c389952d0a95014620e89b100a211e415589a108f6220a028c41d13620f041e683d1091649544d389050b2624a42f488db11060ac40d788af06ee1c2c10c815106560eaca4587a7026e1e0ca22805300a20a4a46dc0f524fa0ae2245c57b004e0054169848b028a0f448748fc709662692245c57b004e0b4c2b482e10916192c6dd448b92920af471882df05c6009c00a83cf07a210a48ba91c3239e1434a6c91d6885315ec2b4864a878315ec013856907820b4c74d82e30c963ba21e0c9011d56164c01f841d07823a6c17182e111b50f0620e83cd07a249544d383cf1dae3b7c769857b004e0f0418282d51d060cf402b8e310916121c1ed87b524521c64214946e92030f4476f841d0af6009c1e682d91d360b4c16a9255067a269c71884871349236e18e83cd07a2495419b8333134e26d40d79645115d22ae2f485e7125a11e44de487faa3201d22d0c5a1291121861e583d120ce468c402d0290966473a3eac95724aa28023cdc3cd079e56820d7c1af13291d5e27996c283ef0dcc0fb41af835e236c4bd84d78a765b420d7c7d51c2e249c1cf897b035e264471087010eae135c40288610f364c9448048058a7e150c4c4936d12fd135e26b82111155135e3ea83d1079e256c3e78989030a06bc4c887011c42385c493839f0eae14fc37384d70eba20144c295ef130520161e683d124aa251c0a788aa8fab0f3c1e886b11c111d5e70b8927079a0f3c2f285ed08e225fa26bce17124e0f341e780d901be38d443f41af92f606bc4c68e13130a260c3ab898909ae25dc43f47578e1e14d46ff44d7830a14fc1098e17124e03642f48703073e0f341e783d12502121caf7880510061d5c3ad878906ea135c943847b235e0e243ea41af92f6385c493839f07960f341e783d11bf225fc455854301be08444bb84570a4e14d44c48459130606140538135035e1d3440087272502053c70e4977abf625da6fcc3cd079e37e271ad5a112fd235e46b88f303ca234a70bc2ab1c2d38ce6838d02917f053c1ce93012709229e45f87cf114d38c61e783d112ba1f3c4d54e29a4aa252a713c5d527b5389617090f49c2f0aa470b4e2391a64954473475790121d5c97088aa9c430f341e886570caa38764a392551309385e1568e1688af4cf401183cb002a0f3c06384569c3304ec31f95bc9c2f21fc23c897f08f6263270ac5371bf9384e3318503280911e62ff84789c13256c35787cf131111e61e683cf01e211e2702c20303fa076a701d1cb233a12c48eb4e019c0245e413b909c9c0309cc13f90b69bff598c9b94dfd83224dca6fdc3cd079e17942f3847913a537e62f984709bdf0f341e780d901b637ba6fbc3cd07a2053c0a889e49beb03c491849e592a249544f24def93a648c449a4de9855a09b26f2cfe71fda14347f44de38d5e4a043808637100257c26efc63709f6) (ReplayFast.packedGroup 6 0x7a44fb89c10006135c47289a507a20f3c07289690f9e27a40c286af10c21c0447789c1132a0f2c1e688b91bee084415789d3086224d470b838106624cdcaae4431873e36e2157c2111bee0f341e7847908e624d4069839f10cd07a62bd85690c862184218845708ca0abc29387f70e96144425985350fea118c36d85710e0e1c040f4457181ca21841e683cf0ae2276c4fc88a72b4221ccb0c45718af615a42bb8571079a0f3c2438a0113ae239c45d95a110e60e1cadf47f58966009c00a83cd02824032288c8610fea115c1e687f70af615a432183d1236e10c42318465055e1d2c36d85108e9703941e783d10e9514461e88027002a0504810803d10c21c041e691b708c638ac29380e50aee0f2c1e78535109e1abc40f85111002214c365928308b21ed4914922d28de1dec7d087b32161213e4758135114d207e3808003079a0f3c0c286af11c6227470888e708e24efc2f28d408feb0f343fb857b0ad2190c1e891b70862118c23280e510c20f3c4b988f30f9e28340c287f48fef1194430863711e60f441e780e512e61f3c506818508ae13242588027002a1fd40a08a048feb23cc00183cd079e1b6c4f18a0108f2568423989411132034c1cf821311921f543fb42af88ca115c2bd85690c86009c1e5801507a21fd440f84ab055d207e013801507a24744262814120411fd6013801507a2130c25884c90282406a232c457086215ec2b48643079a0f3c1e884650fea08842a886ed08e2207c23191b7095646e240fd6d113791fd64278465833e207c29d8431000615ec2b4864310c226541e683cf07a2273c4e287010c6e1abc3fa848713864954661894b137a22cc1ce865706521194a7b47f5800621841e683cf07a246dc7158463137a37e466189c9138622cc45587f5277d207e07283cf07a2207a22bc0e5079e0f4422b885f103e217c22b8861116e18dc29d89ce916f217c22b857b0ad2190c1e583cd079e0f448c5919b116e121c46289bd1986270a462c4570a76217a45bc53b1389217e22b84310af615a432183cb07a237f442791a723361434b6889c4909f218431b96d1139d115e218857b0ad2190c43083cb079a0f3c1e88457109e22dc462863711e6587c2959195230a121c231885f140123161e583d1234e466c28688eb0a5e587a45bc57b0ad2190c0728861079625cc4b586370a52469a427c57b0ad2190c072886107960f341e783d10f9e32e44b989650c6e462a22bc0e5079e0f4422b874b92b6258222bc57b0ad2190c4308027079600541e88457233618dc4798141119204d47fc4457879615ec2b4864308ae0f3c1e6918b01ca218401380150a6a1b6c427848711d605043a588a6909f0f2c2bd80270ad215dc2b8801511ce050445d874b826a400a36dc3cd079e0f442688cc3129e278c4719615116d115e218857b0ad2190c0728861004e00541e683cf07a218dc25a89730f9e28342438a011986278c0a088c4886315ec2b4864310c2009c1e58015079e0f4422b918d232218dc25684b5139e10c47fb853b0281115e2bd85690c8603941e783d108ae1b6c8df84ab08621d2c40fc5390f9e25823a5c57b0ad2190c1e883cf0db646fc2558431132a470c22b853b138a266c243850113851b6e22b857b0ad2190c43086370986273c29d843088af009c00a83cf07a2115c25884c90282403a22bc57b0ad2190c0138015079e0f4422b4687934e121c7184457a37e12cc0a0901688630f2c1e783d1231e46f425891c4868f195c1938686855f050496240e590c20abc38086b10af615a4321839b132a0f341e880e51c2a0d1c4e089c50c6e14fc22b925513861954b6a84870862473c3d285451156207c4e486cf8bca184a22bc347055e21840f2894a880b085c54e434789ae039607288df055e218407288e50c6e15ec2b48643067a265401383cb002a0f341e8814706de235c96092550722239c44e8137080a4a2429a88ea856f078c1a342af81ca23cc26b89ce83d3278c6fc8a1481cb21841cd86cf01ca27dc4968183033e0cf44ca802700460f341e8874b055e1b6c3838709142a385c0d78df908ae250411289e30a6a037c0ce8a0d03d2280492a895711920ca43ea8211026a4d9a0f4c3a1132a007401181e902960ada3a5c3cf07a21aa43598a0d0a6a1472157c86107361b3c07289f7125a38741e683cf07a20abc4f184791bf24db44a08a151986388c50685e9136a2802157c8610d9e03944fb892d1c3a060c3a58a1508ae14d4506884f1282385c1578367113225fc48e484f8a86060c1cd83cd07a217b406f86e7103e1e944278a0124aa255c464821119051d2e2a1886107361b3c07289f7125a38744ca83cd07a2179c373881f0e961e94b688535141a213c500925512ae232419487d5260d24b61e783d10a4e14ac4968a0c81cb0f3c1e880e50a4e14b429789e9125b4dcc486c51d120f07ec374855081cb241c07288b890cf0f341e783d126da330c2388e230bca219a072c90711de0dd443087010d62060c1cd890d125a24d423c8e1713a638844bf85430f4e222c40d80e51bf60abc4f7492d9bee08440c193250f421d54a1896f913a61e6c445490786ea2184367819f0af615a4321833d004e0f2c00a83d10c6e0504960839300460f2c00a83cf0562031c22c485f9986278a367c6cf0d62273a367c6cf139e)) (q (ReplayFast.packedGroup 6 0x1bb4153820503fe1d2c012801302c214ec0a281da8feb23fc4c9837312b105860b080210026031a0b0c84b045620143748229044e00d437682a7040a0d7c38787170dfe1d2c1568161109e53ac40f822925561fd2427c53b23e5212e11588050dd208a411380350dda0a9c102835f0e2e0e3a40fc89310fa21c444b8889112a21ec96e852f2632573a402c0350e960ab40b08eeb055220141cb822b04520d5c1ac82050de6212a402c0130042031c11494eb07264aac43a87f5921211ec48a47d58a6a112a3a5c0350556221401a874b055a271a3a5c03502c211ec4dd416181e217fc4254035925600d449c80b102c20e3c3ea4035927e00d42948930806b24fc0b089250e96201401a88f5263617543fa4035927e1f540b088cf072602c447a8161124a1d2c3828939030a14b44bf8877100a00d4140931a900b0584492821911412006061933d05711f563a588f502c208a49558801100a1f5415c480590021d2c11488f52556030c495480184521d2c47a92ab014e008400988cf018e00d449f47f7856a031a01ac74b02c224943828b1500691fd699e893a806b24e4058803512411f5699e97088e9723d40b0837712491d262be856b0c951b56296898c82c323d436a891f0e9224f40b0892103ca24fa3a4c6d5123e1d241158021044e004c3888339056221dc3a594af119e031c0548f151e960be479d474b85620acc19c86d5123e058449082bd0e951b56199822b044e355c49b8989062a0c4c32786f7041224fc49e87490daa058449086b10e020acc49d87d50f3623d23eac8a10a820584490839b10b2214c3f9881b2b26179c1f88477125d1e6e38185d50d991d2e49d88f50e960ba43cd88f50baa24fa3cdc22b004208a47e5908304ea528c7a3474b845608a483e827721991d260b0892106d623d236ac93f0c7224f419c893f0c7224f40b089210456089c4c4891f057a23d4159893b0baa0bac866468784560b8c7df43678e06389a0b0c22b045238fc2be856b02c20d5c0fd820506ce1a1c32586d38456340a343c3a1002649121b3c22b004a004c09f8d0682c308ac1148e3f119e02c449c8185004a004c1b0893f11ea14b435788a1027e4e14099875510ba24fc2be822b0ad608a4498864b0c7e390c13b86d28163066c0b04035842a0d9c1d887a70f321ebc3aa818301ea24fc35893230d0e124498e92cd04f65374045803501611a1e49f852f126117e62fc82a68af71b5436b86d28aef0b1c1af456986b60d5c23cc5cb292505c610b817101fd10c60c78e3f06ba18ac37482d3066652ba214c68f0d2a1bf220ec559293d106e26284b3225d0f3e2cf85890b6d04f637b86ed0d39045601e8115027a0f6a1e6d06710a21d5c40241e98e0a51641d641af897a129c8ca4199897212dc251919a82c308ac11486bd06bd039610a821310f90146a5c83aa804f4bbc0eb402384321d2445e401da27209dc847401581ca265400e8015004601446de89010109008e011816101ca26541e683cf004e1c3c7098507134e10744578883134a054423d82171342266c9b684731dd626ac069819911b9009e1e683cf2b42039401380150e1e384c28392e9134e22bc4d089a5028a06bc09b81e9135506be29a899a804710a4011857704da009c20d801d002a5b2c49481af129226c42bd82d301ca384c6fc89a7115e26840a289a5026e2814243868713560cf415e825706d638541ca907e8853106c15689b0883706bc0b080e50ce626542bd80270e96014446d82d304a243221e8c70d0d3907a62438a04835f039419b81af03d20ad4072866507a211e445789a5133605844ca933d1372581446e41e983d2039428389b087a3039400e801509ae02121e0d6a31d6106be07281af0e221994214869e83d326540b080e50ce6236c864857b004e0b540f483cd07a249544ca8161225a0f3c3e789fc83d30f04072416182c222bc2b480e482c305840f480e52bf610c20f4c16101ca0ac40d783250f3657ec38781e9004e007401180150c0625744a482ab2bfa24a4b8686a903ce5b2a1e5c66509ad05860b083cb079a106c0b0874b8a0e039223cc3cd0796107a0b0c16108f2220c4d082ad08f626c20b0c99503d20f341e889230faa49540b0895d110624a44d387f7042e03642a081510e4e1d140b98137134905b6728925e82c324a43fa823302c205b41e683d10faa49540f4892312ba220c4d380d90a821fdc0fc878b004e007401180150e960a323fbc189030626ac70a88dc8feb03943ea81e9063a15ec01382d513111f5619089488e97095cb6545698a0e24020f4c32b03d1135e38785070d4907a618e81af25160c740d780e50e22144426b88e507a20f3c3e783cd1c2e06bc18e80e50e22144426b856924aa388c00a8023004e04fc1b0821102660ac4063874b030a07a43ea8941123a22641cf80d901521c9c3a681ac8e97008c2bb826d1122244c05486db9dea09dc78541e98422061429693850e9a37dc0f4888b1bde1c9a2b8c0d926025be22b4c32112a114461c594ae89af0c7407281af0e2215ec2b4864b09ae1366332869e89af0c842bd802705a615a432580150282255c469863f026a0b647e641998a7e0662232c63b065a59b222bc03310fd10c615a89b0833304d40cc42af8d5a1aac2b041eb890e13640f58e5c83d30e641cf898481cb) (q (ReplayFast.packedGroup 6 0x14b4adf42e586460b922c7c03f0b1d1e7eb5887fc8dab0cc493f46d38b8e58da368c6692c8516963828dd68aaf1c14ae742cb8cd20b2a1b7c5a520e10d9e077965e86070854b0742fd864a0c0a17dc45f0a72112a15bc18926d10a2e16f8f98851300d40f3c287057105861b7816105fa004c01082b7018e0bec36a8289006a08a40f382571e520a2c46c80a910f90a2e01a8257068a1e9c3c187990e864bf499288e926da23820f3c2b703ce0a2c1b3828885fb0adc0f3852705160a240b0803527b20bf412b836790fe235217ec161056e0a2c36a828906de08a485085d512da23b44c5932327264bd217dc2b70daa0584114969125550ade17d803502c20bf412b86d504524aac85082b72e110bf6145895f05f7058401a836f0daa0a1c11488012555079e145828902c2079c17d82fd0baa25b499e895e85fb05840f386d5045608a495590d722f207441708ff085f7079c36a8161006a08a412b909d214208a436a803502c2095c115907f2d8a07441708fae856f08a40b082892d8a175406182b5138d079e14586d5051205841b78035004208a400982fb11b2235412b86b103ce23b415b87f72d890ade35887051b8e0adc98e42fb85161b54144816106de00d411482fd12b2095c0c19325213a1e843cf87990eaa1e2442996f906ce21f44c5855705f50bf61448161006a4bd43d387830f324c9417e827705124bd43d488410daa15ec36a822b0ae30b8c86b45578daa058411480130aae3cac95542fd85161b5401a8229213a1d0c4b190a105160a240b080210452004c2ea96c512da031c795855685f71d0c4be428b85f608ac11483590dd20a2c29392e8851708ac1148357031e1fd405382fb05160a24382817d06b21aa405886d509220bf415a884a85fb4c7410c889a85f7058414582890e0a08ac114835703f60d6437486a9031e1b540108013018e0d14b6287a9108221a4368428b845608a41ab817d031e1b4c05886d5051205841b78035073e00841138013130e251446c853f0a5a0a2c43e80c701ca02a42b88f1505f63cea145c36f045608a41ab818f11b20a2405889870a5a14fc369894506b21aa436a8161044e0efc36a828902c20dbc114828b2142175415a898a85170dbc01a86d5051205841cf822b05160ad44c587030baa1b4486b82fd10a51fd636a816104524aaa36ac28902c20dbc115822906fe0e243fa898311b10a260b0836f045608a44c9828906ca0df44b8898311e10a260b080350afa08ac2b58229051225c412b907f057a0b8c4aa90a311061912144c6d5063a05841b78993045608a41ab818f02fa23c410a83ab0f5e1d54144907f05c206b405392aa85131b5418e836f132608ac1148357031e23c410a83ab0f5e02c4505853f0da625540be836f132623c410a8035073e00941138013118e04fc0a7813303f20a247ce46d582c200d41b78993045608a4448825712e202c41ab86d3031e282c0be895511e214fc10a831f0daa1ebc1d5489186de264c1158227045240dc83f908705f225544418a170662231a445c943110625ba36ac035073e08ac1138229063e4304827908705f60a240fc43458e0a5b5c97a8870846b088429d81878e1e15420b0c36f11fe246c0b082351196061c97a87a9108208ac11391ef111618bc4c486d511ee244444c80b111f5061e97a87a70f321ebc3aa821504a2061c47d80b112224a3c485423586de246c0b088ff0e0a224447d889d063a09441d687a70f32061e358870510da08ac113818711ee355c441890f122e227c27c964e830f00d4115822704520af483f904321aa0d1474b825d046a53bc01881870ec9227644888fb06de246c0b088ff0456089c4458899131223da44cc31f19f1224611582291305058647f822b045205841c08357031e232a17ec2fd1035222e2be822b0ad657fa441c22b044e0cdc4c447d18fa21dea0b0c16111fd21fe297896690ef1f5422348738072366a19ac22b044e0cd2369c22b044e08a41ac83570de256621dfd03704ee418a1b7c2b106dd079648b81e511f50dbe01a822b04520efc439836f0566254c3698e3f128623dc2ea837304ae4282369c87306de0efc46880210452004c06388f707124aaa1b7d28b067215ac2be86450456009411480130da6374409f8e3f06dd1b4e43983390ad615f43228877045608a43698e3f10fe079431c88fb0baa460243fc035045608a44b782bd20fe095c48b46d384560094009813f1a0e1b4a43bc2b3112600d406c822b04520acc4608a0f042e07944b680b11c7e0d5c50188ed02fa14fc2968387117d21ce44b83bf12aa0acc4398a12877f08ac1138333062a0c4c37581fd077d21ce463821710e6285c01a80d910fe25c443b891a90ff1c1c01a85e9073e08ac11480b106b20d5c50586a902fa14fca9b4877918e21cc50b803504ae4a1c3c38795057a565a439c22b004a089c114801306721c44a5783bf1312231c478813f03f62554099835706420dbc7e74867843e4cc219ac3351311218629a928886df21841b7838511f5218648d836b12e1217e01280130289214638296f6907f59fc41f945a86d308ac11494e282c30da447d4035806a0aac0b0484b909623b45098b151405212e385884b11e2282c0c28490909717544658b151221201610d968a8e97355c2844161909620141148227006a) (ReplayFast.packedGroup 6 0x1bc4101835f1116575c15b84a1140e5c2497580c685bb00940b0802100261acc190832b128a23dc16e888b071614fa16ec6b3064223dc3a48161006a08ac11482570942122ca8f82dd05da3eaa359c7490d6600d444f825705d6122a359c6b30e5f00d400d816106c20a1c15c891511f623fc1c588cb1236084c0c2870312011ace18e8035050e058415c83b90d66144445246b38042004c29fc0c709430bac3a4848b04ea1d2411582d91e91009601282eb004a0c74197889f0e9200d4245825709420c8c19788a2894308ac1138229062a0c4c37895f91149122e115822905b24212012c035050e05840d8802486d353bc3b28767066b482c41193fd05ee36ba0f2c1610042004c2454025804a18ec1b4890a804b1d241b4801b006a0a1c11590cf05c23f8415c8025002604fc339822b044e079448d8d570626227c48783350e02052c10b84f92b5d0da63a48035050e058411580210452004c15c83b506d2433c4c882e1018e073c7f04369806a058414382b9076a051e3a480b102c208ac010801304ea0b8c1798f3909161a1a058c22b045241f41719096803705841b08035073e08ac1138229112617a41b4801b112a1c1c058888f0a7e051c43c83150626193c378820306be21ec359818910ea4ef498b41478162223c449801b112a1c1c1b480350bd21d240b08361050e008411480130646195c397887b057221d41c580c71c6e225a058c36900362254058887b01ca08ac113886f028e0cbc43c8871062a1bc4975888480370da44418879003602c443d8147857a00d4115822910de0c8483e825710e9006e1b4887d110621e43a4857d004a15ac113801310de0c8400d850504a6128444481451b3e2e2a00dc3690036089c009814690fb1d24351487190e21d24012801310de04fc09986871fc10da60b08035050e06c21a2c4f92b7507960b0838b03c906c61da82b8828f021412940e581ca008401a8287003603cc0a381b106d20d1240fc22b02c23f3416c83b51fc10da640f8997137615e401084470afa08ac012801b0ad615cc009897924fa141c28089bf028a272c32484110c760da4a60481fa67a21f440f8213042e226a43ec01b0ae610342be822b0ad600842bc801312ea26741d09289044a14d466e89a30c9626dc22594c10c7e0da62318368903f4cf4389857d004a15ac009813f103e4a242a588d91302141c324936f1325207e99e8025002604fc0b0857d0456006c2b580210af215cc29a864b089623d440f836910fa118ca6084110a0249f445489812a8a263a43ec8e113c227644e889dd02764bfa40fc81f13ea18e44f8481f8c7e18ec50b43698456405c17090e6868b26b44c589c7251249f429d85350a0e27ac4768a131406283c6d8821325fd051e07281b104360d144d689c706d223b40b0836113d604ec0a385351426280c382863f0f41051e4f58013004a0da40a388ed0afa15ac509864b26dd0da60b08361044214ec2a689eb1182140446b89fa868b0ea438993410aed039607281b10566224a072c0e510fa225c44381b111260d1410c886e868b21d443e8705103e21ec472836881cb21f444b888702c20d8401a887101ca21d41c980b1068a223c3d3852d1bfe23cc98d481f82c20d8401a825727220ec20d8c8b5110a220444b816106c2242443e8889103e225438785071af2152c4378871068a149c29a81350f5e223c3aa81b0903f19cc484887d0c6e207c438853b10de534410c833109f61404b72888c903f21f4301870302c20d840cf92f5103e1ea40588841252a223a484c16106c24a2493e85270a7614d42838501111221c444788951bc6223245ac16106c211ec4dd899d13c21c0c484897d251249f429d85350a0e274447089d913ba22d409a863704261e82484c16106c2086cb6b87ab0f5e06ac3aa88b5121213cc48989dd0e1e2442489c4fb13a124264f0816106c224244ee870f0a0e2446775854b13a223842938535026a06c44ec490993a20cc411582272dca18dc4ea83471aae2532480c6af1c32242a47fc8fb0162244219ac57d0ad615e42b986550cba575c19a88f683cb246c0f288f691eb1c6c112839691e71e0c13d874291e31c5c77548ef80ce532a475c52d2ced23a6b40928d11d256843768417278123a60739681251a2e1c23948e78e0618e419686cd2632516a459c8b303b12396374934091c741fc13b90d681df03bc01448df812a58a246ed3cd2a2a1f3a46dc6f70dda1a7a46bc137065613dc0a89595075516ee05d810c8b73012c9f345558b7615542dc48d5805e374a469c5a32dc12346917930e919f0cb4b3a93e0802b005464a47c3802a1f0a35ac0150d69065600a81948ff700543fd48c9802a4cd2463c0152665197e00a865e918b005498548bf802a58aa0c5c015031522ee00a964691730054a5a48b7802a4f2a459c01526ad211e00a8846915f005491d41e1802a0782455c0152405229e00a9204914300546194029802a00a22bfc0150afd227698c857a913309dc1408f0e912340f413a8f2290ff14b498d4179843205e217dc2fb08b121a610d83b2835f12e40d7411989560462425c0691a5d1b5638486d48da70a6436946d18afa1b422bbd4e902c10b2e2be82ca8327064c2bb40c981320322400c50313cd1fde04b938681d30054143803501d11fd638095a28f43)))) (q (q (ReplayFast.packedGroup 6 0x4aac13e81bc91ef23dc7b14a0b8ac64b42504c2731d85281eb46903c940b5aac8594a03a15e0bcc7d94a018b860244231945128f927fe84a8273221527f681e827320c527eeabf850891eb23d48b949f99caa0a0475849f784fa3d6a4fac27f05023d2a493c3a502ba563492b4863ad7a0a0413b8f2686e3249c89c436d86e20db21b9c863189e0dcc640437186fa0e241b88c5093df27bc57b8ac9064e2b724f9c37707060e145b349f1858e0e3a4f7d449064a0cc461d434384ae0d0a45bcc3f116e5a1c56f48b7916e29fa4f5c16b02de399a4f4c669062d279e10c954693cb117c29a946c93c70d2416885752961278604f826e93bf1c1c34549dd826e04ec54649a186be1adc4d043cd879a2a624edc985205d237e02388de913f175444f49d99b52495a4ebc6f113ad0d3e1a78bac8b5316a434f86650495232605c88c8939b172c4e649d78b9e19a235ec6bd2aa127562f18097071609a24e9c59f0b3a414a4a2c59d12892746b1d80ce92db005c4b649cf82664bfa4e6c35104d5272e31292b4939310e423a49c7ab5236c458b49c59ac649024e1cf870cf63e2a441c71111052706477840e937f08740ec49bd8de20d3418d49bba5725c1a220c657088126e6a1081ff2b8a15b4b8349b5936a107a4b8c9711fbd26d621285052ca526c626288849357221426492c4934f2be41908c3c934b437c17090009347526403a49a18d7615fa24cc2cd06be1af424c46718ada19c24aac9551cf205ac773499da76e36424cdc4b309923e124cbc6252675265677e8f0d09623c0a4c9cf550cf23d6245bc8b7065230aa4c8d39d28d9263e4c784c5098e446a4c7d115099245024c5c4c31fb5261e26484c72339261625f84c10976469a336cfdb228212d489746698cda19a42bf49839dda09dc74746b58d6a26060ca852292ff195c568497d838e21aa4bcc5c90df925ce27d95e892e30b8486646718aea19c24b7c6910d2e1bf24b6c01f02bd250e9cd81c70376250a4b5c62723f925a619d89678d261a6c37e495382de254a4b2c09b01e525764ae896522fe19f48b849658cf61a048ba496381ce58c24b0d49d10492236446910a92bf02a45ad495da21a442433c910492b7107c271842492b3025c2b4826892af0f141e3915492ab05bc0b3902692a7059c7f549519d1a059c7da494f812a57524a6c233000a083c4559706929708140ff81da927b252c49e8b5a92970dfc1be8b74929307340e0820e928b00f449d455ba45248b42ad876291bb025c2e692a711ba112a4a1c15f041d25062cf905c927f44341798fce927b0e24639493b8b0e53ea49cc587283635fa49bc2f31ed124d6029859f1bc124c6b1d80ca925f047c014492d82120404107474f830a1abc3a7492b8b2a4fea494c929026e04ec50d4929945a04cc52049258b1216347c84923843a063c0ec4921858e099c014491f948a290c1938a50923b0654290491b9862312c657491799120c946214915a4260b12489c0371efe00dc28c4911850216fc3f4490f98ce11ec637490b85e6403a0f2c1e51f29242617991749203189c16948ff91fe3de413a90aa91ff09dc1408f2c91f7172422542798b8209e247bc27f11eb09f47c448f3832a10f405248ed9b760bcc17090f291c30b8417490c891b3208c2aa48c18a9a152c0fe93d6916f0c941988c40916b22dc08648a9a9ca0d62452c21d2751228e95f8458913f061438183890a5a226e9c192ed1cb9225e2978878912b18dc297857a912703a4153488f852a3482446c2e91fe1222e2c2920888fb118c23e48898216083a443c1b9041d221644288872042130c7fc4887895612b48014885ad1e40ba441c6652b4d22065e19553194d111e22384450b92148243ec20f118e491243dc6630a0a1a9243cc7012b990c0e10a83792de20c0a43ac7cd269920563878503102921c69538d210b9a028c1148049089e1ddca6f950f0bbe35ac9e6819b043a47dc9ce486f9a424b8a2aec559085d156e2ae855b085e001c1fb486d8ece208ca2a481f85ee4fd23a4c03107ae496430a473785025a22397c4a50c35185601886148e4b047ca6c4715803e09ba359ca21063e2892343c0432419134e269863d0e4a123a31ec4d30e3d18d602988d48afb003c00f81448af356e498b457396be31fc1978ade8a7f003469f42bfa42e0f9c006856308190a2629d93c884bb036c99541eb90ba1e9442c87f303d508de1798f0083cb0bcc78541479f2a09d485f40e58396178a058c4512a4d00d60cd86bd286e0d6c69087230f9d009614886df262d004e009802510ca0392012c7150dd215da00dcf5d05c63ce2009c02500361d240b0822b05120ee41da80130a2200d486782bf05c2079440f4035803600d40f282f30d0d00d63a4801b0162009401a822b044e051c47b88fb10da246c15e825d0c6a18f479c9041219a08dc9dd82c4802705841da8012857f08ac11490cf132223dc15e88fa8027008400980c70e92006c0588161072a0cf429f9147057e3d7229fc161072a0cf400d81470e5d12861798fbe85bb1cdc6cd402585ee006c0128749006a0a1c0b0857d045615ac2bc82270ae608a415c8883076a575c05883150626095c378820306be222a00dc025003603940b08361006a15f4115856b004215e411385730452004c18e82dd05ee262418a8313141e) (ReplayFast.packedGroup 6 0x401a614cdb115ba0c84614495f92be29828aaca8b064a2cba4a0c59d12811b1eac391470d8e44fa8a5cc7315f20c9461e47bb8e0a1eea35fc3550d7d36eeaed8aa695472844504432da2960cb46dd498f95460c8c55a48d191a251ba4c5c98f1fa2262c7f0514bacce31c28a0d6bf228544ce93483d8814b0824052512d948a29441988a1c86e70dcca85441d87b2107449d4845908a1a0a5c8cb9122612886b50911893ff27fc13f8a20a1eb074c4fa50e9a56216d26c5cd8b2dd9436e07e8f5ca1933acc1798e6aa1670bac16c8ea0a15f45d48a684b122d542ae86182e32235420e006840ea1031704407507dad12444a838d68921f9419e89386792255417623d8aaaa0a72c0c820ca2908f62bea81ecb79015229ea81bc4ef15e11afe2e586bea0575a747ac4d438446350a812c1d101990c66b818318a037562c16950198bfe37d407896da881318342aa4319aafe1024a6785a706314046a13900faa221dca7b6c2811ed940162ff9004a00f198c2074a05940a09fc13b909aa00b03c41534ffd8b0e162c8a14ffb960617545834f6b83a6521a4fbd1e9290e047408d892d26c527d64fa89f71ed53fe657a85d515f11496aaa8c7c869f0ee41db89cd0a4a58748fd86fd06220d3a7fbc097019d100e20192ba9feb0dfc41f4fd78baa1c0c475499393263d727e0d14705e60b8c7ef91fd219926c64d88d9d0e225bec3254fbf812e3ed614c962e9f6722e49464f81ab160b527bfc711295d3dae7a582812215055e169872302ad3d1e45c847086f30de4639838716b53ce617090d093b7276c4c24f3584fa3e4244fc487113d3cae7c3828123b13c06b4c917c8a2f117c22c851711f523de7b7828123510de61bd837916e923d647a828111ed27964f284589deb45cc30691709dcf3e9c693c2e1209520f631b883c992f298c23d8c74991b558c7ca4ae989ee349a572cae515d213d427c8ae295d32ba427b8c9095cb325c57284fb1919324e2ea8c92837b5b140de435186a20e3a772d22928dd3b7e09d8137152935766ae86129daf0c1c1a5820e9da7478c1408f92894f129c7b544bd897a129c8a54e9199ae29ec23d8ce29d1b17fcb294e8387f21f32620cc4108b12d663808b589ca30ff421b857e9243080c4904e4b8f9a03b2708c70f1c22154234ec6f90dde1a724ebc6f713ad391e16a9607297926c637c86ef0d4926ae8a282e3219522164d58885098e26c2721c70f0c8d2e563878b949c7f3f7417090ca888725e42214dc79b8e4952684d4db0aea342271bd6510c462c560938123162a0b4271ac9790891389e29a93269bf754ec7138dfa95df2bbc0998b6c92f317144bc4e31889a483a005c3cf0b12002a715c5cb0b8e25ba714cbc9154e13e45e74e219c42348270ec03f1c39389ea9d902b098a477a711c353288e0b5a451c56d0aca15d44514e21a73a177a70ec03700763bf26c3cd8708b11f563ea845e9c3312ac8e746678b1202ca321c6432816199a70bc8b908ed385637984769c271954af74dfba356131c8d243458e120d12334c6691189370e6e182ef05be3f226e1d0d505c23fba11ed08105c23ee2089c113047924860fe81d6845308a449048719b8621c21a2c331068912ce29795c888cb13d423241eb8a5207aa08ac4b3022934063808d008ff705843fd4cc3843237ea4f9c9f31985261e260898693730a844dc43478e120d1a2ddc0e10b7521de2e688769a7f18ac69f4e118092556a704c15525f5145628a844d0aca112400f8567093d377e040807d0106004c0144c838466320a680c3291bbd0e761ce8d0099b3063c66c4dfd8432522a6fdc4f52dc910c61c584309bf314b4704491989f624626dac3a51b69352613d8d488fd30a043f44df798fe320431b8c769bdf0bbc1788fe09b13341c5df49db896e276a4c2cdef130a36226f7d19d2346131c7fd47d58faa11626f1cf9f05c241124edc4bd13b521de0518876939f08444e74dd7826a18dcade4dd3862e57d445549e993d2089c1894dd195ba04cc5ad49b1895e26c48cd4dc78c5a561442b45f78e0217da462d5f5118936ee1958af69b73335457c833118e5199e33384e89b630c7c1958ac88a331464996926c9b5f4ce40da4da9a98e3fac17090d2907b1c14a32883c9b37229c27649aba58a26ac96588849b2356cc55a832b177d330e66195e31781358e10c81f586f607d26a0c047289534fe1a682d09a5f02e405f8028914b0e5c452838e9a0f2d0c1c08bfc80f3086438483b302a25b9432a807917d9340e10e80c3021933e69e880c325dd330e1bd8379168932e626484b5229532be38483ac992b0124229894e99134f3424e86bc9907001495c4c4f837e24b24e0c8d31381312eb028bc698872f445d88b351bfe2f2a620c61310ca533246bc21911ad30fe2c28934986705840ee81df0086231a201c40108061ad20cac1950a3d029610180a5115530c61d288ab0052083c093831a9857370434f4b87818626fe97789be82f3053c0bc4b6783224a425afc7092d3d2c561d1820e95a309fc13b909e94ff167caa593fc948709dc13f90369483162449a4a0994123a42510d08704ee442a3e0c6eb0f8128662b68410942f00fc6b34a1584ee0a047994a138d3e4f943524a0f8b12283a508c27704fe3a221c9c1bf06960e4a507c0312a4928360188934837b)) (q (ReplayFast.packedGroup 6 0xad44429230a06f1544293925f26522b4264ed2c51c652e4e18d86eb25d1009e10e802696cb2e4c64e838916c9324e83094811d812c6e206850108211e8eb1890368da7273436986fc8b470ad464985a30f560eac65787a28b470ad43f98b1b0baa2c5c68a8d1b04324afa068c5a301a14cce6378b71199637fc6694ffb856a3fecaab84fb262d4ca615a8ffb265218342928ce3123233ca998c06702bd31766738bd318ee338c60b96c918b94cb62718508a657183449a5329970217545be492192422eb449093a8a63b0c1c98e53239aae057498ec09f041d349647f8a1502da167402a80730b123492437c86f0d794c6647f8a152b4a05b298bccf70baa33ca7fdc2b51ff50bf65e78ba117620bf4553530d910237626b5d5eb1779286607180e7143235aa35fc19306751386270933a8c4f189c35f86fca61754049fe497992f235aa333cf2f0cce476a649cc93191d4c2636e868493c327841534d81ab8a36045d64f878c1a3e1a6c2c60d187d129e6c284a6a60f192c35148d391a6103a980cd57278a104297fcf932ad242f26bdc5c11af52e0e5c1925692c3160c306896124c14bee0348252a5db524c4ac857516292fb65f98bb717da37fc59d4441978e2e845d88bcf166a11045e852eb98d22db47018490a14709dc8514237846e43ec1709034a5c3089c0348028a123424413b913ea5bf16543ec52dda22a106c7ed52d9867a51ca6e3cdc724ad027e04f835323663e0280dd58b203530c6b088c30a14f09cc13f90a6a5a30b7c1788ea0a59b183456852cba21643f439b8f4aa037406cb038900a58b0ac41cb52c3a5e20a9c8029648840f081c102958b2ca1341e97882529727341c1bf837d172519062c28640a1cb3a7c1718ef08d73472417190e48a3b4f34953826f0d72147250aca152d5d3bbeab780008c8319e43204e779dde0bcc73b4e23841e562c71152bf8e8e1fcc97b95b72b250efe1df8a7f15a14aee69081bc9e6f09dc79b52b983e603fa84cc277213125fe32a897ea56f2ecc1bd8bdc9a2f014c11c4b1b9a3e2c6cac98d16a39f0dfc98e5133a47a210c53c4901a39e2402888c0cd008e44ca223c4470a3d06ee0dd813e95c3024c0794a91a9722a42566cacd15c13ba625791109d373ba41718e9a9907320c12552b1882611ca948c68126b916b637585aca4d7086c96c80fe92cb05149f3926a85430a844b251d9a52247648f783a30c4d4aae7f78faf1cda3bec2c486e0a52716241b44c2d849e1092584cb09162e11ec5164917985a245a948d399127d276e27989da9a7b507469e4e23813e388a094c49d0251330e1988cc286d70dac5d4518587164ca24dcc70f230926b638296f48b8f08144dc42a58b8e0a92497c22b125d267600982b5135901e619880788d831c04360474f8a5a1d3a4a6c2271299239e1bd88e682f30c940bc4499863a2672094c12909314a3e7da871487ff0ffc4e45279a4f224fa906c93f241a47ba8ecc93f23fa47ba616c33118590ffe1ff91d886532a641948ba2a4ff00b4ad2527b848a0a9a93cc145023e47ba93ac24d200a0ae2628cfb50df90dae1bb836b070a3142935c11b09e149a608d89e8a4bf2ecc59b969517b62aa448c8bd2814b029418b5259a4b2292a38ac7150df93a0e7419004a4b32f7c23d8beea4ab090415c42a5854a5712929c29f0571491e120957e9bdf093cac8493fa48e37bc49f524785d20b9c1758ff2a47757441295067a0ce4492918cce319ca2bf463b8b7919be1c1c0a895e4a45f107ca11825292ef562c167490992ee242290ec5071af120fe371883ea38b11c423986ed2389325e64b8c7c8df7083437d8474a2f73fb4179917a921324247f5502f9c9a0bcc7314e259c4a40ba90ccd3f2c6626ea45cc8b908e94846a9f81d8a41328f45b8847b16d5481623d8cda8e971d2c19d5203838e06ec43551f7802255ea8f9c587291947660778476a3a33f8c1799152a39f0e8c16751cda90e481c6cd49c9805203bc4e451cb9ffe0b8486e4d3d802634f43e14d119a5a11ec68851c583fe154245dc8bb18612ba627d8ae8a38713d45174d5396d232842958ca4897b12f46a951c185ee0cea8dec1431b1d392e725841ea373072435351b7808e47a4906811d06ad469e978924128453186762917f18c2454a8d2c20503fe075a8cec57d028a22ac08f831a81df03ac0774cf1ab1633c22d6c6ed0b59465e17782f1200546567d084b12d663b1a8c9c7072a26277a0f8c59f03e146469bd91fd0c564e9270cc8ab0635241e5c28e1886b30d644838356a31f164c9354cb794ee334c23d8cb6991711ec6454e19ad12454a205c5070a06102a701ccc116da14b465d41afac36564a0ccc199035d20c692392008333066470184c31061380e0cc8e19234506be70181af234e12948e8518da45e16828bad17505e20b7c8795175a2ea0b8c8694b15962a0b4a418c4ad232517262e48830a26707144984ba7a26617724c7c98f06420cbc5d3499b97b60cbc55444b1ad76465c80e84b11ffd1c562e583550e2a33c24cac99513365b047b950e980a6167c874467d8cfa1a047c9518b802254728c2c6632af9460e2838424a2af2ecc5548b3717ba2f4cb118bdaa00f1c4c6ce861299233194623c32b15d5146e62383251921137e26f851a9b630064079958a86db0db45d446618cc2) (q (ReplayFast.packedGroup 6 0x2cc43128d130d76007c8c58c870fa917d693e8b33066217da1fdc50107f633b448284768a8717d459786570a862ccc198897b0f5606ac2fbcb4512e62cea2fac54316660cc44bd87ab0fda2cd4280937924822ce4242847b1472185c5a28527167613ecb3445439b422cd21e8cb350dda2a2c1e88b3b0a8628e49e085010be7237c59e41ef8caa1abc24393bf0fe21fcc401881d03de39722a1c543126e2d022a1cb3b166e1e4c29a8b3f15161e4c29383d10bea2cb41cf85f31672150c2f28b450e0218dc35785f716660894ad68b3d0caa121ca3b45f7968a0ad451c821707520cc44f985f68f270f4454586ed2512152c599850119862cf21e8ca8b0dee2d0c4a485072e2e0f4456c85270c5e2ccc5a287930d5e2cfc29a8b3692932d045a195fb147224de2f9884f88f62ce22f9c8a5151617cc5a08b3d109e2d0c49b8a391676237e66188de926f085c483484f8be617fc42748a587f62292483c7072c322cea46fc2b11665229637686f70a0255da427d5fb15b20ae23d1d0ef05be45c2369c27f2d351b160c986fc85a30b3c168801f23651ae69c38c508d6f1164349cd2110c5199e8fc9115225e129489a45db9c7a3f822bcc39b01b215e22e5c5372785160637e83092b8515de01885da894f074ca68448d94ea02a45b9447f89c64cc2222cca714d211ec64f442d997a102e656847b14d90efe23f84a71ee508aea138ec8821b418c8089150804f08ac086802708160efa086c22b0556009c07183370562102c6de821d021a0384977869b0d261114aa4842c888b4a3c6c1442d837a2f0a013c0270456074c30b80270456074c071869b25d1102e013822b043a040491b9496877f213c681431b818627da071c2b10636038c013824d0676050c29d8eeb08be1bac374804b0aee467218dc0e3018627dc01340e38456009c07192ef2cfa530c10e810d01c20c6c0ee848d05620cec155824d077e102c0de826d2c5e36042b685cb06121bf42a284250f4623d2205d2b7120d0efe0b0810d01c24bbcb3e80f500964eac96b892f233a16042b28d8126021bc4a7a81bd08462ea464984f308150c6e071822b25de59f4a6182b10676009c12681d3043a0434070967d01ea534497484f3071e1bac18d811f125e0d249cb802b231e2e1497f83bf081605b416195690502281a205c2b517b62f645548bb317ba18346b1422b8286009a114c26d04d2172ca8b41938b9609b2071c19302c2009c0238c2f11be02e415880e31259064e01381cf185d049e49b8efa81c722ac19d40b7a3ce0efc1409034804f08ac09382b10326009c4f982ab049a02dcafd833b0446331c0719681004e4bbcb3e91e701ea376411495d31fe63fbc7ce8d851cd902de0c982b1045638cc05b8dbd0c2e242419d85350d8a2bc205bc193024e0ac412682ab045638cc66380e301c25a0401389f323ce03d42168673066e1c3c349840b251e349455380b7255510b67198cc70446009c4f9967d06760c2422281bd1a422eb4152845b06aa10b2222cdd901ea2f1ca8390652d263b1215fd531154d08a60de8d8113ca2eb4ae283e1045108ae09382b10326009c4f982b51bb22204afd82b5004e27cc6ec8881045624247fd9156845727cc15a84f30a022e149188edf1fe5064e09382ab049a0ac41cb89bf0a76064cb3e88a523ce19cc07380e303fe59f407a8dbd0e1e57ec349840b0da634945e14193872e26fc29d838f2cfa0cec4de8577114a039c07180e103fe03d415f804d116a0b1c0c98d2104550afe19d838f2cfa0cf41cb89bf033e229407380e301c203d429b844504560d24b3286b7057e104c92080f5170a2a3c3338f8a8d6f479c07a8b85077e1adc8dd90bf2392280483d46b79a9242b41e490bc877f24947ca8f931e4a4cac731422b871e26f48f394e726024974a5f826d298216242de80552a4a01cc306872d191a1ae49169456824f049c158824d055608ac1df8337043a04047198977162a063c35b92ed06b91bfe4ac818f27ed168eafd8e10877f058408082b5018602e405f821d067622ac4a493a9077e2e4c42b888518b90efe5c994151f0108ae08082ab0562049c05c80bf0186087445281d50b460cdc37f83bf04561c8cac588a7110a4cc420f8ca0877f168c1df89cd2be625a46bc46ff820202fc061821d0dfe0efca0a8b148dff519ca4943bf871e0efc45445a38202229405c80bf067622ac2bb83bf8dd24a121b3c0972699049e15892c5193a049c4f980a71b7a185c9e0833b0dfe0c1c496817d192a10948de83670a6a4baa1b3c425056a4c32093d2c5193a08ac15a89d10176030409383370d361a4c12682ab020204249478b152b1625dc80d86b7005250dc1ae820306ce27cc05382b518863762093c9d1018202ec9628c9d04560c7419d91f105ee0c1c184892d0202042445d8c31009e0fc404f80bb13e6029c81b81270336463c15a80f51bb2310c280849d0b462a8c96683be8b4746545f6412793e6049c27980f510ae067429a8dd922f622146308cbf0d8614042d18bf2a06f02ec4f980a7056a537c22984131bb24ba437490370336310e62192cd266540de09388572cb527469628c9d1a6a274419b869b059e0aac08480352ce527469628c9d06760c1c49681010212027c4e8804913e60ad42798dd91102140424e925f0a8a14f40cd9036a4bf) (ReplayFast.packedGroup 6 0x3f405b86188bb700c47d4859f0b12014c0368d95206a183492d89352a9a2084414882b01ea0a1c90587330eda08fc30a94ef05ee0c8413b827f1fc23ef47f985db067657cc23c80e312ce3c1a545d4390ee528e616c808a940f03f4aa74a0181fa30fa4f0c20503fe07622aed22d24520154231855d07ed274697890052db24b0a4b2c0ed0629258e65f96cd22190cd63da83350f6d11a637784688fcf1bbc100814303a2154237dc7e71c811b1e363910d220e1b0c88540a193a2258c20c9353018608746cf856b0ac6028402f94fd2a82062c61994bb089a1bea050c41926a6030c6cf85650a76579c9a293d108b61bb43fe80a092c7274420c8d9f0ac6074c10e804325d24c9c37586ef0a1233744b1896493a310648fb9396937b48d49fe497d856a3fe4553435f831e0d7a36cc09b0db10d5e0c7919106ad25de23882a508e525b614a825286bf38dc1af44b5aab211620ddd199235a12d4800411d823a06ea4a4ceb305c63a524a3c083084924e649c828104fe3c5249cd06304fa3c8a48fc03704ea35f2487c037050232641624907a23e51f48934889a94a24fa3e5c03700151ce69db83ce83ef17a42ea81f68e5725b45cf460f8dd60c24480448b87f62a3a240cc7318da2d645ad440d803e003c131889287eb1654a47432390964bc20d2cd2f290d054e0d280708293167c2c4803100a616dc41482b90e6649ca071c2b9076a094a045c08b209a43e40a98ea100a6038c7a480fd123e1862071c3231f9a43e4045904d0b3e054c75085891112436407186030b6a20ac3b694ef04fe43ea071d0f902a63a84045904d0b120524aa6828706463f340718dcd057227dc1b4c1d125110c8e045904d02a63a8487c858905d2433c2cf812d1c660ed41b480e3029216d4aa68821050e482c15c938905ee0cec38690fb0c2609dcaf9908484bf011402f84150109054e0a98f4901c6097a0a9d0f9011641342cf80e30b1205242da893910424384914804504a2433c1748fcd0e7216e404290ed082a1064871863d21e5052620690f881c7038c87c83f521c6022c826805701ea16246e68103020e042c7a48251219e47bc174872b1f9a51f402193af246e06ec87381d32ad2421424580a31165038e87c83f521c6022c826805701ea167c2c48ea101c600c403989352b4a1cb439a860f241620ac9c493b302a60c8c0a443f589020fd4870448181ea022c82684812d1a3a82240d0f9011641342cf8589020e3d246bf87b71046094495190cf0d020cbc19190f3082e2b246e5831487eb03d487c8589011641341fa8ea1006224d4206c60d21f50fd6045904d21f2167c2c4805f283e10542b1840d21f6118430685b507ea1202071c0f50116413487c859f0b123734750803100a601cc39a882b0b6e34ec33980e3219d097e12890cf23de0ba4a8f8fcc811743e44878295210a0a1c2c4824f1d42093486782a9055609044838f49011609d4a3a87650ece487c411825f0ab216dc33987ca90db162443694ee926f162402a8576921f241c7a4890f123f0a0487d490f849e3a8412690cf120e3d2448f90f929de1dac3de87332b06243a48fc9071e92093c07e8ea0921f438c48790f302de0002487d0f90b1235fc42592f108264382483c907049a47ba483c24d219e22241748fcc9113073c6e689f68117023404590e7111e42123e5c0fd123d1de62c58ba68e73433c00c800d1b9a47bc1748fcd0d4e06ec4be43eb820622221bac44f07d502d604587790e72498c95080b506ea3722395c59f0f9648a43958821047e0c8c1e74905a68619240f086211b35237e8cb91d0919b014c2bb48cba11609dc89048a5914a35c416a48a5a422077a427c3e7242e158c841484394f629f451488d714c5090e12182b88f2740e413b906c8f0b0ae43b8c29b04a51386270820e8ec31e1419d46d9a70e0a9437e41ed978a291c23d8bcc83671a649c740f983da03e40d943bf877e251a32dd06505c6410a2fbc6ed040a063c4f045f58c1a2e9a2f9c723279a4e021fdc8a507f5150e0c2925087a3243c530434183a21d82038c0711515044612a8233051901c60888a39056201c2088cb3500e2085c2a18b3d07a22b6408888cb1685044638b8612811f0d049434071966a2ccc46f8543167a17cc31788031686213c51c807110d21c145a240718a862cf42f9862f1666200c5a185070bee01c446f821902a21eac3a387f325ee136c03683f1084501c646f8793165a150c59e85f30c5e200c5a1884f1472036410c839f02a2150446686d90dc6196c32e88690f561ebc3d3874703f21e0c4218291011e17d410c8151117a4bdc088806f00e21dc49c448df8a862cf42f9862f10062d0c18e91550cca135c59a4803843213e432a83311b4d17ce2f98a39042e150c59e880316862cec6618b330566232e4838b408be7200c5a18b3b0a8617ca427d5fb1669200e4018b3b0a862cf419c8b3313e6235a401cb350fe3141c35147938a862cf41548b3313e6235c59d46bb89ee3f622fbc543167a17d627b8b3a8a8717d45a0854316862cd4afd8a3907a20fec42745f58a862d0c1e885030cc61c3cb63820111ca1bf22a1c54316821c4c59a8501278228e410b83d107f6232c93e85530a962ccc0fe82010a4e1c2419883b30f561ea40d58841166e14d42fa8b3b168a193c2ab84ed0dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x390c2a843918096011c22f43438dae1b32193d03d17a50a968a6873722e508061008c27159e0c9c57142018a362c6205ac9d925c101d600282a50d890016002823300ea094c05a80750df21bbc509820107460e941d08390840311a403a8201016a0014119853b26a6094a03ac34300ea300405a820125be4fc469982e11a6d0d0e10080b500ea1654a47806d15210c06018800a80eb0e8c1d380750602392414082771ada4fdc6d94301860209446a543019c923914a778767104600142cf925a80eb2b34390807504a235140188e410df60d0c180823086870e8c1d3828104ee35949fb8daa86032b3410080b5242e1da4931876b0e7602d42f086c31c72114c2268d65281e386a03ac25100ea0c041798d3286031dbc69c414991fa22f203ac69d09e62b341d283a105e60b8c17893f507420014029859f252600c418e820107460e9c4de85b7029220a43018733126a553403a8217029e05d43a287470f221e643d5830107561b741a18c4c8d3b0e941d0869d06751f763b388230c1a51ea390c721005602d402480450096180c3ee80051a9e36346998a01016d1f7605a8045009200ac3ee82e114752b362c49428947700146aa8d371b8a280404547dd80221f72390c0b5008a012491993ea87230e4451d43c7878e02343904917922e2b345884a91a4664fb251dcac706da373a100c6ef016a08042a9841914760014119825294771bbc1008553074a0e84aa447e789ee34aa2facb3514762a4228ac44d0a2902d61d183a1071e02d212dc053261502d605a825b05022e4a12dcd730fce356413f8d68816b2e7c12d8039016a142c3b587bd0b0e35fa1b9c5870be902d612d83a3074e0e846f38e410b1600fc13f82310ed22e7c1b980a7016a361c6d54b9f9c1e1f9c6b94b9384fa37b25acc67b27652d1613f82731f7525ae4b596ac88db11b422d44498aea11225a1d15108a645e24c8ccb92581261e4c2898713b613148eb442ba54e34842158990867f0cfc13c4921a34a24824b5c27f213123ce12a9436902317a414946d78dae4c2236cc3371a7e259a016c0550059190633c88110c81145628a922b001e00446844021804223ca2a1c76f12d5083610686d88a5714ac2a14979841a25e237bc7e72221168e11185a28c1f1bdc307420783f6081a150c061054116ee04185ba9397011c0638887838a1f9c443441d8b061072052d5f5014914ce29991cc90bf217c8ce44df89be272a464c21d119123ce00b88f293ef1f9c4fb4b41a31a51ba59fccbb1c064c6a59ed6891e992cee38782232ce52ce63578a70966f1c1c3818cd4966b0844109821514492cce2568e7083ef1c0c0fb4b31a5761162597c0450832021203ccbdf155a2edc5cc8bf100f22faa596c16911992c56306880e953b1c346ae46158c2a1c2c3828cf48c2b31f43818c808c1709dc84b45a184ee3ee22adc2f323550be63898d5c816f02dc814860b0b42400c81982f91cf609441278fe11f52167c94842f9a06602dc8148b311fc21a8c340816f15ee01b405b85a1084902de81a80b705f20a0478642f98ab60be430a8a9c85f30be454ed035206639ec05b827704fe3ef47f98b3112da2cb205bd035016e405c2df85a12006182c2c585f52065182e2d0803f200502de819860b153a02dc73d4a9d8ab6105c30a460ba01a40d42d090030b16182c73d88190f6e208c3df87350f6a48a4019924d2065182e2ad8b1488af014c019858b29c2167c3da8d672a36115c6a6920b0c16085c54e93fc965b4fdc5978fe0816f40d42d09003016e5a2413b888f1f792c5617c8614959300c411894810eca11ec77245a1962a3c342d08ac91cf50fce306846324de0fcc4174b15a06a40cc2edc60d0b120b146c987e88b43168481a402d811a00b407e855d2a79168681985a116623f822d0d0330b061684786802d0ab60c7407e860d2a4a2cb48068413162916862d085db2065168681985a116623f84036903504ee09fc7de8ff312da2cbc9fb4b31849a02da596d0292066156c7f086a30d0205bc59345a18ab62f3481985a1201a104c81494ef016e16243b388232e2209347f045a190da40ca2add035165a400c2ad87371e19156e2ad90331cf602dc1268fe1055a16847de93f7127e2cbe16c834901152cb65968f0d0b423ef481a8603055a34844889016965b16847de82b50092025ca87933d018d168681a85c10ab639ec3018277101d156e15a85a10ab6400a2d0c6030b4240ca2bbc16f0aed18568198615020e3c3481a8b158c1a0a045e64ac9820e156a30ad0330ab6400c81a860d0b43285c1278fa88ab740cc2c485a104be40341e2859d0c2a3c342279035202e16fc93084630ab6208230ad033201a0f2481a45a1808a485c17cc6152006106420a9029201a2b244109229241609441278fe11f521c7c31e85a109a20be48104ac9a06618548018415201a167420c90290b1216dc34082511fc1185681a903329da1edc4118251049e3f847d494190c2a40a420b900c8c2b3f8401f859307b21ed490596890b421cdc13b893f05b20bdc7868fbd13c6022a17cc49d05f2022a202c0411bb908fe018850b0ece208c2c4859f0c364a8c11f84fb119908fe2cf80530062142c3b2920b047e1d9c411876b0e661624951807328f6233438384048bb7183481a40b79f52014c03685db1e1a) (ReplayFast.packedGroup 6 0x305a07ccabf183605442a083b30a0e139c52b82171af233a45a5852701f21c9c0c28c1d0a6a305a48ec91d1731203640684208767273c49984e7181a273c5cc8a57043630843848c1907661eac3f98abf11ca305c99e8b4b184602a46ff8c1d0a6a4c84b8b81fb0a021484afb8c1a9833273c6108abf066224ca4e7c9cf09ce0ae24e7cc1f157e30cc60c8c170e2e30849b68eeb184630744e78b4a9867139c23d8a5692670acc603491d86fe308a24bc029092e2472273c2ab09cd22f63198b7889cf139cafd8c0c89cf0ad460f8c21181a30cc2d885af182e2e6461f82b5183e1c2c55f821906620ecc3d5893301ea088c61185d506fe22f4974854d0dda13cc2808c1b0a824afc27384130bce1ff460c48bd8a4e14d498d8c1c89cf086419883b30f561fcc3a387a7073213e432a880302a24bdcac9881b0c6222f402a86ad09cd30ce6068abf187e308419882b5183e1c2c10c83b30f5606acb758c330bce308c15a8c1f187e2e642ea8ff49887520c68d4c3f85620aac6034c3398660fec1558c1898670aac60d4c31a8120154a48442b885606f22c0c3490b0130be2c692770461309e14e82b895db2bd4576847b144d00b6895802d2245300614086da97db409c1408f0497bf17f415c44a1894202dc599c2e10115128617184a08bfb17f493d46d99dc202dc5998e74800b001436c4bdd800a4912395c0050e550d06002834097af001490143eb800a0faa1a7c005069d0c6e002831a8d73001435c4921800a24825e2c00524311606002858091a700144694bad800a4c725d4c0051dad2e9e0029322973f00146c0409f800a027a313c0050c4d2e4e0028e22966b00149474715800a1c52588c0052371072600281c8959b001467844df800a137a498c00512612a460028f809477001471a4a17800a562a464c005119128360028e2a9403001499d49d9800a4992221c0050885270600289c0937b00146274943800a250a4b4c00512d126ee00289ba92df00144b74967800a259a4cbc00523d524b6002892c90fb001443e48ef800a23ba459c00511651cf6002873c92ef001466e4953800a52f249ac0052df5249e0029706920b00149cd4125800a0492435c00510d522be00288ae91fb001491b46fd800a1bf2107c005041d22e6b108bd690eb00144cb44e1800a1382409c96d16a6524a406c423291d1ffe68c8d1d191e37fc5c647e1a1fa44143979102898713142614625800a581c31247db85b20ba47e44791979e0cbc553478d85d23ffa3b7c2eb016d1d4e0028e47003e36c23a2cbcd01522dc239fca5301522d1a390c005285603cc66e46fb81520e0ca9446f9876a10a20f8c58903e1085610a8ade863f0c7c56546ef86561e5a36bc1430c8e1b1609b80b68d3b067c0a18633170a191c05b4633833e04cc76f8afc85bb1e3416e45b380220b1c6e945599ca222e228dd423248203b2241d39d1a4225da214c4291fdd11f62278ddc8853146c7f6847d1cda3fc42c681931fc6120c30685db1df6012421494ef04ee3ebc43885e31fce067c2df8559104220a441292291026498c69885d91fca1b0c05b859512563fa46f28531094648542098fea8ab311f4736842929de3fc42ed8efb04ee3ebc04b8fb503263f8c28d88710092120c2f1894b08ea18342c6816124c21554a3d8fe50ce63e743d9824d2e0603b42b2893f08262412214cff10bb63bec28d8fed0c1a16340c98fe30ed21d9c931882324c2496ca3d8fe50ab23e742ec84290d86104c1fa80b68a373fc428d85db1df5146e7f8860d0a3616cc7f381931fc6120c0248ddc8b673fc4306847d1cda064c7f184830b7e203c3f482771df63ebc024950e8a37064c7f185b31fe111f60c98fe31fe2146c306847d0b6711342298fe712223bea23ec1931fc616cc20a8fe51fe2183428d83c924c23bec414844f0fc211f47f345b38a363fc40c98fe31fda16cc77d844f1fce16fc31980b70d86120c4b0825f1fc9190625c86408c67064c9f88fe28b67176c7f8451b83263f8c02287ff03263f8c022880d1fd63fc430681931fc601142c68fe50b3a146c2d985d18cf2483c05b451b9fe218342c6882524c6146c2f08fae8a37064c7f1804509063fc41e4950f1df5064e0c98e6d049e3e747f884571fdd064e7f8858b1fde53843db8823032610a47ce84578c1a285a214cfeb1fe209347e7860d2e21064e7f78ff10a3609dc7d787371df6025c7da84f308ae3e7414a87b3032600142ba8565049a24fc214864888af53843db88230f6a162c1e18a170b3e115c1e785d10c65178613b8d608987130c05b451b9fe2162ca1d44839fe203d428d8fe329da1edc3ed8fef0c1a120a28dc5e10a36040408480831cda00c407a8ff11fde18345208a0f1f3a3f94209869d04ee3ebc04b888f052a093443a82692846249c076469d9fe2163407a945312a609347e745e19fe2163428d80831cda00c477d828105564aaca3a8d2124263f9a28dcff10a36178408382811df5178673682b501ea3fc47f7860d15ea0ac42f08c6f06563f3a2f0cff10b0609345068f9c8a370ad47f88fef0c1a2f32234d3f3285a13e49d94027800a009a1d3c3a704fa0a048c043a79f2a09fc7b44051833e0cac0998daf00a10e96656847b19790e8e29686af0f5221049524173842606d43a887530e8e1cfc95c81728743)) (q (ReplayFast.packedGroup 6 0x4b1406643b380ee36642b283b2888f01dc29e81d503a201dc92485650092483c1d9d311081e141c1d980b705e210a21d9c777170a0ecc177918087670bbc8b4917f22ba3b14185c4630c1a1f8c6984195aa1e0ecca49415f9da246bc2e190a8819f1d74404407780ee14dc066804900ee253c03b8049241e492469a8109020215ac9259311125a13840678997005202643e7850102be0c2c1ca920c819f0124907897e80ef4c440678049081e36642b3856b088e11f429f8d7100ee0652223c1910202042405c84e12402385422340cf80925a4406680cf2c4a537c0808109012a26040ca862909c1213e4de81cb126113f6179842889bb0bbc17880b6881f104c9d584dd081e13f442789e3a3aa0bcc80f484f8826002226ec41309ba213a4bfc02704a5103e20984fd26220f9c90b800927562d8c2b1800d081e13744bf85db1f0a0bcc781497f9f063b8c44cc28112c922461758a3889cb094c15584e4906f2d946c444e581da139428d483388f633fa3e3cfb704ee40b223ec04908f9024e05d809701262f7a3dcd18b0bc6224a32ec7c709fd190678384250846483c495800d10022a722ecc97f15aa197459045d191322242217c4590c21095e7ee8fdf0b0618343208ef90ba23f4421785650b2a02dc12b844f08a63f547ed85bf0d86176441788230f721ecc7d685c3049e39aa3dccfdd1fbe160c306947b1f35095e2e88fd10c823be402492170ba2095c7e8442f8c823be42e88fd11b3217447e88fdd0c823be42278453085e523a2e8c6411df20f4c2e88fdc8c833f742ed8fde8ba33f7c7e8860d0b06115ca768f9b0f7e1ee43b692630bc23eb41278e6b1522278a217cfdb1fbe18342c18fd508aa116c2178fd3082a104c7ec8b57106620bc41b8823169a174432080b68ba33f7c2e88e6a969b2d347354b579cd616fc30685830bb22d3636180b70ba3204c2e18fac885f18342df84630fbe1f1440380071aa210ba202d5d913d1095e7ef84051cd63f7430685db1df201242e88fd304a65a0c0348a191faa16fc2e1880f1f5a09fca87896d1fee3f3c12b94228ba321b4507827701ea543c7d644059fbe3f7402284150832020c7e984051df20a042e84405aa1e10147d68fd504ee0fca2e8cfd91fba3f7c3068bd90f8250942e88bda962b0d242504a918b1620643db882300da3f74129860d0f6615542b285750ce619124f1cfd11aee09dc4f18fac94af087c52b49e3927e1284072c3492962025c4f1857518360b54a9f8a910022055449680e48fa334c423187d10f89170e2e1827716292d260a180b6955718fc05b4a958ede432251fc13702762a4a50cc44f0092026403485ab044e537c06588c9118e042450c82ab1299259607e858d28ea21543b58007243521ee5f38aab06622ed242dc21b042e2a922d3d2570822169c4b2483b83aa074c4ca483982a256723adc1c1017e02e4455892c84af26f40aa8d2e804b060c12b80248e370e2c9d246cf9552175430883890d9e28a406680a9072e3d9a367caa90baa184456f83890d9e4bd43d488410af6088c57e8637160a5b1c2838aea8d9f14bc57e46bba6961d6a308c6bb152a19cc3088b808d772dfc35d8b69056a28fc1568b4901b201c438d822516ba141cb8b8a95042e1c3c5c089ad0f4e14f43c188390d9e0a4241cc07104aa095c5ab86d7872e50da35dcb7f0d7657ec5b446bb96fe2a545be86bb066e2d340a78a3f16d21b5c5bc84f716f60fec23d8b768daf0c7464c8b5d152a008c09b8b788d772dfc5b48507152a32645ae870f10f62e545bd8b4d064a2a545bc8143026e1aea342c5d5239d18465bf8b790c6e1b5a1a1c7030c2206ac1a1868510b61b8c41d46118e0620e442c861099332b645b4487386a225ba1eec0390b161dac3b4873b0f7a498c43983dd0a5e372264ac6231a152c4602c805b1621324e210859510192b860308ae098c3398413f8e5698bb54244ed937f00b2272a628d13906e2203a627c2f3227512be01896a4895b12b425780b6989b27cc9d2836a987f5424020942f2a6a0414435476f85d21dba032c06100c930ce1608953003e306c50b4c3193ea27fc611c097271530865d68e3693fb290c4fe46498c920cdc9834c1f876e2a4260ec3eb04a5306e14b826885eb0ddc17a48c982022322423c2b50026211a60cc7fd139d0636007818c85830a64b0e400380060b020f7c00303dd15e600185788d83000c360439d80060e7240ec00310391d6600187588eb7000c3ad475f80061d7a0fcc00303f11c9e00187268ebb000c3ae46e780061b9a40dc00310350cd62cf8334982f10649d549db80b64dfa4c3d13f0c1a44f24c2c9db130a261c2619022981b343c9334c0788264c7a5ffc27729dd076629b8191044207625ccc58707b5221e02d8059110d2e4e0838d3c85830b04355937496971c3caf34abfa7522a42032c065048e2e4a52bc18f0716076a4e7d39d057124ce2318c308de71bcc69184748e9f074c94543cb84261d3a1d9c28709cd03e607c8c0d063a2afc1d98933180e0c941e58bfe92672b641d9491d86723dfa07cc0f9180e0ecc56c8c0c8a8318bc40a40f9981a139c52b8abf042e24741d587af0f4a0ecc2838541169603e46748801182e14d42428c1d2cae308a07cc4e714ae2afc10b891d07561ebc3aa87a7073203e22a0c3b3046a) (q (ReplayFast.packedGroup 6 0x48f4279850107e203b457f82530caa4c1418e868b2d6a29fa245c2b51452086ca69935915fa2c04583852706fe18dc1ea43fd95d6141c3e0942504a219020f3d56b25e9066e07a8aa915be180c820860d15d6079c30894f10f521dfc287825503362c1428382b924ea40140048c2c8337180c07a819a83cf03d43018aeb243a2c140cdc1e7160618345548aeb01ea414c1fd8aff0caa19cc56f8abb273a17fc07883f107fa122c1208b4d1d065b7412a819b0ae620120cdc19b0f561ea43f9877f09b6052c287820f04421842287c37d01520a1226dca8f09b5122e33988b715be086c6d187ab0fe603d45658abb055a2bac829939d0a1e0fc457f848b2609103e0b4825684bb28a455d825d15f50836159800916ca01dc207850116ae08342b989f4841b19fc3898b65081e0024159850116ae1f0403b8843041a1ae4a43822116d1210e2b988628cff1c4c5b2840f0c2617bc2f2800905660ab45b182530a022d5c11980771be20ad4421922b001e37a450a81bd063e218c1b08b0514522aec56f867f226648e4b6b484396ca103c00482b316c614045ab8077056a165449f8361108615cc5c290db13f1103e1568b6516c6094c03b82b3081e002490b93ab07ce0984284800d127e158c1258b8303b20e5a5b4c04b12ed103e2078b6580121c4cb308b618d3a18425aed11f0cf2448a18fc16d10c6059c28f40098012141c35192d500122b646bc8b950c220c7c319c63304ad00265ae8503242e00441f38567256a0984004807727562d945b08bc296cb4754175913096c30a047a982e91e052d7613086a296af2ecc5ed8bd517a6330c5544b4da49e4e7a5a4c0972c712c86630828104fa3b0a589c01f012e224a0d9c59503652bbe08380cc95ab186c55fc01d097e095a443c25705de442a0c9c2e905ce064a379c041184652a444387e28b0f161c3794a9d88f62c4a548c2210a764aa23cbc21b042e2b9a341c3310d062c1c31b8afc8ddf17a4709453d87624b6c29e431f8f2e1bbc18f42759f1e09d485b44d98e1e136251fc503138928e628193c894071c5c11292d30aa1278e6bc814293b70e5c04248478b2a188c42349cf8b3a4d724e0c00f002e15f43fd49979d6209fc1e089971d4526f604b94a9063635024cbc0e51d2a0b844c6d4a104ad258633288c4816b55fc05a868c8047054401146258c4a127a4accaeb064230d22c5c0330b16505c3b94953aba62d224a7c7090e0e2ef21eac70507aa2632498d6cf24552436110853b03b5242e15e839c90df541ca90484f9c4206f2426c8d9105d1f8e0b092bd012e06e40e2892f0052256414b88fc89a7128c26940a593ae0292042c0850832011412887e3241e49e23f1c7e310135b3c0a14437886e3d1a3f1c93f0c8e1f7e6ce8e43126a342a042c251010905169dc917e810b02149f8893e810b050c0229217010a14ec3ef408593b6011404280590392011490b87df23ee05123efc16103164f423e7c25122151f1e2ce860d12751f1621482e92cd51e26780877784fe3cd23afc42904fe40c23aec27f20011bde3af8789052106a60ef81a90c211bce69d935b17310b5600f840d05a91b6e5b084288c93050c28cc25707d328fc5774375aba6050c12b43718de62702185c647155500761858eab226e007437b9112803b0074301830b1d560fa428c8375224a507c1b8911c8a330c2c755913707d23d5489c83ed082a0f2488e401d87d20c2c7558045003a48521b8c24f08c61f7c82a87c528f900761858eab082a011428c927d003a273c324401d8a320dc436d801c8c9344dc89c860d06163aac20a911d17b22f94b67846317de2fec03891250a5e192237bd13908ae49c236dc6db2a1d14661858eab020e3d5401b80f5226e44e42c1860d06e2146489282ab2ad21bda37ac82324c648fc2ee46dbad9e178a324c44d22690c2e89b91390c1a192437a90550bb63d5436d91250b7e170c407908f04fe025c14a910504d20d24191830b22391b6e4478375003a41f2324c06d22721924892842506ea176c7aa4649a27216fc36d806d0dea41541f484250846183462885c3101e0124847827f0f66178c14a91050aea073ca1182570c92313a1bac3e908fa1b6c1ba46f79a42423a36dd13701063aac211842504a60aac03494232272176c7aa81090202286489285c3211e025c1b382691b6a169a20dd2dd08363ba2345c7090d1621343d888688db3140c144466d8a7221ba314d5a90ad7050c214453d8e121c14696451f98021b6c13a8fba895b047c9cb43b3921a147a0cac0b91156276203bc04916c6483c03b415f8dfa0d344a9407780920ecc03b81c5292e25dc08d81010ded01de2238d990ace0ecc03b894b1c0a38cc1108abe80ef0ecc03b8d990aca1ddc2b58567088e4c44024840f037e072c427820909c24ac40af819523c20bcc81641958a7a06542568bd28a7b213c10481cb0ede19b43e783b526b2154401386ed28fd12b63e3827705e642e20afc1bf0396213c10484e10eee14f431486d9095a1dbc3ae87cf02be242c8df47cfa962025c3fb80e51f6a295c455896909411d7625691d3098e40720afc5bf0b86057c4b0863f216118a63bb819519c2335c314850d08c6057c8da462997a609dc501453d8a7a278c314901505e64722314c50d19c114f625691d5098e407a1d9c1430766) (ReplayFast.packedGroup 6 0x4c9436b8c62815707cc68c8b8d030a323c151837d09ce2c5c10c839f1a3a1ffc4d682c90a5a02ac3d787a726361d543c1827b25921d0c09783c7029a03740fc41f39a320a8c647821d018614ec2ac836518c6248c954812d06c22d2c58b82191a3a26b43d387830e0a139c68d959b119e07d46fe86e303e609dc1484365962e0864273836525fa1e643d38b4b0a79156629d80c3043a020c2dd9315018626fc22d8391089623ec2e6855919f1161629a85010c2d0abe38283992dd6564c40186550b0a51542ce86311042208c9148763055e201c2f586e6939332ac0cd8c651ac632a245eca51143a330c526488ba8d250ba37dc67911151b5634d89f68c9b167c9ae4513846a0e5a1bbc33510310c9e5d88bd126362f2a028c51319c627a45e98ca10566066c63b837700a2339490e96e30c220c9c45e40519942144c67182b318ee066c1958bd306ee27a453d821707561ea442087ab0356193407e80510c224d6437289c919cd01461958377042e0eac3d787550f561d1c37d805109e6149cb8b451393d229ec5e98ca108f6335c1fd8cdf151e184419383830a2631dc55986d519c92aceb71819b117b149c02846d58c221b540cd451399422b646728143033622f41978512951f27a43018ca114f611ec66b83fb19be2f4c90e80b919ca2a3c6738b0d0c8e2e14197966f070a46048a383b518ed27a6650808303362acc6728acb056231dc1988465004e390c4f4426784ce108a565cab3056a066c6508bd3056231dc10c8ce7161a0dfc56585010c2e2c2c293931b19c12b2e672819b04322a3c0fa4ab3abf632824f4c083278227766df80269393149c27995c68c9b08646d187ab0f5e1d1c3a0952f19be56b41fd822119ae184406d864c938b0cbc00e495390de254a272c71109c9182e305914688e3113c238448b891647d24a3c69b2579076609681d8835f08640d78da290cf13ec660485f96224dfa40bc0531c1a08e23f5c5350a9512f625e90ae8f4b0a0479b405ba3ee4dfc5eb93ac80b3016402d8017020e272a37cc251228e1dbc12891470086517c44846bb8b1a5ada352c083004d15661cb94e728be2e1a295c5050d45144e37c8256869708840c342a397b22f345fd834b17f208d456c96e300e235ac5de853505462fda1a5cbfb15660d2c5fa8513177a1c5c9448eeb0a4e14d45f7807117ee04d424386370fd5144e1a58bf51566330c5f742a38e0a2acc10883b10f5e1e943d587f306962fd41518bee894314e497243758ab2385a1a5cab306962f64b67850117990d2e1a58d6b072e18a21a5c34b00e22fec1c383b50c510d2e038813317f60e1c112871725160e541a58ba506420dd21a5c66f02ba55fc92b85b304660aec0af834b0bca0a741078b9b01a60a4c4dc878717f21e3c197881685b7128417582da89cb197c3524405830a1aea165c9dd01f1076e945821f0322219c34d81da85934bd4ab58512854714ac36e83dc84cf01dc20f4021844e020c4a3842307be0f8403485ab004202ec22792e10556040408481250496146c1658fb28043020c21185ab00d2251c1f083df044e3434155824b0546169c27280ed0a3602d44e29665080a038413380208547020c9778d0d00d2089c07385590aea0b2c4f4801f25ce0b2415189c88d3736b40e893590d3615f40238acb01963bac37587170676495442f49d793ae3862565c1d1038a041c1d080269577167c913935c8d371a6c0e881c50aa12aa6675833a805b3d740168eb29453453c82d8eb513f3167c949427584ea09dc1408f30854b0a947b14499a76e126400e42839a423df20a9c28302a5279e7519101210e44243e890fe92c733546398c3d13ce2be248dc27f2d3120e611a8142888f114c22343dd89ee20e204dc27b07b901d604d80748bc316342f049178b0a2d621a7c295069d008600780209163003c58948a78136306a257c03f095d085610882148b67007c2d9409f840a027a452c64712c5210e27c92be83df14a40f74719973e083a367c89121551a2e01987788d07017c97d409f83f6027a33fca5f122e11ec48d4633962a24fa2ecc901061e057a16dc0b701160b6c25044db9c76218a245c3b50037224400d40d7a62e2f6a06ac0d701aa1c620cdcb070172066c12e86cf1605066e5758ad916c202e657580b915be1c5c57e8b07243a4a2493e8da1274e2c1429384f315fe2c0432a86af03d621e42458aa881732bac12e8b03160e1c0c1d48aa9017228a4428847b0f562bec0d583fb243a2bfc5478b0515fa1954af4819b0d0502e65838aa906fe09741d4822115d62c0c04195fb05562c1455d8afd0c6e5b2456b818f01725a0457d84db0ae6516a26dcafd160e097458185d515d61c0c3d387a90f0621043a193b50d9609542938b010a9a140464440b995fa2c141d48b0704ba2c0c45880bf017224b445588a70bb222dc547960b28b5122e1c28b0683c74c6c0f1889a88cb18440a1863287fb51c4452425d85662b7c1fe8b05056a28a412e8afb15d60fec57f846515f9097615a8a2915be086c1fe8b0509b6083418e8da30f4e1e0c06d84610e12180c55482ad09162aec12e8611019a48f412a8a1501524f1c4928641a38229fa26dc2b51452036c2308adf07fa2c14384860315d62aa41568abb09161844054837d2dae4be43d587a700da1fcc3c18425083e)))) (q (q (ReplayFast.packedGroup 6 0x203a42ac169085106964ca8f6522fa042408089bf085223f40e6858d1322021476089951eca012407a816110aa013c0d28028937f07342c68991010a3b0407a94532902059c830824d221126564c880851d82029c3c4896522f926468a7917d12c30734b4447b388c2118cb819158839b073456846e1a2fa16347b287b3213e1b8439b8ec1010a453a3d9d17d1eca0b143b587bd0b1a1e244b087b31322453c40c82511d81264604289651d8125868be858d1eca00dc16287892426223c8b247b388f21ecc04282528f6745f47b28737229d11e68be86f308f21ecc0e685650b7a16347608031046230bc3b587bd1032453c67d91770d861b8c8bf44798de6094a0e6c91b012e073402386d522120b6417590d522fe24bc04f877502b224b44e592cf00c225849a141cd923610a46e182e905e6027c884917f0c460734a82892c839b0ba488482f322fe07349678a0d268507367df8097039a11e4136896f2685073661083bb0daa10a47df80970b1a0a1c14a9061132250340e6914f23164e2cb28946b1d822a2c4ca4991932232548a74991a2ee025c1e984c51c161ed4905899108aa4a9c1aa896f06762656987915905ee0b1c11c8b8900a63b024c8cd7129fe594476082f71a2d25467a2828121ed1fae78482812061135e1a48c3280f30ad4389807909ae54248fb86131f6a4d1c12b83e9267a351c4318bc289af135c99e8079056617c60a196cd0a670fa41cb842889af01e41598c9080f314cc03c82b30f82135c2b9453380f237c44a882b30e26020430985ef0be24cf40a0839713e609ee174842880f31f0426b864704f625446f880810a66140438986130bde17c44728ddf0fd6126c99e814109e61f0426b82ad05660ad45c58079072e30c23f5c53526e117c699e82b5003e462c3ea45338e26184c2f887c1267a0acc15a929f0fd638b40fe853309da233c6d2801f2316310213dc051033637c44a882b30e2602043e0861309ae17c42f7827b0a022d5c4c89359132a04dc12b4995856a409487a499180a2066c15a80cd0c22218c09a8de9290e095a13dc0510336598471686110a6609ea4c0c98b289a0d924a8c2b3041a4cf44ed494f89de252600e88631c512466009898125e651a2474c6f3257a1a6c1294065838a0192451c4590335162e2c5942690cb13ec70546f7873e1bda390c57d0e4120eeb448eb490072ce453b47c588520ba44f3456f8ade09248fe475781b2036c60545ab8b5601a458d46bb93e24df22c8ceeb072d148e209880288eb1f14173842f85de095a17dc8a305f509c62c886ba83f3060c0fc417589ba08143b78fa117160ed41b0918f110a149c3ab825112fe3b1c25784b101c6180c8748a7f1482085c09b814f05ee03f419d8175132a20ec981870d105a1d1ca3488650f5626d41d58b5a840b264421441798b2a050c5a9857d19b209c208ecc650336047465188d700a10476632819b04320ad465392db023a081411187a91082356c6548051085e15443748cab0a4605e2217c19b04320ad465392db0f5221042938919085e14dc6558179994a18dc94a411d823a3194663825108ea328c6ad956102f22eac00e417980da088c0cd84f302f20c6461a4475998e01b4632819b04320ad465392db0f561d1c1a28ca91b7a13cc62392f6823b088c632819b01ce11d4b4088e904161bb4036824f2afe154c61a84f302f10036006811c922b27cc0c7836a84c7098c35c48fb826e066a18cc31902ba371c107466b995a1d0c27344eb885223d40b48b2089d3469c274924109d619ac1018926919f0e5c49f48a78e16253c5df48698ac648ea403d6a905020efa3a7c50105f1100e3a792888243048420192b49007105412987ff0b5603b43e6824a829b0ac40a646f3820e1bca3ffc05d00d2108a3f9c3b5023e51841a481c7114e2eb4167472580961c9238ac0e917511c1641688471e0d1b8e9a18a0d10250d1e65787ab03560d1a36bc0a701fa05b2336c2e905b23f2a318c631095a2522318c4ad216518a609b8aaa80cb1f8c379806504a517e614c87148bd717342fc4585a38628d22afc049019515662a5854d0dd6597229cc2d91f8d106e4f58950878f05b4797816f10c50e9650293f711e90df65a2842886cb106c12b42c989062372157ce6f05c23a6213dc13504ad087627d805083eb00dc48a41dda5b23a520d6c0f7035905360a687111dd601420a6c14d15b22db20a6c3a915c604cc0a183a915c60ce412b814d0642312433284d71981053619c814304ae0ea4571814d06422d3c33284d716d905361d48ae30672050c12b8321029a297433284d714d9053602881dd17462b640a641dd80a2199426b8bc7029b02ac7eb855f074902ae055814d162e07740978321188a199426b8cbc83bb02ac1518b8d07062c5c314814d06720e5a0a6c0ab1886191c0a189c7016d02ae68e814d01562c5c65e921d1a36077468a8c8f066202ac3828a83043627b443481f38f561ec43a387f3035606bca978055055d077628083fb2d9e3a420a6c8f100a102ae0558050825f050c4e3825681570ac4097821d018602ac0c8853903ba0e3c29c84e7050e19b49e6849d0b0a32f2097c0ab05462c5c647821909ce0a1c5c68d1d135a1e9c3cc932518c604bc690853525c504be05584e705462e3468e8c8f162e08644d687a70f32) (ReplayFast.packedGroup 6 0xec2149c0910c061624a7789f90ece0a4c411859b0b690ec615a86032216421c2e085c30d16440423e90fc870f056c0b983a9065a180c1c383b107d63d2c88590870b821fa21f5c3a92d990ec60b983a92d9a05cc15a8387037a291c10d815b07520cb45e78da30f4e1e0c5cb80d90c0602442c4848928ea1d9c41185b528f6166c149438782e60ea43018d21070e0de404883b10b1212241f582c51b26100a244c0910b1205cc1d4815b0c0609441268e570c823c52201c6030fd10ec60b983a906f2056c19686031e96442c4889100870f0ec41c343eb812205cc1d4815b0c0609441268ec30c82418a1d8c15b02e60ea419683b113ea0bd21d8c18f11ca0d6c3e081730752056c389822100ea2eb419d43878582124a1a3c1d526b10d16a3c943685eb4cf45e1425da67a32aa0f9c21715b905ce15996cd18ca4cf4081415b8566056c99e8379107214ca0adcdf102b6180c15982b514d232ac6328bc304ba327c06c885106fe01bc2f687a7253a18443c18799004a37fc1488c53194a0e5c479415b855a304c1568c0905660ab460182b514a62e5c42887af0eaa0dfc99e8b470e7e03e41a28ab880df00cc0b982ad0e1a01bc10c89ad0f4e1e0c3d7899d1be2328461a8c09193e0c940a787432862592c12a817d18a608644d687ab0f1e0dfc46b81370c7e328c17a85030cc6205415d85cb02b6317c4d0417380de0ea41968219135a1eac0d58ca9186a195c4b98ca080df0864019806f135a1e9c3c18df1055a327cb258c0880df00cc1d4821900de0cb415a899918a632a40f9818f194605746f88221055a083c65086472c6a1c84314412f849a451a037c033135a1e9c3c182ad066e01e412982330066302491e96fc80670a8c6698af5068e0e0c0558385006631bc46b89b9198900ce0558af5026e0e0c019806f0806095a037ccd307060d1c38780330a22315c35882a3070a2bd41908c3905620aa45ca8a73181e140c10b8cc502a215e40c493a7199500ce1c182a319a60e14055863f15ea04dc1a389af16e204bc108852f06420e1c61c87510e9a1d5415882a9172a1fb442e89b914e6303c279857b198a1d141cf80d90966133c2eb815102e61c9c2448033103201bc0c0929a870f2dc457a80ab070e0d14158874514e50d1e57a8347065e33421a3c347070604ba1a3ccd115ea0cbc668838315ea566c669801d0a120ec49458c6f06f60d1a1d8caf52b360e0c00e850919a633440558361068e31bc32384030c510d1e11080ab0c6e2bd41c18caf0432369c1a387a70f521b7461c8783108221e40ae957f0a5208cc6538ccb03224db41078cb3247a0a6c607438387620e0c1b080ab076a31bc1f58af511ae331436c8ca687d751e41c143b1979a334c1c183b515ea566c66880ab0c760c744d78c6f043216943448d630ca619442c185d326bd0e0e1c18b7101562bd41f5851918de334c314869b043202ac31f837b076114660558af5026e334c19c82b114e6085c0558cd11a020ccc61c43eb95ea0fac63783ed8672191a1f5c0ab026e0e0c5b883ed08521a6c1f543ed86f6334a1f5c2190c5e0e0c5b883b181564d146658cd30a520f521c1c3b107060a8a1d8c0ab0276067c2b541f3843207cc6d143458a5e56c2135c27f04fa3dc20cac07b04a5062e7ad91431d6249fc890414b8c1a17544b1414180f648bc614410b8e1e30aa03dc25100f5041e3068d6681074fc422c407fa1ba183486f407b810601ec03f8b4b056217c2081c1430a6501fe03d867301064d4c15a888100fe0ac4648407fa2864464083824f1eb6416401c864c80f701fc03d84f301060ac4057c2b51102272203dc08305620cb403d80af06f2041c155811d1a42042a03fc08305620cb403f822300f6041c155845f0a76040c5ee86b70329042e15a88812232218cb44407b80da0ac4085810700f5042e04192df065a040c08581070556050447e897518e22ec4450814b13260a0424c414b982e27d47b5855c8283040c08588fd055604b404182b52c82050400e8177182e22b455389f50aba3dac450414189e6040c08588fd008a020caf08141094e27d203dc083065a01ec12b82b50a3209ac5e6890317622f3c453818b01062a9c10c83b10f561e541a28bc9049e0facabf814b17420b84a6a426b8556020c196886307da15942ca863304d51466041832d0a311576349845a832b0afc12b407b80f6042c1b0804501061fec1bc40bf817e065223ccf630bb645ca1fac2b106590736083888a8243188409041a5ae2e02aa048c091010a26420a2c18f121903261288078812345f4760891b0122094c760906100a625842c68031034a0734118876b0e66051422780c900ee1a6c8b888d5085105162c680911d8200c40e682310ed2498c830896122ca49b49218ac922b211e420983f5088e051223cc58d01223b0401881cd04621da4931916524da1dac3998765245a418402981a522e2520446a847b08521dec474909e812307344b08ec1123601244ca81a50122025c126950f052a178c23c84530572295c13440918b1a3b0401882310ed2498c3b587330eca246c4b0909f245a3b04126910912ca4594048877b24da157423d87b322b20004209816f22e125960d2847c92373d9448d896492c325848a74995a2fa3b0415689950b7e17048b28d21213d26568be8603039a)) (q (ReplayFast.packedGroup 6 0x296048860d111901d6113875b0be100b630b801127821bac11196c705620654113810100f6108c15a80f5068200b498896b5065a22048908eb12232015455f9444805b01ec21180c101761a340164011856201ec15581952d02331cb3e806101c201d400893c10dd602d42778423005b2bc4196801c802301d4016819500f6331c03096810562089c111825b0022107c1f088b5014a191c93c8397071e14ec77585b312461ba42e384ad11510296111807b032a089c01680112d02331c030825b083e0f841ef92ef2cfa0ac415586eb0de24ba47758c83089a0c3c05283970e31004603a819500f6331c03082ab00221bac37885090cde320a008c0750a1201ec0ca80110a8a00b422d888f08be1ba4b408cc700c2096c279807501c24bbcb3e82b104460aac11380f509a213c4076843b092e125401583e507224c642bf89e104921102076cb83089615b44934011832a01ecb408cc700c2096c03a802d01c24bbcb3e822305560ad497485090a6a13c45c18625124e26ec0088563242a145a03ac02d056257ec11a85f0805b065403d8cc700c20ac4155802d0e1e57ec6de85a90d1e098403a8979023a2f0c1b081bc805b01ec0ca8cc701c20184b4082b1055600b49e086eb031602d4211832c816b089c07697032846146c2d380b5185a59941f1804b28162c2c467418b805a4f04375807b032a331c07096810556089c0c580ed2e06508c05a8c2d009607e20c5c07b003a59f421184ef129e38a48fd85c7294e27d2016c19500f65a04663806104b60ad407a802d0a1213441fa8881031500b612e807b032a5a04663806104b6107c0a28501051e218c4478b8500590a3e1588b56851b12b48f7425d856215ca12dc0ed2e06100458d414b856a052c01941f984ae069647d805082f314ec3244173952e2cac3f38d1e82c30e6c0fc415b8cda25c20a3c50116ad051613081118a0e191a084c96d1a4102b652d847b186d01ce9f48091010a45448b69063007e12942c387ce80cb175401bc06f0065001e0328e57006e001c59081091d8602442c4814724260ab46908eb880cb001c039810900ca02b47df8947105a10a41798ec50b2a0b849c78e96821301940568091000e01cc761860d05462c84024950f1692251c21482f31d8a051437194b080cb3a8c0568091000e01cc761860d04a625b44478eb90b7e1fa472b804916921bfc032827a815b0ad4048800700e63b0c30682a31642040408480ad049a25fc36a8c2108520b8474b40ad8212025c0248ea30556094ca4993f70ada25340c78ff7063609ea039cec31d6a00fc003809108ae4a0c74087b7052a208c41d8b2129260934751840905d619cc9a18ec4800f024474480071d6a00fc7618aa30c1a17043bc40079d863a2450885c1000e02442c4860d0bba20d43b6814726263a740248eb70852301c0904007800e3b12010c03f06e500062ed8000800f021417982e3085212b474b4001806e029c2c480851d8603f400380851d8603f401b80a7037a000439692290042104c8ad848312664fcc8b384d10856213c05185cd089a112c24e851c8043021405384791d86000439a882b0e5a482c01080fd00e602b40de8589079e16dc51a8111127216643ff829504962e7415c40ad8ce619e4323918080e706f40428ec309d605bc885824d12720f3ca1386fb0ce60a1c8c08595271e05e2010c07300024abc0104073810a029c76180fd006e1624003c14728a61864ac1876b000e456c39d80ad0826067c23c81690ad5008604280a71d8603f401b81bd0042104c8ad893322ce350c6904021814e4bbcb3e8ec301fa00dc23c80210562093449c83cf103e096a010d10b183a00840b7819a8003029c0428ec301fa00dc000807300a6015449c915b049a104c885816f08f1051e2c494ef28ea395a090c6d5012205842ca940d23ca012c96f880d0242051c8858ec322f245cc8b3916d02de1a04251850d09fe1fe49168813282242820a3d40d25be02442c481610b2a4794025880d024218340b9814702b645848b1915f02de1a04b8884a30cb9056e04881610b2a50348f2804b25be20340908173028e18342c485c31026056c84d876710465c420b9cea32202170c409908682b70244a0692df02c216548f28047101a04840a392d506360c745ff82d904a61ffc3f1945d20fd051e75e8ebf1d863aec30684a3034904463018555132903fe8a382e3219903763d2814681a718dc32a84f51be501be15680d301ba4cf412e81730c0601bc17a40dda67a02e2069c17307520e5c0b983eb02b605cc1d4832d0c06024408880d313fe09441268aa313fa162432040d3856a056c0b983a9065a0a4c3d4877f022202441c380a704aa0374142858301a605cc15a815b07520cb414987a70f06294c3a18df114d5034e12a82b502b605cc1d4832d05261e9c3c187af0e82024405386030436034c06c80ff0c820a32069d493014e0a3c06983670ead0a3e0b9815b18221c2404883a9065a180c935954d049a4d0c609863920c903761c3949304aa0ad40ad817307520cb414987a70f060244301807904a63a8c2c48031046603746089343175e304a06ec28d051e036406e859b1bc10a4e65783ab043629d2088c091070e029c0ad817307520cb415a8a47179e2e5c10d87091b4603643d3926b0f0601b414982530222) (q (ReplayFast.packedGroup 6 0x12345e740c38b960cac19080c28a1b135c16d44c38c3e192a0c3c2f304ad05060a58141016a210c9a740d78b2a078450940ad85be3f0a015c50d1b7e143403b81870c2e06c4126846504a203340ea869b0a02141c1338e8d1162032c0158619093a01446fd82371646130c06b860d015a107230cc88500a117f64ec85fd12b61042286c18704a2109430b81b1049a03340ea855f11621bb49e1438385ee4ffa0c3c6170362061c0788444830f185c06681cb03aa1544376854d030e0ed41b080a7063a27642868255265a30641c1888103da0a143c087ad28b6319230bc3470199130e2618050815b18e47124011802202b21e8c01107a117ee00889468beb004440145f180222f7a2f1c0111231177600888e88baf004439045d380222bb22c2c0110b09172e00886b28abf00442af45c7802238ba272c01110bd004e00984e48b77004445e45b78026275a02dc01100b516ce008867e836300440d84437802610da2d4c011169111f6008847c8b4f004458445a580221ee22d1c01118b9166e0088c3e8b33004457045878022309a2bfc0110ea515e600885f48ad700444e54445802211122aec01124a914fe0088b2e8a6700449bf451b802258e2071c01101c5146600887848a2f004c70c425f8022097a121c011048507b600881ec87fb00441fe442d802210b2286c01128fd1236008848c8817004420544ff802249d2278c01124a50ffe00983fe8543004415044ef80224962273c01123ed13460088c96899f004c45d44b38022482224bc011196d03be00980ee892b004494e44938022462a244c01112bd11e6008912c88cb004429f4441802251a221dc0130cd110ae00986b4880f0044a51440380222752200c01112510fd6009887c87d70044a8743e5802622ca058c01101610056009801487c7004c3e143b18026321a1d7c0111b2d0e6e00988c6872700446b843918026197a1c3c0112db90dd60088a6486e3004452f43678022549a1a2c0112a110d0600893a2864f004495e431b802622ba0f0c01303c10c6600885e28607004c45540cb8022032a063c011018d033600880cc81e7004407942b980220ae217ec01114590bd60088a328053004c01442b58022292a158c01114390aae0088a4485270044528428f8022288a130c0130afd09760088a5484b700445154249802228da113c01114d9088e0088a608423004453b420b8022289a0fcc011148d07060088a70832b0044537418b80222a120bcc01114f1052e0088a808283004453e411d8022293a080c01114e903d60088a1e81db004451740e7802228d2070c0111511030e0088a588183004450d40bf802228f205dc011144902d60088a62814b0044524407b80222a1a013c01114cd00960088a308027004c008c011004a0ad40138382804b0094013d5fb0022191c352402580220c7415880a5004e00946398b7500f614d46608303199d01ee008807b13ba185a013c01100f62774b674025814a004418e8027017614d405f80b5018200946258aa681830ac456e8c690a5e04d40a1902c804b004401380bf016a029405d936d1c4e0ac41bc831d2cf60ebc3d387a90f061e6442080c109ce19ac65680df004a09541a28c548183004418e9605112a2bda05fc0a50176389c013801105620de418e8b5b16da01c45b9967b0baa18dc41e86dd1b4d02ee01382b101762d6c5b78b6d00e259ec35785290d09009e008807b09e64f0472180268177004415883790e060c7405a80bf042202ec6ad80c118da31a463886af030a375a060c2112c0a2cfa05fcadd15e659ec43f40bb86f2084405d8b3f18d102ee108852f2c0a0c9c635889f18d902d600882b1063a17544be8c4b1761029615a8cab1102029405a80bb1952066c10c8011063a01ec5e1837f004e18bc05787bb0a4e1b7430b84f31be502ee0cd8011063a1c3c6de93a709e60144b028610816b029438583990446004418e80b5195602ec0cd8ca5193e08644bd86af0bce1e9c3d496b9103621045e1837f0d0a1e6c2938675030e32a205dc2b5110102d615a80bb110202d205dc0bb0022082c3cf83f1014e029418e89b715f2333c66a897b035e1ebc6648755080e23246a98b75030a4cfc66040b5816a3294294805081770044105879f0bf6039c111870f1ab6061c59d81c106e102d603d80110562029418e80270c5e5b34057c89d28b502961588c6480eb0bcc88d402da24e183489440118446065411382ab056200440169423020201d40528a19009202bc20986170eb62f74a0688ce815f040403482232e060c8c2fd88bf251902960ca801100f6088c1558101005a508c15880a52e06341c191832d0bf60d9c0ae8a1725c224b40608bc3072627fa052c195005a01a4616825b0022040411182ab2846089c05285bb0182191c368859706e902961588195185a089c008802d00d20aaca11810104b60d9c2808b570ae627fc05f8464805b0044158807b056a00b413380c306360e5c4f98429014a271a016c0af005a0ac4b668075065a088c2a886ed0ffa004408084f3032a08cc2848cbf07420c64097814b05f902be03a802d09e60044158807b088e107c1968179015d01d600882b104460aac0ca870f2bf6061c03a86f10cca26ec0e085f080eb00442d18223030e57ec38782b10556065434f80750282317c32481c1124d) (ReplayFast.packedGroup 6 0x93c88b91190c1a005458e905128f6176c4128f4d24c601041f585e12111005688b9119163a176c7a68041002a288413f86f3063243f412b84b51ef60b8486140158c1a005412b8e9d0ed21bd43b340158bb63d3430686f3211217842e0882f2626208c887947b074630b482840098042015c02c800900ba11f400a8045263e02ca00ac05d003a105403e8083089a02247ac8f4f1eae183493080151049022616285db0eca447c04492290c06093c82b946f0e3e118427c84f50b4d02ce02285cb0bb6451417982e304ae517c8654083882a0074022920f0b962d7416285db03361d9412784f924521c7c82b405d808a0174059920f00ba02cc2ca862f0ce60074022845b0106149c20a927d00f224c429a85790c8605cc572810f01be17541bf80ab07aa13ec592410fa24e176c7a840df8212043a059c5cb20ce0a04084405d803a01742298aef043a02e202ec07924fa53442a6854b03fe1bb412780450632185a004c02100ae0174004802d224e176c01b8f5100f200b400e80b30d46503467440b3882a2c9c67984530156230457440098042015c23e800901660084022807919e61a8c7188ce88167002400e844d006e01f404484090bb620947ab8015a4c6178479380a30b9a00546f480aa802b12ec2518257002a3d4a044d02b1eb21fa42de85c102a6424a004c60d20563d6412782c520ae1d949148009089a00744c3860d049e415c7ac82c50eca48a43b5873b2416181c2c6825f223e1c7c987946f09aa037c23d891f121e02cc04481a30ded0026004814b08f651bc6548415223d054e0518de90545043e7ac83f31e9d0286902814a80bb017414080a120561834204824f10423c4c914947d1e9e105401b40a180ba0284a068ce90c8d028604282772942095c179909701ca0b6a02ec01d00ba04247ac80a1228a1a8c087805115de13046d68256821f114c89e86c30972347a050c01d00ba04247ac940d227a028412b84bb19d22fc2084c58d03e90286a50808480bb1834426926e80b3016420c82f304ae14cc05086a680b34f948a2860d083200da02bc02100ae016402e853e80b34f946cf856700b213647e0405988324f946cf85090ace55fc7e0405780420164894805704be0084127905922420084022931f0211015e010807d049e008420a91212286007402c9129008a4164084859502a6015c230946f245220841e7815b0ce64e3a02bc2570076165482c9121003a0fbc8f2913f1eb6069c02b913109a6517486640578b2a47947ad912120b2015c1e28621035251b424f909510c6043c16e41a98b2a0fbc21f4153a0b2011496a844d28be44fc86684d322624f8c21e8014821300848a1801d0b1201142e3849905e64ecc12b8821245218f4898851529a2481a02cc02100b2054c20a810908c644820a9c02100b2093c12f905922864484a3e922910420f3c33984990b2a4b7c9c7815a8213450c12790590b3e162420a912128fa23449148287104216d4301862480b3008421393e50b8e061c20c84e50a66305c02c845a804300840a981a91d623abc4de85db1ca900860d480211d4a3ac4757860d03de095c01d81090fd239544388ea7132e07762c18d5e821306a475885bf02123a9a0d4c1a91caa054c4c680211d4a0f0475881dd0b2a3abc30682e105463a54423882d271d07760968a9483533ac474385c11d5e18343f4415382a6077c7594153800e10bc0108ea503de054c0d48eb11d5e18342c18ea71d5a001c364827f06e63a1c19f81dd04f10dce19382a3038a4c820d4c45b25aa06a20a9c00700423a940a982570096517c1b94153800e07bc09680211d4a3ac41d7844f02a639521d7c47d035107be0108ea503de1654a2e8e95075e0f761708256875f0ebc9698006875f008475281ef192a0dce16f8e9483df2a5401086311d49077e178800680433ac41e981df03de001c13f861b03de001c13f83d3004107be1b9803f137a3a1c1e085c103dd0dce1e981df04ae0dcc1798eb286e73a941d7837300410ebe30d837390260f02010cea506e600847564373898a12ac12b8ea9008e4f9a010ceaf1d4a008412b82ef0276001c0ea807080430ebc8ff8097211a00820f7c3731d5d077e75287371ca9054e0ef8152816b02d432c8610816b02d41568c051be231d42f68c810ca631fc2688c790172534c02881ef18f502d605a85250c2202e410b865309a231fc640870118f2586402841eb8e0219541ee81ef03d61b2c3f78605108914963298df7033e02d45d980cd0a4a02a432ec6471f29196634e86538ca6319415c85070dca0e5c4f189f30db5194e63282ad18fa2ecc28384d118f202d46bc819b0c220334054805109ee3e1c7c444d198ca194c5b0822118ca0fecad684d08ca7141c3299007104e200449582512305194e1fd84d08ca317fc0788241273e1f341c380a31c12377c4b644c989920b0a326d617159d0536159814c81c33444070419787d6065a20dc41b2531190630188a6835f0cc40d7421b8d3647a20f9c21b03e5076e29b81da886f159421b45c78df23bc21d1c05f0b8d0e061c083a280071964001463391120b6a0f7c70103dd10de2ba84368993147c26480dc860b2eb418282a682bf0ee40af440b87d200cc24b80b70c7e102a006c24b001a249a312d27d0571185e15382b88b97264c33e89c2891b))))) (q (q (q (ReplayFast.packedGroup 6 0x304c0198c730e1620143d581590f9a4e742ff80f1195610d41f8802319aa06bc1728cc9187a33ac0ae866f273e027c10796cd28c6189c2a48ef4804700dc3858023187a053c0a481371981008e01b95dd1992008c6604161842200dc19b957f248e08ccb778c1281c31d540c181ad02c1009e070802702d601ec0c58a9d049105ae0b580aa804f05e4645802680f7330c03d817308f63412011c137065613dc01140179b7e0a243234011802e00421e2c01708150ec600b8650875f005c1e843ab802e17c21c3c0170ba502ae00b80aa86e7005c586436d802e16ca0d8c01703610a8e00b82a2868f005c29e4341802e1e5a049c01701250cfe00b8586864b005c2bf4319802e1112189c0170c290be600b855c81c7005c07142f5802e1462121c017048507b600b81ec85bb005c21642c1802e13fa15cc01709e10ace00b84ee81c3005c07040d1802e0342156c01709650a8600b88808523005c1c34283802e2b4a13cc0172c79097600b8340843b005c3004215802e0ae2106c01705e907ee00b8ada83eb005c56141ef802e2c3a0efc017164d077600b8b1e836f005c54d41a9802e2c920d3c0171185068e00b8ae6833f005c679418b802e2ca20bcc017193505ce00b8d2882d720cc0c54159802e125a0a9c0d9042e0e7208cc3030625042616f808a81e70c743ef40c9a5a2001a05ccabf008902961848626813b0a5ca734083813a03ca03cc679163101be066802b13b2138c6834063941200ac0b64017856601e4372839700f201bc06484250dca5c5c05c87130aa607ec03188e50106005c1ae836d0002029205cc4530199029630181bd1ece420479440178e26184c2f780790aa607f40fd806f0dca0324211842500c623943e080830b520b047da835b002e521c382884705f213b431683b1014a02e40b4819a817310a405b8679106d029647a915681133c441708ef280f3029403c80a500de37c412980890b56107a044c08900ee4cf404489f70b5201bc23e8413014a27cc1cb87c481130294044807900c50226052806f11ca0ab4041860300da02e420f858900620464044859d00aa21b4a2a882110520834914873307be0f8469883f7285a042469081bd063e517ca7341099ea20bac16c92ad28ba3cfa044c11900de01b405c841f014a094c6f882ad0c063d3c7bc81531a420a847ba8089041a3d8422d810905d23bfa084c04b0211054e7bc86031e5a23fc840411981061624037806d0172107c05282531be20ab430180fd1132283c89082e92016046469088ff29de514c15587670662236208cc04b2362244c10688ff04fa116c150915b0213074c2a38bdc817302941298df10b5502960a981190212029405c4153823204240a9825100c6093404186030b120cec17b8a7f20c6176c78a41198212054c1288063049a0cec36a82f70232020c3018589085229fc179864720c9055621494ef05e6428c6ec415380de141c47287130c2617bc0a3c361067627cc48a836b189a08841ad938d17590296037850106760bdca318251049a020c38985910b1202945ab4119868e0e5a05cc8e50f8204243b080b904060d841ad836a8213141c03740b986761f043b0815902aa09346ab82f704a2018c03780830c06191c2c482f914fe107c32d9397072e4cf405c8051170a1b12031c06f00c6487408740638e260464087806f00c61c4c309814701064d64b30822102d614040848fb502da2d5a084c145003e4e5c4e091e7021205b426b925c821321bc08441478e26051c06680772cc1051e38981199dd6043e4f98397000d019e2af8eeb0a35018e0378df1084a107c03187130a021d3c30980170bde3ed403384651dd61102033c16d0faa2d5a031c06f083e37c447280830c0619cc41689b50aaa005c0338063285620ac7da84af0eda043c0b6850a821f11044ec8c4d000d04262e381dd1db9029630180a481f7162443180dd02da23fc33d92b2814b174453f816c811b14046f7408381060acc99e89f3072e0242044c5bf0b1a09fc936880f106a0b9c3b68d770089020e0378089011a029412884650105029605280890d4201ba052c153011b02241288df101f628542ef808d014a0acc15696b50f12043c47b81091efa518c4a882e305c23e4c78481d31f1a06dc08c93e31f050426044824d0e6e41dc5038eec81f70234044825101f65a248d488991d950236052806f011a0acc372921d028d03ee12882ad02e502360468a1505661e24052946312a21b940a282e31f250236140808904a209346f88a150bbe02940cf91c720ee3bb4018808d00a603f439840a5811209441568df10c0603ec052817301fa3bb43f481090b823b642ef8e8e82e7180c7c88e5f101e17042df82831e6503ee1598611042a02d404482510f820ab40378df1063a28543c4877704aa34841d587a70f521e0c3bf81790152143c72f8f7d01f61c4c0cd86130d72179400b8291182a118c7bb874f1e565c5c969817282f309743a1817882e70a043f581691cbd05ae3898df10a6e1f042214153819a01dc372408980f20222087c789139a285206fd1170167450c39b8f58811301bc1068425083e1a0c3a740838e9e099a02ec12d003a2afc0b4804480b328141be816b13fd015e7eb8cb080670aa4609401180660f441928010808b002488b8021002a00dc3069118802b) (ReplayFast.packedGroup 6 0x402208ec78d0089005620c807d04a200b420b845107c6047400a968905ce0244a50878c823b02640a5824f023a101c379809105ce27fa08ec155023a447c174900882ab415c1748fa4829702648d4827704fe42940488d2109062374082829702490476a7687b524164c3c143811c8283390c77541318ce6191c2e340f7a9ae10dc21d40d5846251d41738e1d25a63d7a050c50706d9021e77594f313ca06f203bc4b10c1a06ea035d1890c1a461ca37906a8073156c7ff402d84a2014401c8507005a10642b982250e2e4a2494592d30c8e266c28684c880cf147cb449000807301b40228507005a105c0888b851eba171c891914500721f1a016c251005a00f69458367251100b6066802d2a1a066c05a82190832094402885010a0e029c036831300ce011412b814107863ff46b7803d026249ac06a87b480cf00b429b85070a4e066c05a82190662067c67b8cef0d5e1a1447c402d816a141c0cd84f300da00b409683130ae605da016c0b50832105c128805103361404283802d172634d48e28981066202840cf402d833602d420c85070a02094402882210aa21bb40168331033e052c23d8c0d19b500b61c98980802b5a2400a402780ce009c03b844f02aa08543e681ed00920d84053802d063a144c1cb8eeb0dd21bb40358255006e0ebc02e8387258e25ea035c24d042a224c35f838e805b019ca50807702aa144c033802700ee113c0aa82150f9a07b4024931f08a6166c284825312da491cb81836d0059019e03b8155089e01ac0338077004e021c024931f02aa523c2b283c501273bac4868215049a17da033c077004e05640438453089e012404281550d3617ec256920706b20ecc5aa80671c0614bc1564087804e012498f828d127d01ae3e6821480cf113c22983d3000e024484e91630b862d0a013c06700d64a2c03580770826019c04983df0832113c2298049042a0bd4129896d07560be4121842b010e141c28082a3056603dc1b680270a52261a035c0770826019c20c8453023a01ac04385071dd636fc4a9406b849a1b5403b845300921bb403585a482ab01dc2299288823b4a2410a4093889e114c23894d7273a11cc376851b042a252c36a94ae80cf012420980770832113c2299289010e471428385010546009c049851b00ce072c37485e3056603dc29483a10c7e478430691de822711ec5f340f78546047423d8be2812702f41cb4087a51200be20f84472dc6085407b824d083e0124223826707be00bc04986ed0b4a1b5403581cb11621ba437580870226133c19d4113809211f410a829701d2173c13082cd0ef901ae4a5806a8127093413386d5042a0a1c0498097017a27cc1cb89fd15460244a138e0d02a9024e033841e810f099c20f80930b5a019a017c1b30daa111c23e8049042a00bc05e8087052e044c9ff815d86062762089c24d00d73814035839b1219021e12685b727fd00be23e824d0a3616a41cb8087042a0a1c1be89fd154627cc029802f0122255c4718941022503de10a939d01ee094c20f896d05f250340ae839702c10576129940d042a0be44b6815d0396058607089fe82bb50341d0414993ee07144bb40f7842a4e7407b89f7008e07440e78267017a05244b689fe82935b8c081c36d05f25b4c46240f7883e08549ce847d088e094c4b682f9005a0386b71836c805b095c010860b1196424426380ab02d600b42ea91430fa2425204fc5810e2e518a047c06501522a7c2ea81b680cb09242ea820c80bb0194011caf9042200dc011831d011e017438b928b0a220d845e88b75134e02a41978133064211ec66a82a91826050c06c809f10221e2c3aa8c850369027e33294c913724a2c38b851104662d044c4834d11a63bfc0e68252811f008c1088217006e316c0478b75013e31cc6dc914b16aa33f43d587af0f4e1d1c3c18cc102c204d4664815109ee0384b42409f811e008c18e83952515023e62d8023063a084401b805d0e2e4a2c1b08bd10552304c15b93a7199d0176011832b18e5008e5e8808f004624f4081402380ba008c07b8c3d066e027a07bc08f00ba008c27982f719560a2419d408f8046017419c809e80bb008c279927d011e0e5c047802309e60174010816904ae074c9e4809f90ce3352047c211042e008c279805d004205a40b1808f04ae5b3404f80f71e960c9c8db40f781fa084204fcdad152232aa047c257042200dc63988050f5e316c1b180e116ea129c6d68211006e20143d383991e964d1407b8ccf03121c9a02ec211006e31cc402802309e6023c1b1805d00da01141e987af0e821eac3a3825702e2016c05392ca811f139c0478257275a14cc110818f10d5023e01184f300bb01746604023842200dc01180d9013e31cc0478ccf0292316c0c4815d25160d8415b8bd082bb084410b8333067230f44858cd48293023c6678023013e31cc10880d9006e17a41cf821702920ccc19c8c3d19aa2cdc32b814f05ca1e1c40e8759250e1aa40c282550e362dd20a4c09f18e61c5c0ae408f813e31cc38b808f18b605240aec5110c9105261088217006e0ccc19c8c3d19aa2cdc32b814f2bbe3302047c023013e31cc10880d9006e17a41cf821702920ccc19c8c3d19aa2cdc32b82bd05ca0e743c3808f1039052619e871725164e9c1ca409f80460ea4019c2870429008e1088217006e)) (q (ReplayFast.packedGroup 6 0xa8c05d81b7071202a410980650156069cb71928903be068c3808b5f135a124497c81fb0f5e1ea40bf818125c61d543eb8841084e06d444b81390dbe1c7402a84668177066c478819b00ca062c05582a3004a0d040d189ad06fe1eac3d787a70f521fb40d587d7108202ec0d486af10f208d40ef40bb86fe0e640cd853b015600949b681ef01b608d40ef86370aae21e42bd81fb0dba1b7c9e692e3090a109c23396cf09e61b042668945099501960c580ab033614bc0db8235031602ac29781b70a5206a40c885270546066c01281df006e5b3c77592890a021bac374834103460774290837f01a6127418e828305f20c52012c0e70492019405d80c3028203d401280c1030a079c72e40e785fa039c07a8025090a121c40080ec81cf019412480e70176030c07a802501820e0497a406580ca0ac20a0c0f5004a030c060852d0491019606180c101ea00940c2820d0492019438183890a5a226c17e848701da368410540f5833614d4944819b0186030415882490712019405d8579135a1ea407a884101ce225417e40f58a6a5b8c10540c381861c5c775819a81870bf412480bb06f6052c0a080f50c7e0514012852903d20c741ba8a3f0185051629b824901ea28e40a2414b84921ac414786af004a052c1c581da82ab19d43cd414b82820bf20a2c0e702820a3c35880bb041a0ac42ea88e681eb03d403282b081eb03b40a58141051e1ac40a280bb0732083438180e70c6e1954366885910a606ac40d81350bce17a418e83710416096c1d880f48283083415885d5042a0a1c11081410a4e14a40cd802509424e8497193cd04b6179c0aa80ed1912223c9678299140221d431f86210e1e171c83d80e70b0a0dd432a8eef232505560a085270442082c280854c828302ec0a282b1041a17540aa814113720c742a080ae8283051410a81550e1e08840768141004a14dc9718c89279a1734967829910e90506158820d0baa121c0a04155841a0ac42ea81450176039c31b8375015d052e90e820a828b02ec1bf82b08283083438181e3017504d632a84f52bd10476a15853280d701ac01040cf87d2050c1854067a5120ce438b89b925160aa493e8ad9029a047429a853b00ce114c0a08023028a033c02e81350c522a4a09ac037026a065444f81c0826b00dc38180a911d63c2c09a8af2828b00dc38183610c5e1a3c9f292d3263e003c35c814500e207e45e58aa7057e085c3d04145806e1c0c18f816d04162a4c57980fd0795019e944811d0a7614d40a68ad9067226e4945814100ce166c2288493095e341c24d814500ba2e44b5a814b02a30ba4800414b87b21ed417492291cf240548058d312061051603380a72512047429d853515b20ce4154852713724a2c1b0807117922e5c0fc8bcb154e05441cf80d9042e1012033d289023a14ec29a814d15b20ce415489b90046019c067c07117922e5c0fc8bcb154e05441cf80d9042e0614067928080cf0504944811d0a762b64154805d08b234841f48066823b49f456c83390552050408e814516c6485c1f3888310d1050619c813194064a2a08ecad905420ce4944928b06ce2b6408e84950261047656c811d09ce1c5c19c824f2512053415489b90a2214dc24d8b9102ea51ac4c48958823b1c5c19c928925160d9c56c89b90ce6094c97882a102621254288834f023904c67ad812585d23c2a08ecbc3020b387c47f8a15139e0b0a081c29d043902ce3ba813d0a85028ea138053134502863b7806b80d601b40228e0b0f6e208c05082570166450c17985c7049e028a059c103020a01b40598044820b040c050825705de041404880e51c7d041608180a1002a01b402296bf15a9040e03580d58c1a02aa050c06b0156028403680450c3609fc30691ed294240aa050c06b00da011470587b7104602841279143014741646db83ce814301ac00a801d00da011470587b71046093c82c8739228501de39b8f5c80d701b400a80b9008a007425283d327d244c433393e900da01140a181d10e6e3d4a016c87b08f611e200ac02d0832005422c801504a200b420b841900ee01acb4481bd13ea120c05182fb0286064a035c25100da011420c8015005a105c22f824f00d623dc1358f5f22920f248a8406bad6a0a8c06a8765245201ac23d8507251611e203bc077002a00b420c92d308bd01de00a8251014201dcb4480f790c601fe174851e80ef028400a841904a201b402282c3054601dc16c807e80ef044420c824f005a094403680450102105c2cb82a30a0e140424e8d9100ee2fc415980f70651028620c802d002a105c24189e4802b047404c8419082e00b4128801500fa0f8c04094f3073604c40a0845100da093c08192890592114435d8215273a028402289d304ae0d94b4482f323e636dc3054103802a00b408e8099082e094403e83e3010253cc1cd813102820414036812b024a052c0aa8215052e040a0aac02d08a24a220a5d4ed0f6e056c16d88230c8e04a63398408820708549ce804502061414094838e8283026448694f28263047404c94f3010200b412881cf28be05048f7411d805a04744fb81d12c25047600a8251082e01b4127811d008a274c12b803f12764d74179860d02610476088876e802b09440168417083201b400a9613049e526c08e94ed0f6a0554914814b05d2241a0a5d01328fa) (q (ReplayFast.packedGroup 6 0x15c02c824f008d016614a805900d34a2c10a405986920d3ca31405785b6015c3238d0b00ce1c3c19f893480af093c014815b05b6015c18f829501a6085202bc0290022066c047853b08b9011e18f86d70049004e2b1856d0026282a014c029008e016403494a100ae00d41da834f00de0e4c066836728d6023412b8a212122056c262837280df016402b8035008e004425a839480af085414d824f00b201a4023801100ae03344ec806f12b6392a037c06f1bea0c6202bc0590052085414d8099052a011c053801100f212d41c686bd042a030401b82150f9a01740118057038237e41114057806e11ec02b40c1806e02fc23d87cd16d502c613b82d905d23eaa03cc215049e01a402380110a02392a034c069008e30b2034d27d00520164127824d05ea0264a50805d02b50166126928b042a0a544ff824f05f2011c00887cd06da26e47258c28808f00a4008940d004e01a41268047042a0be414a89ff0f9a33a41b64047849a01a402380270052503401a82a927ee0e9402c8e0106fa12ec54c4069849a00a4a56802724fa01240148011042a090c17c824f0ee24c7c024802719260e5c29181cb017a0c6a023c029281a004406186d525be085417c87cd052a52840b04029849a011c49f80c3042a0a5412782f505f2090c4fb893f018607140dc88fd0e7a00a44ff89b9116d011e127824d0022011c10a833f04860be417a8245052a01e40e781d513b20b6c09180d90dd201a4013802905b6173c2cb95d90c3100a606280bd005101a6058898500d102c60248029017a066c20d827712aa02ae0c3914680f3011c1cb40698d4608041e082570c16450400e816900f1011e00882a9006a011c2cc806908de0e540ea91c480d3093406183b900d2036c04aceeb072501a612680c305b60ee424985d880c300d47034047849a030c16d83b7077200d41548047041e0c341b78acc808f093406182db076e285c01a8095037e067443080cc8023093c0308047089e0044447806901823ec2034c0b105d202ac0308047089e5ad400884af111e0f643db8069104616843068409083a19cc18540ab80c2011c22796b5002212bc44783db018201a406a85a080d3223c0088061008e0df43db88230162113cb5a824d095e40c473c943d20161dbc0ad80690155030617480b1911e09340088061008e113c257825708a2424451084c507ae1edc41180212d6a4504a1e88cb00d227fc06080d502b602ae3118099006a307a04cc2f9072e020e0e58e3680d301a414d846b0105023618e80aa808f223c008807f01d900460308011087202340618047018e0854126824300520884127877111f90236008888f013206f4046806908d6280c0de83fb05f2250c1cb4099911e06f4076831d011a4bc44dc8a0305f227ba046c88f01da0044030939d042a019c944824f0c8e113450a80dd0cf60412008c88f011a00440ac80c300ce191c12e80dd0c6e0b72008c24f049a08543b8888f011a0044023814880230be40768011070d0236058808d111e032c10a824d049e30b46f78771083e138c29580d1013215aa068c2f906da03b2065c0b11b4237ba058c061089a113c944888f01da0be4070408d80c2223c04683e1089a113c2ca945f037a130c94494e6811b02346164061911e0184066824f049a050c073406181620184069833e80c3032c127824d0162034417a829b00c20ee408186f1190619943234103820603440ff80b10196093c12682f5077224d41c583fd05360184104831718be092a068c103019602c44478139072627640e580d105f2051437485c902824f0a0a2c35f071d050623f847681a3032c09c89d908ca0aa41dc80d10de20c4464140d181960ee412680b10dfa034494b864681a302c406886468273040c065824f049a02c444780ed04ea066c18f83c70c8e4b5448281c70d2a1a3c0c684df0586176451d86bd071e053425582d91e821cdc87541038196093c126888f03aa074c073c31f0335032e127824d111e2a8c0de89ff0132032c023837d02ce066a068c69901560332058c24d01a202640658047127e039c17c80b081cf00f406840b18132032c0238393016200ac07340d1911e034407682f9067e04e4448811f02821c3c56340d1911e285409c80ed01ba06f41dc824f055205b4448811f0bb215bc2e2810301a2118447f94092446245a0a0c0ed037a17644484139911e037407ac51f05da03b6126886281cf0b6c16985f30891036e1dc80d98bb20b6a055c0ab01a7019c32340ab804e02ac0ea80c3006a0b6c42b888500a202ac1dc8eea8157030c7bf80aa81870da44fb406589ba081201ac067006a01941c584931ba901963238065006a030c050859a8187191c3b780650c8e00d493e802704ae01d4257838b0c66463c1ec87bf0eda02ec11840c18c3602ee179860a80cb0ed401ac035031e4a2c19982a9077a15a40328393120257cc2184035806a4a2a055c647127d00d6154849323d20ccc19c83a9006a1c5c93e80ab0c8e009c12682511c660aecb3282d3120205d431595f306ba2a8c1be82cb0c9a2b8c0be816508022e3c06c839c8157019c054c64712a501960c7838b06d2243202ac2a3004a02ac0c58065017606dc054838900aa06a43578dff030a068cb7c80670eaa077c42e889680ab00dc012819b26da07bc06d85350316) (ReplayFast.packedGroup 6 0x441c5805b0156007c134834501c502ae1da80110155016e05783b506c200f400884db01ba0bb428f80ab0022016c12940af822236dc001403d855223c401e803527ee030c1da81a506f902ae00a8252814f4e74209845e814b226483640978c1a5532031c01102190176051906480833f2c1408ef68047071c5b4401f8552017400f837f0045007e02e8041003e00dc0088379012e5b3c7418062812f2c2c1bc405d812e01040f9805d003e000c1d787cd016a10d4b6784890901025e0118037000619cc1968041100a1ea442081f3014e02ac04b80a51b4d02ae01b80a70c12000c2d785b100820174339832d100a1ea43bf87b108f60e6400f87070cee19e437380af0d561abc35680ab0ec6202c29380030ce60044a68854b0a9a1bb40ff82a704aa143c0678530815726644cf936d1351029e02e8037000619cc1968343014b18e4001404180ba007c0018673065a00dc111802306fe010405283430c6e089a052ccaf0f5221043d88023073200dc38386770c121b9c2fa8b0b017e225411340418006088c1bf8caf0f5221043d581ab0fe9007e0018673065a13cc00f8041000619cc19684f3003e0ebc0118003006e0dfc65787ab0f5206ac42080972bd20b72020c3af006e000c02e802306fe010200fc011003e401204bc6dd02a9010638383ad0f5606ac41f89de803f000c33982a9003e0104008802928c61d2a043c0111642479c0518938803f0aa4043878900822c840148287000619cc04b836b0b120234a1387730f7a206402380a50c8e007c1d3826f05e615943ec8428814b011c323939709fa0e9a04bc0030ce60cec05280970a110296001867306760044184874a811b004449c4087808200a418e84f3000619cc2fd82a9010e099404680a50c9e1bc4184835b028e38cc0c784290c5e15e46d38dd0814b0a5c02080290552021c04685fb0532000c33980a5060a191c71940a583fa15243b087290149025e14c829700222aa45d383550a921bf2046c0030ce6010401482a90675021e04b826f0aea15941548041005217ec00186730c8a0dac02e8dd88083094404680410b460aa40554041814e139c046825108ea0d5415480ab00822e2404381968157000c339832d13e9021e14b80a7011a094423a8353127e188c27383450532021c055939d28da147426f854909c102ae9ce8876810f4f941a28df508aa151404340a7811a0d1412880030ce60044953826f0aca15d4053847509ce27ec16b40a78022168c3ec83a309ca117480c8318811b09440018673011a0d2402d80998c8e0b6a046c08d0552139c2cd8221068a0044953809907ca14ec14883188133166c00881c30522116c18c408d85520e5a03fc26304ca0e4203ccf6d2341017e87882811e85013e77e82812001011e7af828122a1005e395826d0ce22cd2001c0370046000c00b80670e2e011c2888c590552304464281f6808f005c0338101004600dc5b98fd708f632a4666936d1969005e001805d002208541438017008e01e403f939d009e0a4402f83790f3a2a4203fc2150022401421989f500fe4d1419683f9137237d4a098c5f021501fe02e8379092a3d9a03cc047002e0854143802300ba00dc027837f0446018e23d8c66809f00440489063010a162455d9150808f0d84023804f0a260c62027c361008e1c3c00b8215002240149ce82911b82098a023c017042a017401b8011020231c40f9834708f61ea465a877f200a095414280a71952123429d939d04be117a00bc01104a6000e011805d0022000c1288eed1d0a167c1e788212416005c10a8287244a4c3c11d8385009e3b5417b810f000e0e3c19d870f0cc2098c03186d913a1005e12883b5070a001a001c017008e0ed44d9831d006e008c381805d00220e1415483330122418c6f58c1118762bdc2c4859f079e17a40a78823000615842de82592142191c136857d1bb1011e080802300ba00dc63881f306fe0d1c23d87a9196a1dfc160825501fa0a1200bc06d00ba0ce410a82872d9a011c1c7822f002e01e436a808d05c6026200bc339045e0e5c19b801105c20bcc03f809900ae00ac00b907a81330044047946312a2015c825408d84a20854008808d011e0a6443991e300ae41ea047c011142a015c2e8408d8b8e05b434b869104c501fe1c7821521ee478ca318d3f2ca228544b781cb053e2d4203cc0111cf240c402b8fa680df224407f40598ede02aa02bc215050e167ca4a404780220244003805d20c60f3c91094268053094c008c0470c5e0934008805900de0b6a008c24d00f2011c31780570fe2085401480110f9a034203cc04700522854127862f049a004402b821500f20c7c8f3808d01f501e6127824d00ae0bd417c8243005206f40768397128626e4563405780ae00a450181bc80af011c01480f4808f093c03f8029049a011c03c8011011e015c18f88a2811f00a4126804700f203b406e80d305f230a203fc029049a011c03c80dd01da01fc02e92df024901fe126804700f200a4076805700fd02363e6970280f30934014829500b20854033928b06c2191c24540478052011c02b807901ba03b40de80d3042a090c17c83970536250c4dc832c80f30a5410a80670c8e0164023805700ba2244097405780ae01be14a81310429015e01480dd00ae4b540888c2c80af20e432340478052)))) (q (q (ReplayFast.packedGroup 6 0x19e402b40ab940a2a8c0b4837c802f005c01e819b0e2e019c93e88611dd6140454c839f05462adc5588ab500e22abc38386ee807b02bc55080af042a00f40558ac4815f085403380f90c8e04dc93e803f0c5202dc31d8c24807b00f40cd40ab804a07d40cd8a8d1fae2b0423d936d157900f638b803d0a764f0a00bc01724f9029e1da89c4813f38cc3918064812f52cc9e48396812705bc207408d805a07b2031c2710461016e03582e7000d00fe01f814300b60014478821480b7066c0a1805b007e000409680050a02141c43782150362076c944852717b62f5445c805080b700fc0988005042900fe01f8067007e050ca15853300b6085403182530d1e1a544b682f504820cfc37e89350c96140c11089430e7a0d5c5b34063807e016c03189b911b6050ca15870f09b2250c8ec4063842a50ac299877100b700fc33980030672016c10a80f103d9016e0a1942b007e0cdc031805a80f72cd48c84063840607f4281873c80b707241a5403f80b6085401f84ad02864e5c284822109ce23f455482f4807f016c016803f028614ec5e1403f80c61b5402d802d007d018e02d802d0c8e36445e880630d8e528401f406380b600b46c892d31149016e94481430a7600f45e1403f88be2f0a016c01f042900ae2e382f31cf1001601f805b0566016c01f82a30056141c28084f3000a0aa4016400585460aa432080a900c601ec55282ab17822ee442d8637000a50fc0ec8bba80f7018c15185bb100a1eac23d81ab17d204d45f040638546044c149405b807e141c0158097014e14ec054402b82220aa401580270a0e140401f84f300c6088404b853b018a115404680931b22262c363805b156e2f0403d8bfc812714ec126869b0126252c2f540978a0e0aa4280803f16ad018e283803f015100ae154839700c6009c2838501007e07540e78d910c8e22144c5849d00560cec06280bd1dd60c0c1208d74811b2fc45f58bb717e659bc15a4063804e141c2808015007e2fc45f58bb7155a4f3c0d7403f8002007a017c03f076a00bc19d403f8056019c289402f860e00ac3be839703620b1c06280e913b1001631b81ea800300bc00280ab007e018c04880011ecd018e01f8413005e001400a8011002e094c10a82871b7e018c0b68e851daa171c46884631db63dec1718e9e80c702340088017002a094c01f8dbf005e0014abc8215050e0e3c04b8063046e0d2407e95030ba1018e10a828700c6027a04bcc8d095a0792046c011002e0054129802f011900fe0178005002a55e4008801704a602ac10a8287007e02bc04b808c815f005400b8215050e02ac002802f007e0044129816d1b7e171c1798e790fe6439204bd6b5042a0a1c057859f284e015c04b920b0ce63dc42c7865c815f00442e8809f1f4e518c693409f842a00442e882990fe60d44825896705c6191c83d4097842a0a1c031c0fd2a0500fe0488063000d00be0028011002e00540558215050e009cb5a802f0122001c8a880b520c500be00a8011002e085400282530daa00ac01f8fa705e60b8483d8397071e412c01793fe807f00540138011002e094c36a84af042a0a1c00296b5007e46a4776903100a60bcc54591e3070608e201fc215050e167c01f8ecd07b24d743da867329f20cea01fc02b0daa0854143942700ae1dcc33987bd103226941cb838f067600be16381cb018a1c52002c03f000a004400a825305021634017809f012e3c5c7278f21082636fc78c8f2524c220849148d3105c63c6c7bd8f10812f005c10a8005050216340178015050e02bc72c809711ed02be017858d050200fc0088017002a094c10a828708260234306954d28f6560472d409f802e08541438011002a28540b680970ba100be13b858d007e00140088017002a094c10a8287004e027c01790a5012e3a2a04fc6d5004e0854008879305321fdc04f8de2807f00140558011050200fc78a802720b500fe00a80ab000e02442c48017042a0a1c04b402f842a02fc1cb4005807e004400b801504a602ac10a8287050209dc002802f011a162c787829906a2518c4b38f1105c6191c792408d842a285414c835128c6259c4a882e30c8e3b4a017c0910b160232002c03f0022005c00a82530156085414380050122162c52185dd08520bcc6df9064800b00fc00b8397002e004400a8253042a02fc16081bf0396164c40c87b710461ed490586d504ee0f4c143802f11de17f415c800520763e5c20482f30ce6191c81f400580a6115c11c823d05ee001419d403f8022005c00a825301560854003803f04ee02bc1cb80bf1306041c73e40bf8056031405e8fbf0fee0a5c0ae8968815f00fc1408011002a397c0838e4e8157004400a8361015602bc55185dd04fe0bbc73c40af8156009c00880af214e1774177875c816b2a2ca1340af802e0044055827f015e0d8410a828704e6404485d85dd05de1d7a057c361002227f42ee82ef1f4d02ae00b8215050e0d8413e8011127200545908777284e482c41087730e661f24492954d0da655e4807924d04d6104c7bc405b81e217fc47e83fe802f140401e805b01560ed419981431b7e005c7198493059d02ae055928a80b7140401a80ab002f1c5c1128067055200f49458333028636fc0de80171c6500f6154803d00b606f410f8921123a15f43238229074e12b45988b8480b7) (q (ReplayFast.packedGroup 6 0x1c8c007804d2ca200643ba86232d6a000c19d93ff0d2e1a4462f81570bf20b0420884212d9a00f2026c09f007e1b5425e96a9077e0bc439b8068801f014401a800b05520cec007803f0e1e02ca007c037006a002c1548051049a000c00793ff084a0132028c035001601ac0308035066e0934032803f0daa050c32386a12d6a000c70f82310eca482c0058287006e57849a280512a0e5994b5387371f1501960308035066e00dc32380a900ca1874b324061806a093400582a9066e0184035c0bd003d018601b861b00aa0bc4323806880a341a4115919e809b186cb668054806b002c15d800304a600441208233055200d40028c2c806b0a8c0fc8ba117622a9c6dd880527ba0bfa007c61b11bd002e0268037049a01440058035023e517c10d860f001e01b43918775077e12f440396a905e21cdc03483bd00f6050a01ac00b00a2013401b803507da085201ec429095204ec09b914d022a45aa01ac4dd1b1d002e02696b5049a00f401b82bb000600d403082f100da1c8c3ba86d51c3e0e9c118861b0eca3dcc8cd91ab1d9e41bc905800b27fa2334a408053022e054a034c00323563b3c4fc906e80c300d4028804d049a00dc048821506661b543ba82a500c2011c1d389390cf2167c8f940618006001c30d915320b619e4180403580a20134126803d006e0aec0018061042a0eec19c806905de13741039401006a075c212806b0c362f3c5d0807103f22a9c77e81a102a501a639180370006001c2148073040e500401a81d7054a01a40b480470e9224e2039c90902d20f32028c04d006e36fc028406d80c20132035c27d04fe3c2a034c071026600e2030c333042901560018a2880a300fc12684dd23a210a404882f320ca00fc26e84571bb1011e1358046809b00dc0344039802e2a9a01bc037023e00e436a803f049a01543ba91fd26f61c8c2ba8349009a4014a2f800f0286074c4188199089611740284055806e00fc01c86a100720cdc01b803f2d6a000c36a8e1f076a00b411887f3072e074c9e18e432bc221bc8eb91dd234642d404d8f8a809b06c401cc037007e000c21280390c8e00dc0018253002200e401f804d179e2a9caf080a6809b00dc01f800304a6004401c804d0e4627bc6c58bc6809b000c17c8252807300dc01f800304a61a8c3ba8b9d05f100de01c83b528c600dc02a40438582023201cc0370072000c026825300860aa40308b9d0c8d013603583b9076e000c0268039006e188ca9f82530552135c5e28b9d061a0c3c9c7820f00e604ac212806c80e7057c077827880db00442748791129101ae0018037084a00e4a3180370c8e03dc00184af2d6a08c43b2921f172a5004614833d15aa422488c92a11e9900de01c8dbf006d019e0018f6f1cb227e478b4037800600a4b448039006e010c1dc803528d602541ca40438006094c1cb82f505f2020a01bc067006e000402182a2806f00dc02180678f1a037a01cc03900d6019c1da80e500ab0b04350808c804b009482e805480d7019c01c80e50ede01ac12b80bb15a9019e01c8067076a0394160808d00da01f2033c06b0006094c00896888073019c001842500ce01b401c406780ce0ed401696890073019c1da807500fa01cc00184af0072093403b89f9009e01e410a8169050e028a03ec3b500e60004126807713f200e203ac067076a00b403a4077a0de0bcc7cf407580ce00e400184af00e6093403b82f300ea41ba03bc24d007201cc7cf8003095e01d602981f1050e06c2039c0031cde0bcc767406d80025a22035c76f030e376a033c76f04ae0164179807700e9010e3068151223100ee1798b32802b022c33c90dc80070944001806d00d600ec06282e7010a0bac00a824f2d6a024403380c3042a0a1c0398647000601b4035803b018a019c379824f05ce021416c8043018e238cb44407392ba419455d915280cf000c036806b00760314173824f010a0b6400a82a500e64d2406387371e75010e00a86a31b3a01f40218687125e188c7bf82d5042900ee001806d00d6005401d8067049e4b4c040927d0ab22b1a040c24f002a4a5c6ce86a301022d4c38880d680cf000c03386470141019e01d80030142165400a89b1000600ec90e89da8077019c021803b000601b4035824f013a4d240698890813b2b1ca2f857d0231019e001806d00d61dbc323803b8006005401d8d9d252e093c033808180fa010c10a8397071e10346ef892f013a241201dc003002a1a8c036806b05d20b641278081007602e401a8b9d0552100ca00815b1f8602c4b4440b9872e557c9e4403b800619cc036806b05d20b6401d80f70082518c1a48711076e30ca022d0dd1e7a1f2c822403bad123bf47ff87cb1f3d000e00185a3049e094403680b9018a095c022888700760bbc0488107209d02e62cd8003823a094400183450196033c15480d101ee03343c880b881a34d0c13640cd8006093c06689fb131d033e0168d91019b01b4b448044819701b43b7805904ae01141798076800719cc00182a30196031412b82ef23d9032e033824f0ce6000c15182150196518c0ad860d0181032e80281ec818f01b402282e705b2434205cc06d008a02e430d40c585ce09ea060c7db1c7d02fe05f8428815b02b41778f38815b02b421440bf85c2410a05ec0010d4102d60b680dd1e5e285433c808e815f) (ReplayFast.packedGroup 6 0x7417382d921a5003e00080050006003c01090b305b20ba4734803f01e6191a007c0010006003c17a8023072d0096002801b0bb601ba00fc2d907b900660028fc505d2431200ac00511c214e400e400f800a00040ad800304a60044a778767104604a400280988013187ca73400180120fb4000400b826e186a000c24d003e005400580010daa003a000c00500021b546e14001ad6a1b540188005015a00d44fc802d008200046d4400b802a007c12686d500160094017803308ae00aa005c0150daa007c004824d000a00648e5968929da1ed43df920b0e6a002c00286d5005a0004ab88215050e014c11c88d505ee40c419d85a11f7e21ca00cc01f004e0064b444027849a007c00a86d5000a378c4fc8019817a00b200ac01f049a00140018019002a001c59082df2d123a6200ac005002a024416f8f4521ba1cdc87b4015802a00fc0018e1f2d6a00f40138047008224e2013c9f92d12001402a82df208900560028dc3006a00ec00a89f88033007c004824d0006009c01b80192d12010c7654019807e0062021c0032d12019c2ed8ecc806f0934004801f004e00fc01b80192d12019c44c91a8806f093400f8009004e00fc00c803680830854143833500ae21940514037849a007c0048027007e4b4c01b80031c3e5ad411889f90ed61ef40208849096e3c7c39b90748083007c12689f9014a019a01bd6b5006e3cacb44919e806f00dc03c94e10f7e0cd43b69073058a3c7201bd68913f241a2013c0050006009c019802b0e6e00da015c00500060aba013d6b5000a36fc013802b008601044a882e10fd5010e002808905023b9a020c215050e000c70f80a300ae0cd40b48865009d00ae002802b13f25a248e5402b800a5a246f1401f8012007ca06847d042a1f3404696e30c8d007e004824d003e00ac01d880925a900f600288f5007a27e43d1403d800a417c16f9046807700140018da91b86003c01a89f9042a0a1c04384eb02d20b7c0204035800a00d4177828a806b001405f402b80121654002802b25aa012c26192d3272e050c5a9811b038e24140f0803512de1d8201ac46d053e175a015c24d000a000c0158025005e00cc01a82c5006f39341708e52806b16243ee4033800a000cab3402f800a000c73f8e64805700242ca824d0056085411786470ce61a5c047807f071d00ae0158005007a0b847a2889921ed00ae00289f90112176c7734027800a009c5f682e100bd009e002957113f255ca012c005000605ea00fcdbf00110056000802c801f0014001800705de0b7c734400b9f4a0b848244009849a0014001803b001e00241da80c91c66024432d803f0daa45d424580150f96002c33c85b9047e454a00ac00f000a0e9c1408570801700c40488271000a018c3e588cd0eca19e427c84fb0fca022c247916e80130934004800b0daa09c4002803b00064974a5f80b716460b8c1bb8f9880170024005803f002a0066350802c802b0024005803f0006387c12680630ed61ef400c9689000a01a4171801500890066138800500063a6c40c964c8017001401d8237016e2c8c17187371ded00261268009004e09c4002803b00061b5492e94bf016e23b4171867900ae3e62004c00f04e2093400280030012002c01f86e10192196c8ba89f9015e0e9a007c00505e20422005c24d001200fc0258005042a4b4c1cb81c7071e025c2a7833b0dd61bb420685168013001401d800324ba52fc05b82e31f3201044fc4005800a0024005802724f900260058c95001600140248009001e517c49f400f8012002c002802700920934a2f800309ba242400380910852003c01882f320ca00cc0514009801600140138049000611f410a801904a61a8c00882410fa6002400e945f01261f340124019805e00160158019000a0aa40058003076e0ed41dc80e3178a007c123830d0096047c392813f125e0fd48c280eb06490016002802b8c46342c0054005800a006600584ad09ba049c04885db1bb1001601a800b049a0854002804b023e00fc3f980e9112604f41cb838f038e2ea419d4005842a0a1c01a824d04e2000c002801905ee00ac73b803705e63b4c8ed8b2d20f100de7848fa50fd6205ca3a402b806a093410a8287000a006417b802b006e518c06e40378006479c0318765241600da015c035049a0854143800504e2000c0159463016900ae179800323ce018c3b2920b005619e4026402b9ce6509c7d140198006479c138805d016a0a8c03187650ed6487c399801900b20bcc784903129ba3ee200cc00323ce09c405a80630eca482c00c860d000600aca13907a80331d9c41187652416487c00182f300a20064a6e9435205d001610a8005006a518c021405d86920b4202cc0b70006476c73b863520f1013600191e700c61d9c41182f3009a1024028c2f31f4e1bec813404d8006013200ccf9713f20062026ce77007b3c2444c9030806f00dc2ed8003205e4ff47924037800600ac9fe907a806b002c256801f80b21dbc12b82f31eba176c8a2401980063a4c1798e66801f2154003400b80160a1c01b82a9006a0934028800f003e000400c877506761a5c34885f912d60df450284bf000625ac4fe80ab0e922a8a00cc22d0006006436a84dd1212001c214809105e605a402e40198006011c3c48b21202224e2007c051006a00dc00582a9049a))) (q (ReplayFast.packedGroup 4 0x4e5c0068b5324d100560078015012600e2004c005007e00aa003c001000a001c0138001000e007401f8009000a000c10a94a104a600a44b682f9005e1f4c06f401d800a0302003c00900020014001858904a600440168475007e007400394ef00621d94143896d243e008417382d90aee435c6bd907e8043008416f907080430014b4490c2800f000c00382e7004100c600e800523de11d400182530022162401894ef0eca1dac3b392290e66208c234803305be0b6487f87e110964cba019c0310006094c00894ef0eca48a43b587330b121d9c41184690f7a00148f7847500660b9c868928321ad00ce0088005218a430c425872f265e431a016c0010006094c008858900120014016803f042a0be4143896d2942387c28587650ed6487c3de802f0fa62cf40198819004100ce84494dd223100be94b94e68037001400d806f0e6e1b3a016c0010006094c0028011054600ae306815a801f007c002800300420ba47344009800200140078009004f024417382df219500260028001001e008c2ca800304a608544b6824500122d4c1304023800a22444d5400f8002000c1298011000a003c23a91ef007e4b7c02d94ef0eca487c10a828712da008c16f82d90242442c7a594dd210d008e0028475007e47bc323929701e63134860401d800a) (q (ReplayFast.packedGroup 2 0x4004801d007e0aa4002800304a600340114009800e000494580010006094c00880070552002400580150186003e069801a80170044002803f003e003c00582e92d123f0a005c01f000a095c00590c2801f003c00f8011000a005c49b8323003100261db801105460014004801501860094006c5950026) (ReplayFast.packedGroup 0 0x140008009004e0004004801d000e030c0078007076e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35033 : (runProg 6 (evenMask 217) (s35033,get4 s35033 0) p35033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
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
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h40 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R Z7135 u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z4692 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R Z5447 u106 106),Z1799,Z1799⟩,⟨Z2855,(R Z6559 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u84 Z183 84),(R Z4010 u36 36),(R Z7420 u116 116),(R u84 Z183 84)⟩,⟨(R u18 Z1095 18),(R Z4874 u38 38),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5724 u38 38) u126 126),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3091,Z6768,Z3091,Z3091⟩⟩,⟨⟨(R u88 Z382 88),(R Z4272 u86 86),Z7635,(R u88 Z382 88)⟩,⟨Z1364,(R (R Z5024 u38 38) u76 76),Z1364,Z1364⟩,⟨(R u112 Z2273 112),Z5823,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3265 63),Z6893,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4526 u106 106),(R Z7732 u118 118),(R u15 Z620 15)⟩,⟨Z1516,(R (R Z5164 u38 38) u126 126),Z1516,Z1516⟩,⟨Z2541,Z6139,Z2541,Z2541⟩,⟨Z3531,Z7022,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,Z7162,(R u65 Z29 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4738 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1868 u116 116),(R Z5492 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2946 113),(R Z6623 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4062 u76 76),(R Z7442 u118 118),(R u65 Z238 65)⟩,⟨Z1167,(R (R Z4937 u76 76) u86 86),Z1167,Z1167⟩,⟨Z2135,(R (R (R Z5754 u36 36) u38 38) u106 106),Z2135,Z2135⟩,⟨Z3120,Z6817,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z441 65),Z4322,(R Z7658 u118 118),(R u65 Z441 65)⟩,⟨(R u26 Z1397 26),(R Z5045 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2344 u111 111),Z5854,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3321,(R Z6929 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z679,(R Z4560 u36 36),(R Z7761 u118 118),Z679⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5342 u36 36) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6291,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,Z7062,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,Z7320,(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R Z4761 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1917,(R Z5623 u38 38),Z1917,Z1917⟩,⟨Z2986,(R (R Z6702 u116 116) u118 118),Z2986,Z2986⟩⟩,⟨⟨Z286,(R Z4110 u76 76),Z7567,Z286⟩,⟨(R u26 Z1239 26),(R Z4961 u76 76),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2152,(R (R (R Z5773 u36 36) u106 106) u126 126),Z2152,Z2152⟩,⟨Z3182,(R Z6836 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4368 u126 126),Z7684,(R (R Z507 u76 76) u106 106)⟩,⟨Z1467,(R Z5085 u86 86),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6006,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,Z6965,Z3397,Z3397⟩⟩,⟨⟨Z706,(R (R Z4596 u38 38) u106 106),(R Z7810 u118 118),Z706⟩,⟨Z1659,(R (R Z5372 u86 86) u126 126),Z1659,Z1659⟩,⟨(R u49 Z2707 49),Z6419,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,Z7096,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z7350 u116 116),(R u65 Z126 65)⟩,⟨(R Z1048 u17 17),(R Z4849 u36 36),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1977,(R (R Z5679 u38 38) u126 126),Z1977,Z1977⟩,⟨(R u127 Z3049 127),(R Z6729 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4158,Z7596,(R u79 Z328 79)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5004 u76 76),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2219,(R (R Z5797 u38 38) u106 106),Z2219,Z2219⟩,⟨(R u63 Z3239 63),Z6870,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z573,(R Z4480 u38 38),Z7707,Z573⟩,⟨Z1500,(R Z5141 u106 106),Z1500,Z1500⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6070,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3465,Z6983,Z3465,Z3465⟩⟩,⟨⟨Z723,(R Z4646 u126 126),(R Z7851 u118 118),Z723⟩,⟨Z1751,(R Z5391 u86 86),Z1751,Z1751⟩,⟨(R Z2778 u38 38),Z6498,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3694,Z7117,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R Z7142 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z4704,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1812,(R (R Z5464 u36 36) u38 38),Z1812,Z1812⟩,⟨(R u40 Z2865 40),Z6567,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4022 u106 106),Z7424,(R u1 Z199 1)⟩,⟨Z1141,(R Z4903 u126 126),Z1141,Z1141⟩,⟨Z2087,Z5730,Z2087,Z2087⟩,⟨Z3095,Z6782,Z3095,Z3095⟩⟩,⟨⟨(R u88 Z393 88),(R Z4282 u86 86),(R Z7640 u116 116),(R u88 Z393 88)⟩,⟨Z1371,(R (R Z5029 u76 76) u106 106),Z1371,Z1371⟩,⟨(R (R Z2292 u76 76) u106 106),Z5830,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3271 63),(R Z6898 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4536,(R Z7739 u118 118),(R u15 Z634 15)⟩,⟨Z1520,Z5169,Z1520,Z1520⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6151,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3540,(R Z7029 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z7166,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4742 u38 38) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,(R Z5598 u36 36),Z1886,Z1886⟩,⟨(R u113 Z2955 113),(R Z6667 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,(R Z4078 u76 76),Z7455,Z261⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z4943 u38 38) u76 76) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2140,(R (R Z5759 u36 36) u38 38),Z2140,Z2140⟩,⟨Z3124,Z6823,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R Z4332 u36 36),(R Z7665 u118 118),(R u65 Z450 65)⟩,⟨Z1404,(R (R Z5055 u76 76) u126 126),Z1404,Z1404⟩,⟨Z2354,(R Z5861 u126 126),Z2354,Z2354⟩,⟨Z3326,Z6935,Z3326,Z3326⟩⟩,⟨⟨Z690,(R Z4571 u36 36),(R (R Z7766 u116 116) u118 118),Z690⟩,⟨Z1606,(R Z5352 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6318,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,Z7067,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R Z7329 u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R (R Z4790 u38 38) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1922,(R (R Z5637 u106 106) u126 126),Z1922,Z1922⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6710 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z295,(R (R Z4120 u76 76) u126 126),Z7573,Z295⟩,⟨Z1274,(R (R Z4981 u36 36) u76 76),Z1274,Z1274⟩,⟨Z2156,(R (R Z5778 u36 36) u126 126),Z2156,Z2156⟩,⟨Z3197,Z6843,Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4432 u36 36),Z7688,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1478,(R Z5093 u38 38),Z1478,Z1478⟩,⟨(R u112 Z2499 112),(R Z6023 u118 118),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3437,Z6970,Z3437,Z3437⟩⟩,⟨⟨Z710,(R Z4612 u38 38),(R Z7817 u118 118),Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5376 u36 36) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6442 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,(R Z7104 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,Z7357,(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R (R Z4859 u36 36) u38 38),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,(R (R Z5710 u36 36) u106 106),Z2015,Z2015⟩,⟨(R u127 Z3057 127),Z6735,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4170,Z7618,(R u79 Z340 79)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5010 u76 76),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2236 u111 111),(R Z5802 u38 38),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3248 127),Z6877,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z580,(R Z4488 u106 106),Z7711,Z580⟩,⟨Z1504,(R (R Z5148 u36 36) u38 38),Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R Z6094 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,Z6991,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z730 15),(R Z4656 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1760 u106 106),(R (R Z5396 u86 86) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u63 Z2815 63),(R Z6523 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3707,Z7122,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,Z7147,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z4724,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z5471 u36 36),Z1817,Z1817⟩,⟨(R Z2881 u24 24),(R Z6594 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),Z4032,Z7430,(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z4910 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,(R Z5736 u106 106),Z2108,Z2108⟩,⟨Z3101,(R Z6791 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z411 1),(R Z4294 u86 86),Z7646,(R u1 Z411 1)⟩,⟨Z1387,(R Z5034 u76 76),Z1387,Z1387⟩,⟨Z2318,(R Z5837 u126 126),Z2318,Z2318⟩,⟨(R u127 Z3297 127),Z6919,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4548,Z7747,(R u79 Z648 79)⟩,⟨(R (R Z1549 u90 90) u126 126),Z5178,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6162 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3572,(R (R Z7034 u116 116) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3813,(R (R Z7170 u116 116) u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z4746 u76 76),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R Z1896 u38 38),Z5605,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2966,Z6675,Z2966,Z2966⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4086 u38 38) u76 76),Z7478,(R Z270 u38 38)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4947 u76 76) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2144,(R Z5763 u36 36),Z2144,Z2144⟩,⟨(R u63 Z3128 63),(R Z6827 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z463,(R Z4342 u106 106),(R Z7676 u118 118),Z463⟩,⟨Z1413,(R Z5076 u86 86),Z1413,Z1413⟩,⟨(R (R Z2370 u38 38) u48 48),Z5954,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3353,Z6942,Z3353,Z3353⟩⟩,⟨⟨Z694,(R Z4580 u36 36),(R Z7774 u118 118),Z694⟩,⟨(R Z1630 u24 24),(R (R Z5363 u36 36) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2658,(R Z6343 u118 118),Z2658,Z2658⟩,⟨Z3619,Z7072,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,Z7333,(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4797 u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1959,(R Z5662 u126 126),Z1959,Z1959⟩,⟨(R u63 Z3019 63),Z6716,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4138,Z7578,(R Z299 u86 86)⟩,⟨(R Z1283 u90 90),(R Z4985 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2189,(R Z5786 u36 36),Z2189,Z2189⟩,⟨Z3201,Z6850,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),(R Z4444 u106 106),(R Z7695 u118 118),(R u15 Z519 15)⟩,⟨Z1482,Z5125,Z1482,Z1482⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6031,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3454,Z6974,Z3454,Z3454⟩⟩,⟨⟨Z715,(R Z4622 u106 106),Z7839,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5381 u36 36) u86 86) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2757,Z6454,Z2757,Z2757⟩,⟨Z3665,Z7108,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z152,Z3978,Z7387,Z152⟩,⟨Z1075,(R Z4863 u36 36),Z1075,Z1075⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5715 u36 36),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3068,Z6742,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z346 79),(R Z4186 u126 126),(R Z7625 u118 118),(R u79 Z346 79)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5015 u36 36) u76 76),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R Z2241 u111 111),(R (R Z5810 u38 38) u126 126),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3253 127),(R Z6883 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z586,(R Z4510 u126 126),(R Z7724 u116 116),Z586⟩,⟨Z1508,(R Z5154 u36 36),Z1508,Z1508⟩,⟨(R u113 Z2532 113),Z6106,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,(R Z6999 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z734 15),(R Z4666 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,(R (R Z5401 u86 86) u106 106),Z1765,Z1765⟩,⟨(R u127 Z2837 127),Z6531,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3718,(R Z7126 u118 118),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7158,(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R Z4732 u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1859,(R Z5481 u106 106),Z1859,Z1859⟩,⟨(R u49 Z2921 49),Z6615,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4048 u126 126),Z7434,(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R (R Z4914 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),Z5750,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3113,Z6808,Z3113,Z3113⟩⟩,⟨⟨(R u1 Z426 1),(R Z4308 u86 86),(R Z7650 u118 118),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z5040 u76 76) u106 106),Z1392,Z1392⟩,⟨Z2330,(R Z5844 u106 106),Z2330,Z2330⟩,⟨Z3317,Z6923,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4555 u36 36) u38 38),(R Z7757 u118 118),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5320 u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6242,Z2594,Z2594⟩,⟨Z3589,Z7055,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,Z7297,(R u1 Z42 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R Z4752 u86 86),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z1901,(R Z5614 u36 36),Z1901,Z1901⟩,⟨(R u26 Z2978 26),(R Z6690 u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z275,(R (R Z4096 u76 76) u106 106),Z7485,Z275⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4956 u36 36) u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2148,(R (R Z5768 u36 36) u106 106),Z2148,Z2148⟩,⟨(R u127 Z3164 127),Z6831,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z477,Z4350,(R Z7680 u118 118),Z477⟩,⟨(R u84 Z1438 84),(R Z5080 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2383,Z5982,Z2383,Z2383⟩,⟨Z3375,Z6959,Z3375,Z3375⟩⟩,⟨⟨Z702,(R (R Z4588 u36 36) u126 126),Z7793,Z702⟩,⟨(R u88 Z1647 88),(R Z5367 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6406,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3635,(R Z7079 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R Z7341 u118 118),(R u65 Z115 65)⟩,⟨Z1027,Z4827,Z1027,Z1027⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5670 u36 36),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z3031 63),Z6721,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4146,Z7587,(R u15 Z308 15)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z4995 u76 76) u106 106),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2212,(R Z5791 u38 38),Z2212,Z2212⟩,⟨(R u63 Z3233 63),(R Z6860 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4470,(R Z7702 u116 116),(R u79 Z555 79)⟩,⟨Z1495,(R Z5137 u126 126),Z1495,Z1495⟩,⟨(R u49 Z2514 49),Z6058,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3460,(R Z6979 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z719,Z4630,(R (R Z7846 u116 116) u118 118),Z719⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5387 u38 38) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2774 u38 38),(R Z6486 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3689,Z7113,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3998,(R Z7396 u116 116),(R (R Z167 u20 20) u36 36)⟩,⟨Z1085,(R Z4868 u38 38),Z1085,Z1085⟩,⟨(R Z2029 u111 111),(R Z5719 u38 38),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3085,(R Z6746 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u40 Z357 40),(R Z4263 u86 86),(R Z7631 u116 116),(R u40 Z357 40)⟩,⟨Z1343,(R (R (R Z5020 u36 36) u76 76) u126 126),Z1343,Z1343⟩,⟨Z2252,(R Z5817 u106 106),Z2252,Z2252⟩,⟨(R u127 Z3259 127),Z6889,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z590,(R Z4518 u38 38),(R Z7728 u118 118),Z590⟩,⟨(R u26 Z1512 26),(R (R Z5158 u38 38) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2536 113),Z6127,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3521,(R Z7007 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z741 15),Z4676,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R Z5415 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2847 127),Z6547,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3725,Z7131,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7136,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),Z4698,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1800,(R Z5454 u36 36),Z1800,Z1800⟩,⟨Z2859,(R Z6562 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u84 Z186 84),(R Z4012 u36 36),(R Z7421 u118 118),(R u84 Z186 84)⟩,⟨Z1096,(R Z4886 u106 106),Z1096,Z1096⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),Z5726,(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z3092,Z6774,Z3092,Z3092⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4274 u36 36) u86 86),Z7637,(R u88 Z385 88)⟩,⟨Z1366,(R (R Z5026 u38 38) u76 76),Z1366,Z1366⟩,⟨(R u112 Z2274 112),Z5826,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3266 63),Z6895,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4528 u106 106),Z7736,(R u15 Z621 15)⟩,⟨(R u26 Z1517 26),(R Z5165 u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2542 49),Z6146,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3536,(R Z7024 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,Z7163,(R u65 Z30 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4739 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5493 u106 106) u126 126),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2947 113),Z6627,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4070 u76 76),Z7443,(R u65 Z239 65)⟩,⟨Z1168,(R (R Z4939 u76 76) u86 86),Z1168,Z1168⟩,⟨Z2137,(R (R Z5755 u36 36) u38 38),Z2137,Z2137⟩,⟨(R Z3121 u116 116),Z6818,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4324,Z7659,(R u65 Z446 65)⟩,⟨(R u26 Z1398 26),(R (R Z5046 u76 76) u126 126),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2345 u111 111),Z5855,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3322,(R Z6930 u118 118),Z3322,Z3322⟩⟩,⟨⟨Z686,(R (R Z4562 u36 36) u106 106),Z7762,Z686⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5345 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6298,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,Z7063,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7321,(R u65 Z63 65)⟩,⟨(R u84 Z949 84),(R Z4786 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1918,Z5630,Z1918,Z1918⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z6703 u116 116) u118 118),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨Z288,(R Z4111 u76 76),Z7568,Z288⟩,⟨(R u26 Z1241 26),(R Z4963 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2153,(R Z5774 u36 36),Z2153,Z2153⟩,⟨Z3194,(R Z6837 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4422,(R (R Z7685 u116 116) u118 118),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1469,(R Z5086 u86 86),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6010,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,Z6966,Z3420,Z3420⟩⟩,⟨⟨Z707,(R Z4600 u38 38),Z7811,Z707⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5373 u36 36) u38 38) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z6426,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,Z7097,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R Z7351 u118 118),(R u65 Z127 65)⟩,⟨Z1063,(R Z4850 u38 38),Z1063,Z1063⟩,⟨(R u40 Z1978 40),(R Z5690 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3050 127),Z6730,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4160,Z7604,(R u79 Z331 79)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5005 u76 76) u106 106),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2224,(R (R Z5799 u38 38) u106 106),Z2224,Z2224⟩,⟨(R u63 Z3241 63),(R Z6871 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z574,Z4482,Z7708,Z574⟩,⟨(R u26 Z1501 26),Z5142,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2525 113),Z6087,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,Z6987,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z726 15),(R Z4648 u126 126),(R (R Z7852 u116 116) u118 118),(R u15 Z726 15)⟩,⟨Z1754,(R Z5392 u86 86),Z1754,Z1754⟩,⟨(R Z2779 u38 38),Z6503,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3696,Z7118,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3742,(R Z7143 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z752 79),(R Z4706 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,(R Z5465 u36 36),Z1813,Z1813⟩,⟨Z2870,Z6570,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z200 1),(R Z4024 u106 106),Z7425,(R u1 Z200 1)⟩,⟨Z1142,(R (R Z4905 u76 76) u86 86),Z1142,Z1142⟩,⟨Z2096,(R Z5731 u126 126),Z2096,Z2096⟩,⟨Z3096,Z6783,Z3096,Z3096⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4286 u86 86) u106 106),(R Z7641 u118 118),(R u88 Z396 88)⟩,⟨Z1375,(R Z5030 u76 76),Z1375,Z1375⟩,⟨Z2295,(R Z5831 u126 126),Z2295,Z2295⟩,⟨(R u63 Z3273 63),(R Z6899 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4542,Z7740,(R u79 Z645 79)⟩,⟨Z1529,Z5170,Z1529,Z1529⟩,⟨(R u49 Z2547 49),Z6155,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3542,Z7030,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R Z7167 u116 116),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4743 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),(R Z5599 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2956 113),Z6669,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z264,(R Z4080 u76 76),(R Z7459 u118 118),Z264⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4944 u76 76) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2141,(R (R (R Z5760 u36 36) u38 38) u126 126),Z2141,Z2141⟩,⟨(R u63 Z3125 63),Z6824,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4334 u38 38),Z7666,(R u65 Z452 65)⟩,⟨(R u26 Z1406 26),(R (R Z5056 u76 76) u126 126),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2355,(R Z5862 u126 126),Z2355,Z2355⟩,⟨Z3328,Z6936,Z3328,Z3328⟩⟩,⟨⟨Z691,(R Z4572 u36 36),(R Z7767 u116 116),Z691⟩,⟨(R Z1627 u24 24),(R (R Z5353 u36 36) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6338 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,Z7069,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R Z7330 u118 118),(R u65 Z70 65)⟩,⟨Z969,(R (R Z4792 u86 86) u106 106),Z969,Z969⟩,⟨Z1923,Z5650,Z1923,Z1923⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z6711 u118 118),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4126 u86 86),(R Z7575 u116 116),(R Z296 u86 86)⟩,⟨Z1277,(R (R Z4982 u38 38) u76 76),Z1277,Z1277⟩,⟨Z2157,(R Z5780 u36 36),Z2157,Z2157⟩,⟨Z3198,(R Z6845 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z512,(R Z4436 u38 38),Z7691,Z512⟩,⟨Z1479,(R Z5095 u106 106),Z1479,Z1479⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6026,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3439,Z6971,Z3439,Z3439⟩⟩,⟨⟨Z711,(R Z4614 u38 38),Z7833,Z711⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5377 u36 36) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6443 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3651,(R Z7105 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z139,Z3886,(R Z7359 u116 116),Z139⟩,⟨(R Z1071 u86 86),(R Z4860 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,(R Z5711 u36 36),Z2016,Z2016⟩,⟨(R u127 Z3061 127),Z6736,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4172,(R Z7621 u118 118),(R u79 Z341 79)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R Z2237 u111 111),(R Z5805 u38 38),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3249 127),Z6880,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z581,Z4496,Z7718,Z581⟩,⟨(R u26 Z1505 26),(R Z5149 u36 36),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2529 113),(R Z6095 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,Z6995,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z731 15),(R Z4662 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1761,(R (R Z5397 u86 86) u106 106),Z1761,Z1761⟩,⟨(R u63 Z2820 63),(R Z6525 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3708,Z7123,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3747,(R Z7149 u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),(R Z4726 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1846,(R (R Z5472 u36 36) u126 126),Z1846,Z1846⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6595 u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z221 65),Z4038,(R Z7431 u116 116),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R (R Z4911 u36 36) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2109,(R (R Z5737 u106 106) u126 126),Z2109,Z2109⟩,⟨Z3107,Z6792,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z414 1),(R Z4296 u86 86),Z7647,(R u1 Z414 1)⟩,⟨Z1388,(R (R Z5035 u76 76) u126 126),Z1388,Z1388⟩,⟨Z2319,(R Z5838 u106 106),Z2319,Z2319⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6920,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4550 u126 126),Z7754,(R u79 Z656 79)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5192 u126 126),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6163 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3574,(R Z7035 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R Z7171 u116 116),(R u1 Z39 1)⟩,⟨Z917,(R Z4748 u76 76),Z917,Z917⟩,⟨Z1897,Z5606,Z1897,Z1897⟩,⟨(R u26 Z2969 26),(R Z6679 u116 116),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4088 u38 38) u76 76),(R Z7481 u118 118),(R Z271 u38 38)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z4949 u76 76) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2145,(R Z5765 u36 36),Z2145,Z2145⟩,⟨(R u63 Z3140 63),Z6828,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4343 u106 106),Z7677,(R u26 Z471 26)⟩,⟨(R u84 Z1425 84),(R Z5077 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2372 u38 38) u48 48),Z5958,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3357,(R Z6943 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z695,(R Z4583 u36 36),Z7775,Z695⟩,⟨(R Z1631 u24 24),(R (R Z5364 u38 38) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2668 u36 36),Z6346,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3620,Z7074,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,Z7334,(R u1 Z91 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R Z4803 u36 36),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1968,(R (R Z5663 u36 36) u38 38),Z1968,Z1968⟩,⟨(R u63 Z3023 63),Z6718,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z300,Z4140,Z7583,Z300⟩,⟨(R Z1285 u90 90),(R Z4988 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2191,(R (R Z5787 u36 36) u126 126),Z2191,Z2191⟩,⟨Z3202,Z6851,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z531 15),Z4458,Z7696,(R u15 Z531 15)⟩,⟨Z1490,Z5127,Z1490,Z1490⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6042,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3455,Z6976,Z3455,Z3455⟩⟩,⟨⟨Z716,(R Z4624 u106 106),(R Z7841 u116 116),Z716⟩,⟨Z1712,(R (R (R Z5383 u38 38) u86 86) u106 106),Z1712,Z1712⟩,⟨Z2762,Z6458,Z2762,Z2762⟩,⟨Z3666,Z7109,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3980,(R Z7390 u118 118),(R (R Z164 u20 20) u36 36)⟩,⟨(R u18 Z1081 18),(R Z4865 u36 36),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5716 u36 36) u126 126),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3071,Z6743,Z3071,Z3071⟩⟩,⟨⟨Z349,(R Z4188 u126 126),Z7626,Z349⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z5016 u36 36) u76 76),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2242,(R Z5814 u38 38),Z2242,Z2242⟩,⟨(R u127 Z3254 127),Z6885,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z587,(R Z4512 u126 126),(R Z7725 u118 118),Z587⟩,⟨Z1509,(R Z5155 u36 36),Z1509,Z1509⟩,⟨(R u113 Z2533 113),Z6118,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3505,Z7000,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z735 15),(R Z4668 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),(R (R (R Z5402 u86 86) u106 106) u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2840 127),Z6534,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3719,Z7127,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,Z7159,(R u65 Z26 65)⟩,⟨(R u15 Z766 15),(R Z4733 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5488 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2932 49),(R Z6618 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4050 u76 76),Z7439,(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R Z4918 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),(R Z5751 u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3116,Z6813,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4310 u86 86) u126 126),Z7651,(R u65 Z434 65)⟩,⟨Z1393,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1393,Z1393⟩,⟨Z2338,(R Z5850 u106 106),Z2338,Z2338⟩,⟨Z3318,Z6924,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4556 u36 36) u38 38),Z7758,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5324 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),Z6250,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3591,Z7056,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3829,(R Z7304 u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z939 u17 17) u20 20),Z4757,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1905,(R Z5615 u36 36),Z1905,Z1905⟩,⟨(R u26 Z2981 26),(R Z6691 u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z277,(R Z4098 u76 76),(R (R Z7486 u116 116) u118 118),Z277⟩,⟨Z1235,(R (R Z4957 u38 38) u76 76),Z1235,Z1235⟩,⟨Z2149,(R (R Z5769 u36 36) u106 106),Z2149,Z2149⟩,⟨(R u127 Z3165 127),Z6833,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4358,Z7681,(R u26 Z478 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5081 u86 86) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 Z2389 112),Z5990,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3378,Z6960,Z3378,Z3378⟩⟩,⟨⟨Z703,(R Z4590 u38 38),(R Z7796 u118 118),Z703⟩,⟨(R u88 Z1649 88),(R Z5368 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6410,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3637,(R Z7080 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,Z7343,(R u65 Z116 65)⟩,⟨Z1032,(R Z4828 u36 36),Z1032,Z1032⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5671 u36 36) u126 126),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u63 Z3035 63),Z6722,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4148,Z7592,(R u15 Z309 15)⟩,⟨(R u26 Z1291 26),(R Z4999 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2214,(R Z5794 u38 38),Z2214,Z2214⟩,⟨(R u63 Z3235 63),(R Z6861 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4472,(R Z7703 u118 118),(R u79 Z556 79)⟩,⟨Z1496,(R Z5138 u36 36),Z1496,Z1496⟩,⟨(R u49 Z2515 49),Z6059,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3462,(R Z6980 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z720,Z4632,(R Z7847 u116 116),Z720⟩,⟨(R Z1736 u36 36),(R (R Z5388 u38 38) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2775,(R Z6487 u118 118),Z2775,Z2775⟩,⟨Z3690,Z7114,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4002,(R Z7397 u118 118),(R u84 Z173 84)⟩,⟨Z1086,(R (R Z4869 u38 38) u106 106),Z1086,Z1086⟩,⟨(R u40 Z2040 40),(R Z5720 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3086,Z6747,Z3086,Z3086⟩⟩,⟨⟨(R u40 Z360 40),(R Z4266 u86 86),(R Z7632 u118 118),(R u40 Z360 40)⟩,⟨Z1355,(R (R Z5021 u38 38) u76 76),Z1355,Z1355⟩,⟨Z2258,(R Z5818 u106 106),Z2258,Z2258⟩,⟨(R u127 Z3261 127),Z6890,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z591,(R Z4520 u38 38),Z7729,Z591⟩,⟨(R u26 Z1513 26),(R Z5159 u38 38),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2537 113),Z6130,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,Z7008,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z742 79),Z4682,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R (R Z5416 u86 86) u126 126),Z1796,Z1796⟩,⟨(R u127 Z2849 127),Z6551,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3726,Z7132,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7139,(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z4700,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R Z5455 u38 38),Z1808,Z1808⟩,⟨Z2860,(R Z6563 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R Z189 u76 76),(R Z4014 u38 38),Z7422,(R Z189 u76 76)⟩,⟨(R Z1100 u24 24),(R (R Z4888 u106 106) u126 126),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2083,Z5727,Z2083,Z2083⟩,⟨Z3093,(R Z6777 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z390,(R (R Z4276 u36 36) u86 86),Z7638,Z390⟩,⟨Z1369,(R (R Z5027 u38 38) u76 76),Z1369,Z1369⟩,⟨Z2276,(R Z5827 u126 126),Z2276,Z2276⟩,⟨(R u63 Z3268 63),Z6896,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4532,Z7737,(R u15 Z622 15)⟩,⟨(R u26 Z1518 26),Z5166,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2543 49),Z6147,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3538,Z7026,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R Z7164 u116 116),(R u65 Z31 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4740 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5508 u126 126),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2952 113),Z6655,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,(R Z4074 u76 76),(R Z7450 u116 116),Z244⟩,⟨Z1171,(R (R Z4941 u76 76) u86 86),Z1171,Z1171⟩,⟨Z2138,(R (R Z5756 u36 36) u38 38),Z2138,Z2138⟩,⟨(R Z3122 u116 116),Z6819,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,Z7662,(R u65 Z447 65)⟩,⟨Z1400,(R Z5048 u76 76),Z1400,Z1400⟩,⟨(R Z2347 u111 111),(R Z5856 u126 126),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3324,Z6931,Z3324,Z3324⟩⟩,⟨⟨Z688,(R (R Z4564 u36 36) u106 106),(R Z7763 u116 116),Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5349 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6310,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R Z7065 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,Z7322,(R u65 Z65 65)⟩,⟨(R u84 Z950 84),(R Z4788 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1919,(R Z5635 u106 106),Z1919,Z1919⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z6706 u116 116),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z291,(R Z4116 u76 76),Z7569,Z291⟩,⟨(R u26 Z1242 26),(R (R Z4965 u76 76) u126 126),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2154,(R Z5776 u36 36),Z2154,Z2154⟩,⟨Z3195,Z6838,Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4426,(R Z7686 u116 116),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1470,(R (R Z5087 u86 86) u126 126),Z1470,Z1470⟩,⟨(R u112 Z2492 112),(R Z6018 u116 116),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3432,(R Z6968 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z708,(R Z4604 u38 38),Z7814,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5374 u36 36) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6438 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,Z7098,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,Z7352,(R u65 Z128 65)⟩,⟨Z1064,Z4857,Z1064,Z1064⟩,⟨(R u40 Z1980 40),(R (R Z5708 u36 36) u38 38),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z3051 127),Z6732,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4164 u106 106),(R Z7610 u118 118),(R u79 Z334 79)⟩,⟨(R u26 Z1298 26),(R Z5006 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2229,(R (R Z5800 u38 38) u106 106),Z2229,Z2229⟩,⟨(R u63 Z3242 63),Z6873,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z576,Z4484,(R Z7709 u116 116),Z576⟩,⟨Z1502,Z5146,Z1502,Z1502⟩,⟨(R u113 Z2526 113),(R Z6090 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R Z6989 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z727 15),(R Z4652 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1757,(R Z5394 u86 86),Z1757,Z1757⟩,⟨Z2806,Z6519,Z2806,Z2806⟩,⟨Z3697,Z7119,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,Z7144,(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z4708 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1814,(R (R Z5466 u36 36) u106 106),Z1814,Z1814⟩,⟨(R u40 Z2871 40),Z6578,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z201 1),Z4026,Z7426,(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),(R Z4906 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2104,(R Z5732 u106 106),Z2104,Z2104⟩,⟨Z3097,Z6788,Z3097,Z3097⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4288 u86 86) u106 106),Z7642,(R Z401 u104 104)⟩,⟨Z1381,(R Z5031 u76 76),Z1381,Z1381⟩,⟨Z2300,Z5835,Z2300,Z2300⟩,⟨(R u127 Z3295 127),Z6900,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4544,Z7742,(R u79 Z646 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5175 u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6158 u116 116),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3563,(R Z7031 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R Z7168 u118 118),(R u1 Z36 1)⟩,⟨(R u26 (R u18 Z881 18) 26),(R (R Z4744 u76 76) u106 106),(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨(R Z1893 u38 38),Z5600,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2958 113),Z6670,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z268,(R (R Z4082 u36 36) u76 76),Z7460,Z268⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2142,(R (R Z5761 u36 36) u106 106),Z2142,Z2142⟩,⟨(R u63 Z3126 63),Z6825,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,(R Z4336 u38 38),Z7673,Z459⟩,⟨(R u26 Z1407 26),(R Z5073 u86 86),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2358,(R Z5872 u126 126),Z2358,Z2358⟩,⟨Z3351,Z6937,Z3351,Z3351⟩⟩,⟨⟨Z692,(R Z4578 u36 36),(R Z7768 u118 118),Z692⟩,⟨(R Z1628 u24 24),(R (R Z5354 u38 38) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2645 u116 116),(R Z6339 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3617,Z7070,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3864,Z7331,(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4793 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1955,(R Z5653 u36 36),Z1955,Z1955⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z6713,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4127 u86 86),(R Z7576 u118 118),(R Z297 u86 86)⟩,⟨Z1280,(R Z4983 u76 76),Z1280,Z1280⟩,⟨Z2159,(R Z5781 u36 36),Z2159,Z2159⟩,⟨Z3199,(R Z6846 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z517 15),Z4438,Z7692,(R u15 Z517 15)⟩,⟨Z1480,(R Z5118 u38 38),Z1480,Z1480⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6027,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3451,Z6972,Z3451,Z3451⟩⟩,⟨⟨Z712,(R Z4616 u38 38),(R Z7835 u118 118),Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5379 u36 36) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),Z6446,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,Z7106,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,(R Z3911 u86 86),(R Z7360 u118 118),Z141⟩,⟨(R Z1072 u86 86),(R (R Z4861 u36 36) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2019,(R Z5712 u36 36),Z2019,Z2019⟩,⟨(R u127 Z3062 127),Z6737,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4178,Z7622,(R u79 Z343 79)⟩,⟨(R u26 Z1304 26),(R (R Z5013 u36 36) u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2238 u111 111),(R (R Z5806 u38 38) u126 126),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3250 127),(R (R Z6881 u116 116) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z582,Z4502,(R Z7721 u118 118),Z582⟩,⟨(R u26 Z1506 26),(R (R Z5150 u36 36) u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2530 113),Z6098,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,Z6996,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z732 15),(R Z4663 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u106 106),(R (R Z5398 u86 86) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2826 63),(R Z6526 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3710,Z7124,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3749,(R Z7150 u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z761 15),(R Z4728 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1848,(R Z5473 u38 38),Z1848,Z1848⟩,⟨Z2912,Z6598,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z225 65),Z4042,(R Z7432 u118 118),(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R (R Z4912 u38 38) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2121,Z5738,Z2121,Z2121⟩,⟨Z3109,Z6806,Z3109,Z3109⟩⟩,⟨⟨(R u1 Z415 1),(R Z4302 u86 86),Z7648,(R u1 Z415 1)⟩,⟨Z1389,(R (R Z5037 u76 76) u106 106),Z1389,Z1389⟩,⟨Z2326,(R Z5840 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3299 127),Z6921,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4552 u126 126),Z7755,(R u79 Z657 79)⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R Z5315 u86 86),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2575 113),Z6166,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,(R Z7036 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R Z7172 u118 118),(R u1 Z40 1)⟩,⟨Z934,(R Z4749 u76 76),Z934,Z934⟩,⟨Z1899,(R (R Z5608 u36 36) u38 38),Z1899,Z1899⟩,⟨(R u26 Z2972 26),(R Z6683 u118 118),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4090 u76 76),Z7482,(R Z272 u38 38)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4950 u76 76) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2146,(R Z5766 u36 36),Z2146,Z2146⟩,⟨(R u127 Z3162 127),Z6829,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,(R Z4344 u106 106),Z7678,Z472⟩,⟨Z1427,(R (R Z5078 u36 36) u86 86),Z1427,Z1427⟩,⟨(R u112 Z2376 112),Z5970,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3359,(R Z6944 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z696,(R Z4584 u36 36),(R Z7784 u116 116),Z696⟩,⟨(R u88 Z1643 88),(R Z5365 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6347,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3632,Z7077,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,Z7338,(R u1 Z92 1)⟩,⟨Z1023,(R Z4804 u38 38),Z1023,Z1023⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5665 u36 36) u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z3024 63),Z6719,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4142,(R Z7585 u116 116),(R u15 Z302 15)⟩,⟨(R Z1286 u90 90),(R Z4989 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2198,(R (R Z5788 u36 36) u126 126),Z2198,Z2198⟩,⟨Z3203,(R Z6854 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z550 79),(R Z4466 u126 126),Z7697,(R u79 Z550 79)⟩,⟨Z1491,(R Z5128 u36 36),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6050,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,Z6977,Z3456,Z3456⟩⟩,⟨⟨Z717,Z4626,(R Z7842 u118 118),Z717⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5384 u38 38) u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2768,Z6474,Z2768,Z2768⟩,⟨Z3668,Z7110,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z3986 u86 86),(R Z7393 u118 118),(R (R Z165 u20 20) u36 36)⟩,⟨(R u18 Z1082 18),(R Z4866 u36 36),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5717 u38 38),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3073,Z6744,Z3073,Z3073⟩⟩,⟨⟨Z353,(R Z4254 u86 86),Z7629,Z353⟩,⟨(R u26 Z1311 26),(R (R Z5018 u36 36) u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2245,(R (R Z5815 u38 38) u126 126),Z2245,Z2245⟩,⟨(R u127 Z3256 127),Z6886,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z588,(R Z4514 u36 36),Z7726,Z588⟩,⟨Z1510,(R (R Z5156 u36 36) u126 126),Z1510,Z1510⟩,⟨(R u113 Z2534 113),Z6122,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3506,Z7001,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4670 u106 106) u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1787 u36 36),(R Z5405 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2841 127),Z6538,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3722,Z7128,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R Z7160 u116 116),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),(R (R Z4735 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1866 u104 104),(R Z5489 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6619 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4052 u76 76),Z7440,(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),(R Z4919 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),(R Z5752 u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3118 u116 116),(R Z6815 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4312 u86 86) u126 126),Z7655,(R u65 Z437 65)⟩,⟨Z1394,(R Z5042 u76 76),Z1394,Z1394⟩,⟨(R Z2342 u111 111),(R (R Z5851 u106 106) u126 126),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3319,Z6927,Z3319,Z3319⟩⟩,⟨⟨Z669,(R Z4558 u36 36),Z7759,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5340 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6287 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,Z7057,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7305 u118 118),(R u1 Z44 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4758 u36 36),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1906,(R (R Z5616 u36 36) u126 126),Z1906,Z1906⟩,⟨(R u26 Z2983 26),(R Z6695 u118 118),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z282,(R Z4100 u76 76),(R Z7487 u116 116),Z282⟩,⟨(R u26 Z1236 26),(R Z4958 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2150,(R (R Z5771 u36 36) u106 106),Z2150,Z2150⟩,⟨(R u127 Z3166 127),Z6834,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z481,Z4362,(R Z7682 u116 116),Z481⟩,⟨Z1447,(R Z5082 u86 86),Z1447,Z1447⟩,⟨(R (R Z2399 u106 106) u126 126),Z5994,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3380,Z6961,Z3380,Z3380⟩⟩,⟨⟨Z704,(R Z4592 u38 38),Z7804,Z704⟩,⟨(R u88 Z1650 88),(R Z5370 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2700,Z6414,Z2700,Z2700⟩,⟨Z3639,Z7081,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,Z7344,(R u65 Z117 65)⟩,⟨Z1038,(R Z4831 u106 106),Z1038,Z1038⟩,⟨(R Z1975 u118 118),(R (R Z5673 u38 38) u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z3037 63),Z6727,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4152 u36 36),(R Z7594 u116 116),(R u15 Z317 15)⟩,⟨(R u26 Z1292 26),(R (R Z5002 u36 36) u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2217,(R (R Z5795 u38 38) u126 126),Z2217,Z2217⟩,⟨(R u63 Z3237 63),Z6862,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4476 u36 36),Z7704,(R u79 Z557 79)⟩,⟨Z1497,(R Z5139 u38 38),Z1497,Z1497⟩,⟨(R u49 Z2518 49),Z6062,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,Z6981,Z3463,Z3463⟩⟩,⟨⟨Z721,Z4642,(R Z7848 u118 118),Z721⟩,⟨(R Z1737 u38 38),(R (R (R Z5389 u38 38) u86 86) u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2776 u38 38),Z6491,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3691,(R Z7115 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4006,Z7411,(R u84 Z177 84)⟩,⟨(R u18 Z1093 18),(R Z4870 u38 38),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5722 u38 38),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z3087,Z6764,Z3087,Z3087⟩⟩,⟨⟨(R u40 Z366 40),(R Z4267 u86 86),Z7633,(R u40 Z366 40)⟩,⟨Z1356,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1356,Z1356⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5820 u106 106),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6891,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z618,Z4522,(R (R Z7730 u116 116) u118 118),Z618⟩,⟨Z1514,(R Z5162 u38 38),Z1514,Z1514⟩,⟨(R u113 Z2538 113),Z6134,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,(R Z7013 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z743 79),Z4684,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,(R (R Z5417 u86 86) u126 126),Z1797,Z1797⟩,⟨(R u127 Z2850 127),Z6555,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3727,Z7133,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,Z7140,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),Z4702,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,(R Z5457 u106 106),Z1809,Z1809⟩,⟨(R u40 Z2862 40),Z6566,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z194,Z4018,Z7423,Z194⟩,⟨Z1129,(R Z4893 u126 126),Z1129,Z1129⟩,⟨Z2084,Z5729,Z2084,Z2084⟩,⟨Z3094,Z6781,Z3094,Z3094⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4280 u38 38) u86 86),Z7639,(R u88 Z391 88)⟩,⟨Z1370,(R (R (R Z5028 u38 38) u76 76) u126 126),Z1370,Z1370⟩,⟨(R u112 Z2285 112),Z5829,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u63 Z3269 63),Z6897,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4534,(R Z7738 u116 116),(R u15 Z630 15)⟩,⟨(R u26 Z1519 26),Z5167,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2544 49),Z6150,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3539,(R Z7028 u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,(R Z7165 u118 118),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4741 u36 36) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z5589 u38 38),Z1871,Z1871⟩,⟨(R u113 Z2953 113),(R Z6663 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,(R Z4076 u76 76),(R Z7451 u118 118),Z247⟩,⟨Z1181,(R (R (R Z4942 u36 36) u76 76) u86 86),Z1181,Z1181⟩,⟨Z2139,(R (R Z5758 u36 36) u38 38),Z2139,Z2139⟩,⟨(R Z3123 u116 116),Z6821,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4328,(R Z7664 u116 116),(R u65 Z449 65)⟩,⟨Z1401,(R Z5054 u76 76),Z1401,Z1401⟩,⟨Z2348,Z5860,Z2348,Z2348⟩,⟨Z3325,Z6934,Z3325,Z3325⟩⟩,⟨⟨Z689,(R Z4568 u36 36),Z7765,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5350 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6314,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R Z7066 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7327,(R u65 Z66 65)⟩,⟨(R u84 Z951 84),(R (R Z4789 u36 36) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1920,(R Z5636 u106 106),Z1920,Z1920⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),(R Z6707 u116 116),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4118 u76 76) u126 126),Z7572,(R Z294 u86 86)⟩,⟨Z1273,(R Z4980 u76 76),Z1273,Z1273⟩,⟨Z2155,(R Z5777 u36 36),Z2155,Z2155⟩,⟨Z3196,Z6842,Z3196,Z3196⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4428,(R Z7687 u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨Z1471,(R Z5092 u36 36),Z1471,Z1471⟩,⟨(R u112 Z2493 112),(R Z6022 u118 118),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3434,(R Z6969 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z709,(R Z4610 u38 38),(R (R Z7815 u116 116) u118 118),Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6439 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,Z7102,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,Z7356,(R u65 Z129 65)⟩,⟨Z1069,(R Z4858 u126 126),Z1069,Z1069⟩,⟨Z2003,(R Z5709 u36 36),Z2003,Z2003⟩,⟨(R u127 Z3056 127),Z6733,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4168,Z7611,(R u79 Z335 79)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5009 u76 76),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2230,(R (R (R Z5801 u38 38) u106 106) u126 126),Z2230,Z2230⟩,⟨(R u63 Z3247 63),(R Z6876 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z579,(R Z4486 u106 106),(R Z7710 u118 118),Z579⟩,⟨Z1503,(R Z5147 u126 126),Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R Z6091 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,(R Z6990 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),(R Z4654 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1759 u106 106),(R Z5395 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u63 Z2814 63),(R Z6522 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3703,Z7120,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,Z7146,(R u65 Z20 65)⟩,⟨(R (R u79 Z757 79) u111 111),Z4722,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1815,(R Z5470 u36 36),Z1815,Z1815⟩,⟨(R u40 Z2876 40),(R Z6590 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u1 Z211 1),Z4030,Z7429,(R u1 Z211 1)⟩,⟨(R Z1151 u24 24),(R Z4908 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2107,(R Z5735 u106 106),Z2107,Z2107⟩,⟨Z3100,(R Z6790 u116 116),Z3100,Z3100⟩⟩,⟨⟨Z406,(R Z4290 u86 86),Z7643,Z406⟩,⟨Z1382,(R Z5033 u76 76),Z1382,Z1382⟩,⟨Z2314,(R Z5836 u126 126),Z2314,Z2314⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6917,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4546,Z7744,(R u79 Z647 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z5176 u106 106),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2549 49),(R Z6159 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3566,(R Z7032 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,Z7169,(R u1 Z37 1)⟩,⟨(R u26 (R u18 Z882 18) 26),(R Z4745 u76 76),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R Z1894 u38 38),(R Z5601 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2965,Z6671,Z2965,Z2965⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4084 u36 36) u76 76),Z7467,(R Z269 u38 38)⟩,⟨(R u88 Z1218 88),(R (R Z4946 u76 76) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2143,(R Z5762 u36 36),Z2143,Z2143⟩,⟨(R u63 Z3127 63),(R Z6826 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z460,Z4338,Z7674,Z460⟩,⟨(R u26 Z1410 26),(R Z5075 u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2367,Z5951,Z2367,Z2367⟩,⟨Z3352,Z6941,Z3352,Z3352⟩⟩,⟨⟨Z693,(R Z4579 u36 36),Z7770,Z693⟩,⟨Z1629,(R (R Z5362 u86 86) u126 126),Z1629,Z1629⟩,⟨Z2652,(R Z6342 u118 118),Z2652,Z2652⟩,⟨Z3618,Z7071,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z7332,Z88⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4794 u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1957,(R Z5654 u38 38),Z1957,Z1957⟩,⟨Z3018,Z6715,Z3018,Z3018⟩⟩,⟨⟨(R Z298 u86 86),Z4130,Z7577,(R Z298 u86 86)⟩,⟨(R Z1282 u90 90),(R (R Z4984 u76 76) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2162,(R (R Z5782 u36 36) u126 126),Z2162,Z2162⟩,⟨Z3200,Z6847,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),Z4440,(R Z7694 u116 116),(R u15 Z518 15)⟩,⟨Z1481,(R Z5120 u106 106),Z1481,Z1481⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6030,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3452,Z6973,Z3452,Z3452⟩⟩,⟨⟨Z714,(R (R Z4620 u38 38) u126 126),Z7836,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5380 u36 36) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2750 u118 118),Z6450,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3663,Z7107,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z146,(R Z3974 u76 76),Z7361,Z146⟩,⟨(R Z1074 u86 86),(R Z4862 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2022,(R Z5714 u36 36),Z2022,Z2022⟩,⟨(R u127 Z3063 127),Z6738,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4184,(R Z7624 u116 116),(R u79 Z344 79)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R Z2240 u111 111),(R Z5809 u38 38),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3252 127),(R Z6882 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z585,Z4506,Z7722,Z585⟩,⟨(R u26 Z1507 26),(R Z5152 u36 36),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2531 113),Z6099,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R Z6998 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z733 15),(R Z4664 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1763 u106 106),(R (R Z5400 u86 86) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2834 127),(R Z6527 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3716,(R Z7125 u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7151,(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4730 u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1853,(R (R Z5474 u38 38) u106 106),Z1853,Z1853⟩,⟨(R u49 Z2920 49),Z6599,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4046 u126 126),Z7433,(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R Z4913 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2122,Z5741,Z2122,Z2122⟩,⟨Z3110,Z6807,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z424 1),(R Z4306 u86 86),(R Z7649 u116 116),(R u1 Z424 1)⟩,⟨Z1390,(R (R Z5039 u76 76) u106 106),Z1390,Z1390⟩,⟨Z2329,(R (R Z5842 u106 106) u126 126),Z2329,Z2329⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6922,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4554 u36 36) u38 38),(R Z7756 u116 116),(R u79 Z658 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R Z5317 u36 36) u86 86),(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z6167,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3579,Z7053,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3823,Z7296,(R u18 (R u1 Z41 1) 18)⟩,⟨Z935,(R (R Z4750 u76 76) u126 126),Z935,Z935⟩,⟨Z1900,(R Z5609 u36 36),Z1900,Z1900⟩,⟨Z2977,Z6687,Z2977,Z2977⟩⟩,⟨⟨(R Z273 u38 38),(R Z4092 u76 76),(R Z7484 u118 118),(R Z273 u38 38)⟩,⟨(R u88 Z1228 88),(R (R (R Z4951 u76 76) u86 86) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2147,(R (R Z5767 u36 36) u126 126),Z2147,Z2147⟩,⟨(R u127 Z3163 127),Z6830,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4346,(R Z7679 u116 116),(R u26 Z475 26)⟩,⟨(R u84 Z1429 84),(R (R Z5079 u38 38) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 Z2378 112),Z5978,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,Z6945,Z3372,Z3372⟩⟩,⟨⟨Z697,(R (R Z4586 u36 36) u126 126),Z7786,Z697⟩,⟨(R u88 Z1646 88),(R (R Z5366 u86 86) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6402,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3633,Z7078,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R Z7340 u116 116),(R u1 Z104 1)⟩,⟨Z1025,(R Z4806 u106 106),Z1025,Z1025⟩,⟨(R Z1972 u104 104),(R Z5669 u36 36),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z3025 63),Z6720,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4144,(R Z7586 u118 118),(R u15 Z305 15)⟩,⟨Z1287,(R (R Z4993 u38 38) u76 76),Z1287,Z1287⟩,⟨Z2209,(R (R Z5789 u38 38) u106 106),Z2209,Z2209⟩,⟨(R u63 Z3232 63),Z6858,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4468 u126 126),Z7700,(R u79 Z551 79)⟩,⟨Z1494,(R Z5129 u38 38),Z1494,Z1494⟩,⟨(R u49 Z2510 49),Z6051,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,Z6978,Z3458,Z3458⟩⟩,⟨⟨Z718,Z4628,Z7845,Z718⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5385 u38 38) u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2771,(R Z6482 u116 116),Z2771,Z2771⟩,⟨Z3686,Z7112,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3990,(R (R Z7395 u116 116) u118 118),(R (R Z166 u20 20) u36 36)⟩,⟨(R u18 Z1083 18),(R (R Z4867 u36 36) u126 126),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5718 u38 38) u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3079,(R Z6745 u116 116),Z3079,Z3079⟩⟩,⟨⟨Z354,(R Z4262 u86 86),(R (R Z7630 u116 116) u118 118),Z354⟩,⟨Z1341,(R (R Z5019 u36 36) u76 76),Z1341,Z1341⟩,⟨Z2246,(R (R Z5816 u38 38) u126 126),Z2246,Z2246⟩,⟨(R u127 Z3257 127),Z6888,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z589,(R Z4516 u36 36),(R Z7727 u116 116),Z589⟩,⟨(R u26 Z1511 26),(R Z5157 u38 38),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2535 113),Z6126,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,(R Z7006 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4672 u106 106) u126 126),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1788 u36 36),(R Z5409 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2846 127),Z6539,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3724,Z7129,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R Z7161 u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z787 79),(R Z4736 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5491 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2943 113),(R Z6622 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4058 u76 76) u86 86),(R Z7441 u116 116),(R u65 Z237 65)⟩,⟨(R u88 Z1165 88),(R (R Z4920 u76 76) u126 126),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2134 u106 106),(R (R Z5753 u36 36) u38 38),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3119 u116 116),(R Z6816 u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4318,(R Z7657 u116 116),(R u65 Z440 65)⟩,⟨(R u26 Z1395 26),(R Z5044 u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2343 u111 111),(R (R Z5852 u106 106) u126 126),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3320,Z6928,Z3320,Z3320⟩⟩,⟨⟨Z671,(R Z4559 u36 36),(R Z7760 u116 116),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5341 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6290,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3594,Z7058,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3832,Z7306,(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4759 u38 38),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1911,(R Z5619 u38 38),Z1911,Z1911⟩,⟨(R u26 Z2984 26),Z6699,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z284,(R Z4104 u76 76),(R Z7488 u118 118),Z284⟩,⟨(R u26 Z1238 26),(R (R Z4959 u76 76) u106 106),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2151,(R (R Z5772 u36 36) u106 106),Z2151,Z2151⟩,⟨(R Z3175 u126 126),Z6835,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4366 u126 126),(R Z7683 u118 118),(R (R Z506 u76 76) u90 90)⟩,⟨Z1452,(R Z5083 u86 86),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5998,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,Z6963,Z3395,Z3395⟩⟩,⟨⟨Z705,(R (R Z4594 u38 38) u106 106),Z7807,Z705⟩,⟨Z1655,(R Z5371 u86 86),Z1655,Z1655⟩,⟨(R u49 Z2706 49),Z6418,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,Z7095,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,Z7348,(R u65 Z118 65)⟩,⟨(R Z1046 u17 17),Z4836,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5674 u38 38),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z3045 127),(R Z6728 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4156 u38 38),(R Z7595 u118 118),(R u15 Z320 15)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5003 u38 38) u76 76),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2218,(R (R Z5796 u38 38) u106 106),Z2218,Z2218⟩,⟨(R u63 Z3238 63),Z6869,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4478 u38 38),Z7706,(R Z562 u76 76)⟩,⟨Z1499,Z5140,Z1499,Z1499⟩,⟨(R u49 Z2521 49),Z6066,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3464,Z6982,Z3464,Z3464⟩⟩,⟨⟨Z722,Z4644,(R Z7850 u116 116),Z722⟩,⟨Z1750,(R (R Z5390 u86 86) u106 106),Z1750,Z1750⟩,⟨(R Z2777 u38 38),Z6494,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3692,(R Z7116 u118 118),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4008,Z7412,(R u84 Z179 84)⟩,⟨(R u18 Z1094 18),(R Z4871 u38 38),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z5723 u38 38),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z3089,Z6766,Z3089,Z3089⟩⟩,⟨⟨(R Z374 u24 24),(R Z4270 u86 86),Z7634,(R Z374 u24 24)⟩,⟨Z1362,(R (R Z5023 u38 38) u76 76),Z1362,Z1362⟩,⟨(R (R Z2268 u36 36) u48 48),(R (R Z5822 u106 106) u126 126),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨Z3264,Z6892,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z619 15),Z4524,(R Z7731 u116 116),(R u15 Z619 15)⟩,⟨Z1515,(R Z5163 u38 38),Z1515,Z1515⟩,⟨(R u113 Z2540 113),Z6138,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3528,Z7015,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z744 79),Z4688,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,(R Z5436 u106 106),Z1798,Z1798⟩,⟨(R u127 Z2852 127),(R Z6558 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3729,(R Z7134 u116 116),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35033 ok35033)
