import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s33820 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 8560235083095773691916) (lf 57349)) (node (lf 1826977) (lf 123158389325896) (lf 1826977) (lf 1826977)) (node (lf 125357547602052) (lf 819750794525327406) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664621465828) (lf 936830092729516052) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731907717) (lf 3408215) (lf 9003056024455457079316) (lf 9731907717)) (node (lf 1044936279962468488) (lf 11275468816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192721) (lf 100061195862070) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896947) (lf 122609103093808) (lf 7986896947) (lf 7986896947))) (node (node (lf 114909770817677) (lf 3506559) (lf 1044936275599491120) (lf 114909770817677)) (node (lf 16443220117) (lf 9150566924451595370512) (lf 16443220117) (lf 16443220117)) (node (lf 51133398278219) (lf 9298122889031309770816) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130793) (lf 122608834936902) (lf 16712130793) (lf 16712130793))) (node (node (lf 828750302433935496) (lf 136350717116483) (lf 945870284111102032) (lf 828750302433935496)) (node (lf 9224227824150619963546) (lf 1116978477548601372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 105015306608690) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 7305739390291907379208) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335431) (lf 3506487) (lf 1098959680723779604) (lf 1335431)) (node (lf 6509830161) (lf 16107462768) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 9150422825756193669166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1126030764498567338) (lf 14966882340) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476885643) (lf 3408225) (lf 13154222116) (lf 11476885643)) (node (lf 12617859212) (lf 819734301850910736) (lf 12617859212) (lf 12617859212)) (node (lf 1728595) (lf 864793387868880954) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 1044932977064927282) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 1044943972181000240) (lf 14161191059)) (node (lf 101717107859607) (lf 1134999475544096796) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 136347495596104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1044957723190165586) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 1116988376039227438) (lf 7748569368537659473990) (lf 15944730714125)) (node (lf 16980091067) (lf 100066833104950) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 891817738707189768) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 9002947931467330224136) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 7305757411287486660628) (lf 10000343173)) (node (lf 1368227) (lf 981902379597906006) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212802) (lf 11677630510) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 1004400584578973734) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3195245) (lf 1044950569250865188) (lf 1171471)) (node (lf 1071961176664260750) (lf 9297996761853464100880) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361344659) (lf 8043744288718243676218) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 111063829307466) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 981891931620196380) (lf 1098986073164251186) (lf 10537312389)) (node (lf 12953526455) (lf 8264961085922410414108) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218715) (lf 16643981396) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245757) (lf 7748263089678137262088) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86322065875085) (lf 102265520717882) (lf 8560280153176907939914) (lf 86322065875085)) (node (lf 516155) (lf 1135012670488936512) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 1004384090159480844) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 7748299120674179547148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 7674755343157132083220) (lf 11208351879)) (node (lf 127005875314855) (lf 6420169578360718196752) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813078204559) (lf 9298167915131978907694) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225344864161882050265136) (lf 105014769352746) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9346855575561) (lf 3252619) (lf 936842186350526506) (lf 9346855575561)) (node (lf 16308953267) (lf 1134986279256653840) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672278) (lf 119859653066816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 13154902124) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 13087604808) (lf 8560280143281303289912) (lf 10134659209)) (node (lf 67623924949035) (lf 927827290380369948) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 9298167932724164952142) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 891787497707962376) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939732) (lf 1008913531800387648) (lf 1044950569519480914) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 16912810108) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1908841) (lf 122605478903828) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 7748434228663000907788) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3309867) (lf 9003001976861882023948) (lf 548869)) (node (lf 1826971) (lf 13825761358) (lf 1826971) (lf 1826971)) (node (lf 47833655336967) (lf 7896026214343152943150) (lf 47833655336967) (lf 47833655336967)) (node (lf 1117024664621449384) (lf 990873288258060308) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1138699) (lf 3539287) (lf 114354578391076) (lf 1138699)) (node (lf 10994736874783047434250) (lf 1116985076229275664) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473473078771728) (lf 117659958689846) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577896691) (lf 120952655151152) (lf 16577896691) (lf 16577896691))) (node (node (lf 936828446616682632) (lf 878297594512916496) (lf 990895278289027120) (lf 936828446616682632)) (node (lf 134153036513428) (lf 9150666003643397701648) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439179) (lf 9298167925027583557696) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 990902975072010314) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107389979) (lf 878307492130979886) (lf 1098992671441977424) (lf 6107389979)) (node (lf 68723839311931) (lf 9298167905236374257692) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 115461539487826) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 936856483760046088) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597579) (lf 3440955) (lf 107762072027156) (lf 1597579)) (node (lf 12953329821) (lf 16643981379) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874249) (lf 7600923345159537033262) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639371844329750628) (lf 122609103093796) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9887580933094851559428) (lf 3514795) (lf 990900775847247908) (lf 9887580933094851559428)) (node (lf 26941189349415) (lf 7896026197850478526480) (lf 26941189349415) (lf 26941189349415)) (node (lf 63228026200147) (lf 7896071256936496496698) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724936103172250681428) (lf 107764958822456) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14161240211) (lf 1116982327450206224) (lf 990906273405468720) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 783712101901647900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 1135030259721961544) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 1044957723861254236) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537319477269) (lf 1135002771931029550) (lf 8560235114981610897478) (lf 33537319477269)) (node (lf 1581245) (lf 102265856262202) (lf 1581245) (lf 1581245)) (node (lf 1990819) (lf 936823495659749384) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 9002956938666584981512) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 846758101054357524) (lf 13221666949)) (node (lf 160535408844834) (lf 1135024766928781398) (lf 160535408844834) (lf 160535408844834)) (node (lf 8634058124478159274122) (lf 138550143057966) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 107763280371750) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3342701) (lf 1098999263142838308) (lf 5301985295)) (node (lf 62126769446959) (lf 864770298930003984) (lf 62126769446959) (lf 62126769446959)) (node (lf 1089990970752647314) (lf 12885491776) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 114362363404368) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1135014318951071772) (lf 9003056040948131495986) (lf 1237015)) (node (lf 12953526441) (lf 7600896313666168111132) (lf 12953526441) (lf 12953526441)) (node (lf 138553499295962) (lf 131955757547606) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224522429) (lf 6567707497755597504520) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230797) (lf 1008908582051905594) (lf 1098989367538319434) (lf 121506572230797)) (node (lf 1564859) (lf 119858042454088) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1004403881369075724) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 9002677717688710758412) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3178833) (lf 909808495837659156) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 702640711539064848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125265038) (lf 7084387493895012302902) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 1004411579963850794) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44533509398541) (lf 3506553) (lf 936856486041747498) (lf 44533509398541)) (node (lf 133602945163411) (lf 119856431841296) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430134423) (lf 138551351017536) (lf 14430134423) (lf 14430134423)) (node (lf 70926621122665) (lf 134153572876383) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237129) (lf 1597608) (lf 945863686504464444) (lf 1237129)) (node (lf 94905178124558541550600218) (lf 113260167282716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695248) (lf 1135030259721961556) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105595) (lf 990866690986508296) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 1116998268757762112) (lf 9003056064037875679324) (lf 270363)) (node (lf 1153027620231119008) (lf 123156577386580) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642313) (lf 105013292957716) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 7748479264659274694668) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 846758097832935444) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 1597524) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 9297978763947629002798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 1098959680724262932) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3490139) (lf 107764488011812) (lf 2885902347)) (node (lf 15772016811) (lf 783705504831881232) (lf 15772016811) (lf 15772016811)) (node (lf 132505178595473) (lf 138550679928886) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880275) (lf 12818677808) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 878307490117713936) (lf 111063828348976) (lf 1204243)) (node (lf 65424767508531) (lf 864783497901375516) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733373595) (lf 13825065032) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712016057) (lf 122609103372362) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698127515) (lf 927848737299611694) (lf 1044956072983199836) (lf 14698127515)) (node (lf 1423205656064114716) (lf 95668786495534) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925349) (lf 74773166325768) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 107761267212296) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1089541) (lf 3277117) (lf 990873288056373268) (lf 1089541)) (node (lf 1843361) (lf 963883583041880142) (lf 1843361) (lf 1843361)) (node (lf 58829979639883) (lf 9150449847353957941294) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 120952655151140) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094371930116) (lf 3260771) (lf 945866977925742628) (lf 1206980094371930116)) (node (lf 91276186993368266130636814) (lf 9297978747454954586128) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102158438020456222141603906) (lf 9150449853951027707962) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 990893079467360312) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243008891726479364) (lf 837759151358033948) (lf 115455969345584) (lf 1243008891726479364)) (node (lf 9076653868811560468630) (lf 7895990175650529263644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 123159127523406) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 127558314983528) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 878307492667850806) (lf 9003056051943247773766) (lf 51131384569877)) (node (lf 16980123837) (lf 1116994973444538426) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 1004423672310235144) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 1098953083654602760) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 1044942875622440980) (lf 4764803079)) (node (lf 1368103) (lf 1080987066810892384) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 1080959575597416494) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 945860936248999974) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 3457393) (lf 828753594659766310) (lf 13892722831)) (node (lf 1369155863667154960) (lf 9298023783451228373008) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 64327135158293) (lf 981890277923422272) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 122609640964178) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237127) (lf 107214598897718) (lf 936856486981271608) (lf 1237127)) (node (lf 16711622825) (lf 7600923335263932383260) (lf 16711622825) (lf 16711622825)) (node (lf 138553297944732) (lf 138553095848026) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872513900345000124) (lf 7305577260705321746440) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682637) (lf 1135014320964337722) (lf 9002956978249003581520) (lf 121506840682637)) (node (lf 35738222010417) (lf 138549740404808) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638257863) (lf 891789698409218060) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 1044912086343516172) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133315338245) (lf 3342673) (lf 8560226080294565445652) (lf 40133315338245)) (node (lf 101716168335497) (lf 8264843985735028801552) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434569) (lf 105565330604086) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124957392) (lf 105015977410608) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 82209907429036952849072140) (lf 3375485) (lf 936846584397054000) (lf 82209907429036952849072140)) (node (lf 12416606357) (lf 138548129792016) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 9298086860234290741312) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515496) (lf 1004417079401119814) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1319061) (lf 13087604820) (lf 945859283089244220) (lf 1319061)) (node (lf 103916399583387) (lf 123155772080156) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450596896) (lf 9298140915524447191126) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105535) (lf 828737101985349640) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 589859) (lf 221207) (lf 221207)) (node (lf 680003) (lf 1008926174573494362) (lf 680003) (lf 680003)) (node (lf 13282196226605860028488) (lf 107762072412180) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522847) (lf 8560181039900245147660) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 936830091722522644) (lf 1335429)) (node (lf 2214830097) (lf 14631329882) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 837765193840148526) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 93464864047140) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3293533) (lf 114362363281444) (lf 11476770955)) (node (lf 12684976269) (lf 9150368766067990708240) (lf 12684976269) (lf 12684976269)) (node (lf 131955422773392) (lf 8043744286519220420662) (lf 131955422773392) (lf 131955422773392)) (node (lf 16309182643) (lf 107764958773298) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 927831143100301328) (lf 127556503011376) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 981877088213221404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 15033172040) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 1044949469739343952) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 1080959575597105187) (lf 1099005865581510760) (lf 14698111115)) (node (lf 106115557187741) (lf 1008901985317683246) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 105012487651336) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 7748542312855034740744) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 9002812830075578630164) (lf 1409392645)) (node (lf 303139) (lf 1080977173353726030) (lf 303139) (lf 303139)) (node (lf 12175328519691862294538) (lf 1080959575597318190) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 14966161444) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 3211625) (lf 990906273405468708) (lf 9731940485)) (node (lf 96218744414351) (lf 7600896307069098344464) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 123157785346106) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980582645) (lf 1004411581171810364) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243039678521843716) (lf 10469269532) (lf 127550597431344) (lf 1243039678521843716)) (node (lf 171531867463734) (lf 9297942725255005323292) (lf 171531867463734) (lf 171531867463734)) (node (lf 68725987057693) (lf 14362001492) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 5460866824533992112136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280084) (lf 1008913531129298998) (lf 8117513259410799607882) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 105564391243840) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 1098953083654234120) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 882786900220477452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 8117459186528457113620) (lf 9597689991)) (node (lf 100617059377319) (lf 1135030264486920288) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967751) (lf 8265123225404600696878) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 1044940128051331110) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 3178869) (lf 91266713255974) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 981863889644355600) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761367) (lf 1135012667535720512) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 127556503011391) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 105564391891008) (lf 107764488437816) (lf 14429642899)) (node (lf 16711622825) (lf 8265006121918684200988) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 136355548954736) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 8559955857719852957704) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 13087801408) (lf 1098992666073202768) (lf 121508719730837)) (node (lf 96718788228421268288241712) (lf 14631108698) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781959) (lf 1004423672578670604) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 990868890009862156) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188989885118226438) (lf 3293523) (lf 945837292856688660) (lf 1188989885118226438)) (node (lf 101166412513416) (lf 783718703803252752) (lf 101166412513416) (lf 101166412513416)) (node (lf 62127843434513) (lf 8265006136212335362102) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 13154115632) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059469) (lf 3359103) (lf 891813885987192880) (lf 114908697059469)) (node (lf 16443138197) (lf 8265105194513416765456) (lf 16443138197) (lf 16443138197)) (node (lf 2040023) (lf 1080969471202066496) (lf 2040023) (lf 2040023)) (node (lf 13872528070710259417144) (lf 990900776048754758) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416458889) (lf 123156577935456) (lf 1044943978355294278) (lf 12416458889)) (node (lf 138001260044443) (lf 927827290783072284) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248821457) (lf 9298167939321234718810) (lf 17248821457) (lf 17248821457)) (node (lf 2056383) (lf 1044909887320358920) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 13086916680) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 1135039058768003184) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 909808493555867668) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 7748569336651822268428) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 945832894810177548) (lf 90117)) (node (lf 1269911) (lf 131952334995528) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 100067235512366) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 1004417076045676564) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11342520453) (lf 3424599) (lf 1098959680724369428) (lf 11342520453)) (node (lf 127555698237576) (lf 92368641097744) (lf 127555698237576) (lf 127555698237576)) (node (lf 12396716473473078771784) (lf 1008906378532159542) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8255332435) (lf 114362027737136) (lf 8255332435) (lf 8255332435))) (node (node (lf 114909770817673) (lf 3539327) (lf 101162317971504) (lf 114909770817673)) (node (lf 103366442500244) (lf 8855446040869469945872) (lf 103366442500244) (lf 103366442500244)) (node (lf 67626206978123) (lf 8265123235300205346880) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283625) (lf 1099000917913403462) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 138551552704636) (lf 990906280384888912) (lf 1269787)) (node (lf 9224227823600260169882) (lf 8043744272225569259548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 105015709261880) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 882808890184925192) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597575) (lf 3277113) (lf 9002776801278559600660) (lf 1597575)) (node (lf 6510092321) (lf 16107044931) (lf 6510092321) (lf 6510092321)) (node (lf 57729796874311) (lf 9297996778346138517550) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930667) (lf 108858027065380) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624369291) (lf 3440993) (lf 134153572876324) (lf 13624369291)) (node (lf 12617859212) (lf 100065222246416) (lf 12617859212) (lf 12617859212)) (node (lf 50033618231379) (lf 105565599039546) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306045013) (lf 1098976173398417458) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 108858899480624) (lf 12013723795)) (node (lf 135802102669479) (lf 6715398554930970476572) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 138546787287112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 115455969452114) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069845) (lf 1116988373153112110) (lf 8117504250012521594950) (lf 51129237069845)) (node (lf 12685107357) (lf 963870387090407478) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 891787499385962504) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 8117513223126915891208) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 7453331363877431509012) (lf 13221568645)) (node (lf 1400995) (lf 1008923975214694486) (lf 1400995) (lf 1400995)) (node (lf 981897982089117834) (lf 123156980039726) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 1004403883113906214) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973579) (lf 3244397) (lf 115455969345572) (lf 1140973579)) (node (lf 1071961176664227982) (lf 864770298124697616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970954113218) (lf 8265105217603160948794) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 111063828521034) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286293) (lf 1008913529384468508) (lf 9002902918560800620594) (lf 1286293)) (node (lf 136902151184567) (lf 7084387479601361141788) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890977949) (lf 16912449620) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067049149) (lf 8559919828922833928200) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386186389) (lf 107214866546746) (lf 9003002010946742485066) (lf 103914386186389)) (node (lf 516151) (lf 1376328) (lf 516151) (lf 516151)) (node (lf 134155989721284) (lf 76972189581324) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326217) (lf 8117234002149041668108) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 7748542319452104507412) (lf 13355835527)) (node (lf 100617059360903) (lf 6715317483540607893520) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 9150666020136072118318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991998988336) (lf 107764958707754) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 26939175854089) (lf 3375481) (lf 9002812842170206535722) (lf 26939175854089)) (node (lf 12550824083) (lf 113259361976336) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248573974) (lf 123158187999296) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393833) (lf 13154222175) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416376981) (lf 1376291) (lf 9003002001051137835064) (lf 12416376981)) (node (lf 94902964506261946789871642) (lf 85767544700956) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827031) (lf 1080981565829988436) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 909801896485879816) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939724) (lf 1080971125838446656) (lf 9003056058540317540434) (lf 8117414157133615939724)) (node (lf 1153027620231151800) (lf 113260972638286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642343) (lf 860278798225293332) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440925) (lf 9002812825677532119052) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 90119) (lf 3359023) (lf 1044912086612508684) (lf 90119)) (node (lf 1237135) (lf 13826023502) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 8043600166933097791534) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 1004423673115541524) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 3359067) (lf 127550328537124) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 1134999474738790416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 101553901350691461298454544) (lf 123157516910646) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16846332147) (lf 122610311200816) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155233932) (lf 819744752043212816) (lf 1044938474622779440) (lf 936836693155233932)) (node (lf 134153036562580) (lf 9298239956233342550032) (lf 134153036562580) (lf 134153036562580)) (node (lf 138003542139091) (lf 9150666030031676768320) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712114361) (lf 1004423676739420234) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361555) (lf 107214061240366) (lf 990907379896516690) (lf 10537361555)) (node (lf 68723570860061) (lf 9150666010240467468316) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 630578720997998600) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 945863683014803464) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335443) (lf 3473723) (lf 891794094777827348) (lf 1335443)) (node (lf 15100813469) (lf 16644595832) (lf 15100813469) (lf 15100813469)) (node (lf 12101532530700077023240) (lf 864786791604420654) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1639378441600868458) (lf 114355585286180) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1206973497100812292) (lf 3539297) (lf 1044943972181000228) (lf 1206973497100812292)) (node (lf 61026184060971) (lf 8043600150440423374864) (lf 61026184060971) (lf 61026184060971)) (node (lf 50033483997203) (lf 8043645209526441345082) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724918087124272316500) (lf 107764488331320) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161436819) (lf 1116999919636250640) (lf 1044949469739221040) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 95667980976156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 13825114190) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 122610311331932) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129505521685) (lf 1135014320159031342) (lf 945864780647383110) (lf 51129505521685)) (node (lf 12953559197) (lf 12483625018) (lf 12953559197) (lf 12953559197)) (node (lf 1597603) (lf 945830694914506760) (lf 1597603) (lf 1597603)) (node (lf 17248952545) (lf 9003001974662858768392) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 882786900221427845) (lf 3342663) (lf 891820488291565588) (lf 882786900221427845)) (node (lf 1315106069256880132) (lf 1008926176385433690) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 8265069182209072152622) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 122608701194278) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3285391) (lf 127550597431332) (lf 9731956875)) (node (lf 62125695688721) (lf 7896071233846752313360) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206034056095482002) (lf 927847081589669952) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 122609506746448) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 95668787241006) (lf 1098976173398786098) (lf 3691175955)) (node (lf 1581241) (lf 8264979100320919928860) (lf 1581241) (lf 1581241)) (node (lf 123160135155868) (lf 136353804124246) (lf 123160135155868) (lf 123160135155868)) (node (lf 139104664395965) (lf 6789068426640514777096) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730843) (lf 1080966176089964602) (lf 8117513262709334491216) (lf 121508719730843)) (node (lf 1564855) (lf 123156577386568) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 107764958461964) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 107761535057932) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 9002920916466635718676) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 85771570872336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 102266795671606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419314385) (lf 1004423674591936554) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 44533509398537) (lf 3539321) (lf 990899681570291754) (lf 44533509398537)) (node (lf 133603213598867) (lf 123154966773776) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650887) (lf 927847081992372288) (lf 16577650887) (lf 16577650887)) (node (lf 70926621122617) (lf 909835982755938374) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1515671) (lf 113260973285454) (lf 990899682778251324) (lf 1515671)) (node (lf 94905178124557991190806554) (lf 10469670940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600452128) (lf 1117024657037197396) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105591) (lf 1044909887320260616) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 1116999922857476160) (lf 1098999263142969436) (lf 270359)) (node (lf 1597507) (lf 131952670539860) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 1004400583371014164) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 891820487754694668) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 107762071928852) (lf 1106053)) (node (lf 1826959) (lf 14362632278) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 7084387489496965791790) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 1099000914557960212) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3539291) (lf 891813885987192868) (lf 5033517067)) (node (lf 12550758539) (lf 95667175669776) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353681) (lf 8265069186607118663734) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880243) (lf 7248535600) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 107212047974416) (lf 114362363281456) (lf 1543675923)) (node (lf 30239992635415) (lf 92369446305820) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139035) (lf 688200) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360888) (lf 945870277333106768) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 107214061338670) (lf 120959433277532) (lf 12550627475)) (node (lf 1423205656265465884) (lf 11678318638) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990885) (lf 122604673597448) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 1098986070345678856) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1044916484390125588) (lf 872488965)) (node (lf 12953329809) (lf 1008919577168183374) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 9298023799943902789678) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211051) (lf 122610311200804) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720907) (lf 3309923) (lf 1044946171204288548) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 7084387473004291375120) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102157552558725185994768402) (lf 12482838586) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114419) (lf 1044936275599810616) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243039678521843730) (lf 864780749122306076) (lf 1044956066809086000) (lf 1243039678521843730)) (node (lf 1515577) (lf 8264925057125391384604) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 131955220676686) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 1099005860212703327) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569869) (lf 12215148598) (lf 1098987168515063878) (lf 51131384569869)) (node (lf 139101174472861) (lf 1135009371954053178) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852597349) (lf 1044909887320743944) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 666609713080860684) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3539273) (lf 1098986071150985236) (lf 4764852231)) (node (lf 10847144912193109418018) (lf 1080987068958376032) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912858300615) (lf 1135002771931168814) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 1004418176765280294) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3482023) (lf 107763279986726) (lf 11745222795)) (node (lf 1466419) (lf 9664266256) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1008911876090298432) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 120959433957468) (lf 16712130743) (lf 16712130743))) (node (node (lf 1499287) (lf 102265857007674) (lf 945863686236028984) (lf 1499287)) (node (lf 2039993) (lf 864776895999770652) (lf 2039993) (lf 2039993)) (node (lf 138553499295900) (lf 131956428636256) (lf 138553499295900) (lf 138553499295900)) (node (lf 1153060609606779068) (lf 7453151213295266594824) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719763613) (lf 105564055601216) (lf 8560280156475442823248) (lf 121508719763613)) (node (lf 35737953509409) (lf 13825802318) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638257831) (lf 1004411577950584844) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 1098955282677268492) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188959098322862084) (lf 3162451) (lf 936830093601931284) (lf 1188959098322862084)) (node (lf 128105521160359) (lf 8855139796094808195088) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523123217) (lf 7600923349557583544374) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753663541456) (lf 122608163455024) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 82209907429036952849072136) (lf 3391869) (lf 97863783039024) (lf 82209907429036952849072136)) (node (lf 16443187379) (lf 9150512881256066826256) (lf 16443187379) (lf 16443187379)) (node (lf 9076798001593970114710) (lf 963875879145603136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 945864778902454335) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416360585) (lf 117659019796566) (lf 936857587298205766) (lf 12416360585)) (node (lf 138001394393259) (lf 131951865233436) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305041) (lf 8855446079352376918102) (lf 15101305041) (lf 15101305041)) (node (lf 2056439) (lf 107761266720776) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 1335368) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 1080987067146436704) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 122608701046804) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 9002902897670079692812) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3326259) (lf 990873288056274964) (lf 1597573)) (node (lf 4362346525) (lf 15033720928) (lf 4362346525) (lf 4362346525)) (node (lf 963883583311200390) (lf 7896044228741662457902) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 12818186276) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3342685) (lf 115461874925604) (lf 13624254603)) (node (lf 12617859212) (lf 9297942718657935556624) (lf 12617859212) (lf 12617859212)) (node (lf 1080987069898670224) (lf 8265105215404137693238) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224480056519836713138) (lf 107764085678130) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 927848735286345744) (lf 13154222128) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1008898685977493532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003407790235) (lf 16107044936) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 114356457824336) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 1080959575597277230) (lf 134153572876396) (lf 14698373275)) (node (lf 139101174472891) (lf 1080959579355742254) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 107764958429192) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 9002920909869565952008) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 882806691966943252) (lf 2483134469)) (node (lf 319523) (lf 117660831105108) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 1116988373153153070) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927727) (lf 134148203995172) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537279629) (lf 3309929) (lf 1044949469739221028) (lf 10537279629)) (node (lf 131403384971431) (lf 8264979093723850162192) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 131953878499386) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 108864806051910) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312403) (lf 10940022812) (lf 1099005860212703280) (lf 10537312403)) (node (lf 12416639145) (lf 7084369465202851627036) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556701) (lf 14630469716) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 630578717038575624) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 1080971125167358006) (lf 8560235117180634153034) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 1008911880922333248) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 1098953083654496264) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 7305577262904345001996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 8560181044298291658772) (lf 10134560903)) (node (lf 96218610196615) (lf 1117024662070427760) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858267791) (lf 9150566940944269787182) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695729) (lf 1044926379995160614) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892968591) (lf 3277173) (lf 9002812839971183280166) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 1008885487811231760) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 65426781003847) (lf 113262583201856) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 127556503724136) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 105564391104576) (lf 1098986073566904376) (lf 12282159239)) (node (lf 1531963) (lf 8855301932278463594524) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 138554572243056) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 666607518889443336) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 927847087293972544) (lf 8560280157574954451026) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 15033761888) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 1044912086343999500) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 1044912086343614476) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188989885118226436) (lf 3342675) (lf 8560280123490093989908) (lf 1188989885118226436)) (node (lf 127555698237606) (lf 837761899331797008) (lf 127555698237606) (lf 127555698237606)) (node (lf 62128917192777) (lf 9150449851752004452406) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679251) (lf 14966882352) (lf 7852679251) (lf 7852679251))) (node (node (lf 114908697059465) (lf 3383707) (lf 909828284765110320) (lf 114908697059465)) (node (lf 12685090965) (lf 9150548910053085855760) (lf 12685090965) (lf 12685090965)) (node (lf 2040033) (lf 1116998268757901376) (lf 2040033) (lf 2040033)) (node (lf 13872528070710125199416) (lf 1004423676470984774) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1319049) (lf 123158389915744) (lf 108864805371974) (lf 1319049)) (node (lf 7010609527555859234970) (lf 8265069172313467502620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101206689) (lf 9150666047623862812768) (lf 15101206689) (lf 15101206689)) (node (lf 2023663) (lf 74774038839304) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 117660831105096) (lf 1319063) (lf 1319063)) (node (lf 15302435010) (lf 1135043456814514296) (lf 15302435010) (lf 15302435010)) (node (lf 132506789388457) (lf 909832138022010900) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309861) (lf 8560226075896518934540) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 9002956940865608237068) (lf 155653)) (node (lf 1269903) (lf 131954482479176) (lf 1269903) (lf 1269903)) (node (lf 47834058006599) (lf 7600878309163263246382) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425576) (lf 945837291984273428) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11342585993) (lf 3473751) (lf 103358119936036) (lf 11342585993)) (node (lf 1400875) (lf 1008898685172187152) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 113261912113206) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8255332403) (lf 115461539381296) (lf 8255332403) (lf 8255332403))) (node (node (lf 720655664502898824) (lf 1597475) (lf 1098979471933243440) (lf 720655664502898824)) (node (lf 134153036562610) (lf 9150593946049359642640) (lf 134153036562610) (lf 134153036562610)) (node (lf 104576584825608357357961242) (lf 8855446067257749012544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 936859779543466058) (lf 17249018101) (lf 17249018101))) (node (node (lf 3959660571) (lf 819750800632234030) (lf 1044949475913433168) (lf 3959660571)) (node (lf 1548349) (lf 8265105201110486532124) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 105015977697340) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 7748479262460251439112) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1204363) (lf 3359035) (lf 828743699055116308) (lf 1204363)) (node (lf 1319069) (lf 16107724912) (lf 1319069) (lf 1319069)) (node (lf 44535120453641) (lf 864786790799114286) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788193594314408036) (lf 122608834625572) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3473761) (lf 936857579513495588) (lf 13624500363)) (node (lf 1540236) (lf 7600878292670588829712) (lf 1540236) (lf 1540236)) (node (lf 63227757764691) (lf 7600923351756606799930) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676557187077582389332) (lf 1098983324385181746) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161207443) (lf 1080953530431176720) (lf 1098987168514752560) (lf 14161207443)) (node (lf 100617327796375) (lf 6862972507520915324956) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1008923970718318664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 1099000918718709842) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237069837) (lf 1116999921649516590) (lf 9002947965552190685254) (lf 51129237069837)) (node (lf 16980091067) (lf 1116992774421282870) (lf 16980091067) (lf 16980091067)) (node (lf 1925283) (lf 1004411577682149384) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 8560235080896750436360) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 7674692292762348781588) (lf 10000375941)) (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 1053955576127045770) (lf 131953073193006) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 1004406082137194534) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 3260781) (lf 1098993765584617508) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 105562780467216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 9150593969139103825978) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 122609104093258) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220741) (lf 1080971123422527516) (lf 9002920932959310135346) (lf 1220741)) (node (lf 12416639145) (lf 837755297430192156) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766813) (lf 119861129461846) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 9002641686692668473352) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 12483584058) (lf 1044946171472969802) (lf 121506572230805)) (node (lf 516143) (lf 11274977352) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1004393985764278284) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 8559955859918876213260) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 8117477200926966628372) (lf 11208417415)) (node (lf 127005875364007) (lf 6862891436130552741904) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 9298239972726016966702) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 107763548807210) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 26939175837705) (lf 3424633) (lf 882806693443338282) (lf 26939175837705)) (node (lf 16308986035) (lf 9664364560) (lf 16308986035) (lf 16308986035)) (node (lf 14430134471) (lf 131954281152576) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393785) (lf 14966882412) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1237141) (lf 1376419) (lf 891820490975920188) (lf 1237141)) (node (lf 94905178124558541550665770) (lf 1008892084880998428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827023) (lf 1135026961187029076) (lf 1827023) (lf 1827023)) (node (lf 974943) (lf 936823494652755976) (lf 974943) (lf 974943))) (node (node (lf 8117414155484147122316) (lf 1116998268757737507) (lf 1098993765584830546) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 117659019165780) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129454243913) (lf 1004393986301149204) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490077) (lf 882806691430072332) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3408175) (lf 9003056020057410568204) (lf 155655)) (node (lf 1564823) (lf 688163) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 8264961095818015064110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 1044916484390510612) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3391835) (lf 7248150564) (lf 2885787659)) (node (lf 12550791339) (lf 6715398548333900709904) (lf 12550791339) (lf 12550791339)) (node (lf 132506252353743) (lf 131953610063926) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662547) (lf 127556167467056) (lf 16443662547) (lf 16443662547))) (node (node (lf 936836693155233928) (lf 878301992559493136) (lf 103361341259824) (lf 936836693155233928)) (node (lf 1499191) (lf 9298275985030361579536) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 9298239982621621616704) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018089) (lf 1044946171204460618) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361547) (lf 11678277678) (lf 1044950575425060946) (lf 10537361547)) (node (lf 68723839311901) (lf 837765199477293102) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 666607518017028104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 990899679288590344) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597587) (lf 3506491) (lf 909808493555744788) (lf 1597587)) (node (lf 1319057) (lf 16913031292) (lf 1319057) (lf 1319057)) (node (lf 1477237857751474184) (lf 7896071250339426730030) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 1639378441399517284) (lf 115455096930340) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206980094371930122) (lf 3162467) (lf 108858899480612) (lf 1206980094371930122)) (node (lf 25841409253391) (lf 8264961079325340647440) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026216531) (lf 8265006138411358617658) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798484) (lf 122608701341752) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7748434236364146507923) (lf 92369916755996) (lf 1098992666072973360) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7600842270470639566876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 117661569302606) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 1099000919389798492) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 878304194132918326) (lf 9003002008747719229510) (lf 33537050976269)) (node (lf 16980123837) (lf 1008908582387449914) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 1004418174752014344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 1044909887589253128) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3375433) (lf 945863683820109844) (lf 1105927)) (node (lf 1315106069256880132) (lf 1080983770423492698) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535523139655) (lf 9150512897748741242926) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 891817740720455718) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 3375473) (lf 1099005860212703268) (lf 9731956871)) (node (lf 62126769446929) (lf 8265006115321614434320) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045651) (lf 105558754000960) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 115461875818578) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 107214062026798) (lf 882808893406150712) (lf 5838921751)) (node (lf 16711688377) (lf 864776895194464284) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520860) (lf 138552827412566) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606975708) (lf 6936642379230459625480) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88521223348365) (lf 1080971125435793466) (lf 8560235120479169036368) (lf 88521223348365)) (node (lf 1564847) (lf 131952670539848) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 107761535541260) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 891789696731217932) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3244369) (lf 7748569341049868779540) (lf 1122313)) (node (lf 8486322021408760414342) (lf 7600761199080276983824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1712209) (lf 8264979114614571089974) (lf 1712209) (lf 1712209)) (node (lf 1153054011731804368) (lf 105015306240048) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 82209907356971112272592904) (lf 3187075) (lf 9002920928561263624234) (lf 82209907356971112272592904)) (node (lf 8929061901273685835922) (lf 131951059927056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430036119) (lf 8265069192104676802624) (lf 14430036119) (lf 14430036119)) (node (lf 66528306077753) (lf 1004413780866187334) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805747849) (lf 113262785265742) (lf 1044942878306795580) (lf 10805747849)) (node (lf 103916399648939) (lf 117658213859356) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 1135043453861691476) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 74774038741000) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 1135012670153392192) (lf 1099005860212736104) (lf 270351)) (node (lf 581699) (lf 136350717116500) (lf 581699) (lf 581699)) (node (lf 13282160193960349040712) (lf 1004403881905946644) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473695) (lf 1044942875085570060) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 891794094777729044) (lf 1138821)) (node (lf 8191210140627507527822) (lf 14362894422) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 102266258800686) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 105014500835364) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3178845) (lf 945859281344233508) (lf 9597722763)) (node (lf 15772115115) (lf 783705505637187600) (lf 15772115115) (lf 15772115115)) (node (lf 131956429430990) (lf 1008906378532257846) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315731) (lf 134153237332016) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 10939924496) (lf 115461874925616) (lf 3422724115)) (node (lf 65424633258023) (lf 11275567132) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 14362001480) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 990906273606893648) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 963877534318641198) (lf 1098999268511744092) (lf 14698111123)) (node (lf 12953559227) (lf 95668786593838) (lf 12953559227) (lf 12953559227)) (node (lf 1876163) (lf 860278797419986952) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 7748524298456525225992) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 81371108605972) (lf 1409359877)) (node (lf 15100813457) (lf 1008919579315667022) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 11677532206) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211047) (lf 127550328922148) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 3342691) (lf 1098989367538040868) (lf 9731940491)) (node (lf 91277957943850287122137102) (lf 837748700360425488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438002440724053245970) (lf 1135009369000837178) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549875) (lf 107764958855228) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243039678052057092) (lf 89620667236380) (lf 120953527566384) (lf 1243039678052057092)) (node (lf 66524816023607) (lf 8855220867485170778140) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 136353267253326) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366077) (lf 1099005867393450088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85835946946058649289785356) (lf 13087719478) (lf 7748569370736682729546) (lf 85835946946058649289785356)) (node (lf 1548445) (lf 105564391145536) (lf 1548445) (lf 1548445)) (node (lf 7047258149) (lf 1044957718224109576) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 666609713886167052) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3162443) (lf 7453376399873705295892) (lf 4764917767)) (node (lf 10847144907794593103878) (lf 1117015865977405536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405666967755) (lf 9150548926545760272430) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 990883183862710310) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706443) (lf 3506545) (lf 891803990382477350) (lf 13892706443)) (node (lf 63225878470707) (lf 79170474934288) (lf 63225878470707) (lf 63225878470707)) (node (lf 1531287651155091538) (lf 1080969471201968192) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16577880279) (lf 120959433171036) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 107214867333178) (lf 990899682509815864) (lf 1761431)) (node (lf 12953526441) (lf 7896071240443822080028) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 136354475212896) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 7674512142180183867400) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386137229) (lf 107215269199936) (lf 9003002014245277368400) (lf 103914386137229)) (node (lf 70922862534705) (lf 1376340) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040911047) (lf 936825694683004940) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 846753699786522636) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205138888510980100) (lf 3227987) (lf 9002947938064399990804) (lf 9740205138888510980100)) (node (lf 128104447402121) (lf 9150287701274697891856) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 864791189650931766) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731804368) (lf 13153853488) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 82209907429036952849055752) (lf 3416479) (lf 1098976173398310960) (lf 82209907429036952849055752)) (node (lf 12685041813) (lf 9298086833846011674640) (lf 12685041813) (lf 12685041813)) (node (lf 16711950551) (lf 981890277923520576) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 945864779774967878) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220745) (lf 117660831776854) (lf 945864786552963142) (lf 1220745)) (node (lf 102816351084699) (lf 136349911810076) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821469) (lf 9298167937122211463254) (lf 17248821469) (lf 17248821469)) (node (lf 2056431) (lf 936823494652854280) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 1597512) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 1117015864165466208) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 891794096455729172) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195173) (lf 8560199054298754662412) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1044916484390027284) (lf 1138823)) (node (lf 6509830173) (lf 15033983072) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 8264979110216524578862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 13154902052) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3318163) (lf 120959433146404) (lf 11476787339)) (node (lf 1540266) (lf 6863008529720864587792) (lf 1540266) (lf 1540266)) (node (lf 1080987069898670224) (lf 8855446061760190873654) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007157) (lf 1004411580500721714) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 107212048072720) (lf 134153572876336) (lf 10403094675)) (node (lf 101717107957927) (lf 1080956280015552540) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 16643981384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 1004423677276291154) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 7748542346939895201862) (lf 8043618171440365453450)) (node (lf 1548475) (lf 100066833006646) (lf 1548475) (lf 1548475)) (node (lf 1892547) (lf 107761267105800) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 7748569334452799012872) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 7453313349478921994260) (lf 2483200005)) (node (lf 352291) (lf 123158389325908) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 1135002771931070510) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 134155384815652) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246853) (lf 3342697) (lf 1098992666072973348) (lf 10537246853)) (node (lf 855780147877691534) (lf 8855274904083629555728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 136351925076026) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549861) (lf 108864805265478) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220755) (lf 10469531676) (lf 134148204101680) (lf 1220755)) (node (lf 1515703) (lf 100066027552796) (lf 1515703) (lf 1515703)) (node (lf 12839492374438441861204) (lf 15033172052) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672121417788) (lf 630578717843881992) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 1135014320695902262) (lf 945866979670638666) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 1080969474960392256) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 1099000913752653832) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 891794097328144404) (lf 11208302727)) (node (lf 127005338443943) (lf 1135039060579942512) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967695) (lf 8855446057362144362542) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722499121) (lf 1098983323579875366) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7600842263877932630150) (lf 3309941) (lf 882806693174902822) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 1080943082922901520) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 12885590080) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 127556503011423) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 107215269986368) (lf 891813888537444408) (lf 14429642887)) (node (lf 33539064487979) (lf 9150449837458353291292) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 138555109113976) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 9002677715489687502856) (lf 1056863) (lf 1056863))) (node (node (lf 6936696433977169445004) (lf 963875884313002048) (lf 990907373990936658) (lf 6936696433977169445004)) (node (lf 96718788228421268288176160) (lf 16107503728) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15503777959) (lf 1044957718492545036) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 76973062094860) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9731907719) (lf 3424597) (lf 990873289130475540) (lf 9731907719)) (node (lf 127554691580040) (lf 864783497096069136) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750363153) (lf 9298023804341949300790) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 108864469516336) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 3408255) (lf 945857082320945200) (lf 88520417976457)) (node (lf 16443220153) (lf 9298122862643030704144) (lf 16443220153) (lf 16443220153)) (node (lf 16644833494) (lf 8043744292016778559552) (lf 16644833494) (lf 16644833494)) (node (lf 136905775554793) (lf 1044943972181205062) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1515681) (lf 131952670957680) (lf 1098987173883838534) (lf 1515681)) (node (lf 9224227824150620029098) (lf 9150512887853136592924) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821409) (lf 9298240000213807661152) (lf 17248821409) (lf 17248821409)) (node (lf 2023647) (lf 9002812823478508863496) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 119859854393416) (lf 1319055) (lf 1319055)) (node (lf 13222035588) (lf 6863008546213539004462) (lf 13222035588) (lf 13222035588)) (node (lf 136904835899561) (lf 909808494965243924) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326245) (lf 9002947933666353479692) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 8560280119092047478796) (lf 286725)) (node (lf 1564827) (lf 138551552344136) (lf 1564827) (lf 1564827)) (node (lf 56630687899719) (lf 819750795330633774) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664621465768) (lf 1004418175557320724) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 756683911430455428) (lf 3490135) (lf 13153730596) (lf 756683911430455428)) (node (lf 10994736881380318601250) (lf 1080956279210246160) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12396716465226540187664) (lf 12214501430) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7718199347) (lf 120959097602096) (lf 7718199347) (lf 7718199347))) (node (node (lf 7674566190327676371080) (lf 107213659176976) (lf 107764756480048) (lf 7674566190327676371080)) (node (lf 134152768077972) (lf 9298167898639304491024) (lf 134152768077972) (lf 134152768077972)) (node (lf 104576584825608357357895706) (lf 9150593972437638709312) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114409) (lf 945866978798223434) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107144219) (lf 878301994572759086) (lf 114362363510864) (lf 6107144219)) (node (lf 35738222026781) (lf 9150593952646429409308) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 13154902111) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 891820487486259208) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335435) (lf 3391803) (lf 846758097833033748) (lf 1335435)) (node (lf 10805813393) (lf 16643981347) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 105564793733166) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 111057050353700) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 3490145) (lf 945864778902454308) (lf 1155085)) (node (lf 1433647) (lf 819734302656217104) (lf 1433647) (lf 1433647)) (node (lf 47834460741651) (lf 864793388674187322) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936103172250681444) (lf 1098976173398679602) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 1080971122617221136) (lf 1098989367538040880) (lf 12013756563)) (node (lf 135801968418983) (lf 7084333436405832597532) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 1117015860944044104) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 1044956066809110620) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143888187405) (lf 1135002771930857507) (lf 8117513257211776352326) (lf 18143888187405)) (node (lf 139100906021021) (lf 864793394311331898) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 909801897895477256) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 945830695786921992) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 8560136008302017871892) (lf 13221601413)) (node (lf 160531180961796) (lf 1080981571400237142) (lf 160531180961796) (lf 160531180961796)) (node (lf 1053962173196812426) (lf 136351119769646) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 107764958674982) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3309933) (lf 1044956066809085988) (lf 5301739535)) (node (lf 35737416622097) (lf 7600923328666862616592) (lf 35737416622097) (lf 35737416622097)) (node (lf 1089988771729391762) (lf 9298167921729048674362) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896951) (lf 114362364190800) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537312389) (lf 1134996726765027356) (lf 9002947954557074407474) (lf 10537312389)) (node (lf 16711622839) (lf 102265050841116) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218653) (lf 123159664394326) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719037) (lf 666607514057605128) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386186381) (lf 13087752250) (lf 9003056054142271029322) (lf 103914386186381)) (node (lf 1581247) (lf 117659019165768) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 105012756086796) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 666609717912698892) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 8560199058696801173524) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 7084252365015470014480) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297806) (lf 9298276001523035996206) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279994892218925104) (lf 122608701227050) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 44531361882121) (lf 3449251) (lf 909834888277475370) (lf 44531361882121)) (node (lf 16308920467) (lf 117657408552976) (lf 16308920467) (lf 16308920467)) (node (lf 16577650899) (lf 136352327729216) (lf 16577650899) (lf 16577650899)) (node (lf 66528440295481) (lf 134153573490804) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416376969) (lf 1376323) (lf 936856487249707068) (lf 12416376969)) (node (lf 94905178124558541550665754) (lf 1134992876326420508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 1117015860944044116) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 945830694041714696) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615890572) (lf 1116998271643877440) (lf 1044956067077619804) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 119858042454100) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66527500755017) (lf 1004396185324437524) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522845) (lf 7748461250260765179916) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 1098955282677858316) (lf 155659)) (node (lf 1826967) (lf 1335380) (lf 1826967) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 9150404811357684154414) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255283307) (lf 122605479493652) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033271307) (lf 3440987) (lf 1098976173398310948) (lf 5033271307)) (node (lf 11745452171) (lf 6862972500923845558288) (lf 11745452171) (lf 11745452171)) (node (lf 123709085573265) (lf 136351656640566) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 127550328922160) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155217544) (lf 864780748316999696) (lf 108864805060656) (lf 936836693155217544)) (node (lf 31339772796967) (lf 837761900137103388) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 9298276011418640646208) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018041) (lf 1044957722653294666) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550643867) (lf 13087653934) (lf 1098993770953605202) (lf 12550643867)) (node (lf 1423205656265465914) (lf 864786797241565230) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892581) (lf 1004384089891045384) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 1044942874817134600) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 936830091722620948) (lf 7158066364012550996100)) (node (lf 1581217) (lf 113262784577614) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 8265006131814288850990) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868452) (lf 122609640030244) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1206980094170578948) (lf 3228003) (lf 1098987168514752548) (lf 1206980094170578948)) (node (lf 61026049810471) (lf 9150404794865009737744) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026183699) (lf 8855301948771138011194) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250566740) (lf 1004411580903374904) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1220629) (lf 878297595318222876) (lf 1044950569250865200) (lf 1220629)) (node (lf 9076653869361651826838) (lf 783712102706954268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 119860592590926) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298289549712696230074) (lf 127550597431391) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 864791194952532022) (lf 1044943972449714246) (lf 51129237020685)) (node (lf 12953559197) (lf 1080966176425508922) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 990866691188293640) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 9003056017858387312648) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 990899680093896724) (lf 2617319431)) (node (lf 1315106069256880132) (lf 1135026965952036954) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929465358) (lf 9298086850338686091310) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 1004411579695415334) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 3441009) (lf 134148204101668) (lf 11745239183)) (node (lf 1369155862660497424) (lf 9150449830861283524624) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 51132995624981) (lf 963875879145504832) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 115461875032146) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237139) (lf 100066833752118) (lf 891820490707484728) (lf 1237139)) (node (lf 1515689) (lf 105563585773596) (lf 1515689) (lf 1515689)) (node (lf 1135030266232520860) (lf 123159932829786) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606975676) (lf 882786899952041992) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914654638221) (lf 1135009371618508858) (lf 945870278205522000) (lf 103914654638221)) (node (lf 1581121) (lf 136350717116488) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 122608700981260) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 945832893064970252) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133315338247) (lf 3293521) (lf 8117504222524730900500) (lf 40133315338247)) (node (lf 8486322024707295297670) (lf 7895909104260166680592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 864791188845625398) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663541480) (lf 105015708942384) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 82209907429028706310520840) (lf 3219847) (lf 107764085309488) (lf 82209907429028706310520840)) (node (lf 12685090995) (lf 136349106503696) (lf 12685090995) (lf 12685090995)) (node (lf 135804116164807) (lf 9150512907644345892928) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621024313) (lf 936857580520210502) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12416458901) (lf 11275624532) (lf 1098986073835339836) (lf 12416458901)) (node (lf 103916399648923) (lf 119857237147676) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095471648) (lf 9150566962934502342742) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105567) (lf 1098953083654012936) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 1135014321366990912) (lf 778273) (lf 778273)) (node (lf 614467) (lf 138549740404820) (lf 614467) (lf 614467)) (node (lf 13282196222757368004680) (lf 107764958527508) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490079) (lf 107761535647756) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 909808493555646484) (lf 1204357)) (node (lf 1318945) (lf 14631067738) (lf 1318945) (lf 1318945)) (node (lf 127007486173319) (lf 7600896323561772761134) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943819) (lf 122606686879780) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3277149) (lf 108864805060644) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 8264925050528321617936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123159329751184) (lf 1080963973643927606) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315699) (lf 134148203995184) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 13087408144) (lf 120959433146416) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 92369446404124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 14630469704) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 1004423677142073424) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 1008913530592428078) (lf 127556503044200) (lf 12550627467)) (node (lf 12953559227) (lf 981880387553411118) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 1004393985495842824) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 9002902895471056437256) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 1098959680723877908) (lf 2483101701)) (node (lf 15101075617) (lf 1080977171206242382) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 1008901980485648430) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 7248535588) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3178857) (lf 945870276460675108) (lf 10537246859)) (node (lf 91277957943849737030778894) (lf 102264245534736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020455122562727954) (lf 12482936890) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 107764756766780) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981046450943836164) (lf 107212853280796) (lf 1098999263142838320) (lf 10182981046450943836164)) (node (lf 171528109367350) (lf 9150368772665060474908) (lf 171528109367350) (lf 171528109367350)) (node (lf 53332555767837) (lf 138552290541646) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329235005) (lf 134148204101727) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127537679366701088780) (lf 1008906383028650038) (lf 9002947967751213940810) (lf 85837127537679366701088780)) (node (lf 2072765) (lf 12886278208) (lf 2072765) (lf 2072765)) (node (lf 7852630117) (lf 74774039224328) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 6936642381429482881036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 7674737328758622568468) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 1135030262339436640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912858300559) (lf 9298122879135705120814) (lf 114912858300559) (lf 114912858300559)) (node (lf 70926084186217) (lf 1004423674323501094) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745222791) (lf 3539313) (lf 936839987327270950) (lf 11745222791)) (node (lf 11289668611578869858322) (lf 963849490866438160) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1531274456545771540) (lf 1116998268757803072) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16577880247) (lf 122610312052828) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 105564391079971) (lf 1044942878038360120) (lf 12282159251)) (node (lf 16711688377) (lf 8043645193033766928412) (lf 16711688377) (lf 16711688377)) (node (lf 794719) (lf 138553498501216) (lf 794719) (lf 794719)) (node (lf 1153060609204125884) (lf 8117233999950018412552) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121506572181645) (lf 12886237248) (lf 9003056057440805912656) (lf 121506572181645)) (node (lf 96716463925156082222497824) (lf 14362673238) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911015) (lf 945832893937762316) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 107761535156236) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188989884648439812) (lf 3277139) (lf 8560235087493820203028) (lf 1188989884648439812)) (node (lf 128105521160329) (lf 9297861653864642740240) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 7896071254737473241142) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663492304) (lf 13154902064) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 79724190736521) (lf 3539325) (lf 107764488011824) (lf 79724190736521)) (node (lf 16443220147) (lf 1080943082922999824) (lf 16443220147) (lf 16443220147)) (node (lf 1843415) (lf 1008911876090396736) (lf 1843415) (lf 1843415)) (node (lf 13872496543863466164280) (lf 1004418178912763974) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1515669) (lf 119859855032410) (lf 990900782826750022) (lf 1515669)) (node (lf 138001260109995) (lf 138548935098396) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304993) (lf 8855446081551400173658) (lf 15101304993) (lf 15101304993)) (node (lf 2056415) (lf 990866690986606600) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 10939433032) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 1135030262674980960) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 1004411578487455764) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227941) (lf 9002920912068589207564) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 81371108507668) (lf 1204359)) (node (lf 4362346513) (lf 16107044899) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 8855274920576303972398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 13154115620) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3375457) (lf 127556503011364) (lf 13624270987)) (node (lf 1392780) (lf 7084369458605781860368) (lf 1392780) (lf 1392780)) (node (lf 131956429430928) (lf 9298167919530025418806) (lf 131956429430928) (lf 131956429430928)) (node (lf 66528306159701) (lf 1004423675128807474) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013707411) (lf 963877532305375248) (lf 936857579513495600) (lf 12013707411)) (node (lf 135802102669491) (lf 1116985077034582044) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 16912449608) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 1044950569250971730) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 1116988373152940067) (lf 9002920943954426413126) (lf 1286173)) (node (lf 12685107357) (lf 12215189558) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 122608700948488) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 8117504215927661133832) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 882808890990231572) (lf 9463472261)) (node (lf 417827) (lf 131954482479188) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 113261375242286) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 860285396503117862) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 3178861) (lf 990907372917112868) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 9150422809263519252496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 138550948364346) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 122608835657798) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537312403) (lf 13087506460) (lf 9002839868166017318962) (lf 10537312403)) (node (lf 16711622839) (lf 819740899725983772) (lf 16711622839) (lf 16711622839)) (node (lf 105181121531399715726983196) (lf 16107044948) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067245789) (lf 882782501905465352) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736230924) (lf 864793393975787578) (lf 9002956974950468698186) (lf 85837127663781805736230924)) (node (lf 532543) (lf 1116998271979421760) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 666609717040283660) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 7674512144379207122956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 9002902902068126203924) (lf 13355786375)) (node (lf 100616656707719) (lf 756690508969115664) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717255) (lf 9150593962542034059310) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129454063665) (lf 1099000915765919782) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 3342709) (lf 107763548422186) (lf 1187857)) (node (lf 12282388627) (lf 1116971880478736400) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 117660629778496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9150697582724241866934) (lf 127558315704424) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 11275624520) (lf 8560226100085774745656) (lf 14429905047)) (node (lf 32439015923739) (lf 10469572636) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 9150593980134220103758) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 107761266622472) (lf 1007735) (lf 1007735))) (node (node (lf 8117288054694580748428) (lf 1008911880586788928) (lf 9003002015344788996178) (lf 8117288054694580748428)) (node (lf 96718788228421268019740704) (lf 16644374648) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266164902) (lf 81370236092436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 1098955282677366796) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11342520455) (lf 3359063) (lf 1044916484659019796) (lf 11342520455)) (node (lf 1044936279962468488) (lf 92368640999440) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843385361) (lf 12214403126) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896979) (lf 111063492804656) (lf 7986896979) (lf 7986896979))) (node (node (lf 114908697043081) (lf 3473791) (lf 990893079265738800) (lf 114908697043081)) (node (lf 16443187349) (lf 8265123208911926280208) (lf 16443187349) (lf 16443187349)) (node (lf 1794139) (lf 9150548936441364922432) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 108858899685446) (lf 16712130805) (lf 16712130805))) (node (node (lf 1515657) (lf 131954482937968) (lf 1098989372907094090) (lf 1515657)) (node (lf 9224227824150620029082) (lf 9298086840443081441308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005126304) (lf 9298276037806919712880) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2023615) (lf 882806691161636872) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 123156241842248) (lf 1564833) (lf 1564833)) (node (lf 125357547602052) (lf 7084369475098456277038) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803241) (lf 1004413777510744084) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162407) (lf 8117513225325939146764) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p33820 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18498f826aa64701a42ee8420a6430914391871d05d94c7e06b80d3005d4c762ce802304d544261e586d302a60cb2818c5570f3615b27ecd031221206b47ec5207832e481a98dc387262d4c6639085450ea1131e1fc84c6a62f14dc9725315879a033c33b531384360e1c0c281b8a31713448c553118332032c10a530d8f26156c98484a31116223447d88f5113e2204986856ca61f06142ad93090946222c44688fb11ea1f7c44081b9261b07ac270530b8f2614dc978821d115606e43f3c8410fcd4b9611192e4a613062438d84a30a094c1e1168180a60b1c8c1be45718aae15c2200c04308014c0e2b1855f09f94c062e98604a5ff088497b52fd8c8218fc2d652fb8796054c19452f9843a14dc97bc5570f2615b497ac6f125e7228c472c8e711c94bc62ab821d0a6e15b2977c0bb03c94bb63b587730e99131e34c84c6a5d7063405b81dca5d31e7c3a744c78256131a973cb750a6e3552972c5570f3615b494083dca5c71674011826c86ff0f241bf52e183f2080c0c052df8402083c0c052dda5a24b6e112820303c14b6602e826ca5af15842b184c2a5ab176c2eb8784a5a70a341be42d9847e0b62968c22503014b3e1658c30a59b0fe409084c6a5971c8c1bf52c999ce2dd41c38cbca4ef1e7c93b52c787f2131a3e0c89d0f814b160a9832ea5870fd42e8841ca2ff45f48bf844d2311233612085d304d10f961e3822f075a0f92405c8cd10154b0606282b487030f241c052bf87921c8c1c042c3879a0b0a95ec2bf2577193432485ac87d31ebc1f45211900a1f127d5c23d01260a2a404c117007a13449228807a48204d23edc89d0fb51f7641987dc9007200c26984cf1f51200e7d184d11f551f3e2cc859b0e5d1b1e2c885930e5d198e2ee92108297120411087970aae18e41e280c506b6227c45288fb11a61fa440588f90f9e234495b82b501e203cc3318665050a1724027808d0066184c2d8828b1012201c44e88e10f7622bc40180110b1a095c0a586c703ee1d9c0c1871507014ae63d7823707cd4ade31c83c50596031415952b5819e042a1d9c3b325671e8c1f352b18f1e0f6a957c5570f2e12042b752ad84660f9a3abc0bb016e1d5c030802ea55716dc01b824aa55316dc39a862ca54f16e4309823d011a093c14488050fe54a96948879d0f094a8e1fa85650ac61082950c235251d205e0498288821f23b440b4109821e07f4084410781a2041a8cdd2a10b7616e48cd52a1a14216dc851529f8256132a93ec3bf24f94a7618e921085d300bc90c82e906594a6e04d8442a53320d494bc8fb10154a562ab856f036e4a4e45087e191ea1f82948c71f0e3a16b2947c0cf021909ae120826aa51b026c222521184824842945c3c707d14a2639085450ea5119e2b280db08cd4a1e04d8446a50b0eec3aa52838aae088c93e856f250320f4453c8a9114d49fe1d8874ea4fb088c1ef527b8e3606241b3527987921cac93bc63f0f090ffe2b083c90e5a1e120f3c04907fd07960f281f903cd496e2c6925b0c5949d6125927380ea49c63fa87bf91de1efa937c6450ce549b60288076849b08e43f9824ca4d71c8c3c252698f3e1d32931c42924c5499e46187f6a4cb1c843a6526381ce121e32c8486a4c31ccc316525f8066039c055525d8b2a163c20e525b917e23b445652598e66134c356424f847200ec12752578c2218a292ac6130c51494e3ff88be9187238446152518e6a1ab2927c8bf0c51493636e815f0659492e329849890ab215447687f2a49305b40b08214a48f134408b8136a48b16ec1275243826e49063fc87d991961f62381c85511da1f1237ec6fd0e061e1291fc1af016148ee32186728cef1914161462f8e021c343c2462b87ee48ea190c5d304e60c84032826c8b0718bc2c1862a8ce319c43b68676a47b1844316523b8c3e029422252398b5a19443458784a46f161c2f6411b823a046c10a44678c9e119a91ac3cd058147d62b2864f08d51d5e0e081cd016e085408d91f48eab1d543b48756a3eb090405f802f038207348fa52298012000c914523382a60cf40c052318aca119a424c89d109148be3b3866511f2233647d88cc908723b442a47b38f66210a916c84311da22da911c3f324452016476880490af211442b50e782aa085243bc6130c22439a3dcc7b910ed48ae00480011173171c20647b78f6e22e2422c7b710890ff61f983fca453184421b4801900223bc40c52278c5a215447688bea44b23bc40052238b82100242ec3f30b7e0ffa15ec3cd05791ef63de885c9fa33f2c2df8fd08fff23b43ff522187e60ffa90fc8a5243b234c3e7521b82b20574017521982b6055c017521782a2053c01743e7878e0f9a90ac72103221482909c0c5058e03ca908c06904d90e661cc822907cd483e41288fb11e10f761df83dca41b1dc43b6828f0581482e0c68191088d482612080230b3a09ba125c2390495481e3b8876905260e02902ca1909462852901c7710ed2063c1bf49e39212278c48882cb13112426484899d058e249a8fcd1f913b1480616482cd151d47ee8fd91fd23ff34642408ad2a3fb11ec2388d30a3f7354c576847d1a35242616482cd121147e64c782c9144947de03091f580ca08528f9c2c9059a2a628f8d1f123e600cc01b8fb2a3e747c47a3803b1e7147c601a8039007a3cea8f7c22307b5) (ReplayFast.packedGroup 6 0x199a9ddc04707f94ee60c293b783764ed63f088a10ad54ece90f8570a763021411693a1275f082c0c053ada4320cba9d5c0c908a14ea63968524a74f08bc9d2c35525154e8e05c80b5005d49de2a985228e7b1014364c6cb029a138a31dc719030a0f0429c878d043a155c44f88a1104a1f8446d836906ce06e40dd873d0e7649dc04686130cfa045431488bf100a043c456828905b21b2431d88b0a74302149cfc22d02094e760a9832ca737031c22884270cc94e5616380c527294e6614f9397808a02fa9cac3dd26e603c29c9c72703260bac1c15391851a48d247bc7e711ed4e3e0c4871b06d14e3614b829ea717017413553898ba609aa9c3c22b0a8e15fa9c2c1910a454e0e2ee841ea70316e499e937fa4ce18b29b5c21d26d54df60cd872d0a45199e1b4828524691986333875b0cc14dee10d9374a6f34dbc9bbc83d114e15c29bac79907b94dce3e8883ca6e3033c91a536f8f360f729b6c1af20654dae9579369a52606ea9b3c8a710214d960679350a6c74a042b753618b7a18129afc8d10cc94d7631b840508a1235e41f88d6a6b71014215535980b6021a9abc1870e2e128c2825355914e23529a9c0cf051a4d463229234a69f193c91a534d8c7a0ad29a5c2852693029c14f53478b7e0fea9a2c8db11410fa61e383e8a68720f4453903080b7016402d8214a68300443f7533f845e4a2a994c12f03014c960fb88b2a6231f4c46b530f8c8611a2986c6430cd94c2606380f2a5a71e34962c5390ad94b067a384d11edd4af6416878d0a72229c2b652b18c8a0afa94ac82f11554a0e1428368a4ef1cec2db873c82970f240a54757808a1d5a93ac531261d0ba61e582e88583090416052618d864c3292cc3cb258949161e692bca47f087494a5213806e49d28f7c2412649240e01c923e920316dc92c48ff8b76494247ec5b724c123ee1df928291eb0f2499448f38ac24c42477c559261123b638f927691cf0f1496048e1879a4b4a469c3bf2561202611c8808902f185440b48b987da22e2454c03d248922762da824a85af08fc16b42478472091a1efc3bf07bd0ace1e282b2850f08f4143428b847a0a2a144c23d051110ee1f7843a9123087c909456f8aae15ba205c3ed0815103e1f6840e86330f0c18c42578476095a129c23b04a5095611d8254856b0f1415a42b1878a0ac221bc3ef086d0c6e1e1831a862f0f0c18b436587820d9215bc3c5056d092611c824885b708fc16d4841877e47ba1edc3bf07b50f661df83d887af0efc1eb44b587e212d2206c3ed081910461f6841089630fc425844b987e212e2259c3f10965141e2ac8506889f157422747eb90821faa41fc841107d20be420882e9027210440947d390821f4a0fbc8a903ed1f9645487e490cf22a44334833915222423e8c8a90fa11ff641987fc8f9720cc3e547c390661f0a40dc8331035004644e80109133227444c486f913a21ba3e4c89d0f9121e644e887891a3234c468486591a62192428c8d310a1203e469880e90fb239c43e488391ce220a427c8e7109d236e47a88f2911b23d4446482791ea209a458c8fb11611eee47d87ba911723ec445487f91f621fa430c8fb10c1209647d8824903b23ec40e48cb9196236a44bc8cb112d20c646588309047232c411486d91c221b242cc8e110b12056470881490d723bc43548ad91da22b23d8c8ed0f6121ce47688728ecf23fc3b348f992061d9a45ac8fd0ecd22ce4808766916323e43b3458d91621632457c8af0b1922b6456858c8fe322d42c647ef916616320fbc7ef03ed1fb63f681f68fd71fc40fb47e98fd607da3ddc7e903ed00463dd80108f6b1ed400847b18f6200421b5c3c106d50d8e1e0836286cf0f041b3436987820da2282c5590a09137e2ad84de89c3156c27044e38ab6138a228c55d08a110d61f7843488730fbc21c443387de10ca25bc3f1096d15b62ab856c8ad3155c2b4456b8aae15aa818c22320614c161e4930488030fcc20043e9846e0fa296cc24125b14b2e1e492ca87cb0d2c1f2529d8bba4a72957c221255d49f63cd927c9f5718547d5529b87ee4a6a94fc699253d4a1e1fb9286a67b16e4127533b80be497293dc3c124f54a361fb928c83cf0fcc0f34677879a19da99cc047244148562a29214a64701241fe42bf879a0afa162c3cd058911ae2b2846a8a3b158428e43fb87e60fea224c3f70891110e1fb844288830fdc22044658aca1192231c56508c511a62b2846886570f2c195432f87960cba198c3cb0661130e1fc84c287070f241c1437d87920df21bdc3c906f509b6120826c84d30904134426f848209ba265c3f9099513161fc84c484cf0904133441f87ea107a279c56309e50ca61e58328865b0f2c196520d81a648321ccc3c907310bb612282ec852f090c14b442187ea108220ec3f5083910661fa841888370fd420d444587ee1112223c3f7088d13261fc84c887c70f1c1f143e1878e0f82292c5610a4914862b085208a3f158428f45238ac2148a905c3f7241515fe2af857ea5c70fd49915109868e442296bc3f925ad16ae2d592e2876708a41d9524d8796493299bc04710b90c861208320a66b012491153338c8a19d2998c10d00c209aa160c26704da175c160532f8a6a4b92443c8a9110d207e473881ea65b018410a532b8c8a19ba994c28d06f54c9e116810ca64b)) (q (ReplayFast.packedGroup 6 0x3aec76d8e1d1dc2171ca908d9b084e00dca8f824aaa43527c75d85c7296209c473b8ea90cb61bb412493e50bd5547e3fa87b70bda547632d8e76aa370a5c14e4da19b423b6aa8cc099052d545e0ed829caa270234055550f81fe15cc24f4da187960f34a878e1d1b423b9c6cd8ee100ba39dc137865b0b1e16642cd82490fee1fd446187b70bd61b8477086bf0e62544c31386131cc554563a5829caa270f241e68297076e02641525511876e1d4a6d0d49f07960f342e285c704de01746d0550fa93e3aeca848e1caa1b1f0c03b550b8b3209baa84c427006e5402422c42700a22112a83c61f014a0a5aa82c65b0bd9540e3fe889caa030144a4854ff806e2272a7ecd9507f60f341e5858f04de004c1fe54b7a96e2402a7dc013244153e616682cb184d53de00b9220a9eb2b1454982c915d953be2cc8444a9bb221c2715271822e19ec25a4845a4e201da3dac8450f69492e22580df249552e600887faa93f0f2c1e692418bba01a4137523d807a4902723c5b90496499c91e4d959b2a391a72ec01d017d378e3fe824a9b2b36549918de29cb31cc42a94e5189ca107a726c24b011e1fec3e480ae9c2b114c315440b8b8e102a6cace1529de39742688e471ca2527c3f987b329ba3964a5c859307fa506400b8d951c9a4b1aa79c509250d53c60738074a9df52e42e08e46a9db1394a75c05f083d53a604780ae9c7f17041fd4e159c7e385401e8807293f527c70a54e7869e2e9aa72c7f911961a9aa71c20d03fe0602a70c5730a95537e34686be9c7f045c08a8e5129b638faa6ed3471c8d536e1e483cb29b304ac34c82eca9af012442e54d59186189aa69c491021953462d894cf8cb618a2a66c5730aa5490609a92411139532e31494c98b0e17aa726c4d909ca3934a63c4270b8e014420754c5807a530e09a9241049552d62df820d03fe52d2a60c4e5259952fe27294bd8ba2107aa5dc5c10801488e0209222a9730fec72354b791961fe2a5ad221296601240c054b38b7e1002a58c3cb079a52be02e8266a61f124498754ad87821c6445854ab907e23e225fc59b083a12faa54c24304820afa25fc4bf09e50dae38d818906d5529e3d693a6a94b1e942ff866e8d271a5c34954a398f231bc23e8a9ea94315cc24b42e785ce04b43468306a85700bc98f942aa93f00f4123549d8b824ce2a4dc7ab046a124c2bf5499a46a0b0c148825d0b59525e36186f0a7df18e423f82cb0cc9221606493ee90cb1dac3bd866e889f0884063844f0ae11d6e063888510fe219444f84510eb65212a4ac22f07c1524e01b85bb292301dc938824aa91f066c3968520a68b1e349a2548d81960334017548b831a062ca1bc08100fa00ba9b9d37307bd0d9e0c2871906cd08de11b9436a9131b6c19854878f3652121d7c3af07cd502e110847728155216110847d0ae1520e365814d0631520629c81ba8fe31ff43f8547f846651ba1a6c34d0f524a2aa3ec3a9255951ee94a856ca8f304940175477a43200bc16f832ca8eb0b8c1bf5473843a061c2969369a6d215b2a38c6c5063151be1d483e0a8db17a45f94bfb8bd22feaa35c15f09e551a636186f4824b04a40928214a7932ebc5fc93c91639519e2358494a8cb2f845d593c916294fe61d483e686930d243b6928a875b0eb49fc5463831e0e7c0ee54618792063c10a545f8a8615faa2ec18f0701516e32780db08d151661b49457904e20daa2acd0719ae11bc677536f84464dba304c21f256e1e6494b883507bd181e303858f0c11514e90f80f0a57f063c95f545181ae098c16147ed8fda03c29d9c221276603caa1ec64f2879513e15e944d84160cc2a25c4990afd50bea1781b8a8933554a23c53916e9113e227944590ca22929a2c56d268a1ceaa21c0c7018a3132a20d31f058550fe1fc83f70a3d50f606d82c2a77b063c0f04863a77a218aa1dc195042950e603680f2a86f1ebc2bf54358ed21db42919433840a48c2a18c8f7037550be3f2882c901b209c406542d84a2239aa15c28f246905261e088250f760d9c0a482d3065914160c38504a8530814291542784b20afc15e877b28454f869f08438a84b0b0ca11c20b065d5086146934f81b64d3a174c2e904f1507e3bc8752a83b08ac9e253ed87924fb2a0dc2050219506602183fca82f032c085541583360dfa174c10d050603342fa826f0b5a1b5c17454139106228aa08c88d1141503e1ee81bb281b1f9441e540b818e03c29c3c7a1270d50263cf926ea80f1cf443f9405913e15c2a01c13b03b94ab63d692aca80315cc3a952bf851a4afa9ffc285278f06149e353fd8316063401753fb84a20a029e3c38b278d4fe611992b28fdb48743f653f78ed61dcc3a953f5815e18b43e588c8a7e71e843918752a7e31b543c253ef8c7a113a9f6c72706fe1a4e3498784a7d708a49f4c7ad07cd4f9e31e82b2a7cb1edc3fa53e3a41611aa9f0c7bd0fdd4f7e30e8296a7bb1cac1c053db8e4215043a953d98f6209329ebc28d2722081495f53d5830a0e1c0dd53d3871a1e3c1ee53d184324f3431dc38b0c754f3e06282c701e14f3629c878d0add4f2e14687690eda0e04102939082970b2c0a553c9830a4f1e38c8368a78b1eac2bf53c384461e6c2b850e78ac6439a9e0c7ad0ce9214642888a4a77f050409d802ea77b220c27146678f5e4e9a0f9c0c103e6) (ReplayFast.packedGroup 6 0x171c04786111a26283420493408f7f045c2d7858f1ede530c33d81170b5e163c7b587bf0fb621e4923819f035e3fd43eb48dd8b8e109c028840c8fab023c30884368f7f237433d86ab0dc254ac3ea88730f7d1f5e25a84b709b213fc20f90a529c242a23dfc67b022e12d426c841f09fa04d43eb87bf1ff655248564ffb92023dac6898427214a15cc8544ff5884e344a7f8c31d04d93f36391874e9edf19ec08b81350faa1f5c3ec88730f7e1fe425a889d09b2107caa48fcc900f201c7b74fd18b8e109c2f74f6f822e48f47e94f43885219642f64807822e16bc01888072986433a403c0311e863dbc08b88069f5b023c3d880ab00de344a7a1c5af0b1e00c40098f431ed642f408b8d13084e42bc20e8453089642d40478611086e549c42f4f6b8852344a7a1c1170062530a766c4271171101e2d7858f00263b3420391ed219a403408b8031100d101e2c8858f00620054009840721963eb48058239216619ec08b8031002a004c25a84b709b213fc20f8447235e4714028808f2155101e33d81170b2216bc2c783f11ed63f447a18239217612d425b84d909fe107c2238ff11fea14048038d13084a101c7fd857309fa1b8430895210b1942ee11c90b390f61ff445450ab8472045c1f887b10faa04d27b5c8091ed619ec08b90b3096a21ec43987dd11b2491c3568901033e1cc486385530ae615dc85d80e7244e2b948558107083942ce404867b022e0fc426c841f215601446898a0d080e54bc25b84ff088e42cc047861126813b3683f9081203a3d647e2867b267a1fe446586ad0d563b3439986e109b241ec20f905b09fa15cc8389227884a344a766c67b267a1fcc3fd87f910e61f2446584b509621ab400784ff0e621ccc92f907b20e215cc2a44807900e4cf26f7c7730ed6314e35e874e98331b74a3548178b22163c229841d100300742224685811e1844913843686f700ec01b8f3e850f0a4c0cb837a84a70f6cab086f4812338741c981d501223a646e58def053200f408a8e63050e555412942d58b7619f412582d9021e1fca129c2d50fe6092c2c2858105b2200412942d58ffe043ca9c42879c3a0a1c6e583931d3207541878ea905aa1a1417e8ee68d0b075414c8e63047613442698ecd1da622a477087f30c2620143ff881705123b0400594f30a1209542d084c30b96139475d42d583aa372c14c9556850f372c9bf83931d3207546e58685061e3aa414c8e63022a0e1411d83c9079a0f1c60c8c2b05fa0b5477383b5076e22a47708b2f18a61fcc10d8733021e0a1a9bfc2991cc655540ea46858532398c0ea83cb079a555460346818c260ef69bf824a87230edc35f42d78436503a157c34f060d0a2e0bf8306850f0b6416d830f06be06eca0688d28353046434384b681233ad46e58e1d072637bc01e8e991b0e0754181830903523b842dc824b0fe61fec3fc87f70fea201408787db11861edc0488e632aa616442d08e770d7e1b843848edb0b92550a048c831022a0d74a738090835337bc39886bd0d723b8401e8d870b72092c3f987f90fee201408788311186024473195530c16166473b86270cb6194c3008eda812304540ea83bd06ba184c143828b05b60e3c1c882d70c4e0abc15680910d021a143cc81a906264c92a73c3c9078e04c41c694e6aac71e5437a83df2ac320fc475555f8b22168435f555d87920f2c1e3955b967a31c41c38c6aaab30ccca71553984a6162416c552f90f6549e3ee8134aa3b0f241e683c7184e0e2460a43939c3a0e4c2dc8ee0a4a30ed41854ec7802e009405f4393aa4e5474a6d8edb1b963b346f7803d07263b1c12584d1022e201a763c0df007a075477382f305ee3aa475a824b0ff61fdc3e0881524a2366c07f8e771d8e0f44770865d05a149460278072872700f4a6d8ecd07920f2c73b824b0ff2232c41895591cc60a6404c95531d6a3b842c885a105da005c9288ee705e63aa41e883930e6254ba1c9d53907254946268867b24a15566a6d8ecd050a202477382f70539549ea9385a105ea372caa9829c9bc7378c46f555387920f34a8c551d84921fe43fa88cb0f6e3b84a8e8ee103aa17242f082510f061dc41e385eb2aa63b9c17b82f31d6a3aa43378e7704f60f445de55579cc655561548e76aaa7536c76686ed0cf63aa417782f11d6a37bc26888feaaa3184c47e554f8852171c02885ed00ea11e4206554d8492552e9338628aa93109c93655458b8e1964aa255478852497c073800b00e948ae2e3922aaa8b108c2f6522b884648a632f85ec90af113491488572455550e32d85eaaa83171c2f65531859618a2a7ec68d258d36862de92209b2b19cc30041d59b2a53f40ea8da0aa5f1c1c35f41d5aa5e54c41e583cd0ba609bc00e804d0026233413a8e1d1b3639dc01b82470ff61fe43e0883103a954de2d0829683ab01cc06f953701ca3b847698dcb017e067c0ea8eb507a21ce41c9553f8f7e1fd4123553d8e0e1802a9dc6e10d5554e60cf80beaa6f037c0728dcb03ae02faa9ac3b70e9d54ce12587fb0f8201caa98c3cb079a23341398ea8aa5f0f2c1e688cd04e609d4a714da1a9fa368476d85b51c393686a7e8da11b2954b63db85eaaa57045c09a5529917a1ff4124552787920f2ca92c11f05d9548e16682cb1855548646586aaaa3f1424261549f8d1a4b326d0cda1293e))) (q (q (ReplayFast.packedGroup 6 0xb3c153870f853e0a941ce8296890f10a424346a7822e205c22b8455235a15cc353939f093d1a9e337879f0aa6067c098462381ca188c40b91248bc71a9c2f191c3226e03942f846a7821219c431185f1224e46dc32d842915b9188e07280e72259178e35285e301be0394a50912708961f522f1c5730be2449c8cf841f09b2196c2f89127059e0a9c2f1819f0152023487685e5852e0e8c15245e38aa6152c39887bd0b16189a207c03123d247b4866900d1f5e4cf43fd87c10f9244ec072840f0bca178c8e385f1811e02aa2f1c031102e178c8d845e78e1e1e122f2d00d1f5e44ec07281090ce22bb2207d13b0ca619748eb8573093e1254068939e880f1644203907f210240747ac8fc5099a4cf483d87f30ff6210c3e087c9081e419c22384ff1f8a133483d8843081e419c439867b0b1e1794838881720b6014403980e520651796073925f0016003c03a84b9084a136420f905a8bc70144039440f811e1f5492f80ab0896179c838440787e2101c7ad8f471eba3ce411c867b099a3d5c99e87f30ff61fe43fb87f510861f2446588c30f6e103c32986591eaa15cc24a844b0faa178c7a9440f8b5e103a2f1c7b30b5e194c32c8f55102e15cc24f8f5101be171c456862301561a9c00585e90819141e0be816b0429103e2c186290d425322203c5910b5e163c203840f0bc6141c810906b088a092c22587f30ff61ecc43788dd20be114c93190748a0f16442d7858f0a0e405c223844509fe112c33d858f0f7e179445f85f1118d1efe22588b7117617c63d988730f92237480a841f08a6136480c84b9001e497a2f2c5af0bca406440b9015084e014446e950d1095179621486590b061a842f8450784961fcc3fd87f70fea1f043e488c30f6e1794283954720c1141e266906510e61ecc2b986a520aa107420f845908b6136427684eb10f2141c32d902c8f7b13fc25c800d00e51b8e2a481910aa5141e8328dfb1bfe128437187850f0e141c31387310f6b15242a986e983221492283cdfb1bfe37f46fc867b0b0e183430785eb0dda141a371d0651bf637fc6fe8df90cf61c543da86270b0e18342f586ed0dd2141e371903d116605f44198073042a00340c1850709711ed66fd8dff0e621cd42a485532086144c0e982148d4b109c02888dd00ea112c2f3c0df2941179612587f50f6e1fe446587fb0f921fcc43987b3099a19ec223844509fe112c46e85e50016003492f84b909b2107c82c90570ae613f437085e70aa6067c05480df00de127c32985f08bcf1b8439886a68bcb092c3f987b30896237427f87fb0f8221cc266867b0bca12e426c841f20b2179c82b842929e1179e12587f50f6e1fdc46187fb0f8215cc27e86e100e6037c24f86532995179612587f30f66112c46e87fb0f82003c2f2880700e5179612587fb0f92497c3e0845300e6039481745e3a106407c834867b29fe111c22287f30ff613fc22587b310e61f0446e905d083e114c26c9073097210a4073800d00e9103e047840f203e53fc3fd87c9206a12ae07280aa881f178c81084cd2036103c42f88430f9622fc308808f086e18b405790190e62067ca66440f8c22023c1f887d50872112c25184ab083a40542e3842700a2103c4f887b48bc71844047824b0fe61fec3fb88430f92230c3ea843924be02ac05786290c5a112c27f852f01be067c32987310932154483744078b2216bc2c78fc71f663f2444e84cd0fe61fec3fc87f71f861f0446588c3080e21147dd440790e619ec20e841f09b2101c7de844708a613fc7df84b9085212d60068076880f112c43988430cf608e41f88611115a10dc7df840709fe10ec00784b8886f184421ac6590c51101e2b985490e62189c2f186a6835316442d7858f0062005400983f1080e1efc0d484351f8e3ecc7e482390cf622743f987b3108621cc2f28fbd0c2222b42e38fbb083a107c22584d9096a003c21b45e5888e111427f844b0962237426c841f1f7510d62c885af0b1e1794841901f086a3fd482e44358cf6107420f844b09b2227421a87f320d221cc3ee8446886b023c44e87f30ff2210c465867b1a2610a4839843509fe140483e85730a921cc435645e58b2216bc2c783f11ed6179481090190cf63fd480a841d083e205c22584d9202e18443ea8d13141a216c3de88cb0f721fbc25885e709fe14043528d4120361cc427a85488bcb3dac12587f30f66202483a85e520d61114229844b11ba417a2f2c24b0fee230c3fd87c90fe6210c11c83f1011e18447d685e5095e10e2404c24b0fee230c3f9823907e219ec40485e51fea22622f2c611115a18a42f28d12913319ec12587fb0f921fcc4399055083e136425a800f015621e6072902c901319ec12587f911961fec44c87f310e61ecc7b58447088a13fc22584b70962003426c841f1d9a415c40485670ae6416429ec7330a792026a9d84fc900f039481547dd89fe12c20d4c5910b5e3d6c7a38f5d1e7219ec99e87f30ff61fe443987c911961ab435588ff0e621ccc3768f4d1eae3d2c1778f49035213fc22385511ea61f5e0cf94e88f7f16442d7858f006200540098117100e19ec3df88091eda3cec3eb887b10e61f7446c8f6d0cf6491c3568901033e1cc47b485530ae615d47b286591a2634fc211866d1ec2190c20e47d787e212d425b84d909fe107c2238f611ec6) (ReplayFast.packedGroup 6 0x3d940ec87dd1e510766308808f1bf5002624a8eca800f12bc0ec8e39100600cc6b287810ede19bc71780071b26488c79440078b62002400180070ac63b1473d8f690c22196ca6788bf108622b421c84ad0952358a33fccaf0596304a0ecce39095e068433f80a71c7a0764152467f834212bc7148d650b62157c2b086111e8e1f2c464862d2552533c398867f1ce53d1e047855f0ac202bc0cf854a9e73210c3ea4dfb8abe15843fd87f70f92230c057862d033e37ea3eec1d90fba3b12787c5c9009e09520ecc1d90abe158479c4ecd8d8a22c242bc42310ad385e2e485c71bef385c9718e249013088c3cd934307bd12be6ff84af1e6a20226f2c55f0ac23d1c3ee48099aca380c22684230aca3442257cdff034235946fb8809095e383a6c7c5630aca53ec20d44af8aca158c9718de51e96363c02780331e1e381c11d808f07de34bc2d88611095e1fcc1258de0895f1ec425788ac901337dc1008209014e3b340ee85650ac64b8c6f2823b011e0fbc6b28d2f0abe15847878e070a921d2c7078e130b62184433d93e0834306847058dff101237ca697c5630aca17242e38de525c637da404c5630ac215947ad8e070a0220246fb8d451a5e101468b48098ac6159440441a183423ca27b5c477018e4eca7b4c5630aca17242e38f039c964b8c75f4e5f8ac6159472f92e31e05201e2b18561100d3ca63b7877d1e51395e72b92e31df506867b593351dae068476241e38abe15842988f6883431fbc05387770abe080410485611da214040d08d4f0a6a14dc6a88b6f0776078a7b5cdf31ea752ec7a94f698a6e353a7b2c5b5049d3d8e2b0856525351f76a4e855f040208242b093350fb93d1e3a585489e7703fc24b4f358f021dbc2af85650cde1252798c4410b221002787c5630ac2131496b801f0b364a8a76fd2f30df11fa644187e89bbb19f43564d659aca3b7a6dac05f2545359679d8f0f1e6218442af85611eaa3cd42db8d651ec2377404794190a92152c6da80331e8d3d863bb876f0abe15842a4854b03b61d3a794c1771e431c4c9814d659eb63c847aa8f351e623cec78787770ede1584794874d099a14043998d649eb715842b18f59898a4b5c7abc59329ed3d562e08401266a3d4e96f8f518e164c0a7a5c5630aca178a7a4c01709893d1e3988f31033e4fd27a2c7c90ff6092a7a1c5610aca029430f84489e7737e476f4f398e96153a766c55f0ac2152a6fdc7310a9d37e62b085650886110400a85912441374e47286f89b8b158c2b086829b731d4c17e874c941b0cb419782e104c216b24f8c0c927cd23fe99c810491b31e043b7866e918f0eec3a948bb908a0f7a44cd3550cc921e63cc83d8908b4d7c41d480988361064009858f2441201e09084ca9007158c2b086a48fdf1a3496b47dd83ba152a352c12109891a0e1fc929e8cff07642a646579ba64b8c6e245e380be106a26ec72d03360e0226dc22f06ae4a2a252c24104f5121e0349382886f0e8496544358f3e49aa207c345065d102609292c6880f015c12a41a18942149c0d041a980620fea0d3c7210a39068628e85011a7501be921824a80ab187c22340538b625514024d3e5049500c60238043009200c400a80130942163c2d785910b8216fc0d48407099e134408b840f00de3ec440192c11b763d146dc933d0fe61fec3fb87b310861f6c3e488c30812162c2c4867f094a1a0c21a8fa10ae6188c7cd844508a6112c7cb841100aa014c098819f034e06842a981f70e62178a204d33d0fea1edc3fb88c30fe621cc08b84091f4210dc7cd844709fe12e426c841f2a8a3e5a204d33d0fea1edc3fb88c30ff61f243ed87f310e6210c11c8db91b76045c1f885730c463e6c223844508a613fc7cb84b90b8e137426d84d9115a13f4306860f0dc204c40d381a10bde17ac20486570f6222cc04581f680df004c00a8031080e133c268840f022e16442d7858f00de403c7e9900904961fcc3fd87f70fea1ecc43987c111861edc2438ff3083a107c22584d90d4a12e427f84471fee10dc7fe85730a92152c3dfc3bb05491a9626885af099e402412587f30f661fec3e087f50f6e121c7f987f711861f6c42181170b1616242548f431ffa205c2b98ff70876002c0988073033e037c2a9849f0e62194c3134487aa9e1a947fe406f802600540188407099e1344207806f219e43242c885af090e42d4222844b0b5e1efc40b8573215e171c213805111ba212c3d987c3116e01d42f680df0ca91efe85e84290c53039c0848ad2890f184424387c50f96210c46487d5086e18a422590bd0ca61ef62b98494890f023c2f8925f015e037c85e819f294215cc2a9844b0e621a12037c013002a00c420384cf09a2103c2c885af0b1e121c03791c9088a112c12587f30ff61ecc3e088dd2366114c8ec842901ce01ea037c08f09a2133c8f58239022e00c400983f104961fcc3fd884310e61ec43e087c900a246cc20e841f09b201bc03d80e5227901be225808f085201bc8ec80a90ae6067c2a584ff0f7a162c21d4487802600540188407099e134420785af04961fcc3fd87f70f66210c43987db0f821f2443788151186121a353c0e701611956329849e8c4718443ea85f1249618a22f1c6270cae1954459448789a2133c2c885af0b1e178c222844b11ba188c24386230b221114353912d0cb6)) (q (ReplayFast.packedGroup 6 0xe2c1b34e4f874a4afa725c22b28bd27b610d93d2939f08749e648a9847222a2420c79b108126fe068930e87cb1e8c1f249478ac24852498d2ad017624c2499c1f9040a042a498c9331262273c1c3894692630e241c68930926726fc4f6838b1265391600c801b25f9390e5e9847717b5390630982889c7b14242234e398b7a1c1c9804e2f8b9a173c3c243af84520eba714c5432839389604c80952469385e2b7944508a1384e01280170202074405f4e0f83221482703c59d0b2a1802701ce030852108c7ca4e03a35210947d24dff80ce106a25fc20303f6077a0acc01f02b212fa6fdc5d5083937de03182149bd737ac57584731a6137ae23e846f15c5379e6f3847d08f62bb26f3caeb08fe354a6f2c25f065d37066f28de7084e37026f3cde51f12108c7c74de59f0e370421491729b8337048c2406f822a01ba12ac5c904a93706214842522f136f62b280d1042936b631b80c7107a20ec3e8886711a24e6c0794da58c8e16b26cbc57f03f207f429187752461364e16580c50902514c95748fb8f3623ea6b1c68f0d7d34be0518511088d23ce11688f3286e2f9e2b0943a89b71ea426d48ad846a124c085484991de50442b54803843a06e23f4c21d03751f9e10d93d48fbb1e4ca344683889a34ca2f7c67d05b112b62f784ad1dc901be01e806e895f157c2b28f3a895b17bc0b98e210b6a12b4004803d0fde3b4408b94c2895b16042f084af02ea367c21384ad1cf517be2f7812f1ea517be2f0868289971e4ca3940098fce00f42da87dd02e6157c2b1824b09961fd43db85b50b02157c2b285ef0bd6108c32980088fcf38843eec1730fba164c96b85c10fd23d84a0c88028fbb10040b985630ac21f9c99c87dd1007200c6d684d11bca36f2401c12f23e2200c71784d11ea638f2401c4270b6a54023f3c7e7025e3d4c3f4c7e91e5a134478e47e989a6133c79247e78ac615843eed4f709891f6642487fa8caf00d4936444983ba1d3c2a6417382e61122265c6e109f911262b185651bed05ce2248e5f0fd2364c0b98d97006e16d42f08f29095e132c26894c2895b00dc2da95052a0622f2224c7e91b2605cc2da85810bc21f9c00384af0fb2195c1f88d97006e08e43b78563040215842b281771ac64a2c1418bb917ce2f8c5f2824b060212b43f987dd115a0f44305843108923a023f3c12f1ea61f9a3f4c5630ac2131496b8f570fcf158c2b28f028fb3158c2b287d925c63afc2f080070cae12bc4018d930aca158c3ec92e3266a397c2668f611df51f662f084af1e5217840038657293a392a265c117022a132c6c986990fb11f762b185651a5d05ce7a58e251e961f7475c81730b1e369432b803f0fcd1f767a587e90bc20bf43ee4da582e6166c2f085b5000e132c01e81ad100f092c3fd87db0261132e2b185610222045c2658d928fd305cc2ce8e5f100e3d2c3f448078ac6158433d867d1b264a7c3ec47e99c4a08e4727805d1cbe16cc0b9859f0b3a166c2cc85810bc21fa46e08007095e195c02088070892364c77683f1115a18547348099005e047c6d287d89b83389472f85b3025e00f40bf8d630dda092c18387f91b8a232c11f8d928fd316cc3f987e91b6b00f412547e982e6163c2f084af00821f9e9108ebe8fbb370475f41739b6a3afc0b987d90fba17846e0423f89a21aaa0b9cdb51c9e01742c087810426083c3be823f05a605cc196826f1c4a48d42da8f431dda0fbc3f38e5f1bce00f412587f30fde364c34387e89b4b08fc6d24de79c4a16d411f85810bc212bc4018d930d0e36967a18eed07de09243f987e9915a184478047e78bc21a741838305025e001c14c865682e736d472787e71c4a05cc08a830d1c9e16d401e824b05aa1fcc72f810f1bce1a1c6f540498b6a012431241738bc205cc25747dd9b6a36923ecc5630aca1f622e2c7e909c516062e385c90bc217140bf8d971bc2171c2e48dfb1cbe3da42c085630ac200d43ee824b0ff61f6c6ff8f591b2537fe08b84d1026937ee7a885c49bd71fbc6c94de7861a0c7474e811505b137860bb84ae9b4b393c138805d1fe134be75c92e31c891f6674e92e31c8117163ec8d2f0b89364e2b185651ca64b8c77b45c59b2617142f082f9095d364e2f08d931e5212ba6c9c7d91a5f04bc96f47d98b8a37142e38f4b1dee05d46978da51b26045c2c081350fb21fe412587dc9b831dbc3be94bb1e4136962e385c909a23da4a5d8e5e9b2700f43ee45c58b8a1df43b785e125be4c0c38994bb1ed11716107877d065a17242e385810b8a17843ee81751b2e00dc12587fb0f8236947278dc10852364a6e0c077009a0a0c1364da58ac6159420c4d978ac615946d292e31b2d364e79a8ef09ac7158c2b28eaf25c6390a32bc5630aca195a3f3c27125b11f762b185651c2d1f5e02794908d074cd4257c4af1c1d18962da9228895f001c6e085610aca1a0c6f082390fae35942da80071b8212bc79a8e02895f1f746978e13095e0fbc45788c30cb218943998f611c151f5e3eb85c11be511262b08565013611223eec6110c2637fc7a18de68faf001c6e093391be51a0e94d8dfe895f158c2b0867b0cfa381c3418dea8953084c100810c83b31f9c47c41a1809e484a003c0071e864d22003cd650abe15840d084af000e00ec7b287fb0f92076478887d70a9507666b285b50076) (q (ReplayFast.packedGroup 6 0x511c2eb827c8163056405880b5017202ec053822d0eda4e9c3c187750f021dec8e285e124c6381ca2385910b26165c2de8fb1242e03446de940509fa4c9c971818309e611b4139812503024e8c264812f04be066c28682970e9a0a741c28c9d05d22e2c10d81b50fc222846bd82c920e6317a6bdcd7b203235fa64ed30b193a0b245958795043606d43f187e111ca228483f9073181932765b98795043606d43f187e111ca228483f857119394c2e6718b4f261633725c5cb3705922e2aa23c7830eea1e043b68e2f24c6164432842e99a16343c6838b5d0f2e511c91f415981620d3c05a8643287618fc32080b9017608b43ba877b050609e433485fb0482043417482050416503c1fc920902b20604292939d09fa0be4a4d82f525d21542679cccd19e631d44318ceaa83711bc4fa52e38f061e043bd806b09e60fe4a3c4c2d82a205ac61640b1845a4e84066941b0162498c9874cff8b3a4b8a63dccd719fe33bc4318c7aa61f1e0c3ba87810eda4c3a9fac7830eea1e043b693f4a877185c222542b81a21252987c28304fa0d149fa4c2d985a4c3aa0dc1090cd247120acc77b02b150563c187812823025c04a82149c87390c540540f80c61072834c6c3080a41a4271540581a2116499353f5a5aa09ba9f5c5371f354d7e90b935f005d4036067900c985b17342eb8280985330a48e48c2ca7cf1b0c95f53e1897613ca9eac22502860d3c96e81e1010601fc0c5818d005e091418153d383f2506a9e7c2dd086e49b6101832c82b313cc1fc86430f061e043bd92fd243605649365331840a0e0a857c1fb2661203612882d3056e20341b14eaf8a7242bc75753cd8e321c5c656933f1a054ed61cf8f5785ca3d5a9d9c33304f14e6e1218241048a513a0afc77b1bca49340af8dfb243e13ca9cac46f080a15c4a2293aaa707008420e537f819211bc431519f8d8a467c83f536386960fa29afc13d03014d761208278a6af0cf48ec5355844211dc2b8534384360e34469956124854d061d592b8a67f0b94a0a533984160432998c20b021523de29d88f6a61f09bc14052f382aa13f2971c5a30ca14b7e1c48f94a5af0b741bf52c18482091419552bfa95a1c641c592a391e21cea94fc55b1cd21c5c949c88d116949b6a468214a4d714ec1b3838b030a50ba931c5cd0c0136963258da48eb3031c202875b08a2138c43087592809492e172837ea4871e2435086f4a47b11cc43148c78a8e231a914c14d1f75489e0c78436a44717a483f5015a02a238a90fc24507f21a642d6521585c20cb28f6c33d27394766170939ca39311cc06388628df7090c1208f508def1bec3ac86f6a2e745cc61951c78322077a8e2c34f0505470e1c48719236f1a8439d51b3a24e19c28d7c0dd042946b610e8a66a33f23a4202814d29b9200e237821d0a6e200a8bdc525040613ca8bcc0c910c7053443148f78e7623dc0dc517398621a84615513b8e320d92431c4050d96218a89bd38b266144b635084d4a24f190c24b5125988611dc61f50ed8f2615c2867c025003e0372866c2dd2499432e0af833090074ed440150bd87564faa721c5671c8542d61a5933e89c3053427050b384b209ea857d2930ad942b61768306a1571e3429a856c90c7218c22850a98a720e347cd50a582fe1c4a83fc335015941f612c833b04f541ee3cd9363108141ce3cb8570a0e31e5c2b4506983ea1142833c4951b8141962139096a0c311bc7ca505d86ea085282dc1270429416639c873522c5415e2e58410a0ab066c0c984c8a07b00dca7f842700a249ca819c15f065d40be35086faa05b11f43c9901ea05753543fb501f844215c480ed21f01d9101e2e58406a03716f41854f4584360e344694855824a13220f4c03b1e8a544a001c03b1e8a000a0dfc855087106f60de81e9037d314e3ba876d18a5406629c89cf252606fa80bc41d01ae0af26b5cffd00d2193c6fd4c979ad633e419a8c96a02b2074a41500f80ca09b2806c22d1fe5402e0cd83829ffb01a41354fbd81a63ef27fdd4450ae13fde03384ed083d3fd632d91869f63123c7d84ff3892a04327f8c2f70b850c8619082149fa713ec24a4fc790ce23a27e2c4f70831214642885709f6308d42c8858f25423ec218cc0351ebd07ae47188eb103a20fc18c81eb07b5374e1ed8dd310713efe1118ede9f7b026415e4fbb880a138a7cac2231f2902c60588fb3841604127d8c10d01a219427d6c42722f53e6e818928110813e563cd937710813e26119928a9f0f05d41854edf9dbe15c27b7c259065d3db612c840e9ed31f242f840b18b22163c3c18f3b020a36f40678650815b1b1437c40038162000c0564f6180be4b0a7adc64f0f793d6697985709eaf063c1bf4f5391ca233a7a8c0cf05793d1e38886069e7707e410281049e6b089c0ee4f2988aa4a32792c05f08393c862b9854c826f04dc00780ae9e23089c0824f03822a17ba780c5930b1e0c747f8801f05d91d5e120875692630e144984ef7806e54ca6d6c47f1b593bc62dc954c88131fbc2044eeda95250aa75cd2bb2931212629488488d4f00cc353475b88e61d6a227c477089d3abe10e94809d3b087c9ca4d938442364a21ac3c90869182616686089d03087c9e74e7388e24d72734c53126ad38e613a8e389bcb056c6f24e5fa93a3d82729d3371e69103e0a9840e86cf) (ReplayFast.packedGroup 6 0x18c43bd82190eb231e4a518bff18e6521429c80c5272a228c70b8c7710fa100c0aa84f318ea12848964759816217341a782170bf615b422784cb12161e2432185e10eea18c41e186c5125203143ac89df19da278467b92fd0aba1a8429d92bf0de232b4471839d279a22c23acc19f0f12029c23e8758925330bc615917325f1242e32180a713de342466c8c3319e235ec3c9846f018a1d6680f84d780da09e466a826e8997190c31f86310ef6510c4d08d0713d6335c6778d0f28aa1e34a428d7b25fa31ec451889f16ba055443e88610a7233ec228840309e6128490f868d09ae04bc183444f8ada085c32185fb0b9a17843ba8631058e242c2278c9d076e0a7412192fd13aa261c4c88759018e11cc27b88631329113e2e682170bf615b44858795043e0b1c321863f069e17843ba8631089e13dc26589290d8a41fca8288e9070a0e34443829d2a32279c4c28b2893cf544c9da86be930b2cb49148b30925330046028c09180e031c487c4730d86101435084511f8e1bc2265cc11189e30f48e48c56889f173410b85fb0ada242c16385e1014e24a43ac8d7b089e132a3acc2c713aa261c487899689972c8c599890f1651113e3ca821f0c861dd4318838d2a0a30344c28c051d5e132c22781f10306302c2178525130e4bf4600846f0eb212ec60449299822318461e890f8d8a0cd476f490b858e190c05387750c6226844d28d7b25fa2cdc64e8c67121613dc607490b871a1e3c1638c3b189a11cca21821f0c621dec62f8c0f0a724b3ca39815508064f8462d456d842e190c2fd85cd0bc202c43ba890b159e2b0c54f890f12222b1c3628d7b25fa299c64e8ad10f1215b427b8acb245221fc56488e30d42525a2b6c789159a087429c856d1146239456486a10de1242e10b86430bf617342f080b10eea1db44948795121632741db92e90ea60a7434e852704864bf448d890d12261b1437888e9114e221c8189229247213dc48f490b8c8618fc33485fb069e17342f080b10eea1db453984f7046215fc2938a931216279c531cc632a26169c35f49e78f2a29a45368a63233e29ba485c795077e190c3ba863104360e344f38335121624345528aa9154e4bf42ae86c30d424a7c95f8aaa95271e545708ab115ea467c57e4a738c8618fc2e685e1014e1dd454c8aa11526318c486941b14e6248a549ca6914e229b45498a629543190c3ba821b071a49fc19a890b121a2a945508aad25fa11bc29c84cb27722aae555933f15392a665708b0715622bd4549c46f14e71b1419a8fbe92530efc32180a701621dd456f892b15322bcc4948aaf1af6157406492fd14ea327410d8b01161a1e3c1c68a7309ee2bec2e2c6cb080a05342e24a739d5e2c1210bc34f0b9a029c058877b1612511c98586010c8e540ca899249081e054c9ce926d04ea546414e838505ea060410b823116061e4c5398c3908fa517c16682c718ca2cd4a808c1e94e72c0c62e8de7158a2c2c5498a732a022af2549c2c9152549261a7930b0b9a1804a2380b12a26164c3c1878119aa3b1c1378279007e02fc06a8099012e0a749249521873a42b2a89c3b502860c2a5adcb5b05962c9a936c7750ef60e7416e926d06fd343668682cb186535ee3ba8d7aaa0b1b1419a8dd29603061c0c28b00aa070edc629545fa8be34346578b5b2a0314e49dc545f85962d3c619945f182553ee2408ce4a0af015c82b4d7b876a35ec63152cf8f1a385a76fc2211dbd3efe3ca8fbe96ab2d4462a8b549dbf1e4c23e8edea4ff086c8548dd30d8a2ab291ec9eb058e269262ac0c92479303ea218c0f058e31ec677847319ad303ea218c0f1876313491e8c5493cf1e54a6195612a0926864f382c7134148e6490892325f927564c582c713a947ce3c187750f021db43bd83b7053a1d3c12186b51b4a186491c4f57882a01aa685c7750eda49fa631c3b518c60a72682cc45058e3392585ca9b05922c2a631c2432a323d5c2d64b01957e4cfc5804c39a9f630e262ecac318c62b72581cb0318ba0b34a894b03aa062c0a62fcc5f058e341a62ecd05058e3172631c2c915212c2658491f31a160b1c63151f3a3e64b3a584d5011611544e1658c2eaa1b088c8d655058df202b43618aa8aa072a5c1648accaa0347cc56754fb859a0b2c61254f7813202fa72ec6131de133560098e5c987330e41638cd4a9e32c14586853914e9500e1da9402a8372874a0d8a0aa2f71dd43bd917aa9d3032415b54e78bf619c299fc39d267d53861db82a4a9bb04ac60c4287873a0b7414354d58d6a0b8418254cf8f061e04091905a918f1dd43b688c6a9970ed415254c9846a0344247810a90a31e641ed46518142498a215c851085502c604280b08b4b167c2d28650a9871e541ed4cff87ea33faa4ccb59195a0e2c6845481a9022ddca48c389168d52068548387197d2d161c48b44a8f317542104cff87ee33fca3ac0d108c9374e3ca8dd2a8d70334035545f830a3abaa29c77505320dfc9315273806e49cc123544f80ca4fd2a02c775053a51d493153399bca51da931c619052d05663ba876d076e056414e8c530e9e090c93186b5261e008c6d2530b8b7a498a971c2270176041280cc5d508313ece0fd8fb29f6303340ad806a82b30edc0ac8d7b8c320a7264ec3b70d6a4ba25c5c1fb267117962f2829e85d3090c14f41598ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x266c1fc89a093370edc4ccc7750eda1d3ca8186b5257526264e79295278d2616a2492e71ad9243e0ca927690835484185482b82fe09f2413c08305051fa61dd92888cff117406e43638f061e0430c82970ca2027410a40ed94de0b3468640b181da1e0c3c0834f054a0a7c1ce8619052e194404e80b1046208540a9944f02d209e2058c0ed053e1864152839d052e027401486512a0e0a141c294e1069e532c174876d274e02c4318877b06c6243c420867f0ca6190c4c287890fd20f0438c898916b22aac6178ced278e15744158827101e22d415b86c504a2103c55449898f12190c3b693a70eea155c4c4889f1332149c29c852b0a462d5a4ccc221136215ba4c4c7190f1218c43bd8825295a4f1c1b286c505a64e7459d47e98f12190c320876d274e18c43bd8ca5168632b4609855d018e11dc10c8539078a15bc70b889f08064a5c15b8251081e09ec63485fb0d8a2a4c2d68a9902aa4f8233fcb0316b614e433f93c7030a20b445387e5139e03a43f448418eda4e9c05887750c620efc163821f059a1e3c4cc8643130a21045998c1d18964f1c38c855d104a209c41a88f1116a530c372873b0a4e14cc55048418c8600a43188841043e44944c485391655262638c85570f1e2792420c6430f1e087c1a787830f021dec5928c170a7211dc2b788ab107e210419a8bfd02a6476410a92fd0bf605ec8e24985954e26244c24999859a0b1c581899b13322cd460f863b278e061429c89cf105a03a43f287e8921f1db49d3880d99d20b1c624436381da0a7c14282a5073a0e14a70834f29961db49d380b113c6190c1b1880d14ce2b34559821d257a4f1a406c0ed29960d3ca7082a5070a0e7414f828513c6190c1b1876d274e02c440686430eda4e9c31884cb121e27a4575853914d527a657587190f1e155ca8689e58ade227c45088ab295a236c41f873b0dca2102487c6310ef6299455d8ab9151e273c064889f11564a5c41f82b71082094419a840f153920363c78aa714ea53c455f950d28f64f1a1b1c76d274e02c4318877b14ee243c5838ad115362bd4560821d030a155c1df80c906c620d442083351562103c406939c86c718c43bd9297104a1eec15b836304a20c4c2078ab093c702c43b693a729e9275635085352689243e4878b0c9347015c12b499f867649b24c4c99f1312273a4cfc9d5058e268c4cf863b184127564f289e90c7632c210bc789258903b605887810ef6278c31f864301da02dc1128217068a054c6f280dd153e51840e38911aa320a7210bc0ed13c6085c058891113aa27ba488c9e3042e03b405b80b112212a4e5638ca8922308944f7829d1222063c93149d5844a02dc0e3891081db02c410b8a930462278c076876d274e27844ea4a93842e02c45494ac798260314650886319492abe2a19384955b20d4a6149e19246265c16389e09557031c0628c4a955331e41638c0c954f317c5824aa5807e02fa550c52318b12a7e3c18781282a46ba549ca93282a054c0b48c2c9527335454980be952b5584a344a9381064c3a495d523125633e2537cd0d058e3192495c2c718a1057e5648af705922a52076c76d274e085c4f1864302be26c41a7822112561e4c2b380a7016215c4452921d152629bc0764a99916252b438b8caa9527190c06380c513222752539c22121d929be0368282936311dc61f82c719b524461a286430c821e0c3c089b104fa01fc0b391ae82bf278c32185670162132c1a789e31256085c05887930ace27540af891114db088c2b8415f913e218445188830c86190431f863113aa27bc2ca891b1226057c834891e93c702c410b834f094a1db49d389e30ef647144f7803f02a64ce40bd941494c72c2c56849ef850609ec02e93f493d7533c01749e7850609ec03f826e925702c410b85670eda4e9c584892b13ab1dec1a791c504f6129403f93f523b22752495d23d1255275632192fd092e539a4d8c7830f02513c996826e934314942a5498988ee34d24c3c2c7188d26165ae82c7166d24a680e856e921f319c1638d0e92171dd464e950325f91d6609584c88adb15043a644cb9bd62b4a10bc76d274e085a227c14325a1085e1a780b10ef6085c2fd863f089e4764960926d1c8a4bf4a8c8029053a0ed405f444f842e17ec05887750996113c64e83b7118e391426bd4f70539113e3188217099613dc321856d0eda19a41188c0f0bf615fc293844f0c7e0d3c2e685e101621dd453184d7169a275463789d319b2332c6668ccf07861b1497e87890aba1a8494f92bf1251135e3ac890b1852135c5aa490b8f122ffc6398c7518ee031448744d789ae11cc66d44d7985203143628219033e1e240538cf30d421bc447487d109ae03b23accc7d186633c462a8d008997113c2b682170bf617843ba876d099632741db92e90ea60a7434e852704864bf44d889e1247a1b1497f44cb816217341a782170bf615b422784cb0c861dd4318890b0f121d644ea8cd318de274c665855726aa0f0c36292fd113e22c4a5687171253328499f8cd08eb302c42e6834f042e17ec2b6844f0996242c31f85e10eea1d644c289290d8a26c46bd8b3a930b2d644f08c62925324a40628789014e11f4a42901f114601b447282790de248243508d7b16a524a64c48d7b164d1d6605885cd069e085c2fd856d089e132c48587890c86) (ReplayFast.packedGroup 6 0x1bc453cc7630cc913c611084810ae113062788067083d01ee260852480f301ec0008078925729e45cd8a87058e2ef20afc92b02bd36e620c90191af717643c24cf39c5e18025c7ccf30c0d29e65c782cd059229e25c7cb8f059629f26b6c4870586193c80c4d6b828204ec1e6931f042a06349df4d29a95200bc98f805d0585343e12082c49a1b087c1ee4d09876a050c0f24d07a52e50b265cc5e90c7232e4a4b480b8c720ad44058aa18f222a82680c52f0946477a67cc6370f2217a433288cf11aa220c67c4cffa6e603c267dc1530301201e01e880685cf169c1734cf990ce41a2173c5a905ce00ba67ac68d098533ce13c85d30c0133c62cd860099a317a437c4ccf8b3e4e0a665c59b281d30ce6199116998f021c02c805f08d132e67a986649963107c0319230995b017c043414783fa081405d8f352806051ca464cab8c361102654c7750ed219ba553c79108f62a9a652c6b9193b0edc3aa4c7d8f2a31ee1118a7498f31dd43b4867298ef17e42f9929098bf17d42fd9290895b12b46b24c578bfe1e9433a413981ca54fc0394133827200140994c558472013ca5c824697e31844a684b0f87122c3a5adc6e31e6a154a58cc1af0366409a532d36d1fb527ae5888bc107162e9a4f4c9e9293126665f88bf70a662c6a2d5c537163116966948cd3071a2d920acd4e10b4a03fc05a8159076e2afc62b80f718aa020403e822d02ea16ac67f89eb060516ae62a81590b4a0edc55f8c5702d22d6c11687830f0203dc10a80b501761db43ba874f0d6a1d4c53295030ef61bec4cc85ab005a317c146854103392d6ea81877b16b6496263ac22d0286522c0ee4ab19562455a639c52924c131be38e8c9c98db1b5c90a4c698c7a4eaa633c6d726ad319636e903298c717747fe4c618c2e3ca262fc3f907ea2c0255fc7750eda17343a786bd157d175e2eb8d6a98bb11646fd4c5b85922e4a62cc2350afd315e07f867098ab05fc2d24c5381fe0a92627cc4f162931466728cbb070e2dca627cbab070e2eda526ca47149a128c51f4c4d8c2e110261ecc3d23fa11bc6994c4b824e0672624c05f1bf530fe67b8b530a5a33d261ed1fd1aa530ee02e8b4a9873028c28b819c961b2c348144c33a052134c88e45a58b4a5382616ce03239a46842138f9c985319a408448c1876e4ba2435c86b1182160a5d0c335174130863ba876d0ea5041e11a848f020d2d7610e8b5c983b033c0824c17870e32e24ccc3b71331303e2eb8268981b2d041c38c6c8b573d442d592ba98172ed45e78335173925764ae8bba98130b7498249c193822ef2603cbb511f62f2a602cbdf176e0cd45cf4bff844608745884a999532346a58cc52916312ff6121829c975f485c9834b89972a2ee41648bea96b7175c1db829d05764c748f9431d86160c741844b578b7644f24ccc6fb13312d562da85b9232d2d2e2eb826a9687456c2689152966b3d3c7c984d11f152cb632c8f7a961b4474268911495fb19ec3564855a136404c26890a28b4b05642d288550b9a1dd41db950325d22afe35c86049343444c7b98425221d21562d285cd02b2540c30145a58b4a18fc3388f29020203e424987750eda0edc05d92e90ea62bf435c8abe8b4b21542d287750eda05641d683b70ea63d6c3ba876d076e1d4ca8189350f7a192c8f948558b4a040459a80f9161a0eb43ba876d076e540c05d874f0d6a1ae44d08855092926862d287750eda2cb22d2d3d3168602d405d943b0b4a1bec95089a08b4b2d2c5a185a519fe02d4a8183b717164f4c3c187750f021db48f9940525aa51ac9d14b438c9e192c67f8b4296970fd42ea8b4b1bf60084a81899b23e52d2e2ea83f50c9e2d0ea8191f2961b2c3459a8b3ba7762c1259ac7750eda116424a8b2d876e5002586d3bb161527de10e93b693832ebc1c38b1c92bb2fcc1648b98926b25fc4a682c912b921563c1877b09fa2c0487383f910aa066c6d289c113ee27fc4e9931b12692afe55f854a9617444c88c84291ee52c1e5c593d3021a36f4a074b059ee64464213910e96072e445da82c917992c0627e815509e52bf632183f51bf6008457d4af78d7a2bda57dc7750eda1d3c6298af78d6a4bf216bc38705ad2afe55f84fc95eb286c23d8a2092df25bc4bc8959125a4c6c4a94af39f0645b4214916693d709144f54ad180a2013c86a47598d321d62565c03d1e9d267e181874b060d05660ac86450c7e1db43ba83b729c202d414e874f04860a5c485899f2412021405a864504f209f4179866927a6514a0acc7750eda2b440428acb02b2193c06787bd264d0566042815895c319643414acf8cb2346a565c7750eda1d345658ace94ef444c53b911895a31ae4a9a4acfa6160a0a565c7750eda36e2564c21d277121163cc884526f52b1e2968d3a85af061416b4ac18436541255fc78321ce2aee286917a95734bcc0c04ab1a2a2108c8a74aab8f061e04554c12509892a9e83985e911312a862f4866490ab1e0c3c08854953f101487c4a9d8f320f7a54cc4751a212a4e35c830a951f045416a4a778846443a53ad37724f929be1118a678f364de2532c76d0ef6283635c871291af235c9ba49ef86764b0450649e993d20e241c68b4a93d3331c1c38b8887030a340c783a30701279614683a50539278e176830893630a341ce829c93430edc3ba876d0ea6)) (q (ReplayFast.packedGroup 6 0x3a6c1fc8ee909ca121c2e88a4309fa330ca7684c115ea1c041a98f53089e148c9708c9b170a04bc29d926b1d620c3c72a4ee988c611943ba94289d37147428f877528653a4e0cd93a89d1f15742ab88711a61394643884829c23286c6d94deb89763692438c4fb09ee1f0c2ad88711bd615046a58d4d0d4234e26f5c5591b2f156c6a2487189ee15642ad8d45081611b443894351b2d21c627b88709b67118c91884e50826081457a85249b4745ec2314af58e4a1ca42d6440b95ea13dc01883fb0f86102c2ab85591a9e3b5477187331aae1c843a6879f1c22354a39bc5bb099a1cdc57e4af58aae156c6a38af518b13656118857e98b3156c69c4af590e2102c1fb807500621f0c2ac85550ab611b42208af5142635146a58d15087a1e9c380857f18b207fc573847f1a92190c91487250f092bd623686a1046215fc3d08d4c90e315742ad8d2c8c4b034423444419e4e134c76e81e71c19102e20585590ab6171c2208d448b8f156c2ab8d468883102c3e185410ab634e46a686a1087713ec6a5440b80ea00c42ac85550aae11b4205843b0c4a11042238015013e488476e8d8710e211a42e384ca90e315642aa85570eda1dd43218cf309ea353a312c43b0816185605184468b8f15dc6a744cb89da118410a44b39bce346221dc4f70875121657a89fe887712cc2888509081601d401887c307f63b7476784d11be210ec6c383f70aae13e40b8817521ce36742308b011d7a121421289fe896713dc24144858b9e1b542d644838aae34f2205c7c3081610f421dc55d0aae34c42a084f51a5634dc3508d34881715642ab8d4f0816185c2cc803108da15d427a8d94881701d401883fb1db90b562ac85571a9d09366f584ca80eb01d401883fa812715742ac80930c2a10ea03ac24d1c3e0b546ce94ff1c3e00dc3e1855b0fe61ecc2058ebd00ea3b3c2728d1480eb1fec3e087f310e615642ad867b09720034242807485ab387c12687c309063b3c16a85c689071f0c2598dba849b00c43e1842308520fec75e8d9d1c3e0b54767824d09a236ea16ad4ed09ca166c2ee84c7259a4b1c7248e9b1be2044401e82d5061e05fc755424d896221ec3fe848b1b7500c612684830c4a16fc2c9887100623c7a438c3fd2832005c6d992c7084a139477e486d88664b3c29e46258852108c2c7803107fa50640098da31ca236aa018c03107f9122e01e889c8907093431293bb0b7e11b42418e370cb215742ab886c8907164c24183fd002e010c0188d8b1bae4b1ca7f87f30f66102c2728dd08907122c2418e9290d71184a0744838aba155c32c848310e221a63fe933c8c4b09342df8f2f08da19c4747865d1a35122e2ae85570cbe3d94074848a890b03ac73c424d8c4a1f0c126855d0aae3b8c242886b10d23844241486b8b22210c43984331d86026ca79928d088e3b3c2888ee8890b373477187c3049a15742ab8f33090a21c43fe933d1c3d18963e1824d1dc63b543998e790aba155c32e886b0905171e75e85c708161ecc45b86251cf13cde2198f2e8a7b15642ab853c896315642ad867b09613ba633d8d870b2e16542ac855b0972044408b8df1008a075c01780bf02a205c46de424d9dc616bc1268ebd084a367477487fb0fee21bc46190bb1b9a3cdc23f92550b06399439a82991d6d3cde2ae85571e6d42ee2ae85571e663cde70884889e6703a473c4ee99c3e22a46ddc1751be1093670f8dbb1d9e09346f884b389a242ec259424d9b763b3c7718e1f0b5e05d46ce80371e663734774824d009a19ec2ac855b10e612c42668ed503ae335406f8ef69e6700dc33d85590ab6039c99e87f30ff621cc3e484b9001e02aa774c0370cf616bc022824d0b2e16542ac855b108621cc21984b91d86044471dc09b005d384632e8e789b77164c2c784e5083e007c96347c38f86384479947c39dd21f0ca598dba9c234b9c9628e110aba155c79b86590b62120c43887fd1b6a38ea3e1d2e70aba155c95e92e710e21f0c74b80eb00f110ce2ae85590c2210ca95ed2bd0909102e2ae855b08154b9e77494191b7610a49a38f32896715642ad811709654b3e4218894a58b4c8c7744e17824200ba436cd1b1a22385c68c448b891621b43fb52bd81d63a5a343c68705b14a7e3d183e28873184421c529590961ff4a7f5289a0e6504c271507b844641ea265c4cb1a3211dc688527faa0e48c2936c3cb0da61e12930c251058549263228c5680ab029402a523d82aa23cc99352398922033c33b91f380d247ca914c5f90be616b290ac6d10e25483e3d586430afe07f423451f7a3ee09ba8fecf5f20ca427a8f9c5dd0839477e2cc85910c0947660c2942f278d0c861908676a3930074069826d0ced1a4634a86910f09468636a87850d2a13ca84dc4cd2135467e0699234a2e74b0c2e8940f00d219da896c5d304d944963c48719278e483c39d50ed8d161a243c250d584e64c0254ac21f0f2a2a541ef50338f4a49ba064c0c92699407e11680810172307280ec7ab092649ba53ac799044611ec53a46cd8d9e1b342d64ffd88fe1e64448931127dd3f1e3ce86b926313cd610f8f349f3b08d43d7928a9eb70d4c1a786069ea70d1c92c47038be21c0c3ea4f35a6e603ca794c6d31ed92a761668a9c9c8b123470bc6431c071eac33a44f18f2e13c26f2c5ff05052e6e21f846a950f) (q (ReplayFast.packedGroup 6 0x17242f6481b842207fc08580a702ea02423e2c1d50552398a3b2c70726c11ba619e9258889b18f48bc423d96323ed40d88fd483432dac6a185391a7900260048e3280a719cc8fd4011847a02343d840098abe15943748765002235940048efb1e9636c40b985b50abe1594214844d0342120423c8d30801300446b286e900123d8c785855f0aca3cac0298765892a3c5a029c85700a516062b18565081511360048ed71ec63c2c2c085ed116e22f43d987fd049653fc0008db11e963bec45c844d1ca63c5a374c8d900233b5c99b80098eca36c42b085651dae00247988f0a80131d946d88ed7001216eca5d8f2c8013376404787651b623b5c7a58efb07da00ec11c824b0ff6206c374801100ae1f1400494b31ac9206ea5980068f8b1ba4a6247af8e0e2c023b2c7651e1637e476b47658f5e3cb42dd8dd9011e0fbc3b2803b0472092c3f98ed70f621ba470594d7000d1ebe6ec803b04723a2c07287af1df60fb481e8d650b7a206c785808f1dae02ac3b287c50f621ba40f38e0a90373d0c73581e90b723caa3d7ced70b82363a3b2c5630aca013c0288e568ebb16ec6f18afc8dd3045c08a8e9f1b8a3c722e3c11709a215f633d84b68aab16d4a7f93e51fa1148e3d6866e8a0b318c06d91f289df14e410e9344899713c49408a9c84570644115854303c1130629788ee897314c428244b3911a220221dc21d26d1102e2e8841884a71e846ca403184a613dc2ad855d006234b216cc19913fd0b5601f8e3a84a715742ab80311a6107bea18873a806300c416c870505aa07bc3b6855b0aae11b46a3825309ca11a4068840b0d7e1e7c259440b8ab6155c16a8d4704a6139401885c11935094e2ab82d508da00c416c876b0ed21db40f782530ab6351c69e8a1b143a1dc4241840b087a05542308e3f082634642d685bd09de05ec47990e71bce06442aa42d584a60b642ba857d0f421eac3d381ef0ed200c427b86bf0b7a156c6a58d491a720b546b981911c1e527c25c42d58ab6353429d8f270bd23452129c2d50ab2156c27b8d4483df1304018869d05b21a3c21d87a70f421ebc27b876b0eca15640f7875d0ab635c467e8d6f0996094c2ad855919fa0ccc19a939d1931132e2ac855b070a0e341c48b8324063302260c557098210ee26582d90ed200c4346843b1c1e148410182050ee2155c69e87051c7e346429185558f3e3492291c5a90b4e164c2cd86011bce23cc27744cb85b21da4018868d0876383c3d387a10f5e13dc3b2855b1a7235346a58b6d19be295c6338c888877156c2ab843b1a8e15d416c448388c621c4918443b85b200c4346876d0ed21dac2aa846d081621c491885110e8a1dc42ba843b0aa5102e20584688877089426542d988760b6424144b9876a0782220caf50b5a10f4291443b89ee316416cc46d0b8e365416c85c7088215642ad85411a890b662ad82d90882353216cc5c7088211b43748e4b1ae600c421d86e114861afc344868d0d1619e46b185590aaa156c43a878503aa36246c08119097221ec40d82d905b60c3c1c58d8305fa361252bc335268521d632184410ab635243c1803108761b8452186bf0d1615546798e3f1a2a295c43a4a43806216f42e0858f0882156c68a84ef29d6290a6b9c55b16d9330e0cd872d06fd10ee21d85c78882171a21dc4410ab610ea5c2c5d129d51ba62ac8d97088311045c244ef99863b72220c4f70dd211b42208d7309de118c21e83f70db208442aa803121da00c42ab8e3f143616b464dc5bd193513be3b984ef10e135ce06882110416155423687851ae60fd420980310aae11b450d8af50b7a19b42594d7389e614542314c9b94863462374c44101a213dc32185570965110627b8b85193613ac22080311c7e1ba46928191044a361c8734d258aae355c5b885530a763b52374c5550e42361c3c24441970a13dc64d84e50aae11b43ba864308be1ba474d84411a31330e2148d9c993700c42ab846d08ca11a468c8e3f14ae1c1c5214b8589ee0b5257cc5bd0d7d295e018864308be4c2c521cedd08463af243ac0310d1a1a3c33c88750cb210a477194bb1b6d21d62ac855b1e1a3a8478f8119097221d442c8f3693ff06540174871840a118429247c3a81a0f6a018c557006221c4260c5591a9d121623184650ef6102e10584f280eb081429240319d1e102c43880750982190c1fc80310aae171c2428dea8983156c2ab846d08c613946a3407580ea3a3c438840b0062155c23685c71b460fd426092311b66081452b869b8e421492260c8710aae346420587750dd211b47478e9b0c8621c4220c55302b2379a03ace8f1ca221c4205803103de156c2ab846d09823a4c03a8a45148613f46928cc306a611043bd87750c96190c6d286e90a4a35cc34d8b850406081423f82d308ca2be493594eb025e4c1a220d23108c6081406c8525083e1dcc3b485d10e2501d620584c108da00c44388e8f0aae368c1fa8e11006221c47288e8f0f8611b403a840b088213043ba86e91cb1130623687c3006201d420588711ca23a3c22087310aae0fe426084e50976118ca3a86431b4a27fc490847f14a113062ad855708da3494260846328ea190c57c847f1ae513062ab855b09fa131c8848c9b06a6121c26085d11d423acc1878e5a898313f41a994ed0982113c2a9444183de156c2ab937d0882) (ReplayFast.packedGroup 6 0x193c7734efb880a1d6c39e4ee787ea0fdc06d846a93c7241c163894c8f5f3bec508893f0f5e3b6c73482051e3a3b9a3d7c7af09f2278a78ec3f507ee190c23549e38b4e165435f83f507f230640168225028607840c789e28f5f1e7c3a987750eaa4fdc33783f507f21eba78bc64308c53c2e3b98b009df728441c9893e9dcf0fcc1fa83f91432282c7738a1487270e4c50589f51df63bf627b8a149df73b6c50c83f307ea0fe4773c4a31dc310148ba4edd89ee28c276dc191287d3b5e8c88f8d084e45da769c2ed06093b0606d91f49cd308940a181e0911b0b74446434386860f8a445c58f0b3617cc2f747178e2e39a43c486a111164a8a75dc18b027e0782759c69509853ac69dd932303bd3a7e7588bda9bf7198ca1e4c6d913e209489d4b19844a51823c3c50524690d0611787ad06824a2a215c225238d108629d8b7087232c6463684211bf625f48f984f900da100c1c8867308da48e4246932b0bc22f6c5e18bdf15021e4c215439180be0fd458c8c6d12fa52a421085051bf6198c70193511d3e021c01f879f0f5a1eac3c3939109f201b420183910bc20a941c28bdb1d662eac5db8bdf17aa1c6411189d4885708842154eb395162f44110847d08552f061c489d488432c646368dfb09f225f402f943d262a4ac420e8087051a163c2cd801700823acc3cf817f08421afc8564ba7974e2f0431d8b109d6719cc27b84969bf7121ca1e85e298db0e442e894eb09f2181a1c8cb1900be0fd41c8943d01b64d3c12084870bba198c6f58e03067a3a7c9ce8087007e010c1488c6d1fe20a921c8cb191e96017c2f1841d23e637ec75982bf040a07f40678391067a10821c8c28d079a4d6402084f9002e166c2c782ed02fe0c0c1c883069d373a6c5ee49999bce2f0a2d5c5ab13313a7e1e6822d0102439c0bf80a11d3e4e72759d43d1bf60b0a28ac7850a2a3aca75ac2fd0549179e10a8e8f06f2179c4464eb38d2213225c8cbb5058e2e4258cce5716323aa67548a8097332a145cc82c717752e361638b8c9d632c548548be09c07176436e94ea98d31e5c2f4842a9633395c5c18b191d66017c1fa8c6909224cec667841d176e166c3d685ee98d33acc3384b199d6631a458c897d0926380a634c3cf1d622e0c759840312fa19d4236849117b6088c3cd8bd317263fec6344eb1879e2e0c7588eb30f3e1e1c1e7867108da124499d840117b6088c02f841d0b36178c631840302ea05fc272857118ca2f4c35f889f180a218464c8c6918813ace75883f50c0e17447b091df12fa53ac30280d11c2212442cb86730ee23acc91e92869d670344116810a9d633ac475a43738c3a0dcc14b4eb19d6612447584eb39d6a1e944be8eb30ce93ad626d8b829d67174427c94ea9d6313e42f1497d8c8631224a5c97d12960b244ac4ea9976e0b1c5c94ea1a82246ba74fc127005d395672a83e69d372edc1668a80884350f4632947908420b0c2ec94229d330ed40f24e8f864a4172745d43d287618ac15f4b5596aa42842d8909e9cef1ac435b85ac9ce739cc32f8ff49ce7461432e91969cd750f43154e63859a2ee272dc3cd01a6028c10a4e598f463f32682cd0515d9395e1a58e529bb316846ec4e5583fa0b0a729c3a9292939466b183029c970344065844498db0fd412085dd18da198a71dc645016138ce1528099053931b663685ac9c3b190ca3c4e1783520ff2708c0d10c8612449184e0b818e39cca2284f09bf31e7c9954deb82a6403a6f1c6dd2195376614892448a1f186c28784469b97114c8f94dc580aa4d3c2214db3813e115c2214db18b36164c3004da38a2207142a54817902e114c9108013002a53bc20e4d9ba52a23726cbc7b311b9363e28484c89b1309641614d878e0e2c326c2c6d31ea5360e29b88fa99a31b0c668435586aa52520ddc185071606ea6c0c643082a11a26b9d49d03b935c62b193f09adf166c2c986049a8b0ec49f441ed8d260bb207ac0411c2d03be07781ed01e929e63c88839107623944688a790df134c6101837e9a5b0e1c9bd818528b134963d683e29a1f1c9c925434d87624a7a119c233069933f63d68f889983303c466867491330b2c31c879709e2120444c4c9b8a16130a64ccb4320751d663ac8c188d0f27644eb802e823304643434c3b8ef630ec1974c5b8bfe19c262cc4710c6e218a5c1cbb71633316c5ee4afd8b3e165c3004a438d4247a250dc6a122c527fe2cc85910c0123661218d0e917b0f343d586450f0922e61e5815720b62236369832c8f8b0b7c1944739a7fa07722f7d2fd0cdd0e4e246941c8513223439c8091053a0bec7708e1d0b721ce414e888d01220e4c74c8e630c2639dc3e281d51d520c3c12487f3060220140878ee70512003c2f7488da6921ce670e8e770e72372c44680e51b3622e41e683c92a0e3b04770861103aa4cf445b87f30cb61ffc4218edb080e1f5475d844b1ec122e61e683c92a0e3b0477087391b96184473b888d0596387445bc5b92a964cf2446c7391b960f341e495071d823b8470e8871a67a00ec7b487fa8e733b841e683c92a0e3b0430880a705323ad470e80910e7221c2440c03700e51ce673b8ee10b7209243fb88c307920f1c778862d05921ce476981d7169e21d61c58ca290e3387414c8eb51dc216e412487f711860f341e495071d821844a8e862c90af)))) (q (q (ReplayFast.packedGroup 6 0x287427b8a1114561a841aa85730d350d562d385950d7e0fcc8ca422987ea0fe41148c190ace13f2114ca2b090a284411485350ad2228c47281a706aa26b436290bb24850d565158485142208a429a8569114623944da86c524860ccc19a8687072a5252114c6f51456121450883f907ee069c4e88e93149e14a42b488a311ca1f742b383f506aa08a44de4355866a1a1c4c1839506a91bd651586f5142122c60d383f707f2271c7498a188e2f15cc8ca469b942228ac37a8a11090a169c2ca86bf07f24744260c69b2409121650881a707ee0fe42608a2b0dea11b42d385950d7e0fcc1fa83f707f245fc8c78a190946282c2428a148deb1a84516469b834e0fdc1fc84c19d26271a25cc723074a4ba221dc6c5066a1bd21f3c3f3222d0eb60ac86728453306427e41a794560f9c3c487190b4e16540d386bf07820fd41fc843b04523b6c5088a190d4215641d68c19142a1b0c68084c1111e20cc2b9857511ca296c45986f1144a18c42f0866c875b28441f3843b045228ac76d8a19136a1b141d68efc845308a449f443b943a0f9c5158a1113b20f6e38c822317810eb676684b3098108a60d38a2b07b60eb41f387190716286450882290e2e3bf21f3c1a714590eb60d383ad0e3228b21edca2d0a7628421d6c3db07ea0fdc1fc83e7075a1b043b9877b0a4a1474102852708d615cc33981a7145628b45088a0b144a1e24350855d1ea64afa1f3c3f707f21da42ba851c875b0f6c0d383c114560fd41fb83f9087650fc29285270eea12e411a8ffb075a28b45088a0b0f121a842ae91250e760a1446d9371131e18f41f388b51832480a25cc527030a169c2ca81a70d7e28ac1f983f9145a284448b878907161a8410c81ef11ee04bc586857301d2462221dc5a70b2a069c35f8a2b07e610ec5168a110a761a848ca443b87ea0fe410184f3040e158429385130f0a18c41f3c1a7145628b45088a150f121a842ad93e687b7069c1fa83f91e150eb61c2838707ce1a1a114ca2b143a28b4508821d13a9069e52a84b90452069c293869b03060fe44a38f2b06b628ac01485a31a8a029c1d686870f2a086c1c387e708761f844bd883711620f6c07f833513723cc41db951a9a8b12e4114869b040a07e479585950b3a0fd41fc810b020a2c04042876b0ef61814337905c94ab08a41fc8947127d22c604293d2897300a4114801b07f2251c05f94e084530f0451588b11432156438d8229097231cc6a28a549e671b0c94988ee9a8b284429883f507f227d427b8a15094610142b991a698e711b42498a2513ea3d4c52d888710ce41a477e4a558972112c11488b10727284449f85470726126225cc22908da286438d855911620f0451583f507f212e45058ee71496263c51289f5122e18e416587910bd2295491744b9891e282a114c8b10f423654014835b11624e1c50c8a2b0b46149c25c8a11144a24fca048297131e31cc114868698e7086c1c38efd06d31e540c4871b0ab20f0436188ef112620cc41f882f11660f741558368897328444589387127e22c450c8a2b0e3615641e084b914b50eb6014801b075a02fa52dc79107ea0fe47a988b314ab1b0c3628a5b142912e64198fb5097122c650c8a1d14aa22c44ec42298052006c1d68d45076208a405f82a091633ccc38d85590f3e0f0451583f507f228446398a15183222c44da4f338a522842458c6c50f2640c4451889f11ca22c483f86311e653b3625184e094ab29541e08a2b07ea0fe48388a11143a28947a98a19122e31cc2ab85290e364abc7668a14a4071b144da5071a406282c2ae8a55078228ac1fa83f9142228745128f53143231cc29484750e3628548388ecd9832227c76689b4a4070fd41fc8ffb0ef62c02785cf0b07ee0fe429286e30a3947d63cf91e982b219ba8e3c6430cdd46be237847b147145ee71d866e9ff70fd41fb8ffa99731e4465c5179858e245a8b1c39d22770b7418143e1810a4712117c687045e0f841d48686a197021458250bb866a276285ac085260d42b61a79512873f0e7c9de4a418ab615645204fd5818e03147ea4a498f56124c33947dd8f260fd41fc86f50fba1b1452450a1932e0b24529505d87ea0fdc82dc495093e3fee068846a9feb1e6416486649fe318dc31c8fd5946a3b9c4cb4fd1859a27627e6c14328c5061e10d81870371268ea2b8366903308243c2432b8da60caa08cc30f0232206491289a29a4b0ea46924fb59e5613dc9024239847200ec04793d88fe308e42dc86110fe2092a7c4c4db0d0d3da601b85b92a96092a757c78d1d5d0f8e1c283d10d0e1ea41f14f6192ea10144b64d3185ba0cac19487731a613d4e31c8637131e3b9c50549a38b96268a79bc7730e9d269610f830d0046167413794a5134a0b1c44883df00da4eca4d2c9ab134a1e7c83f8f338bc219ba798c34504b209e2524c9bd1832292234dc3f707f21a6a796c3f507ee3c5a525c3f507ee190c24684629293123ca3a49419282292c4a44f2b8a82069a343c02d004600a400d86869e3b0c8c13649d99cae276276ec0a7037525de2ab855b0aba3b7451a495592aa3a4c4bb4a5b983226d22b4c7930ad129663d690b494ab296452a879714b529663c8879314a5292e52c852d149d069e1fb83f9034d250e1d882a4928325042998539149525064a1852b12813b6e2a18eda9dcf) (ReplayFast.packedGroup 6 0x13e41f3899488df033c225801b0ca605240d3859507e616741fa8495264e02141a98603156225821f3c405229d0f9600d814914ea27d2156c2ad08dd0f8e4fa801b08f611fc1f28922855b05240d383f307ea01b46e0871122a1008e213914e80370f8c00d81a706a2008c1f38a0504f60a0c9048ee7055a49221fcc7a526550f9e1f181a700360d44011827b24123b9c141814907ea0fcc55882ad810a138a014c90907cd008e0d383e30bfe28fc1f981a707c60d440a483f922a60fd48a7870722b63aac00d85ff13760f0c50280230052168c2ce83f71932133427c84fb02ea050c5238a4d14a63dfc4a2814d080a3a4c212821d147227342b58ee7030a227c4ce826f052e1eec86e82ad21c9140e9c8820511e9138e34d8496898313ec500446f8292069c1f983f51b821c447bf43e38046006c2ce826d12fe2544260890712c20f8c23684731e5a25b21f1c1a707c61a6c237897a87c725840d384f90d36136c4ba897b0d0e3bec1f1896c89834c544a6896107ea26fc4b6863d034e13e427d897526fe25ea242c63d26fd11be7c483e782920d1a1f1c3f71dce38444f143478f3631ea00dc9d907ce069c27d8485140227e400d81a7068e054c4ec888d089e270c49b838707c5006e0d3848513f213ec50083f507f230644fd8d8508de4c7432286d3068e44240a989d904a20b4c1e5814900460fcc00d817b02ea021c64c9365019e1c1c25685e7098112160d38d8508de4c74773834707ea0fe460c814907e60fd47b0914e88df069c88483470da6121417c81a7068e054c85a89f502920fd41f981a70bfe0d1c558846d0da644246c289d9079e13ec79490f713c23e541c28251090a12b43d2828302f60a740d386d30796008c01485a3052e0ddc747867f0f090f9e50281a7068e0fd41fc8c1907ce05241f983f9149a454a1f3c1a707ee0fe474989cd09f6294c1f3838507120e1c52e8fc712890f9e0a483f507ee3e547cd846d235e149c77443e382924faa1c9c14907e60fe48a9422f8d963b320a4c3e30726069c1fc84f913b205244fa83f307ea0fdc3cd83e708de2c1411789a10bc211b453688a511a2138c7fd80d125c618c43328a3f149a2514749931b1399138e0a489f507e60fd423789a10726069c26fc4fb093d11be1f38ee70726069c0a4859507e616741fc817508de17843018707010a2c3451f891d1132264a237c46f010a25a2237c9f5034e13ec0a483f307ea29dc1c9849e87cf27643cd8393034e13ec27c814913ea0fcc1fa91af14da229446883e7148e28c431b86650bc229dc5828975010a12721f3c1a7029227d41f983f507f20f9c517846f134229dc0ba8d8688df0e4c7e981a687cf05244fa8393235e069c27d83f5080a125488f4393834e13ec1fc84f9029227d41f983f507263cb44d08a7702ea1c1c5868a3d145e28ec202846f223d0e4e2368393034e13ec24b8ee713b20f8c3cd8a6d114a48744ec814913ea069c1f983f5122e263c448806d160a17fc4b443e3834e13ec50e4393834e13ec50e839308da069c4ec814913ea0fcc1fa822314ce0e141f180bb01fe2c143838971034e13ec1f385530a961c8446043e7829227d43d7853707cd0f8e23689d9044605245338385045a069c27d89f5066600a42d183f307ea0fdc1fc83e3160a3ecc60e870705420a5c2278e930972154c4a083e687c727643cd8a6d1146213c111814914ce0e141fa89bf034e0fe427c89f507e601b40ba83e30bc21c1c5868a2f26b628ea1f1c1a70f4a13ec1f191e916b50f8e0a489f507e6445c11e87ae8727069c2ff814913ea0fcc1fa90ca845f05241f983f9222907c60428ee720190526199822f0a0627d41c987dd1dce25dc1ea83d30666069c1f183f707f225b427c84fb08e6031c7b0897512f625c43ad8efb0ae2254444f86d310c211443b1876109c6137c0f884a302922552281c503122d0e4e1c9869b89f6069a1c9c7dd1dce140c1ea83d313ea069c1c991fb0d363f4451c84f91e521bd234dcee713ea47ec0d3891b1246249c27c8f2920e6247c34d890c87271f7477385030726069a3eec98f22f2140e28189688deb26ec5299407148d1a6ea09873c8a0702141e781a70a0647142ff91f88a07069c27d83331dce033c9938de5092913064e18223034e4d9414284c1140e502435c88c10e4211b442489fc8983088c855838918d912163d285ff0e250f961fa83f708da11c423d9475146908a631c8228874f1e7450643958eea1d421c9c645092e315a1aac3f507ee2522064c2c7019108a612882b4834f0d540d383f507ee0fe41c98229034e271c11380bb1f9908a61aa82290e62069c51583eb07ea0fe41ca84fd160230643bd89c7120a28744fa8917136a0e9c3c9847d14e6393c45188a51156263c4b483e511ca487441f814b0d0e2694512439586aa069c1fa83f707f20e4e4e38e930a960e4c0aa84f30ed608a40d389c70e4654421c9c4fd06ab13dc1f983f507f228541c9835514163b844fa435586aa0e4c1fa83f7149651d4512891713ea28ac1fc85e908fe381c8e6435594560fcc1fc83550726282c5258a251c0e27d42f4918c86ab0d541c9c4c114210d564fa8355080a28521aac44b04523cac5208a2b07ea0fdc1fc919d1de615cc8d38a11116214c42818c73072508a65168229142214bc45842298452)) (q (ReplayFast.packedGroup 6 0x81c14e82850c56187414a881903da067436084e7060a147434e8527133a26942b48810934b33bc6758b5125f233b24cecc2f164e30ac97c8c30902318f4a7445699022229c671856916ba15aa4cdc9f711ce14b4674926519c1265e64995051abd26563ca835f066a1b140f549938cde26463bd876d0e25263e2d688ed0c0126361dd81e4931717546bd44b3896608ba00dc01b1ced222e00d888a9307006ca20497f8036266a4bdc01b1bb103d600d80f485ab006c16a4441803611024bbc01b15e917be00d85ee85b3006c16c473980361ce24bac01b1a5125c600d93fc828f006c0a3496d8036317a4b4c01b18ed1b3600d86cc92c3006c6b5495980364eb24aac01b18e9254600d8bae929b006c57b494980362bea4a3c01b13dd242e00d890a928b006c99c494180364d7a49fc01b27a924de00d8da491e7006c4794935803650da497c01b291524a600d8eec924f006ca46492580363ae2491c01b28ed248600d93be923f006c95d491d80364e8a48dc01b23dd246600d92fc922f006c922475780361d5a48ac01b2549244e00d9290921b006c90c49098036485a483c01b243500be00d802e8b5b006c2d649038bd2525a47ec62b1b8a31348cf47cb8e66160a3e3c9030e661f1c3e588cb11921ab42c588fc86570914120833f06552416122824111eb0cf497d4819840e20622cbc5970b3e1812473c21d1d5d0d2610f83488b3b1e3c2ce48d98c723fd245ec3a527ad22ee3c88cd08997088c26548b58132514a446c33f11190d0e3d483428d2b1a5464d48b381b23602458c6451b11224e10f8a9c90ff157c45e47c582ae1f120cac48d241d01ee0ca807a8fbb0e846044031806238023ddc0311d911ebe0188da88ec300c478c475b80623c523a8c0311c551bd60188dd48d3700c478d468780623c1233fc0311e2519960188eee8bcf006c153802b263d16a611089288b4f1e5491144e38f1e470a23ac789205d1026346840886c3062ca01435f8f2a41fa1aec0d124610d2616383de862b1e849ed42b5a6de4a6415a402b931a09041218f5100550c4e97d894e80570c4c4c684e30056169c24d4313931a0c4c18a86fb08ea0d7c23b85a712490c564c683150df6245218ac315131a090412194a9057a1db40fe834927f225621a4c98d062a52a43bd939b0eda0d249d389ae86932634189831506ba0d241a78243048252a43ba87810eda4ac41e68597094a274c6798efb09f227721a4d4a90486090415e81fd06910d76a54824304820af40fe876d09c6276c9d2896a862b0c4c110898d06c20b34533898d062a0d841668245048643c41ae90e086c3169c5104315931a0c4c18a82450482090ca5492b1057a1dd499889ca86bf138c1208243256228da18ac221059a299c121838505390c4e015898d09c628cc4bc85a714a218dc2ae82450482090c37d94a9057a248423a877b0eda1dd4060820503fa4e6c1c189b713920c4c9d289de86270f0c122824104860b343cc821f21e2438486b835f06c20c4c18a93248b4f090412192b08b470ee473444758056263427185a308ea24822d1c02b131a138c2408479146511d623a89188b3b0e2468644e381b6193c46c402b931a090412186fb295250f495882bd0056167427182e88b3b07f43b6944a8b2b165c120859f0c061c4413c402b931a09040138e8b131a1beca548241287a090c95882bd03fa1db4015944a896712cc477402b931a1beca548241287a090c15e80c10ef64e6c10287750a4e09141218383141224ec4e28915136615740c28219005613dc509402b848a090c1c189c50782283c2d4802b09b2053496387eb0a4a224c4778a1689c7090ca8b44c188fa31f2253c7210ea11276122824307424c12237c01b045a11bc03e94372746505a237c01b02124c9c06693a288a30eec9774217843a085a1fbc40510c221fc22887631f7502b63c980ac87eb006c85a814f02a24e8c9d843f3803602145d743eb8ba609d496c43e789ca121a1f2c0d129a50f8e37f87050f090e4e04d939686ab121c7019258855b191461d423d8086021a119c01b0e4e1cac91441f1847a3f620d3c21d0436086456641498a4a147c390855281e32fa458b8bb921522fba038cbeb1cc62a0a016c799117500a67c1842722d9006e0d384fb0052276400d8071005a194c85081f112f501c601481a70982069c27d8071005228d40a481a707ea13e41a98a9f148901c6016802906aa2872016c9d90052006c0d3802d059a13ec491402d8052069c260802d1dce006c4ec87990052052434d8923146a087c6d68a9c805b006c4ec8799005205240d383eb07e60fd434d83e31fe228044cb89230c123f5410f8a9d1e6a20f441a883b00e225ec3e8929711a20d4407888e70cca13e41c9808d20ca291451e84a718a900a60d38f89005a159c1f1801b0ca605240d383f307ea0f947ca8029059a0e147738913120e12741a882ad15621c1c7c3402d834e00b41198686805b159c1f1814907ca3e541f383f71dce00b4042896c87ef0e1400d82c907ea0fdc4c894751ff603440ac89ab18a60e34971892e87cf159c1f383e4805b05242b383e31f2a0e1400d86530b2a0fcc2ce83f5005a180c8338960805b069c2d3802d06a20a0c13c89b10e0e096476943e780360b241e7846f0036194c0a481a707e60fd449a898b06a2) (q (ReplayFast.packedGroup 6 0x140487f41bf8c2206fa457d2591b0a173c30241bd803e008400e85f3037921666c286050b9e1ba22c6c0c70b890de61bc82968afb13ec3034233879208cc1044501a1f643f42db861107de140433d88af0b1a21643dc857c93eb0e749c649ef832e064c0174945808a05840b6863b128a02fc0e0805a93c729dc6248b0a93c319c499b94b30211277e58389a093bb124491d415782ae04b24ecc47d068d27560fe93ae93a70f2c0a98200939b1e942ff932a936f17447fb499d879a0554112867521ce06040418970931f04f40a285e6931708b406782008e5318946634075887a1ca403a846a92c30cf42274945803218ec0228921017d1e1e104800718b917162ae83c30b89078e29d81e280cb019403082008baf175c3c38c62922b413c82684cd20a523b6050820091731c641c584ee8fdf0cec4a247c3888a110c30d85208f631afc3c286890d1619a433582088f0b33c435f47818b720922003c00713391df6003898a8eef001c4c743e3800e0f8a3b7c0071cb51d5e0038ea08a2b001c28a46fd800e2c62317c0070c5d141e003850683db001c0f64693800e22e2348c00715511a0e00391a08ceb001c4b04321800e0c8231dc0072821188e00386908b03001c8764565800e36e22b1c00723ed158600393588abf001c9364529800e38ba21ac007086912be0038692895b001ca304125800e0492254c00727d9016e003805a8893001c476441d800e4b521f8c0070ead0ee60038914842b001c37e4213800e49e208dc0070235082600387848403001c10a41e38f1246da039c21b070e1f0c98940538f3e17fc35c8f37074d003e003899d0839002632e8f68800b003c00280aa800f002400380730ede157c2b1877d09fa52cc8524009800e078c00487770abe15842b280530412080424a8449076a18ea100c17500e5014e3c0876f0ce63b2c77280530cba39ea029cecb0aca01cc7a58ebf00a61a0c76240539ec63b2c3c082130ede157c10085650216014a107c59b0b26180a003c5291eaa001c6e78f631d8a01cc3c0876f0aca35947a58ee51d7e0824765866d15c108262578072800f3d541078529000e00e4104420f811e02344db42098fde3d54768811700e63d2c75f8529095a015c6b2823b07e21ec43f9848b1c4101ce039833303c60024107855f0ac2113c2a5407393b201cc4ea8de080e701cc09781e30012157c10082090ac215242a583b903b905ce42187c91186188a039c07303c6002472f8d9e80e712a40f180091cbe3b2c4ec89d503c6002472f8d6502e627642af856502ee274c71094ff0ff61f0403980df092d12a623687810ede157c2b284a90b0219d48fd458188da078c0048e5f0b02367c7108ebf00a2273473d80eb24e512a623684a893b71fd43db954093b30804107932913b11f5e01b87d693b337b44ec94d71d5927660f18009000e372472f8eac8893078c00487770ede157c10082090ac2112231dc8c10a9d085e31d821693ab157c2b1871109f9274e6f980351b3d27462e98602939b3b2c2128d9e8afb10e4007857c939716ec6ee49c9806e1d724dbcec51e86399a356c2490ff21fdc46588c30d5a162c95445a38bd22c7a297c9b716cd14a6383930283c7149c10481e30b4614a2295c01d010d14a62af85610a52353c6ab852f1a7914a629585350a523542295cd430a5634ea4e3c9c51aae353c2998b70938b27145bb852b16dd271629685391aa1078e2b081e31387270c29b8ac693872dbc2948b6a82e7013c028817283c7157c5b8855f03c634f24dfc3c90abe1e84391898a937b0cf419749bb87fa0fec009925c8c7b031c31e82c7056526e6a7389190ce526de5a28b4c936b247c4c144e18d9613824d9c17f21ed26be35d86b30b59009e3cf890b0ce500665fe802700320ed405f82e8935b0914120834525f526ae20f8dc0862709141208312934b0edc5fe499d80ce37da4cdc19b0e5a0e7496b4997888e186c3a94813844a4b840ee481181b200ba3f1c3a1052a37bc2d647df817a02dc4834621a0aa4b2a2b4cc6308ce47ca11ec05f047912de08b84b68557167c2e985d100d600ba0dec5f9046625dc0ce41b5836a02149e986690cd607e41f285f50bf609cc02281c1023a025c102820305f62ff414e802f00d610640de84eb103106f64bb8379033906d60228097023a02149e993370cd219ac24981f907ca17fc2fa85fb0bc233f49ae802f04f209448f9825f04b606d20dbc7210e9d06d623681c1023a025c10482070406060c09780a709fa46842d68569036e155c3cd82232786228c44f88a111ca4a5c43087e111b606f41c28299076e0e7453781b50aa606744bb88190c421b0421787df055614d45bb42aba1d60aac59c8b2509c62cda155c861110a0aac5bf94ad16911f7e597888516f106f623681c1023a08241038183025e029c14e89a5050a187434e86bf10321d4c36085270de248fc59b881116f906de0e0811d0412081c0c1812f014e267414e89a5050a187414a86bf0ea6149c0de8c0d036e2dec5c38b3306be204440988ea836f086c1c381b7198a1f8c472835e837b266c10d81bd132e1f7c94b8811188526761c2899c934b0a74182829503d9267664589951aa9266e5c38995168115a623681c10306029c2b48385076e0c042a98ce313362d3a2b4c4fd08da070408e80970412) (ReplayFast.packedGroup 6 0x165c2a88c49140e0ffc45a84dc960f0d84a4d8527046a124c6dc80bb014e2e8c4f08b110e2205fc2fa8a4b160e292471d89a11a3a32cc5af8cc726c633225d1d47d06c240746dc80b516421c448ef8297053a36e41b08b210e2213dc2f080bb06660e1458a8bdf176e086ca828dd30d862e8a590c3611623124c338407b80f615424f5c9eb071a0e1c5d94b0f96422c3c5884dc993d200a468c4db986c2124c0bf810886c30d3c1b08bda996b1d540db854a86c30d3c1b04c1ba4c600749fa4b51814e2d445224b318b4218746248208947b0e1c65a49f58a6a33a21b0c56706c21e7c51e80bb016a02e44fa8bfd23ea2dec1d08b31262a2944980912d0b7a007c0db819c96632dec8ef8567074224423f3cc1b0fce2cc25bdcbfd12d21c249744a3d854a27d61db8360938b0edc35c91f512d24ba21f2ccb31a26332468e83db1a3d0d861f280bb06c24ab41998a3c87cb0a941b0c36113ea029c05d933707ca11b407c83850666296417d80910a0e3e540c18cd113ee2c421f2c36113ea0d4c2cb817f045a0f948ef928d0176159c2378c79121e27141c2833314b22dea4fac17f045a0d841a991df273e307406589f49b5b028414b4da999462d3c1c58ce886c325941b043979e020c221b0c22d02fe0f941a9856702ee0d841fd83fd277626ec14f85931952219400b8f3b072e2c0431592770991367e8ca918b122933462b38d9e947b159c64c4361948a19c40b58361164e060c2b380bb08da0ccc6688a3d255a326251ec0a706660e147ca89f706962c421cbc3b514790d86116817f273e19c4236817706660a9414f804b070a0a144938f9506c22edc5f0839715e936966388c2719be33242268cda9b3f068429a853716ed2d6e31f870e947b2d6c97744a592da082200dc5ff094a1e7c5228865111628f4224801a9b13040c07d820095532aa41044d878f4a222a1d0c79f07421c8c974875305e610dc0cd854a9b0337ac1168065131609aa63bc25103aa08b49e98c7696fb1e7c3a9438396fa09141c144438146110a6bec06504d5142e28585489af70e347ca4d7192d21c1c9744d6b8bc650645584d6588463e5a6afc4d122d135463ca83d89a8b051409e802e9a7704942644d29884a425a680c9d3014624d2508c63f0c82284220ec1d508392f263be8b328fe30fbc3f84bc797522e745e48bc709662f120cbc05d271652bc2cd841d13a6065c16c802f03261cba679cbd1179614e458941978332065c397461585b21852678c2ed060533be66e8a6f1a7933b616e91ec9387270c6a78d3d0a622dc2675cbdb19a32c5429b8bd4998f1e5416b4cc58b021afa36cc6d90bbd326e963852499333a7c5db415785be055a649cbfd00361d3a641d1511efe10a48ab4c7b8b1e166c35f4c77931644da63ac907121a3122639c77b24b131b65da8a6f17950cae19f832b18ad317e5da83471795315e3d2888b10ca19bc389863f135d31565cf8bdb17a62e4c2428bd698a72f6c5378bb69433001c50c82008d0706dc2a9451982a60f2c36e8c190d0608240948518989b0f2c63384fd0dba319410491f30a33080c2798519099131262e786de987708b41099306986338f45864c2fa3e6268234bc697060930ae6938c8315822d921d6c79f07592d5e2dc8b56981b1b5c1964c09966a10948be904b09a245d25bfc17516fd2f06a268676975f0a6415f4b878f264bd4a424b7f82ee09e252dca5b04f12df62d69393124d2dee7cd8bb696f34c04a444b67819a032c10947898f261e246be4b5d813611aa5a8d3370121296e2e985628e4f021411693a1019603349ae93b1042705144a040fd879208241098726816703dc07e803f125e02cc52d472d8e5a402a5a4c79f0cdd2d1631192c693271e944c94b3783fe08440824b33800e107a597cb270c760672113c22703bd295e20e85628e931b1452b47438e861d22593c10101f20802403c5b5100d2c960fe898f24652c7e36b8208963301841364a31803a28c257dc00708352bde3ce855e8d9b1914153802b079a1e94366820895eb2c544c48baa95c310741364acd9fd63fb42138f3e958f0d3c52647278e4e16b2518c01314612aa66b886d90b592a7e0bf827a953b109c8ba917d099a45da536c125258d1d263a4820894cf4554269915a94bb41447a7842720951b5e36d86d70b59296e48482008c37186c1044a558b421b7a529d1671f0610948b24a51879a24244c54a4f92da1d4a526c1fd0416263c0c04a4b83fe08440864a47813a03720eec22503b929163b887830cdd29068cb8fad1f2128fe0b28171040100a60149164874f28d43b983a6947b2644a524a3b8bb63c7251ccbfd0f3e25243374a3784a20754100890d0ac528d635c8a338f3a1d3a518c01f12e928be10281fd03c128b63b987690e2528ae0e881c9040128965778ae50d422bc250ec3cd0576174c30086cd07711e8e3d18e54943313b420d4a1782f2059c31d4a1586764902509c16902f60802508c9af1321283620e826e941725c41004a09823e00ba503c3c905c618ec0174a0580fe08944b881e0807306bc01c87fa940305641dc451d92ee147209bc76b0ef619ca01cc0390fb61f2409b49fd8c2254c24fdc599052d0dc614f8371054927e693387ca8be316e42dd90828b97523ca834501807617c211dd0f921a2440c11d85cb220a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178ca75864b06b92bf6745870e92cb25945de4a998bd22ec2541c3cb163d296e745898a94a337eca2d4a498a1e082251ac37513e754dc1764265852209924f5c3b7074d27a6369849093c32eac5db838917c1180e2cc85910c05277e1d482a493bb00ec01e8fb8938b063c6d649bd892a11ac4c5c0551986541a4c1ca991a3125fe2d28347169925ee5dc8bef071a2c5a4b9c38d1941252e37d894a8b47168c58e496ba8a224a24b2c5e9177d25868cc84d323210b06a58805d295e033c160426584ca16b24acc865052508ce3d2823280a70d44029473997fa1ce233ac2250ce910ee3ca843a92071e444814955a952260a4a7c6fb12fd25262c8897a925f11c467c49258df6249248bc6fb122d1e263c887889247087496940758c8e01d2486c3cd131523d60a98960915b1e4c97846fb8df600622cbc5090b22111c012859309911076128841c87df176c104423987de08e2190c3cd064104e601b81388b2b165457e452b88f631a228cc38b2249124e1c591d889234b0449143ad97fa2522198ce4317b50cae6738ce90d423372175cbb915060b1c5ca423597d22fbc4738b16837b00fc05f81b5802a14aa03dc97317b500ae0158493075a00ac249807b0ce1040e5868d1280f700ac27d802b203a526c24982350f56292463c87830b9a18fc0818c29021a278472580bb019a06d405889df13e6247403d89b8836b00ac2498103036a2924614901d046a043406680b501722e2c2e68137226e165c19882eb128106d6015949b1492040c61480bb046a124c086863f1c9631e49e980cd048a247409585250aa1040e042802b1492040c07b80bb0f06526c2cb816911e61542081c02b149222b4065901d16b500ae01581bd221200ac0de832b005606f40818de309f9040e0da866b0cd2040c01583cb02a62c9c24891f30a3213f2445cdc1178506d60158153037a06d43388137273a0cc42e9817f18ed0fd6334866b10310f966748539169d0dbe5fe892103b9040e0158103037a0cae43291ec851730341208328820706f40da802b0796040c79d8fb30516163c6c088f485172de43024103836a00ac19580fb0206477c4e9828b06830a7c1b88dac851706d4195802b020603ec1e580810cd206f49b29315051e25d4980811b0b7a0a2a195c1b5005642bc0de813706620f2c2e989331b0106f601583cb048a0d0436983f506de02ec05c80b501f204044868201024e247419587a50cd206f4104436f87ea0d0401586d307960cac3d28245111619a42fc8209095e16b430e829e86830fd4015815307960dbc122892f0056054c1e583f5164e049c48e80bb01fe25544328341045a06d48fa9233137a4c8c17a80691262372401483e4925f255443283f50056054c0da83cb053e253c49785991e7636044de495587ea12440da802b0cd219ac8ef895490b34c0442c495582a60f2c4aa836f86da2c9c1b78375053925560a983cb129e2c9c093833d1899253e116829f125e4e7c60e8954925f091407d8d8911e602844978c4a8e4f133c8c743f5848a11bc16f802a86db0a7c1b682a487d718ac14f436184ca19da149d2c112b106d60158345135a06d414985ff18ad0a4e1a28085045a054c0c089ad0526097c48e84fd023e4932149c34518ca13f20dac02b135a08b4042810501960d140a9896a82b34cdc141402b80560bac0ac85f5052602d405c822d010a4d741fa81b514a20d8407c8a3704f10d8614980b9016a0bac015808526ba05641fa81b514a208b45258a5a852700ac175872682b300ac1758283010a00ae175802b12ca0edc8fa8bfd02b24c541b083eb129d056601582eb12ca47d41d691df076e2ff40ac88cd052602d405c80ff121230eca3584fd09d610d448849a597da2e845dc4965805626944e2802a925b25a41ffc3b714690d8605d879f079a4d94a049353262a0a64080912d0ba6403c980801f0b7a06dc5974293a9c200aa109c3a5052d051e1db82a080570a4c01583fe81fb049c100402b828e1c0414982130cd224b43d289dd266e17e42f982eb09f20a245ed80fd06c200aa07ec20901f2040405c80b5017603f44bb890912a2046c5974213925a0a4c05a82eb045a4c9c4ea80cd12ca084a4bcccf3179641ec5da495392a627a2149c2eb05260ba44a7497395ea2f82149c2a505260bac67e8c05125b051c1f593150f4a277449642938526051a49acbdb1f2a2eda496cbc309f23152149c2eb19fa0a7c1f5931517860e141498e11073a541a149cbdb17a641845db41478526051c1ffc0bb12590a4e1ff8bfd05d6315a0a3c14705d624d41ce829b17fa0a4c7d9939f12d7033461d495f96262f441c68bb4926b051c175839d17fa0a6c149893505c604f418143ff873a051e0a380bb07fd25560658296929f3ecc4a74953a90236a24a7c22d273e2d9c0c0493193d62c3a1ffc3ff1259051e1ff8147125b0bac67e8485980a32620a3c3b517fa051c4aa92e287ff0bac1ff80bb014e19c42368c57126225e46688953159224b21ffc2e918ad0d864af894f12d612144b942eb85d60d8424983ac870730ac66942eb9b7202e41b08493046a40743d58b0707fe539c588817f0bea4f4c0868a4918f218fc1c18243116a26e4175892687ff0d8458387ab203a08d4a4d84931b7202e405d8b210e2205fc9e98b8b021a13dc1ce8d0f019a) (ReplayFast.packedGroup 6 0x3a479f4cb781f2519a62ace21005d30fe73595069873179c15e4c17843a15c25ffc97318c52fee5af8d130a62345a5fcd1c517852f362b987269793445488e84cd222d29262ba8a48976b4d3c02a8ec0975f445c267911497232e448c8436f8dc60dbc2a942e5848624dca2782e506c52e6605b80bd005d04fe12881d5027d285650a8c6294ff29fc5da82cd17992e5e62182c91aa52e468bb903d1f19089e11380d10f792d2e232846301b22d2a4b9d34f23e6245c66582bc8d2f249c9cf452f8a5e1a5c4b9835b071614ba3c6cc6304ce303c030846a8f131e243c687971afd204606a8810971b01842344a7b9bce47fc68d43958eda0e520f6c0fd03d91b6620986d8948b34bc6f14a3d8d2a367c5e4850d0d2125e62dd94e50495255e3908eb2925b16ec2da91988fcf1f9c84e49198c464b32464cbfb17f1212658a853b17c11f9e84d90a28eff463426691988d2f28f466c46759f1613347c9463f9a8633741c48cb6825304a461c45ab8ee61dec3bf8aa8890b098c242456b85ba33b43b9837c8a9b338c60b8b70890b054c33a92d086632484968423383a6154a0e1c1c325c1085e7c9917d084e466203dc21700f600ac00c8c5680f7085c0158019125a085c2ff84fb090a0a7c1428d851a4a0cc42368701005600643348233102601ea292cbcb17522f444c48b1286630a941c284fb09f21e94015923b24de0cc462a8b9118d9121610b802b003224b414482170e02121433487a50412085c2f9802b003217e44bb85ff0e021214334823308da029c38384fb09f234946c288130d2e24c42a68baf0a4a16ac88b8b99126200ac5ff8a7b0ad622844ab87e1171a0b1c3f38849172d14961758c3f17d1121610b85ff0e0e13ec2fc87a500560064339923b24de18fc48c8ddd2a323842140c9770a49085e01580191026085c3298a45090a0a046928d5711920edc4bc48c98e623f948ac858311921ff46dc4d678ce21e7c0158d669aaf085c24286710f3e355a6dcd33d2121367e10282111791359e8e384969aaf00ac8e394a092f34fdc6b34485842e34941408d57180a25e410b8d570502349401590f71906008c24284f7091a106c80c8013003e25547544d5790ca49624bcc21705022f0a4afc95f12f133de540847d17b52b265db8bdb17c22c545ea838d262d29ee52f8ac914f5108666884211aad291610b8a4519ee1e7c10b802b0032242c3374cf79a4a085c1408cf710ca359e92c8c0499ef085ca7189d51a4a0a0401590f70ce219dc6548b910046326427b87ab091a1592653ccf7192a0cd46b34c3f94de30fc6538ac916a529160159397012a025c5228a3e989b1e4c7ac87930de112a62548db918992e9ea1e9172839f073c3b242178056006410b88139c0e204a10bc2791a4a085c09e81451b12367c0158ea912b7301487b48c19c664e5a10bc2791cb64bec92c82dd19f622bc3b982310b7a230410b495792b6255a5c6cb8d14f5255e3298957174d396e72d82791a4a301272dc9d50cee09e4692802b1d5243da72ac23119f5392e489874e9c8713ac235400f800e080400780d5005d38f60038201013a00ba717cc7f19920cd468e43ad8f3e0eb43394e2b8f3e293a409c3b510253886484806a9c0f050c7034e1d8dae49625e7cc7b0ec92e765da8bcf173a2f4458987491789204e0a18812842f194c4b18bab17c2259c5ef8bdb042e2c52708c02b0ca60cc484c90e91cba461a703c0bd016e380648492d091db02744764c4d895231326fdc58324ce1e02694cd291ebd37de20f8b33003a0672400c419083616644004a4f805600645274df380563aa26f7c96d24d1145627385149bdb2b4c66482c7186937ae3d2802b1bcb46cc3374de388ae0802691d2311852036420f437786ee348a6f0ccc30a91375630d928682bb05746ea4ddd85ca0e7418246978d2e36a25aec09516b9296e0528a5a9bb3075c9cb4dd581b23d5a53eca7d14be0e345454a6794ce40ea011d15700463dfa655c09f088d1376a2e84dd1955360e2a9852091f72f545ed8bb71b062c52296cbdb176e2c545ec852d11f5374e31d80be96d72dac66e8387196d373e31184c29b93160457c496b8c8a25aa6cfd1df25f60bd414e8d9f054936e614a85ac9b530c14a92830a97232e4453f4d9f853234c4a8c413f827e0fc26c7c3b50539362632289549963004c20f49f98b7227e4125440b9962102a6c0d02b049535f635085189a4718743974d0f883a35f263bd1f318ed33f62438d3099f300ac24b4cf38ba22cca663c469197f03649c44ca18a5216b263bcc65083237fc2ec832e98d3193c06d82c4989b4f742d64c4b84121df436f4c3d803a067403246af81fa0bb2354c3750339161635785850d5130ae0329388985324dc2314c0d9a3e33241c68b5e96ef32fc674838716ed2ecea368bf496f32de420f4bb1999a348c1c68b62974732ec67283891ab52e86562847919b52e5670e866c93bb27741254b798f9e1df248ac05508cd074e0e981cb0401191e23286250c8e34ba3a0c2d90a49073e3a085288247073c0e3820081fb048c07e47279b3e2454269872696cf1dfc3b8871296b738f42d08d8e85830b047a84b2197862f7458fc5e917bd299653291329623186c223496192c2414230dc6170c352c3e5e18bdd08f62f6a3e3c4d30f8d260e61e8982960f)) (q (ReplayFast.packedGroup 6 0xccc042802b069609144ae8bbb160509165ea8c5f163a259453a8bb281e30814116820701e203f4122802b010a181c0bb817f01be0e0c60e93bb123a013419e89b129b20b945ea4383840a08b410380f101fa0cf417789e9053903c6042817702fe0e0c1f093d3091e0d2c015860706660c241db86e307e6258407843f380562c821f0c20502fe08b49dd8104870700ac0428607040a0f841f9817f07064a842b993bb02ee2f545908960870700ac042820507c20fcc27b93bb02ee05fc9e985731cae2e0c1c143f382fe08b40158ff287c3081452243838c0e2c844b08d3885cb24b459a8854810b0b9406680cb041602141a7935d18750b96042822d00564e7c99380a7016a02e423693bb07c217842ca834f07e60e0c27c84fb09b61c1c380870d0bee17f413c813d12821fbc128848704b607544d98a0103061b8c17285db098e0c141c2802b0f1233445cb8c688f1300ac88b8b9713ee1bde5a78b7305922caa172c25103aa00ac24a8c3d1baa0e7465b829d05ca0c122edc51d12ee31843174383810a4e7c05c802b07c2165405a834f264e4eec11680df1b6251fc13c894104a2174c026825f03aa18042d785bd070613dc2b98a6d0fce2f8c7574383810a0d3c015822d273e02e499383e10b2a02d41f982791282096c12f825103aa174c2b1813d192a27fc48484fd092a0e0c2a58da31576191a1c1c3e1005602141a7822d273e02e499393bb0b2a02d41f982790ba618042de85af1282096c12f825103aa158c0c1804d027a3254a3f8db10bc211b405380df0bb61bdc82a81291b5232dc1c283b701620e0c5b28cd113ed1bde58087e725da2ec456045db87c200ac042834f045a4e7c05c93272776165405a83f304f2174c30085bd1282096c12f825103aa158c09e8c9528fe36c42ed9055025236a465b83b70162445c87b898519a227d419a8b408bb70f840158085069e08b49cf80b92776165405a83f304f2174c30085bd0b5e250412d825f04a207542b18183009a04f464a947f025e029c06f8b010fce4bb40d09155194e1e2459f45698bd21bda282c085010208b41208569019e249c28294af29ba3aaa2b4c0852962090403e88f30ad209b4331859b0bb62fac2794569810a52c4120822d249a1d6407e8a370ad12fae11688f31a751d663ac924c97cb39ec5b1cf792242422c4cb805124252cfe6538b3f192e11ec91f4b359dee2cd23f3c7e70ce92b066668c8116c62b046904be3990e350419a8cdc8fcf3bdc3f34bcb97ca2fb45f5892f17c5239e5e58bd111ce2c4a64ac24100d200ba5a0cc9f192a14ec5a04b1d97e62ef498b8b1c889b2f4c5cf844d17ad34e66898d2b1a7e34e44978d409da7028c2224ed184a2075467d92e10ac53b3638386069d97146c2234ec998ca361427e4b6596ca29bc5a645ab8b5613ca762c3b50e713afe06b8bb482df0cb40b78eaa9d730a641814eb38ee2507a757d09122b63abc7bf89c922a53abe8ac915b0e664552583d4eb160e16642cf86149d5b0b7c755c329065a176c89b4ea19706181c53b8bc29aa32c848804c6996e2354c6718ea118850b1624382c518d2406259bcb371e762bea54cc02b15320422354c3cb13a603f43544bf58dfa0bbc0f0818b067a0bb25ddcf9512c91aa605086a890e3401c86391e710e247025d9cbf517762fcc6a88a798bd229e254cd42b020929160bf939e8f8f16dc3e348c9868e2eca2d1c9650b46232410d88d3106a20949e493c71531191e6de80d10c8e29142354ea18c72211274fc20b025a2042747c29505393a2e5f3802e9cf7421c2da91189cef0964a1e49f599ba27d46714e6b8d422a5258cc5490dc61ed42728c9a8f871f0c28f42bfa6a22c6415f4e679ee6039c7eb4a8f951e4472731c62318952a3e81490ef151e421a607cc0f29e934166718aeb058e310a66cc4cf22a5303ea7c8d049613057c07686a1161105be3bd9234815f1074137408d811a3364057416382de01140b181431ba50fbe1348c0f0f9e0fba72cc2b9148d1dfe3bf91909b0f394418544b58f8212d2694d1a31f3e42e42aa91d28d5b1cd43564a359a52426216accd505a9137631584dc93d3028451a433f867e27a236cc64b0db11e262b3878887370e6c72c4d018b3e361a4a4c6fb129128261228a08944300640158a20940700640158a02832f09040cb4b2f82022cba50ec24114392cc630c8b30946f08b46804a07848a281a4d9c241146d1ec62de87b08d5b16dc356499793662c123f1c09b132d127624e87e299271e746494e5f9f8640242688ffe922b24546344e5d80da4fea253c7a10a82129a72dc34519f538f648f92349c435144131877b05252ace1658ab287e309440ea83f08b571dac2d54b81909206825a9c22123592cfe59f8b81066a2d4a33ac6751f1938460a989478dae251a5d0cba119c9381e10887832461378e91884650c96107a6eecaf119d20b346ad4d9f9b3e134c266906c8f1b198c760878c9697119c6318b4a9b73367c8e584d120dd367e83a91d1099e47526bfc25b12510d8e1b1846a925b24b485185b3213d35b65698cc9059a346a6abc81108d130e61478c3899b348447d54ccb814238f216ac0191d8e0b5257dcdbd15f52e5e5cb8ce294c725cc92040ed81da298a4b9d34f12e5035e6b680d701b6106a4b9c97323e6163c80b40e981d6) (ReplayFast.packedGroup 6 0x2ff466189fb0501021688b91910cb6464a010c0f100420214106820f1036292a042c02101e20214116802b016a13e427d80cd019e407c37d92b501ae0ff4086846f28b605d434980fd1306032c16040cd816a13ec042802b161e02d426d84fb010a00ac07d40b5804203c4042822d016a033c37d92b5021a11bc0b4817501fa3ae4067810d02de0b02065c2990262459a05ac10b277602e401580850c0e0084078822d016a01f40b480f70402032c7ce84f7160e03346028ab1160643da066c22d061a3aac18980fd08dd032e042802b161e03c4a3f80f1016a05a401084fd0a0a3b2408240b582164eec01580850c0e008411680b509ee4f4c5c58afb111502d608593bb017202d40158085004203c411684fd1572055408680cd01a228244c18eab28fe00ac30380cb181630ec6678dc08197181c0658c831605042e01580850c0e0084078810b1f3a13dc084816929920ba42378193180a08b475641939ad62f0a085c02b010a0084078822d09fa055410782351266042c6de8983032651fc750423580420422107d32328324c1a0c9c391281e163c200911282630e1418140cb8c0e317c122915e80430214015846d019613ec26d8021079a03ee5c18378804300ac06584fb092a008407d816909f204c437d88f31d7d04c606584fb004205a4a0c80fb01fe136c04282e911e6152c4e1802b0829008606584db09f613e423680f1010a08b401584951532034405a80b92776064c0b28021051204c408d8a3f22123614446833f033a131c17a848704c601d4a8d40218b3e00842ca894b083e1b8a098c02b019613ec24a80d1010a03c423684db045a2a6405a80b92776064c51f816509f204c49a780d70c9e3afc760828505320a4414686470a363294317893100521492098c22d019613ec54c802b092a034404280f108da136c05a80b92776064c08d891d009a28fc0c18165014e13e406f8395041e180c38387010e1a23341558a6d0b5a51ac2d784590c5e0284098829d0fce32941c28234872b0e544f58552872b27ac1ca8849082b2e0c88b439592f608d20c9c02b260e25442cf8bfd0b2a252c7fb8385160a31b2065c0f1010a032c0c980fb072a123c5e184f70bc60f2c0a9830d045a00ac18988f30d22181c5908bd517ae2f4c5ec8405094646a21cac19301f6032c0a983cb01e2021411684fd1d92493412088f30eb21aa42eb419381960214078822d19f64c8c0c98f9d091e31dc186802b0c0e0c4c1ca843917850e561168153183a02d461d82631f61064e078822d019633ec9918153079600ac0428607092a13f454c8ec901a236f492680a7016a02e408d818305ba0bd417c947f165e325460c85170a1a32dc1ca89310052239a065c085178610542b9848f09ee03c47ce80cb01f605a423680850056064c1e686fb11e630143038b21162a2f545ec853122c11056078947f010a032c0b480fb0056125420a83cd0df64d3ca1e88f3089b01543c6441588da04160158085180a2e0c47d40cb810a2f0c20a84f701e23e7401580850c0e032c9dd810501ae30140114105810a105427b848f08da064a065c4f701e23e7401580850c0e08b47d98105166e060406580cd26462c144a58c3a882b02145e180f1045a2ae40158495153251fc99184fd02aa02143038415079a24349a7943d0c9e0a64148828d0cc61e343238029025224c49fb8b00882b00ac042841517fa252c1ce896e882b08b454c80b501e22ae499184fd02aa00ac24a80850c0e30ec20a843997062c121f9c5e113d50e0e22a838287c311ac1c1c0a31d9620621bccc531592313c39183fe832711345c940f186a603c2098c5130a95028605088190c3a0de2078c16b02fe0ccc042822d0056181c0788e3f069604c40868a4b251e4f4c0688b550b462ff414e846f0c56064c27b8afb1b822c0c1f9419389fa260c1c1854b13862e0c8944131805603c471f80850c0e05ac0bb817f0872029c0488b270b460a740c984f7091e15e42b983e10bb62f0c053809116aa00a48fe8a5d007a092c3fd87db0e9a26c4498803d0052037c18a8b2f022204c40d88b908e9b00ac5c145db81e238fc01580850c0e05fc19980df16422f921f0c0d708320f8463d4193810a03c421c80b9005638fc2d1829d17fa05ac0bb80a701222c9c236860702fe0ccc27e8495067a0bcc2ed874d03261e3463080551316140c28b851116024fdc4af89530051064e015849517fa03e405a943d02ba26f448e819324c51d360158663287a2e0a2edc4fd010a03c471f802b0c0e05fc2ed86e3960a2f0a2edc41505b233ac2a591168b470bf407844399d6a03c21f0c7530c3a1c8c6d642e5811e10e2122c8c912c903c617293bb0172029c0b580f1121a00ac042860702ee05fc199822d012224b41008dbd164e09145fe829d124e18ac1f084f715f637041f992b916050fce015860701be2c845b143e189fa260c1c1854b1386460a1c1c4bd029109161a582e502d603c41168177014e4eec0488b2700560214303817f048a13dc57d8dc1076e0cf45ce424585ca03c40b58b27045a36f49dd890d005602143038983048a4612172c22d02fe2a6427b8107020a04242bc802b0f7a032c0b580f1121a021419982a5053e0dcc3a68bc3069618ac142802b0c0e037c172887110922e245e542e5870a0e742d14245870a))) (q (q (ReplayFast.packedGroup 6 0x43d2021d3472281000687a908f229616e400087f31b6a45049919038800300048a280430012436c3ff84072286205c8a0400181163f8c021908f229616e400490db01d6092c8a08001266e45245f8925304a903ae0458fe322961fdc4618bf10d6e4522045d14b211e16e401d933d0fe61fec0b987f68087423c8a585b900863f8c99e87fb0fee1f24461808b228a27f4280408b8012436c15490e314b60e7461f40438012436c15490e30086451414c8a5a8087452c35b914905a2423c3c0914a801300248a490f50086196c8a54043a296423c87a8009229216d404591430086451ca94922a8087450484780092292022c8a186a91efa010c02e82411d4a03ac7f188b70c261844871914502d205ec31580a500aa115c74540eba7764502045d141011645143088ef1211d022e04590f5102e451c07594191ef9022e8a08009229243d48a582471efa0174128908f1d4e3a8c021808704e244fc04593bb1fc5022e32d85b500763d940f485f7116e1fec3fb86ef0dce183430787c9102a1d9c0558131101e022c15b42478012452412386b1228a452c8478009229243d4a7f82d18fee230c5f842478012423c8a494ff0ff61f0403c40098d6e3f8c847803b00121fec1234009a1ea1adc7f1874d1efa039484787c10012450c0288880801321bc3e490f50d6e3f8c3a68f7d01ca423c8f9844b0eb2451c8a5933d0d4e197400487f70912183c40a88c305a2160c1c684ee8eb3450487a86b71fc61d347be80e5211e205c28091448e9b52cc8a046e3807e021a35bd33722811ac621384292282450c40b91468d5316d4a7f842713b519462da95088bfb1f2492f45f7a67a22dc3fa85872a59028e0518a128bb7019489645818b7a1c1c0e88af88a1f0b1c62044a9a6ce4ada24bc91f24c50eee1dd8451a7760a921eac1051691085615c829c8123085404890ac85572ff43ce85f70bfa392a077c02f04be0bb2048c70729c203bc98589ff0b7a0eec5fe80a7266e0aac0eb809103a10aae07780b7017a16f4300821507760f5413b822505fe4b6c15581e087ab03bc2de86010ba6085413c83bb17fa03bc10a83d5017a28121eac5bd0c02174c05b85db04f108560778ecd04290dae3b58f36842b1efc1dd875503ae03bc3038711061507463a2873f0b023282077c02b014203bc24b83bb0759055e63c92e881df0eec15284510ca24d1c29386430f3e1fa485e85e107762ff405080a7017a02dc0e481d10122143c9748529041208542de858109521b0463a8605145626e406d8811053a11b414281570dba295c27380db01821a740158e9f05a60bcc03d806d0d5238bc1ea842d109a214c41287d301de2adc1b58ae887ab341435885a9205a0f5467346b195de2b141e98c4c8d5343dc6f68d050d522bbc7df8ac48d5316a476f879b19cd055e36f84c302ad143e2288651268e029c04881d1039202dc32183bb17fa1c8c38f850f0d52080423587df19e51aa606d951a8d2f2b9423e8d3c8ca3190c3cf87e907762ff43aa8753131a16f448987e30ba228bc23544518f3e00ac1dd8bfd0d2e194499a8eb30ea6293c4b482a5017a07340e0856108a11a5e1dd875503ae0a92328c1d70f7d11462de930105fe01ea155c20503160aaa050c7a108a200ac00c80a10ca21c1c35b86b10bdd151e4dd91f300f502869c38697028615ec3d085470776231c0f093f701420a7234bc451005600649c381430af61e842a383bb131a02f499581e10eaa293c2de87651ade174c0c589b48d2716e46c044518286151c228898c891f0fec1fe858f19610b161628ec088a34e1c228848f0032050c2bd87a10a8e19443f483bb118e02f40f087530fc608144b8846b082e1af448946838b7e2742228d3870932151c0a184508ceb00fc07f85608ca3151c9424647902228fa301c03b1c99179e01d80371e79110e94d844303bd0a4e40882930ef6380c23545db80fe24822d1c5bd041225b466245958042137a292c48d2475125667c849486b30d6400d451b859a29e444945158ad634c414282510561144e1a2850584b222c43e28b2509e7020c2f344e98f3e17842fa85fb0eee392c360869d18990fde063930907ee1f3223ccbf7175a2c6c237c9a313d9115616488d711b110e62de8784882b0ec43d14395876e28e21c8c02b224d0de600e8015010f008404343778ae633e43de433f8e0e1ec2191d241171a09ba0bccd1b15a611e46884167807e0d3c0bc8167010e32b42b08dd300b24f8a189c017003e021a06ec05901b90ba65958a6b058e2d3a160c2051d3d0a0633a8a9d0efd095e64a84ed19950916331878d0a2a13ca11acbbd10122fca116c20906462832113cb7308f62dc2107c20f08523592107d1b1084a3eba0c9cfa123ae109c8d2416f9b3e36e20a4cd1d1a3e1a8488e41318cb60b3a086c5990e1d042e2b98c3281ef13a453640f1895e0ddc10440b38b92095a040c4e7029101f62b986830a950086010814300fa081c010808101760772040c3b5004101f601080f100fa03dc0598bfd038e284a03ec0f102ea03c403e822d0042020476240f181e2008405d810881e303c405d802081f7489c6f040f181e203ea082c76d0eea1d3a07dc02100563c4479d822681e3008409d8141004202ec174869681a30814328927e819f1c8c066c7a10e9d032e3be841e816b) (ReplayFast.packedGroup 6 0x25140508c7b24a106fe325923103fa118c2e8835d08ce06fc0f493c11d5107a62e881e9069624aa0f4c67128de24aa0dfc64b08c60d3c2ee85d104f50496a1e85dd28b50426a7985090b4236cc2648e13024900060009052815715cc0b94001a68e0004a0c8f5c8113023c99e81bf0c22180c2999380800b10a41d64001a06e00049dd8fc88003420401980e5000241ac04780ab0f921feca7f90208003420407280a70002205c82f903d20410006036800120ea0424214865f15b900061f98f5d206e10747e480e50066420c32990210be24cf43f987fb0fee043c3e48815059e0a9c7b481e9000a02ac2c5860b2046022414b835b06da0b6c000441da042414c244906b266e0fcc7ae8653083912261f98f5d0be200dc12587f71186420c3299256883b420433886a9102e417a203c80d15e10fcea0c90528773039c56943ad8b6a196491b88b6874f28c404343a389ca3ffa192c7ab22f50ade102920b1bc50aa613d841d13cd075e12a804503ae022a151c68d01ed056e0ad83288517456c8aa84cd22a509c612a80450286022a130c94504ab4c8c144415f8042057a11fd50b052d03ee1308e1c81bb089401080190746518c97580bd121103660a184f909f6063c112802100320e8ca3192eb03c203ec05e84c712121bf406c84dd1d2615243918e4f01ba28cc38589d481b3008400c822507464baca3180bd12121bf40c781e109f603ec06c8a06845f036c50940ef81fa1abc07783250c7506de30e8ff7077225dc078828a81d719ec11f405380a60d3c627405380a600841f94053803606dc1c38021158a0aa496480eb16ee1a745b5822f04aa0adc2a68271054622b402994090d821d8c44f8c271d52341c37442b7870e0e1427b831519be3384251853111de223c43e84d484ab08bc0758b7716d61a7400d81b7070e0aa4964838518a2095427b831519be338429888ef111e23944818cc884ab006c0db838705524b24628879101d62ddc5b586bd00422b141c28bfd0a9a120460b8537113e4a5c6278e1104aa309c12c8948845f08bc00d81b7070e0aa4964955b0d8a03ac5bb8b6b070a0a8c18a8ce10a6212cc09842a396d61a7400d81b7070e0aa4964854d04e24be42f08670845f006c0db838705524b24aad80eb16ee2dac34e838518a233243c886c500422b142f48b8719c61bc418a88e919c2221c1178130836f03ac5bb838505464b243ce86b9194a06dc27d854a854732cc65182a318a203ac5bb8385074e556c15b8c4e874f0a8c6288021156e11fc65183350a350ade1a786e100422adc15b83a720fa30521d3c47f0bd20b340628ffd1cba202a15bc153069e00845fe89ff128e1af41d642a381d62ddc1c28bfd0f3e31bc20382a30a9a313c527857313710a8e1c280eb16ee0e9c96482a32aba006c651821b056e313a203c38501d628e45bb43a786a6129c1d342a3870a03ac5bb830d189e31bc0108bfd069e28e42fa85fb0546538414e8e330b5a0c0c763829113e506c60d8880887e70e140758b77075b0c2c151c8c129c1006e00d802114d5006e5a783bf168e03ac5bb8385075a1224628879909964b241f98b710f42101c18a8b6f16d6156438d84df2aba556c274871f0ea6149c00d850116da1b7410486190545140638d85591e6513a60758b77070a0eb427486bd0eaa006c15244e9969e122462884cb25920fcc5b8840701d62ddc1c2831516de15645a3871b09be556c5fe8e11189d137e3cc83bf066a1b14a558892899712241d680df09bd12260758b77070a28e40758b770f3e0eb41c284890ea6006ca70448981d62ddc1c28bfd12da313a1d6c0eb16ee0e141d68488894f2ff46b84489969e03ac5bb838518a20b3462784cb25920fcc5b884070912129c34e8b5f1542233c27b88e512062db2253c489169e31441c280eb16ee313c26592c907e62dc420382cd168e129c5b785590e3613a42f48b5e8913122462844e98f320efc91786c309ee2db2265c6b906a20aae15583a6891311fc5af4407989e18e4595863716d250f412c8b3d066a224c41c88e50b4e2d7a1f9d2c90446313c168802107a20cd4535955b16be17a455388990c6e2cac73b8b68862f39dc59542d18042132c53542b798de1e7c5fe8a39137211b427442a989f603ac5bb879d0d720e1465a427182e61534627805381d62ddc5a78c6f0f3e00ac10e838517fa28e402989b9149e538471992c908da37645a884e884ab364c95b8247814e0a14151423d9c661fba0b9c021093d04c627b8cde8037008400d834f1629006e58a813100362cac13c8fbd1549006e5358b4f01d62ddc23680a71d021f4446a817316ea006c62883f311b105ce2368b4f014e29ac740921d114a087c29387950ade15cc5b841318ae609445a78a6b043e03ac5bb846d070a2ff429380a70a9a1e6c2b788a3114a22ac40f921d107e3a045958259167a04c45ba801b093d04c65358ec719aa1b1419a8893062e2dcc169890b133e011449440eb81d652445a740eb871a21d2045c02102e205946e940498b7a54f2021c0471b410026303930100f50006847800921b600048a38043229217240458f7d006e10a4024408b8042002402191490002451c04584232282450c54f823c8117022c847803b1fc600f481c80211d4a2512045c00921b6010c8a485c9211e00048a380498092)) (q (ReplayFast.packedGroup 6 0x12cc2b143db8b0a0b24058865314420d3c20585fb07b60ed485681431ca10f6e2f082c90446339c66e8585005602c43298a21069e102c1958ce9158a0ba410c853b07b61dac3d58d0511724bdc65186c519da31c21edc011044633742c282c90162194c510802b069e102c67482e90a764d1c2fd85f5065619cc6e483db299a194c8f590c902ea3bc415787270c16487a1edc22319ba161416480b10ca62884015834f081633a4174853b06560f6c2a99194844700ac3298a210b0a0b24058834f0816101c111850f15c9102e015879f094a31bc1db8a3929c21dcc5be8e330a0202447638dd9154a0c0c13c832705d9088e01582c90b0a088c68283250022161401582c908161a841118d0507b601fc3d587310f2a194c51080b11b9242b4174821b071a14ec3a484df0e3214640c281ef850a4d240f743db8022161416480b10f5619cc398802b069e194c5108813238a0ba49a38dc90a761c5a111c02b0592102c3508585069e1e543298a21044642ac1ed88a311ca10ec26f807f1026471417485e1071a13bc3af86f089bf137c1638c15050e300a26fcab715460a1e26f82871a891296008879f094a19ba25bd34b278d0b262da85850592275c26e42c9896e0b24510858509ba16d225bc585184e12dc2dac021181d16166f98b828b0713ec24a44b780560f3c25b84fb1a0912de0158567294a079c62d4449802217d401580190f3e11242c1440b930e2bba1f6c45310010f360f3846a8797016c50343c98ae634221b1d50706c50f1e27d86be872300440e69507187e0ae408d83f08553190ca2d8cc6800b0014823903f266e0a92002c3911e9a404482482a9208a0f247db800527ca4cf2154d049078e404482482a9208618441e488b71f6d0f269dd903e85530e447a69011207e205c15443c78cb6409a1c8d419207d0aa635490408513190c2058f1684ab0b344f6423982fe2c2a11ac3a5019d084603f808313dd08367198aa50549081e2dc85b5227107fe27b8bd683cf0e4424f41d589161fe446586ed09a61ccc2c2411583ce164ca6040eb8b7612d2021c5b90fad00461449347004200443c18771079a0f1c3a6804303aa09444154043804200443c18771079a0f1c021892b0cde52d4144404385121de43b883cb079a52d41544011841a3a5414494bb1c3600440218e8d0b6a09540758e6f041a3a5414481d504a20f243c1877103fe081c1e38d9904fa0bf47388d730fae19bc2f489c0808703ac737820d1d2a010c144401181d639bc1068e9505120044021c2fd00860a92008c1d51d1a172470d85b504aa37a40758e6f041a3a541798e6d007a22743fa87b70bd61fcc3ff811505121704128821103fe0f1ca5d949d0e16366413e88ff1b8e013c7878981177e2a240088608841b386c12a8de9007a0a240ea85bb041a3a342e4889d0ff2232c11c8e8529b639b433e82350d56134c7438e910fe21a9c73f423583aa386c1068e8d04aa37a42dd80eb1cde09443c18771078e0fb42698e8702fe366413e87d70bd210a433782350ae63a0a1f6c2551bd2386c11c8e8529b639b408a85bb298908e670d820d1d1a09546f4803d113a1fec3ed87f310e619ec268875d096e491c39884ff0a66067c2a88e86841b386c12a8de90b76083473694db1d0a045c11c420d9c3609546f485bb022a0834742823989a25312106c1d501d639bc0bf8d99009e386c12a8de911521fcc14485bf0b7600f41e483cd266e48846e38013047252fc73f8e7d2a0e0fb40088e6081d703ac746875906660a2410681ff296606023acd4d7051103ae1998289041a07fc12a80eb29760602075c7591cda09546f494db1d0a3a542d986ed01d6237c3fe848b1c351d661448759266a075418785e1066609441e58e9516ce1bb413d8ba48eb30b4c1999559060e52ec144474d8cde24aa3a3c07f010600ba381c4e529f9119640884648153039405442eb9abe45ba038c0711b120baa377c02b15a51b9e6188c32895700cc25545839c5617ec0e885828d83166c633826c8c53029c036846d0c511ade48987528d63007c00b80868d4f165c9108015002e2d6a222c09f102211122c4c4110b12240225ac03d1152531425a87fa801b53140068ef68adf1ae42b740898b72022224bc243092d19764828e10858b036c162456d8f4215b2292c7ab0a490aee15d8c1a8c3303545cd45f780c23962133c26d0b3609042c78e3d04cd17c6111802116a517764bf8b64832f52c40cb45a7926e348a0e7c747039d102e2e8840a8b072ff47254265848609922b6c7210ad915be1a883b7055515360108dec8a63273c4c488a1050a1f8476e829e8a0317ec1e483a50972293c74781d089d301b48e244df8676458a26ed4a509ab17fc1a88a1089970edc18a44b38676494418191631ac6164448894ca894f02446b34489892a19c2107c02b0499064e10781928003397c2448001099e4012244c4cd09a63f02231c02115a5107630887d50e06210c23f924e880310043c9879519a51006693879b19ad0d7632584630ba2105c2098167083a163c0df835d080213ec233ca7b222510763d28b9487e70fcc3cc878f1ab50fce672878b19d1059e0b3864b08c6104c27e436d99ca356419a8c8c84270a94109829e85b7351418541e988fe2b920b3c64b246203541ae8e0708ce16640868aa502ce) (q (ReplayFast.packedGroup 6 0x2b40108e571362038c65d818515da339410f8131191a112c063816d09ee35b42e28d4882db2bb450f8a2323f64f446a94073816202b40108e571362038c65d8131191a3394097813d028a050c0f98b731a7e18c43278d330aba05b41f980731bb905b64a780b081c702c405680211cae26c409880e3158a2adc551879902da04bc09e8145028607cc0298a6b15ca18c4327821b15c615740f5807315e20edc082407384360efc38c926b0a7601cc989831103b107ae0c280b10d3a253c6ee871911ed05b60088021016202b472b81311362038c5518ac503fe05b46b681eb076e0afc181830b15de38fc34782ed0bd20cd48ab814f012205ec6e994e083d7395c01080ad016226c40718d6d158a1e640988aa3156e37741c481f70d3a0a6c57786c50bd20cd437981eb04a210e413d429b804202c4056813115461acc35d89250182036c27c8ae318b22b9a0fbc021156e1c641c48799077e2a8c05680b1215a0abc53582d3030a086c1b38829105a2094417881f106a214419a8aef09f22b9c2ad86cb029a23e40fb831b0c620304930416d83fe008405880ad1cae04c45518ac513621bec8e2881304f217840298251132a2bbc15f859509f6217453d816d15d507fe01080b1015a395c0988aa3158a26c437d8083104e204c13c85e100a609444ca8aef057e165427d8a7b15d64d1c0b6ccd10aa6460a071c2cd1cae038c67384fb002202b40108e57059a038c67381ff057e0a6c6b6847f01621bec671879702da089440983b5127e4bac036807f01060c0c293897506de03f405380c10b510afe1db8a928537395c16680e319ce07fc01080ad1ada11fc05886fb0c9a19244d790ad061613ec1db816c83ff00840568d6d194602c4097813d028a050c0f98053169e3374327818519b6200c0c4c4fb19c5038e05880ad0262038c1db8189061604f40a2810503e735fc4aa41899cae02c4056802102620b3463886c50d3a1ad435e89250182036c5d08cdb1ada18dc43185e9170e337c27b8ce282633db412c877b04f20b0c3e284f281c7395c1668ca319d21c640108c710d8a06240ff8053169e35b423f818504320b340108e57016235b414d81310bd2061410c82cd01620afc07181f31052213c21642bf829a156c1e080b118b207dc66d882d25064d3a14dc64f09ee336c2c68cde83ff00441188e5718e200840588143076a544c115830309ee1a3c6b686af19be3afc0608c5919b5062616680211cae338ca7d816d2a261a746b685e9170d05b66718ce91946014c5a782c9030a26249a5936a815b02b40108e571d3502b652c81ff005606240b680b115022edc5ed8bc304421e5423e9485115620fc056829b29860ccc15f8be124de12549a782db050a0a341da8af485b702c40c4802b015a2f6c0b68bc3150211f414d8bb704421e54a4288ab107e530c19982bf17c2054c32294510df64d3c142828f051a2bd419886e305490afe633864528a21beca0483b7147212549a7943d051e09946a2901a853702b40c480b10c8a0a6c45e84a700a50a6e1c28bb701622f841c48bab05ba140a056c18917b605b40ff8bc300562a045db8795290a228c472847d0dc202c46028b9f1f2a02b421d83850bc21a7499983d5092a2f849a78389051a2eaa0ffc0b103fe1e7c3b5802b0312194c4b3896315022f6c5f08ced23da2eac16f896b178611f49e88b15017a532a0ffc79f0ed200ac0c4816d0dc202c46028a81176e2f6c5f08c9907022f0c5d5847d25bd0626292818883df08c4919418983122eac4d880b0831302c49b18bb70c8a05b437086fb03122f640ff829b23be0afc5f0838903dd0afe3d5856d0e4216f454141ef853617840158a8101624d8c5db821f02da2f8438c82bf0b7a07bca61883911ca11d45ea41ef97c21c645db87950666544c58a8bd5030a212435081ef0a310afe3708d6f23be1bec30293010dae0d8448b8bc104160a14169832f06ca0ccc4128aac853702c43d5932a83ff00ac54080b126c61eac0b68b9f26560d6c5db821f0bc254141c4805301222f820c4c02b15022f4c0639363176e087c5e1818905362e7c2e281fe853702c43d5932b016213fc47e8bd3178605b437091df1ade45cc42c80b126c61eac322865302da16f42df867305361b745eb840500222f5c27f8bd51b9e128c8ce90a7235610c4778429b802213fc1ad820909ee1cbc5eb80a10d86255c5ea8053162a49d40978bcc82db02c40b68bdf00420b6c74d829b05d213ec24a903285370a6c16d8bb700422a040b68bdf1d362f0c2f985f90162191437d82bf050a0a4414686cd175625dc1c48bd9271e20b445384fb290e2f6a174c0110bf21bec2f987a50c8a157c4bb86d3269e2ed438881b685370a6c5f042db89b62f7a164c3e519c50a6e01082c907660a6a164cbdf02da02c437d8e9b0c8a17e42f989690d9a2bdc14882be85372f7c0b680b1069a1c2468583b1068610548968cd51285088e5ba8cbd1aba28a451393d082db2f7c01080b107f2136c74d40b19cae02c42da416190ca1292058c02b0ca628842c282c90162088c1a7840b19d20cac1ed91c5104e09ec03f840705d212cc0b0839d194622e41928ce282c3004403f834f05b60c2c130816102da23b414d44b3869e209c63d89e710ca4e743f782f71c65101e00883b5215a050c112897118f6) (ReplayFast.packedGroup 6 0x118455784c30e4e12de27d8021096e344c0f4c1e91a7d0a5e112857f0ed2050c27b818113aa4b840a88ff7097e37fc2cc859b1bc603dc2909286815f0a5c3e780ae8a07076414f4501843e33fa1b1cec106c513cea8b829e89df1eac33744df80420064041807f045d12de6898cdd1a8234fc28d8ae48967008400c845b00be08ba257c0070835124e71d867289131af435a8924864b01941924475962e2fa45dc8d7b17dd0ef62dc83bc88e34fdc2ef86b6879b3dc4880842721f10d762f194eb0b320d746978461065d04262b983771a5e0f32008c01102110a8e00882a2836f00440db408b8022022a051c011014510ee00888ec83a300440e84431802219d2216c0110b01105600885a2881300442ed433f80220cfa065c01101950916008824484af004412b422d802208b20b1c01102c503de00880f681e3004407844078022398a1f7c01107dd10160088dd287f3004451e43f3802224621f2c011149108ce008823283db00440f643e38022373a1edc0111ba9073e00881ce87a700446e443cb802237da1e1c0111455003e008800e8783004468743bf802230aa1d8c01116f10e9e0088c4a870300445a2436f80222c420e9c01103a5048e008812286db004430d436780222cc21b2c01115510d860088cc486bf004450c434d80221d0a1a1c01116650cc60088a3e865f0044509432580222b82032c01100c90c6e0088786862300443d840078022001a176c0110ef90ba6008877685cf00443ab42db8022141a164c0110d210b0e008863a857f0044311429b8022159214bc0110ac5090e0088be6845700448734223802214a2107c0110811082600884ae80b7004402d411b8022046a100c011041107fe008820083ef0b342408a6e83d70ed4115412580be1b8a07ec0ef013200849cb80ef0532525401080fd0dc2049427d84f90e0a1c1c1418b810aa637942ca899903d6035c69441eb89f600842ca8999125644a2092c099004203bc55240fd81de0a64010809918f6361c2e085bd01fa08c405f8299292a00840098827007e154c5c08125051a24c48b5412584d601ec495911681fb0a646c385bd0b82164c1818c7b01de525401080fd0026005c413803f19f60bb4136828d00f624ac4ad40fd804253da077c011053202641218225017a24240a18e0106061a3c092955f15f203bca8c89c5079503be14c8303048602f404c8e01051a00441128099048603f4327943d01b603bc1d340fd8022090c4848225004207ac07e822f0d5e25d402e8c7283d7004410285f704f61582092c0110d1e090c484822500421aec06c87050dfe1c1c24b866f07c603c42ca861d032225dc0ec8a130ac204942fb827a83b300444768296838b1ba4602414181760064409413b802204ec0a081c50c8d06ee27d8548830b0044317416d841e260a0acc011142e2a9209fc015027d049e146829c815b22843f0889f104a12dc0dd4073815a0d3c03940d38432086c063c021158902c635a86bd0b5901ce03980ad024e0a0c058827904b6034c0ac80c70bfe13f2069c0210df6034c4ea82b912424e620acc155015a02c4093827904b601cc14185fb0bfe191437d9351124a0a3c36a84a5268e35146c392e10532012c0ec40c7815a02c4093827904b2094403982830bfe1784a5384f7018e34746648c7f1c5e345480a835e818f01cc05681270506149427b85ff294e008405886fb02b205b41e181eb15de339c6a58d3507a6156c0a680c70e7a222440989b10fd62dd40c28cbc83d702b4058812704f2096403982830bfe529c32286fb066a2b1c409840b13624d445a78be3065633a465182850a7614620b6c0ad0162049c13c825900e60a0c2ff86450df6323c5638813081626c49a88b3d190e324463582850a7635f20acc0b100e602b409382830f5649bc23684f701ae149413c82590bfe1784a53865302b231c46478c8519121e5436184050df245747c0909311d23da444388670c1a41a20acc01100e602b40938283016213dc3d5926f0a4a09e412885ff0bc2529c0b68cdf1a9626541c282a502b20ddc8ac8e2b067e41646a6416da906208440e888711c61cf466d835f1a69049e056808300fe01cca538653004202c437d89cd03d6096413a932b0ce205b4192879f08da4d3c06d828503fe2424146822f03ee088c14d8335024d0a6e6518b4f19c62624674422398d62cf46458989192107de57782231aa9049e05886fb015a01fc0418073139a07ac13a816d01b64cac192879f03fe24241178d45005e07dc16c81270a9e271c1578e3f22a908be0088225141507fe90680b083ef004405880ad00e627340f58275045e05b20f5c0b100e602b4041807f0df619dc13d82050416034c2fa85fb129216b40eccd4505cd05b61928488827f009461c4131827e4e5a071c47f08e22b8a039c0211cae02b405881311362038c576807302da0edc15f830306160db434786bd05da249400b80db244234cc24c915108e635b20b6c01101c6395c05880ad004226c45d1807315da1bec69f816d16e6089440983b5127e4bac03f808328321ce46b6890912e2543c100916701b611cc699416d816202b40108e571362038c65d8ddd0e322e8c1f98aed19ca087c0988c8d0a7605b4699934f050a4f1c2498829104a220c41a88f111a61cec1b684d109c213e46a4416d8162))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec78441eb807601c40f085b70aba4c8c11581eb1c62382445486850fe63c243d9823b902e4d1ca0c8ef91e4e23746d741eb8b6e4c8c2ae83fb0ae64d1c35383fd2832164c00b92c709ca0a4c11d81ea8527155c71a8e231b22109c68c423b8b6e157445486850fe63c347758d971b4d08ae0f080710b6e4c8c2ae855b04561344716934711520ff4a0c8f1f0d0a1fcc0a88f070f66205c11bd4c71de908ae70b8e04807701c426684d300763b3c104d3231c0900ee0f080710e6616dc2ae803b04124c8c6fa881703d508262ad85571d7a37c427286a51a8e15b46a6403b841237c470f8733007605d46ce933d0fb208aa117c0ef267908ae2ae855b00a210442c383bc8413157499193472832377c7068d9b1b1907ae3428dfc83c33b8c71b855d07f64d1c1fe94191c2e164c79780171b6e3c8c96394ff09ca1fcc6cb8efe83bf3bac3538ef883a3389c71886a71c59071e2ac85570a1215cc6a741bf9cca024c76141a980e639e20cbc0731d11063e27292c682a306a46d5410389ca0fb2077c7fd1135037601c88a8815f115c19740a3813e028a038c0731d2d01ae8ef8d6f17fa2be42de8abf03a1018e0c88007044a120c580841f08c208aa003c22500d6001c031857300e23ac4102818f02864eec25f810307fa00541fd8591088e0d8c14f407180c601ac010822509ee15e408180dd0ae6001c0a184fb0142006403880af017a02dc19e8e5501de2f34aaf83b51d76111c517893f1d82065c14940ef8286018c038833d1caa054c2b98bd5037e137a057c3c900c501c603185731a120ed40a180b7017a008400c800700d613ec27b80630af2040c03889090ae608940f08a2f031e0d8c14e4071a50e16649438a5507b501ae010801903be018c24c806b0c8a089427d84f70ae615e408180710cee02bca288153045e02f468440af89321914050932b08124c046b7818f0d8e312410040718042018c24c806b0af24cac010801909f613dc0318579093201ac0ef88b126a201c433b825d0c8a050c050833f04e617ec2d68209060d01c62c885a106ce17ba035c14300c615cc74c93bb015e06340c58021003202f4017806b00ba05fc0318499038e050c050807112b20cfc1854071a77602bc0c6818b0042006405e802f00d601740ef820309be05fc0318499217a071c2b981030286089422180bd2776008411284f700c615e408180dd0ae6001c0a184fb014201c4077829c80e32f344d28071047501ae9dd80af031a062c0108019017a00bc03181c7031e080c0ef85730206050c2bc800701424b7403581ef069e0fba057c1df00c615cc0818143044a008424c857901420cbc16d89d303fe01ec0a8839f015d077e0a180630ae606fe1da8a2e81bb0b241f1845d0932191406e4103828607aa031c14303d6040c0bf80a100c606fc081817f2a2506fe0778d8e80c706fc0ef81032832018c27d8b2100e644620efc1030286089403f80831d8906fe081941900c6050c27b84fb0142008421c8db1098601cc5868d3f1a262b9423f91128207018c27d81030142181c21c90ac8207050c0f5800709ee040c0b3cdc102463d241fe41038206018c0109341238a29fa081c00709ee040c71f8cf51b82344c68a8d1709464452081c06309ee040c26284c3002e007c2cd83fd1356446c88c8acf2225048e6e08e171859040e0038143076a0a949dd810280c7018c33840dd9556433c262406381ba29643d58e29000e050c27b84fb01420894010934700c62f3c6b784c3024649bc754412393422c345e2410380e6268408140638bea49bc1a7806281bb29643d5941d09f600840b4817f01ba01fc26f926f2476291c27940dda8321eac33982ad00e6256a068c07314ed018e768807a800f13dc050822500c6150c2b98575024603441a1864b0ce6089427b80d100c615d40508543000e0ec41cc822509ee03441a1858f07f613ec0508c7b00c615cc2a185750246037423081bf07f2050c5868167066612da0b3c4f700c615cc06e820b02860d7496840dd844a13dc06880630aea02842a180070762050c06e86fc81a30894031857509ee02842a1818f0ae6121c091891501a207240e582a0824712bc20c829b031e1f3a031c4f7044a018c091820508b612ba091c4f700c60fb42bc81430142089409181ff06be001c0a784590702147c1cf83b08247018c2bc84f70142063c0c8812308321f3c14d41238286080c11280630af213dc050818f03220ec402f81810666004c1fe82c909f61234091955f0e4e0ebc25b412380c615e427b80a1031e06441d8841708b212340a18203044a017c0c0833300260ff416484fb004200640b385ad06c20824393812303ca0eac25b41238286048c184416780c611642bc84f70142063c0c883b100be13ec2c986c711ea0e9a031c4f7044a059c03189bb1d620ff41fd8205031a06440098591088e378a0b3c4f709f6089414b816900be53ac2f18599056e07fc230816680c7507411b814309ee0894199806303ca077c2158205059212dc17e872680c705ac112857f0eda050c27d80a10a0e001c03181c70a3248c490585a12abe143a28cc50700c613dc1128007038e05ac0a184fb014210642cd8c7b0a1f2fd4184450789ee106c20f8599056e13ec05084f7083e31ec2cd841b02d60ccc112857f0ed2507411b814303fe) (ReplayFast.packedGroup 6 0x1ac03980d51c5e03fc19189a101b64d3c08d814504ad03fe2ff8311060238aa06ac5ff0bf64354a6b90f680d717fc29280650bf64354321802b003204ec035855280cb14942ff811d09fa00ac00c85ff00ca0354102819b032206642fa85fb0c86059407f8129087a16ac0348d4481ff11ac272851c81ab08140c885250c86154c28884fd01fe390c1a64065805600642fa85fb12ee149432181710bfe0cc403280d501b6248413784fd0dba08043cf855312ee148425d8440823b14940b894d70056006408e833100ca035449081d31bde271c0399116823b04c40b881650bfe17ec86a8275023a070a0e9c5250a95070e152829f06e2070c21d819c826305c40b2802b058604c20e7d0872236445c88e8733222a27247b941cb892a01d42a541559c7205fc01587070b7a05540ba87651ade0c4c5e786410b9e22bc0e7843519e1055638381550f56072c08c83d2839705fc0ed41558bea38e40bf802b00321c1c2de84fd03b205540418b7f03be358c08c83d329be1dac5808d871e4a154c0e58e9f03a5077e0ec817f00d61dec0f541d983b238ac0f582f703bd076671c870716fe05ec27e815502fe00ac2de8d6329be557c0ef8b011b0e2e9c1ce83b503b20a7c104c093154907ae2fa802b00321c1c2de879f05d21054346897d1601077e71c870716fe05fc3b5877b07a60edc1814119869e077c13c94b30231077e2ff85bd21aa1914aaf865d02324fd40098da08233190c3838e3b0b7a537c6b1833f03d6077c13a897d21ee43bc88a90d30232443a0f5c7071c7643dc3838af90d1216f46b194a723da38ba0f0c0fd0539077e617807a83b700ac00c894d0f3e01ac0ed8e2a80d71d2c03541db8e0e16f41db836080d71c1c035802b0032102a093c127125505760ae849483a3137c22741c7818a14020dfc45908310046008932483530044917419780221fb2038c6b500e1063e843803d2051040e0398102822f0174919826882070eec01080a1094e127c23340ff820a0dac07f409f813e274a07fc44907a903d65d7902881df116c0ff40bb8d2e344a05bc073222102a608b84cf2989026e00380be812f024c04ac0ff003200fc4848aa5000e12cc24a406780ce007c02281c1039a003a049c095012e0cba038c6bd126d016e5828d188023004471f81a8807700cc054403180421262008c55d0ab201c4018801100b600ec6df93472832370c6ed8d8b29fe1fcc3d9887311ba37441fe83fb0026163c20f85c709ca375a02dd3bb002100ee9918011807600c403880110042016c0498dcd1dc63b5426984cd1be23b3c70f809b0fe64aaa04dc7b31086026c2198ec2813704841c9810307e23af40cb8e4881270084008803100e215642ab8dcd1dc63b54399886d1d86024c3f988950a7e067c1c9818f1be1024e0188dcd00e23b8c0088ed510da3b0c39980210ab2155c04d853f033e0e4c6f88093038e237a04dc0711dc6016c44d87fd0135024e038887309623b3c3d9803b1dc6004476a886d1d86016c6f8809302063af2049c55d0ab601442c4405b80420064008803100e215642ab8dcd1dc63b546ce8733016e21b476182d5033e016c29f8df1038e226a02dc5590aae067c0e081cd0a7e016c44a884310e6024c25880f51d9d02de6ce80111daa01c42698dba81374aac70f4093813602640df401180e23b8c077801103b63adc39a8bfd0076075c6f885730aba15642ad85571cf202ec05b80bd012635846bc8d75120e35a41e184d1102212f476740938ab2155c2a2809107662bfc68183d5059a35da008c03b01de075c6f8857300e23b8c2db85590126387c2a9873103a21fcc3fb88731186171c76780111d86184431386530172127a0e8c8a900e1071e3fe818f9152387a049c03b01de15cc0388ee30b6e154c3988021017e026c04c8ec31cca21dc0498843117e195431340ef8062373201dc7bb00624eec37a4031807601c40c7875b0ea203bc018811589a60372077c7bb01de19fc0e381150cc9071e3dd855d29ae05d43b08d9b0f5d063e01d869b0ea21eec077867f0d4e063c34340ef9c2e1eea01dc1eb0352071c01d81e100e2074499180ef1bbe3824117853c81df01c40f0803b038e06a40f581d1264603bc115803b03c201c42ab87330a7a226c44b87fd118a22a4aa88e1900aa350c2b68d3c81df389c7848dfd0a7a03bc45441d18942157429393230d4e07446fe934707f650641fe88a91e1a164c6d380170fe64b1c3d988dd09ca077a0f5c1a9038e00ec03881eb1e0e12c443d87fd264637f44548e2683d706a40e3803b03c201c440b81eb041108de1fa85208413156c9a394191c2e3c7c11b8daa83d7212c42387fd0f72225c258853d03a222a410441c7807601c40f0855d0faa216c44b853d0aae071c0c78e30838f15cc69e418f8aba05463ea886910bd00ee03881e10b6e15740a8818f0076071c76784d11be207ac2b9849508ae368c19841c78aba071c0f5c6851d85065e2ae855b20ad00ee01d8196831f00ec0cb857300e21a842ad85571a8e13e46aa41518076078403881eb0e621a8411583fb0ae64d1c1fe94191c2e164c00b815104761fcc99e8e2d031e0a4a11dd4190aba156c3d988430faa369c7838f0d298e142c58c81de82a310bc40b86a703a23bd478f855502a108ae2ae8e31267a1fcc3d988430faa)) (q (ReplayFast.packedGroup 6 0x59e22584290cb23d047d4841d1bf63e64398873508be11841f282331f0905767b384292181056e0ad900120ee476c7d291e301ce1f1a0adc4290cb23e8c4fc8fa8829718140018600808f011c26b4149890e09e209dc1671b82048c1fe83fb0b2e143400b8593193504c62dc8602825b174402440fb804200642c7859901f5012602480030ec904a60399024823b08141f0411981ce16e412792130ff6002c2fe40ff876a532c71980bd0fdd032e89e86ed227103262b987b4812f1cfc3a28200812b097c0ad4057800619c200dcb150036395c5a780c916e2015c1688b7280af395c5a7801b011a02545b686c301922dc42f880732ac61e5493e883911ca1be42d9881f11060d1c329802b14d6276423b8057167a0d1404b4057a9061b242e4885700ae48b420640c9811a395c5a78795003602545b686c300e60084535821f07be20e441e888311ca1f4404f8b5f0df2032403680ff167a053439e86c901962da4201842328b6224459540ff8192027c04a834506aa020c00d807316be000c1fe89968193023472b8b4f0f2a006c04a8b6d0d8601cc0108a6b043e0f7c41c88e5013e2d7c37c8003110608c406484270d9203fa064c08d012a395c5a7809f16be000c039801b0f2a0084535821f07be20e44418231019203fe59e83451cb6046499184870045032604a8b6d16be053436484e10196100c2508122813f01cc00d8e57169e02343ca802114d6087c1ef883911ca02545b68b7311762d7a00dc01b1cae2d3a00dc333012a023449d80730f2a0cd459e8b150042054c535809716e208c45af80ff16e6144c595801b19da0b743b992fb04a2097c243809f252e20d468683850ad60dfc21d82111a8a395204fc2dd004229ac062807301920ac45b48285032a1cb43ee8550803700845358b5f01fe2dcc2898b2b012e2dc43d5821f18ce02343ca83cf127601cc5a3801b07ba20d494b8825013e09440648b69091a26e204fc7ab0462054c04a893b081e0ca43e287730ef60b4c93d8b6f07020464041807f0e820b6404f802e82333954991807a81ff0084535809516da0234039892f16d20c5c23f85e9043e0f3c03980c51016115412883851a62014a04bc02114d60f3c04b8b7303ee13c41c28053113e34c42b5929704b20a1495b8b2a812f02340108a6b0f2a144c5958b5f018a0f3c039847d290a29bc44f838500a64a5c28a40959cae2d3c04a808d16be13dc5b88e57169e01cc63e89d9044e00ac535408d811a2dcc04b8b75127224f4039802114d62c5407f84db1b0a3ca45a78251165618e406282b5070a014c0a584f081ff2dd407f84db169d03fe59e8097011a2dcc0108a6b090208842b38b75127224f41e784f916da05343658b5f093e521c70581f725122da41c280530806516c0a58b2a811b0234692808d06ae2dd2046c08d16d2190c5ba94a51629023658a802b14d6025c23b8b4f0f3608845ba80730ae229bc7b5889f114a014c94b8861243a0d6ca058033011a2734595408d93e2023444240ef92d20612065c02b14d601cc236848d07ee2da204bcb7509f62dc204ac02114d601cc1e78b5f09f22dd427b833516e22cf423e86dd19da006c537408b8b6612d200fc01f0056006426e401f86a600ac00c8c57003e160a033c46b1d8232fa00fc01f0cd22d7499b85f91a021e940158019030a1c044bb8065176a11ac10281fd08620efc03d401f80561e9400f932304c2019c04581cd03820c6c3ba809500f6121c8f984ed01dd02563d287110cdd022e00f80450115019e00c86cf0196019c66a401f80564eec04b8025003e3b1c04a8c5d294a1e9400f80cb040200ac00c801712e23404081866f1fee17e438894bf12ee01ec09680f117fd025e07f93bb0f4a00ac00c8c5d0196080404b8119000617cc2fc92c30e2252f47fb807b048a06dc5ff41198f4a03fc62e866e81ff4eec02f806906a601ea06ac06900be0572065c7730da2032a05bc05908d5028e61b81c715b50196100897706dd018e0398c328007018c9a380a30bf617d401580190ca6019407f811900e6445c8438f731fae03542dc8f69035e02243058613000602dc2d690df01ce1a24345868d00aa08dc8894119a68e01cc88d40ff80e6019403193470bf617fc3299117210e446c2dc80d501fe537c054911481ff4d1c032812f031e446c84380630ca61cc471586930532184c86f40d5a10e16e4097818f04961fe446580ff223901960398063268e40a40328b7e80eb00dc565406ba31245f42128f9280c7018c2b993470f5619cc03581190bfe124c29280a30bea3f144d081491a2501ae0318573004f00ac00c802680c700ac031849500d5018e08e85ff09fa17ec2fa802b0032190c031866b01aa08041b284eb039601d40818548823b17ec2fa802b003225dc4b6854880c7190c27e813718f248ec459879f0aa6152403184e50a123c5a08dcd9509f903fe39989010b161a4a035c24d00d5028e051808300fe00ac00c8093005e05d40aa827724a23b1a06ac4fd09ce0afc174850b0401028e03994b304ea194c7eb911b210e22dc30586112222028c57e406ba68e01cc889406584ea535c0b8806500d619a4335849509ee0fcc07f80731792073a035c02b278a01cc126911280cb05c4a5394d70bfe17ec86a82750bea00ac00c86430a4a019417c84fd249a) (q (ReplayFast.packedGroup 6 0x33740158ae500e6050c0038d3d0d2e130414a8be3056a18fa0d0c4731c8a34aa06cc55303423dda046cd4319ba1b8414a863f071a0364046409d813a02942354311840a4f8a174c17b08761d1a0efd1fb038d05265c2814881270b542be82d5012608c40b4819304ea008404982d509f6026ca1e81de8137126403982e881270b54010803f0126026a174c0e3036d0b560108a7b05a301cc0b981b68237319492c876b0da6046a165cb2d1ef10586001890b02c10ace00191c484230b2c062821913da0e3441e82110fa250e2123d297048e0aca163d201183e0b1c55e42cf8006318c15042c985f6058c152428d82ee0b2414e828d027e1c440018495287a0e5c86a42c9827e000c164943d14a205dc18e42c982da071a09fc0270b7a1914388802b0032000c0ae8d6f21aa04fca1e867705fe0814152949d085a537c51784950f8605b44e39182804f2dec001802702ba1e7c081802b092a53841d08e33053a056c9cb95190b7a0c24780943c82b70a9414e815d02b64354391943d2a310b063298731210e37ec88d42bf85320c2a0e7d2e5039e29ba15bc04b05810ad619e916285630cf424842a9800e338a153cec1116a11aa151c5cb00a9023e236808e83a30d3c0e8401380263882150c0030551056601081588417000c1ca41db8e56076a0dfc5d5037d03de10580f681f70d1407d4297831e2a3a14ac07319dd0a4e1b6838281d303a473342898482121213bc20b0545058e010816281ef07ec07b426985ba0ca2133c07318a5098636086be849f33dc5e141cf8042159c12780bb0a6e073a127c24f08fa347c29a8d1284af53ac243807a849f2bc429a8ae4849b4d3c226943c848b1e34a1e423b9cee12640db4237876e53549e787dd0db61272119c47f0a3508be30a832e84572f6c039876b0f5a1e7c5db8c5313c20d1c6768c04844701cc0db9347044508a69a38227804201cc11181b7011e50645fc4223a64611b400b8073000238fc010822328320a0c5e1830b079a0e146028e5518a5088e1f48a59093d068621081a0802f4d1ca0c8e3f1322088c991800107f60ff42c98017044e08a43d487a503e208ac18541f188da07c40b6422b80e60e141418c5284534854963812313261652113cd131a3201cc1858385044e1e743d48d1f265e3322113ca2d1322157c420422387fa005c1fd8593268e38fc3d387130da64c8c42041f18c4a29ea04fc07303e2079404f4209804208220dec0210379084e0018b488423031410f87991a1a115441a85e1252e08a413f41eb99ca11fc56241e9893e06da0efc15d0e1d06d6866839d19f90616001828281e3099c15e40ef8ee60bd41964065804200643d285f30bf205d438387010e22019433480ef030a25dc18380f1053d01960e380030be6008427c8701036a17e43d2801908da077c32180650511077e01084fb0499076e14a837c83b351d400c846480670dec7af80331f9507563d28e451bc905e60398f7081c705e40718d3308e62bb20e9c46d14f63c5c12641cf8206006a056c0ad1245072e039910a838f01cc0db40b780be02da0e1c2830006070638385bd171d06de0db9347222506de0db8001222506de0db8f7522564224a7f87fb0f8200dcaa4911e836f506488941ad8be2069c5ac41998042079a0caccd922a9064e21d829e82df00f418c415d8b3216440a5415b8446052a083c70d0e020192072c6c303510376a5b88a8811f50649a380011c7e0ff409183fb0326005c2c992c7099219c46f384f50ada023c0f486a1144a11fc6ac408f944a11fc6ad40798ed215fa01dc0730a5900e668b8b5f0a66347a000d3bb0001005606b951880034d1c9918039000203741fe941900260fec70b89bb0b1e400c861907923c23e9c7fb841f29fe13ac3fd87c10f92039400a864300f2205c22d81c1237a45c404781ad007644c203cd1e1239e039c214807881cb3e9c8018573020e05748e74015800200e49a380dd28320ff400a8e1707f616448f08fa7218653fc3fb8815200644c4072815b054e0b3c32f8173239d056e10985e50aa505460d9801a81bb4c8c01c80011c7e037470b91e52186400c08a907881bb00e40008e1723b900e6272848e800350642288e3f02b64eec70b93471376112c1fd858f07fa004c20f84e5033213ac7fb85af00023f3c85b881708b6116485881c1217e1ccc34240019c7e056c9dd8e171376112c1fd858f07fa004c20f84e509d63fdc00a932300023fe40a891b510d6117c01c83e5036d00e67fc816f01ba472a000ce3f02b64eec70b93471376112c1fd858f07fa004c20f84e5033213ac7fb9323102e116c22c81c1000205448dd8f9920c646e4a7f84d30071000680083a3000206520e0c573036f0d341194199a18a478c8e890051f5253fc40b87f31e7246fa06ed06d216e03748e841959f9e40147e08f410e660754a7f8fe70d5a1fe47f488cb13960bbc7f0415d88520ee20add3bb07f60ff470b93472832163c2d78013083e13940ad815d1f9e3d9c86080e70cb21bbc68d415d82ba06547a0933d27ca0eb20cac65929fe059e3fa87b70bda161c778415da00204647d2415b87fa004c1fd858f083e13949919419277647c49a38e171c7e05740ad8e17268e50641fe801307f6163c20f84e502ba13ac7fb89bb002a16bc99193bb23e238fc0b38073225d) (ReplayFast.packedGroup 6 0x784015802f00e608a400d911702ea05a40bd9029080a0412017c02b0032000c432805701ea079c252816d19520474041807f03c2153c16c8619005e02bc487411d92fa084c08e848703a504760f080f50aa65064039817509ca04720f0c3b52a26040c0f094ca83a7000c13d412581ea05b4321821b03a6000c00f803f024a1ca20e9c065043505b60b681d2843703d46f5420f838e4c340b640f589f6083c114802b01ea000c6b7831302ea13dc01d8129258e2d0c01640f581ea19c2107c22901ea0fa43d5802b0032083c001866d12fa034426a80de841f03d41f487ab09f630140b482ad0ce503d60ba941900e600b40858573283205d427b802d00e6083ca7e80f4841f1eac24685730af650640ba84f7005a01cc0158313043a433c10780f4842b21fc14641d18e32078a0c3c269079503fe07f8bc282c3086c5d440ff866638bc12c80df04f2024c83e40df9c5e0ccc5e1822f01be03fc2828c2500721414612822102a6194c5018073278629bc45282b3243a01b407980c103a2061a07fc0df03262f0c7178513186d037e5e18215199208bc0c98e2f1786087c062840100e603fc68680df107903fe159806d1122487445293c30006194c501816110ca03fc2d2422f83262f0c0018653140600ac717833300e62b0c56d803914de0e14413886504790876001932a830f05840c34193800e08c471781531786000c3298a0300560ccc41388650fde10140c940df8fa203cc03682b2807300e406f81a084372f442378b1281bf00e4010821514f500e668e8e2f01be00e20c3c3850a5e046e698825f00f3008400c82868073008456980070666006c0c380070462054c010846d0a4e00e46ca93c502361dac3b680e309ee121c1968469098e01e20c3c007181a087c3ca807307ba20f441b87e511b6061c68f812f0435061e0c393131a2e266c659421b8666458c65984e30059037e5e1846d1c5e037c05087a1066601cc01089ad09ee365456f8a6915ae149c2a08ad50f2a086c56c84a318ce130c0b083b7046e2b7455a83870e360b5c1b49171212a4a9c69640df81421e842368e2f0666087c10a80df09ee365429385411a2a00b468e8d17046e39dc659805306d230d206fc0df01c50856236805683fb000c6fc41f18432087c5a641df810608ba00bc353002d074e24a81c683830edc10a8488836b0edc1a783050606263c2444195a8320a0a002c2eb000905be3b584e70701056e46b8660809705140254155986600b209fc01b176e099c096c38d17c1047e0398b0482230444381411d81ea00b2082c1af1fad02b610e80ac82030b1c6098ab3058e32ba07cd49f098e0c12023c047054902d606283490a02091c41a4079840a07f403c852081370654094409182de404a024c331027a067201dc0210e0e00ec17e80f90b7a024c5c7403b80921734383812d0076024404d87ab0ce5026e2e980930c0e0a7413c809b0b3e166c2de822318520bcc4c54091812202d404981c0816b1c1c01d85790092024424c85bd0b36056c1e34091807601242cd85bd049e0f1a01dc091009217342cf870702ba166c21685d30b9e04b42de810108da127c3358495000603e408e943d0666009c17994df054a0a7471982a3054e02d40fe93e9007504060808a7b038d040602485cd0b3e1c1c0ae859b085a04b42de80f9027e009ca6f829d0546074c0e3409180921c1c0488c7a81f301242e9815480c3174c030814a8173126c0ef4061876e01842c98591020a0dac07c8273054a0a7471995191b52514405c40f981f20c14164830881f30dac03085930b223c046d482a5053a38cca8c8263017308ec0a2849080c327941d282a500c2174c08f92070eaa1c8c2c88c93020a0e6c11a84b90c0e153405c81b503e102e612080b880c3174c08f83a5240e1d542c88105046a12e4120806127960a9405cc49f020203e405c89b31a5e27bc034905a823f1c8c1d2874e80c3174c12780610b7e1a0c2b7814a80c3093c08f827300c2092412c89e512e60a4450e859305690926030811f076e06d6139924105560a9414e815d036a5462030c11f04e60a5403083b705560a9414e815d046e5462030c295023e09d413985d304de01841db89a1146a466c12787310556041452982a5053a0574234951904920d6c11a87f9106200841c791fb07a2454214ac24f023e09cc12c89e5052a36c415ac3b71b510a562b7811f849e3d1c4e8860701220ffca8183b70e461c841858305023e0a549c4814512510a5600e8061033a0cc20aac1551c7e01ea12ecd2f19560b6a127d34700e60b0211dc3b70639088e12e943c83e307c40db421194be2a1429c8a8a8343093c0158b0e811b0e94470402d9a262f541a782b5011a34fc0108ae508fe0a545ea8073005a310411d8be3044643da016cbd50342023414a8021056a001c00d8d3f1a8217a466e8ae5043e11fc0398639042211540168d4300a608dc5f142b589f6068214ac1a10cce2f520d0c08d1a7e34f423d82d0811b2f5401594a703420a5427d869701190a560d0835917a906860d08bd5141e05820d0cbd5294e33740158ae5000601cc6a18295003627b441e88a7056a0684015801b00e62f54a538cdd13da20f445382b50fa200ac5728bd5294e337410f800300e6391469584e926110ad669e8697139d0a566a08bd5294e)))) (q (q (ReplayFast.packedGroup 6 0x33943c887970312339a040c52b0806020208bc0d114ba2b342b9801b035e3b5a04dc09b0059023e0478b0a817302e40b6410fa4de3302084c38b03a100e61e78038820b05a41604103843e074a06fc77b02dd004e00e801281ab07ec13b40bd840a042205cc0f50a8d025e00f800705a9007e1da80b90286025c08180bd003e07740c881ba817b025c003816d0f4a1c449864097869e001c04b81a1038d025e05c94cb039208941a782db000e05b422d846d01b601cc9dd814325d6149c52c833309e602f401d8097061102f64cb8c068173041405c87110f4a050c1da81e5003e001c10740b981720d3c00381a081730d3c1da8e69031a064400380b902da371412240b9838e050c1a783b51cd2062c0f28007055605b405c80d509f902e6003814303320794734818b055602f40c68a2f044a0c442cc811702fe0ab2038c1a70be201c40d640b1843e056a04cc64f27e9025ea6580bd043607fc0ae951905c609bc003816c812300ec183408d9e8a07c2040c17328b501ae11a938880d3000c0ba94d702ee05940b8807b00d62d2c15082cf00d21dbc146406b8102000c0ba94d702ee01ec2e98171028604bc01d81c7027a051448d815d1ade47cc198818302da3b4c00d8073278a13dc1f480d30a4e4b3404680911d2615b402981b90fc220dc04b80df00d60cac13389ed08e634da04bc01b01a601cc00183d7176d02460a1804909721542046c5d300060074136896b04d502060ba94d702ee01ec27d84f9090e0a840b640779a5e0a8c198401580ee1ae400a84fc80e3087c0ab40158102010ca4e803b004e4ae400a8c21129e01c42b98b8313c62f0a00ac043257202043d0949d0d721ad403b803b004e0ccc19e80150e46049c1d389971785005601d86b90142010c18a87a1046a08bc0408e33053a02340ac86b500ee00543a983a70a4e15cc0308bc6802b1af439f871f002a0a9a046ca3b04021c8c9ef819d05720b6a040c0a102b208d43d0803b00860cec14e8e3304fa070411f93f50e4608b203bc10300ed01d603a809080ef010c14e808d046a1ad435e803b004e010c04c849701621cfc3a2809704921b74148861f00ee13dc2a580b9256607e404040b9970602ba058c099011a00ec013804301621da49ef872109ee4fdc04c86bd0d6a125c013810f017209940e0824c81631d4c3d082d4811b0bcc35a86bd0076009c02184370e46188404681db04060a1c0588a150db226fc05c410f804e025c1538295082602e203bc20d1c660a7411f827c80870ed41a7807302b201dc0218b3b1785010e168807705f64eec0ef8159021e010c94e8663061a0bf414b410f847215cc08780aa8087446c7b9804321a501de9dd81df02b20b5c03b89a11e8e15cc087c0270aa501de16b82d100762d5c17d818f04961fec3e087f3021e056411a82c71ee62b4403b42d785a20bec0c78235205200ec5ab824b0fe621cc88e94bd09b200eca5f9115161a49c2168d3bb210d0b1e177912d061a40a488e8f0321dd077e9dd82fd05f6028e03981548043008405140198032077a023c021008d040601081008583006417442b780321d1a0f5c02103d508460108210856b008458440b1803202c2159c019056d0ab600c8c5483ab00840ea41ad804206b2083c019020d023e010808e824f008409342ab80322e62084c02102110a9e00c847080e30064038420d80420832151c01908890a5600c86b681c70084071428d80323512143c0190b5502ee01080ba81db008407642758032355a139c021154909be00c881084cf0084512400f8032003a131c0190b4d097e0108a7c84b30064614424980320d92123c0190a39090600c899c847b00643ef423b80424e5a0d3c021034d08de01082e6846b008466a422f80423b1a10dc019121102fe01080be8427008454041f1804229820f4c0211519079e0108a9a8397008454b416780422a420abc02114e104ee0108af08173008405c41238c86148a00cc0210031018609d8695024500ae5c2848704f5009e013803b0729009e0b38027005612341bb402b876e055a013c395020600ac1db804702ae009c106801f00c201ea0b3c3b70eaa308401d8b48820b0cf40f0405780ae2f0a05ac21f00e60f7c41e8833152a1a742b684b917f632cc4778d16814701cc6898d1f1a3a2b4c7358d1480af082c68f800310ca32a40f3878f03d2028c277887f0c62059c1c2800700ae11b408281e7079e037c015807314d202d459441678006219465480a310fe39140f481e70f1e04141e780df005601cc1ec8835252e059ca65829f14d22ca45b082850c79059e00180a310ca32a443f805703d2079c3c7846d0056029c0b383b514d23a74594416780e64eec88340a383d2079c3c7805708da04141e780df005601cc0f880a702ce26c41a380730145059e0f381e90426059c1c48cb282cf000c3298073221a072c84285b102ce1e02109c05708da082c08281e7079e037c03983b50bb907c602b846d041604140f383cf01be01cca6585dc83d3079c02b846d020a0f3c06f8d7b1a3201cc0f389ed106a209402b846d00062194654802b10fe07a405382a5053e0e7414293c7196507a61c6878f15a63a7461a41e7a94e33220e9c22103e2001c669417b88da19c2082c3510006194c5018c56815f008453d81e881072c345f1402f8106) (ReplayFast.packedGroup 6 0x242fc804913be00bc60240138082007c02b82a1268e115c01d8019004e00749a88013014a0a340258307064e0ac200ec05700824d1c2e9801f0032190c013802f2712007400485910e1d0026083800880af007c02b8059264638fc185405780ae006402d811e80b3016402dc04108a619c202cc0410032016403983851c8a048c06381cf00b50166114801f803e05ec020801f02463914199802f00e6031c1a38bda803f009c15283b7004e007c020871102ba115c229829f00aa02d402c80bd05b5016600f8027053e015402c8773054a4d1c020848d08da00ec199802f1c1e0ea417d872708e90166013801f054a19ac02084570c860a4c100829f014a0dcc0be8320803f010400f87a52475007e9a38059003e071c01d80610f3e01a42a980630175018691d804080b300bc0208d6f02ba006432180270f5608c40088d9502d613dc12e93471a5e547c0ff843f07ca312418f82b28083009c1f5403fa68e01ea014d45b07ce0a249708d82803305fc09280f500520064020802f00e6016401f8e53018e01840e78bda80c30e1489d805280b300a400d817f01ea0064020802f025201840398bdb0362073a01fc02f14b2301200cc02f010e016402e86b11b1200fc338801902da066405b8027065e01dc14f403f807605fc013806502ba52cc017808700e60de407a816d0c8602dc0ba86e70059009e0178027007e0de405f8029803e0782013c06b059200a4013806b0cd64cdc01d8043012e01f40514029838e00bc0148525034100a6013806b0e22057463c8029026e085414e951900d200ec1848375012e05ac0be8235046d00a6021806a804f01ac00f802914b2009c01780c7025a006a014c06b00522964199802f034224d2014c06b00860cf41a98a59004e00bc0038e4509ee08d420d93bb00522e72035c02f017207849dd807b00d600bc05c93bb00f6318c03980c1960a015a05cc027149a4d4407e82bf0c8a38940a1823a816b145c16d4077aa0e066c02a406194b2031a011c231004500be1a7802f030900ce019804980e643da019d41902f1008e0a98011030100860398f72802305dc007c4f70462001c0a2813d09f6059400785730aea008c00880770c2e16642d0836d0cda1b7c01080e3038d00862cc861704ea10f424381868023008c007857309f605d427b80070066391452c80b9018e00b4030801108c6345468e80210f2a02d2019c023001e15cc27d813d028a01cc1f4803301c606da019c07309ee09bc0ec9231090e1dec13d81c51aa1008e007857309f604f40a284f702ba01a403b80730c0e06dc071814903b1003e007802304e213ec0ba823107d20124060839d180a13ec0ae827102ca04f40a2823116fe0a7c15d8032818309c41524049854a05740b2813d028a0bd41ce80ef25f647b43b5877b0066181c060896b068100ce0f98502801f003c0ba8bf8802329640c9400f802213ec991817509ee003c1808033005a0a04243807b04fe2c82019c77f0059003e007802304e213ec991817509ee001c95c8033090e176413c81c4801f09c49918175000e012401980492572003c01184fb264605d427b84870b860be413c92fb1809012600793230602170a007c011004613ec9918175001e0bd41808049050200b2024c4f7090e095c13f92fb17be2f742f4877f07d22f8a007c271264605d4003800f006700a456681511dad003e95c80110046059427d813d028a4c8c0ba84f70462001c0078487083e081400e8033009209a4243827f180900cea47824707da014c5794011804609c427d813d264605d427b800701be131c8f680c9259a166c2c9814b0cf253f4262856d0066033410b8a41159a3b5c8fe86e50dd61bb439982672702006c6a68c9104323b647c7860d0c1e06940a680e100210336243825704fe2c845f0801b005a14ec52140338066121c13f8bde806700cc10b8a411dae47f43998978819313dc27d84c7027a037c8f6802307d238ba011c4fb027a4c8c0ba84f7000e006c01680c9098a037ca7e92cd098e47b42cd85930e4a052c2b680231a3e347429d8a1a8047320c0118579037e101a064c271264600b4003801b05160c048a6915503663f92063c003176d03061e08325164a274a00cc17f01e9000e00c8003199208c43d08073018e03040f581b70062036c3278e77284207b40da40c78192337c00c80031992036467386c300e6309c1e280c719ca049c0f585e90c7232e40d4869d0e2a0edc06640c78416000e0648019018e01cc07987ab043a000c7228cdb199211cc6d280fb068a106407a8229160903ce00c856701e60aa400d40f399ca33a406c8cc903d60cac03980d919ce032466f892f19b6240c65c88e3184e2094a10934f27fe328a06cc4fb0031032627b801881831eac10e4081845201ea00cc073015e00640b68643294a2eda00ccbb700e602bc1a780c700e6338c664847d003201b400181c7045201ec0b68643169232a458283e71b9603244fa91168033031c6718cc919ce11f453988a5243a228c40f8793044201cc7b580f319b603040fa80c5184e0204458867718e2094400c833328e1006633b825b0446000c9a88073045203647608b050c3e006206cc67704b607f408e825704820362040c0c719c6332423e8a73114a4874110807301e6031461387931ed6336c0408ce4824f)) (q (ReplayFast.packedGroup 6 0x42c00f4015a33627743fd87c90026002c0038073003e447481480170ae600f488b400b80023fbc255800b0271004e0108007802205fca0c802900260fa400384f7003a0de40de84fb00360094019803109f62f7c1f480c70d6200140368bc3002a00aca1e805d04da1b042c78261108100ae02b80031ffa084a012c05f01ae043420f401b803a004c01484fb000e06f427b83e906aa00cc2b9807300350076014800707d2004c00e84fb041200ec27b802b04f601fc11880330062014c012814f008e036c1218ebe80a701fc04c82b7013a0a7a00ec0290462001c002801302a613ec859801d00a6009416f82af2abe1c3a029c105053d00ce0688073222600cc0634047847e0a7a01dc39d054900e60388041009a013c2988058806701b401c8032806f031c02b8567006e07dc10892e4806f015c1c2825f053a0a1401d4003808e014c0018037008f018c621403780b6310402386a1006e015403082330ad223ac003883f0119018602386a1079e2e4c0b380730206001c1a7956300c21b146004055866a31040238055006e0f3c0378e2f03d2001c2f48b230f3209541c6806a80df0ccc6208047000e01cc030406b8d4220e441b88e511b61bc43af81e280c301840f8806b13d901865c9806f0b3a0182037c6a1006e1e6441c883b11ca23440358b290bd211fc543406b906e236c5c9810900c3305416e809500f1011e00280370f320f3c5c9804d03ce26a44d38007069e087c59c8d1f0bd211fc11983351822011c9ba8845016220e43b186330c6a239437886a30d3e496a02dcc4700ab018c02a84fb0395015601b82cd00c9000e0018b9280a7199c5c94047870a2e4c1c3811b184500460398011003d00ee25484f0804f009c06840158dc20182002c0050ae60edc3d087530e3e4fcc00a891100220edc02d4015876e0c541db87a127ee005402383db0075011e0a38015876e1d5435e87a10ea64fdc610801501420a94147871d045e08ec181932104ca509201dc00509ee0b140184015876e1d5400a82a48037006c0258a64803b0b0c139400584a6132c3d0802d000a1ad435e80550e7e13dc67a83fb0076011c06882591a2a345c00e84a32301011e17682630535001602383b70f421d3c067802d01424d8c27b805312ae00440024047876e02840234069a46a03c43bd939c806b071c73991190cbe00d201ec733007a03742c583bc80cf0ccc1f484f709f63954263808280cb13ec00f40638ace00a2024d34f006100260248001002e06dc0048659223101260008017036e00249dd8659059618a47ed4017836e023c02493470076005c0aa93471342007c00b89b70aee0602030cb1f00ad015602a95148013002468d405b8012027a02cc0090201015e0048bdc80a3002415a404f80121bda026c00901d9012e0048b20809300247ad40458012057a020c009172d00fe00486068063002401840378012311201ac659000100be0048f468053002416a4027801205ca011c0c50186390200fc009015d005e138807329ae005c843401d8012038a00bc017003a007c991911c803f0bfc99a800900760a0c5ee8001003e06dc58581190595007e7b9800900760a0c5ee85e700024cf43fb88c30ff61f043f98843007616e400f91110c2204c404482e50c5a067c04284ff0e623c8200fc03b223243dc3ff9549221e372c86982f9009e02cc18790ee803b3f7c99a8fd6802f4c8c0008f73006e005c88b8733003a391c888401d803a000400b91170e663dcc01b85b70d3a1a0486f801f1fae4cf49c087f30fee161c2c5860f0c1a1ecc46189790f961e442368e750c563854225910f11ba01440728410803f00b400f8bc8803b000400b91170e663dcc01b85b70d3a06dc34090df003a0a6488392ab0ff2232c39b9115003f048414c80450c3e02940b1823b054603e40e6823d095a0e4200ec0e9193a04ea00bc01700330024055401780023dcc0eb8fd7267a1fec3e487c1036e039c92f800b1101000688d93232236005c8469347040e44e481a8f7b006a227400c87f30ff61fd40db87b30f821edcaa78001224500660049035015644d49dd8fdd035e0a949a3801d0032134c17e913c80334234103801d003240d200ec0092236007481a80171ef6423400f9139040e19442149123036e4eec0558fdd226a02a408a81af226244f40888806803f4d1c88d401da06a005c7bd9103211a007400f91390506122c32887f92246208c6318663061a0ce419b86e1079e03fa00fc0171ef640d401d913d292603ac268804d00a244c4a5f9122803b42347bd90d90fae081c01d8b56803301bc17790f2802f446ca59817f220652ec0658017032a2f7a009c0930013296401382a5070a0a7c14280c700e60024199802f299653841ce801b01a60f5c41a800f904a5192004c01300120064040802f001e05b40cc822900e6007403380c0803b00bc00e80190102318c007816d002611b499581d504550076009800f005e07842368e53049e04fa007c0190452004c01783e90ae615ec00e800f005a026c0c080d514cd007627d80231809004e004802f00262d2c0b687ab0032008c087401380320202004c019003e015c01f80410012114c0178c6300ae01a43318461003e00649a894090a4a31e401480548013015c02093470ba6007c00c8643004e00bc00988cd2392) (q (ReplayFast.packedGroup 4 0x4e00080110121003608b802680130044183400580220d3c003800103860c1a000c00127760a94000934705de089a000c005000200bc000800500e6003400382f105e60024236801302160d2c039833318bd004e0038f73223a40a40459118801b00bc02b8353163e4462002c34f00030044000830b054a0a74014800501f9002e03980648003004417b800b00860034000800b05a6001c0a0839d07520edc063807302c10036000800704f201d48cd824b0ff61f040038073205244747b9865701d6443c1f38b0c8003004c00d8015076e0ea41da839d002e11b400c800118661c9c0958699098e03dc06f94d91ede0134027853b0072465427a80508003002c00b801908da0afc8cd80a7000201241d480448003001c03a824b0ff61f6c3f98805000240a486f8f731cea445c09a8133001a06ac0d181130046065a00bc3b707520ed41ce800b057e004c00381c7002e00b400e9427009a013c02c853b009e001c05681ef00810076a6c8a631811006e003828300ae170c01a8019010a006c63186630bae0b84132401b800e290410b803d14b9004e7298012802b01cc032803e8027001c13c800b018e27541698141057e0e741db82bd000601cc01b90f700ce11e2005d19b13ba004c3fd87c9001600540398fd7223a046481481b7096a) (ReplayFast.packedGroup 3 0x2c001803f00e6012c0004003800a4d1c0398002800b01cc1a7822700050006000908a8007421c000c00f00260044000800f06060e1400380050012275402b83b50752031c3cc800d014e0a6411a801500062f0c109847f1d390056002800100d10036002800f00020c0c1db8e3f07520ed40038015046213ec5e1818118f63fdc0064015834204fa004c00f00020022007c073000a0d2c063805706660004164800f06121a74109889310722394002835317be015c19985691785003e002834b018e015c199838500860edc1ce83b510f20a7c41a8285001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33820 : (runProg 6 (evenMask 217) (s33820,get4 s33820 0) p33820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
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
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h76 h82 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33820 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7024,(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R Z4576 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5433 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2694 u100 100),Z6143,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u76 Z178 76),Z3718,Z7171,(R u76 Z178 76)⟩,⟨(R Z1021 u88 88),(R (R (R Z4775 u20 20) u38 38) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2050,(R (R Z5610 u100 100) u106 106),Z2050,Z2050⟩,⟨(R u49 Z2927 49),(R Z6372 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z394,Z3885,(R Z7509 u88 88),Z394⟩,⟨(R u90 Z1333 90),Z4896,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2300,Z5742,Z2300,Z2300⟩,⟨(R u108 Z3105 108),(R Z6596 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4247 u20 20),(R Z7748 u34 34),(R u76 Z612 76)⟩,⟨Z1497,(R Z5176 u106 106),Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z5903,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z6820,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3578,(R Z7052 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),(R (R Z4610 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z5452,Z1817,Z1817⟩,⟨(R Z2750 u118 118),(R (R Z6196 u34 34) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R (R (R Z7255 u34 34) u82 82) u118 118),(R u65 Z237 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4828 u100 100),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2083,(R Z5653 u100 100),Z2083,Z2083⟩,⟨Z2977,Z6439,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z441 65),Z4034,(R Z7536 u88 88),(R u65 Z441 65)⟩,⟨Z1375,(R Z5072 u20 20),Z1375,Z1375⟩,⟨Z2344,(R (R Z5772 u100 100) u106 106),Z2344,Z2344⟩,⟨(R u127 Z3153 127),Z6664,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z676,Z4362,Z7776,Z676⟩,⟨(R u90 Z1533 90),(R (R Z5240 u20 20) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2534 113),Z5994,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z6868,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7119,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4676,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),(R (R (R Z5474 u38 38) u102 102) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),Z6244,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3811,(R Z7280 u82 82),Z300⟩,⟨(R Z1179 u88 88),Z4848,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2128,Z5693,Z2128,Z2128⟩,⟨Z3018,(R Z6538 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z496 76),Z4172,(R Z7596 u34 34),(R u76 Z496 76)⟩,⟨(R u76 Z1426 76),Z5123,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2377,(R (R (R Z5800 u38 38) u102 102) u106 106),Z2377,Z2377⟩,⟨Z3210,Z6725,Z3210,Z3210⟩⟩,⟨⟨Z702,(R Z4474 u100 100),Z7812,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5267 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6032,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,Z7145,(R u65 Z126 65)⟩,⟨Z952,Z4753,Z952,Z952⟩,⟨Z2016,Z5505,Z2016,Z2016⟩,⟨Z2882,(R Z6294 u88 88),Z2882,Z2882⟩⟩,⟨⟨Z354,Z3854,(R Z7404 u88 88),Z354⟩,⟨(R u90 Z1265 90),(R Z4867 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2212 u44 44),(R (R Z5720 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,(R (R Z6562 u34 34) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4216 u20 20) u100 100),Z7682,(R u76 Z593 76)⟩,⟨Z1465,(R Z5149 u100 100),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5834,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6755 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z720,Z4540,(R Z7840 u118 118),Z720⟩,⟨(R Z1653 u88 88),(R (R (R Z5284 u20 20) u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2647,(R Z6104 u82 82),Z2647,Z2647⟩,⟨Z3452,Z6965,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3524,Z7033,(R u1 Z7 1)⟩,⟨(R u79 Z750 79),(R (R Z4590 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1774,Z5437,Z1774,Z1774⟩,⟨(R Z2699 u100 100),Z6155,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z194,Z3724,(R (R Z7208 u82 82) u88 88),Z194⟩,⟨(R Z1046 u22 22),(R Z4782 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2054 u38 38),(R (R Z5619 u38 38) u102 102),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2940 113),(R Z6387 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3992,(R Z7518 u88 88),(R Z402 u88 88)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4901,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2326,Z5749,Z2326,Z2326⟩,⟨Z3112,Z6615,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z634 15),Z4328,(R Z7753 u34 34),(R u15 Z634 15)⟩,⟨Z1504,Z5189,Z1504,Z1504⟩,⟨(R u49 Z2515 49),Z5931,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z6841 u34 34),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R (R Z7085 u34 34) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z787 79),(R (R Z4615 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1837,Z5456,Z1837,Z1837⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6204 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z268 u22 22),Z3763,(R Z7261 u82 82),(R Z268 u22 22)⟩,⟨Z1130,Z4832,Z1130,Z1130⟩,⟨Z2089,Z5657,Z2089,Z2089⟩,⟨(R Z2988 u26 26),(R Z6454 u34 34),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4042,(R Z7548 u88 88),(R u65 Z450 65)⟩,⟨Z1388,(R Z5092 u100 100),Z1388,Z1388⟩,⟨Z2349,(R Z5785 u100 100),Z2349,Z2349⟩,⟨(R u127 Z3164 127),Z6692,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z683,Z4367,Z7784,Z683⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5248 u20 20) u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2538 113),Z6003,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),Z6873,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z7126 u118 118),(R u65 Z70 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4692,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1923,(R (R Z5480 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2847 127),(R Z6255 u34 34),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3817,(R Z7289 u82 82),(R u15 Z320 15)⟩,⟨Z1191,(R Z4852 u106 106),Z1191,Z1191⟩,⟨(R Z2134 u106 106),(R (R (R Z5708 u38 38) u100 100) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3036 63),(R Z6543 u34 34),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4188,Z7631,Z512⟩,⟨(R u90 Z1431 90),Z5130,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5804 u38 38) u102 102),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3219,Z6735,Z3219,Z3219⟩⟩,⟨⟨Z706,Z4498,(R Z7817 u118 118),Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5272 u20 20) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6056,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,Z6900,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R Z7150 u118 118),(R u65 Z130 65)⟩,⟨Z965,(R Z4758 u100 100),Z965,Z965⟩,⟨Z2028,Z5587,Z2028,Z2028⟩,⟨Z2891,Z6316,Z2891,Z2891⟩⟩,⟨⟨Z369,Z3863,(R Z7446 u34 34),Z369⟩,⟨Z1277,(R (R Z4871 u38 38) u102 102),Z1277,Z1277⟩,⟨(R u108 Z2219 108),(R (R Z5724 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3082,(R Z6567 u34 34),Z3082,Z3082⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R (R Z4220 u20 20) u38 38) u102 102),(R Z7691 u34 34),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1471,(R (R Z5157 u38 38) u102 102),Z1471,Z1471⟩,⟨(R Z2475 u44 44),(R Z5849 u106 106),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3248 127),(R Z6760 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4547,Z7850,(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),(R (R Z5294 u20 20) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2664,(R Z6114 u88 88),Z2664,Z2664⟩,⟨Z3460,Z6986,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R Z7042 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,Z5442,Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z6167,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3739,(R (R Z7228 u34 34) u82 82),(R u1 Z211 1)⟩,⟨(R u86 Z1053 86),(R Z4803 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2066,(R (R Z5624 u38 38) u102 102),Z2066,Z2066⟩,⟨(R u113 Z2952 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4008,(R (R Z7523 u34 34) u88 88),Z406⟩,⟨Z1345,(R Z5062 u20 20),Z1345,Z1345⟩,⟨Z2330,(R (R (R Z5753 u38 38) u100 100) u102 102),Z2330,Z2330⟩,⟨(R u108 Z3117 108),(R Z6624 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4340,(R Z7763 u34 34),(R u79 Z648 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5212 u20 20) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2526 113),(R Z5963 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R (R Z6846 u34 34) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z35,Z3602,(R Z7091 u88 88),Z35⟩,⟨(R u79 (R u76 Z791 76) 79),Z4628,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1885,Z5462,Z1885,Z1885⟩,⟨Z2806,(R Z6219 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3771,(R Z7266 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1150,Z4837,Z1150,Z1150⟩,⟨Z2104,Z5661,Z2104,Z2104⟩,⟨Z2992,Z6479,Z2992,Z2992⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4142,(R (R Z7555 u88 88) u118 118),(R (R Z480 u12 12) u26 26)⟩,⟨Z1393,Z5096,Z1393,Z1393⟩,⟨Z2355,(R (R Z5792 u38 38) u102 102),Z2355,Z2355⟩,⟨Z3177,(R Z6704 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z690,Z4428,Z7795,Z690⟩,⟨(R u86 Z1541 86),(R Z5256 u20 20),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2542 49),Z6016,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z6883 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R Z7134 u34 34),(R u1 Z92 1)⟩,⟨Z917,Z4710,Z917,Z917⟩,⟨Z2002,(R Z5491 u106 106),Z2002,Z2002⟩,⟨Z2855,Z6270,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z3829,(R Z7308 u88 88),(R u79 Z335 79)⟩,⟨(R (R Z1208 u20 20) u22 22),Z4858,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2146,(R Z5712 u100 100),Z2146,Z2146⟩,⟨(R u127 Z3050 127),(R Z6548 u34 34),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4204 u20 20),(R Z7645 u34 34),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 Z1435 90),Z5140,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z5810 u38 38) u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3226,Z6739,Z3226,Z3226⟩⟩,⟨⟨Z712,Z4512,Z7822,Z712⟩,⟨Z1617,(R (R Z5276 u20 20) u100 100),Z1617,Z1617⟩,⟨(R u113 Z2623 113),Z6067,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R Z6914 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z154,Z3696,Z7155,Z154⟩,⟨Z1004,Z4764,Z1004,Z1004⟩,⟨Z2036,(R (R Z5599 u38 38) u102 102),Z2036,Z2036⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6358 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z377,Z3873,(R Z7494 u88 88),Z377⟩,⟨(R u90 Z1317 90),(R (R Z4875 u38 38) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,Z5731,Z2230,Z2230⟩,⟨(R Z3092 u44 44),Z6576,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4228 u20 20) u106 106),(R Z7721 u118 118),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1481,(R (R Z5161 u38 38) u102 102),Z1481,Z1481⟩,⟨(R Z2479 u44 44),Z5856,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3252 127),(R Z6794 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4553 u38 38) u100 100) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5303 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u20 20),(R Z6131 u34 34),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3467,Z7006,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,(R Z7046 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),(R (R Z4604 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R Z5447 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6175 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3747,(R (R Z7250 u34 34) u82 82),(R u65 Z226 65)⟩,⟨(R u86 Z1110 86),Z4811,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5638,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2958 113),(R Z6410 u34 34),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4018,(R (R Z7528 u34 34) u88 88),(R u1 Z426 1)⟩,⟨Z1366,(R Z5068 u20 20),Z1366,Z1366⟩,⟨Z2340,(R (R (R Z5757 u38 38) u100 100) u102 102),Z2340,Z2340⟩,⟨(R u63 Z3128 63),Z6643,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4357,(R Z7767 u34 34),(R u79 Z659 79)⟩,⟨Z1529,(R Z5218 u20 20),Z1529,Z1529⟩,⟨(R u113 Z2530 113),(R Z5974 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z6857,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7106,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4640,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5470 u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z6228 u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3794,(R Z7274 u82 82),(R u86 Z285 86)⟩,⟨Z1167,Z4841,Z1167,Z1167⟩,⟨Z2109,(R (R Z5676 u38 38) u102 102),Z2109,Z2109⟩,⟨(R u90 Z3004 90),Z6500,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z4153 u38 38) u102 102),(R (R Z7564 u88 88) u118 118),(R (R Z485 u12 12) u26 26)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),Z5101,(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨Z2364,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2364,Z2364⟩,⟨Z3197,Z6713,Z3197,Z3197⟩⟩,⟨⟨Z694,Z4456,Z7804,Z694⟩,⟨(R u90 Z1545 90),(R (R Z5261 u20 20) u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2548 49),Z6025,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R Z6891 u34 34),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,Z7141,(R u65 Z115 65)⟩,⟨Z948,Z4720,Z948,Z948⟩,⟨Z2009,Z5499,Z2009,Z2009⟩,⟨Z2871,Z6282,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R (R Z7318 u88 88) u118 118),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),(R Z4863 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2189,(R Z5716 u100 100),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z6557 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4210 u20 20),(R (R Z7650 u34 34) u118 118),(R u79 Z551 79)⟩,⟨(R u76 Z1440 76),Z5144,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5814 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z6745,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,(R (R Z4520 u38 38) u102 102),(R Z7832 u118 118),Z716⟩,⟨Z1628,(R (R (R Z5280 u20 20) u38 38) u102 102),Z1628,Z1628⟩,⟨(R u113 Z2634 113),Z6088,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z6955 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3704,(R Z7161 u118 118),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4769 u20 20),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2040,Z5604,Z2040,Z2040⟩,⟨Z2912,(R (R Z6363 u34 34) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z383,Z3880,(R Z7503 u88 88),Z383⟩,⟨(R u90 Z1324 90),Z4890,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5735 u106 106),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3096 u44 44),Z6587,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4238 u20 20),(R Z7738 u34 34),(R u76 Z608 76)⟩,⟨Z1493,(R Z5165 u106 106),Z1493,Z1493⟩,⟨(R u108 Z2497 108),Z5865,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3256 127),(R Z6803 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4564 u100 100) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5311 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z6137,Z2684,Z2684⟩,⟨Z3493,Z7016,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7025 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4578 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R (R Z5434 u38 38) u102 102),Z1765,Z1765⟩,⟨(R Z2696 u100 100),Z6144,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u76 Z181 76),Z3719,(R Z7172 u118 118),(R u76 Z181 76)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4777 u20 20) u106 106),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2051 u38 38),(R Z5613 u100 100),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2929 49),(R Z6374 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z397,Z3886,(R (R Z7510 u88 88) u118 118),Z397⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4898,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2303,Z5743,Z2303,Z2303⟩,⟨Z3108,Z6600,Z3108,Z3108⟩⟩,⟨⟨Z618,(R Z4252 u20 20),(R Z7750 u34 34),Z618⟩,⟨Z1499,Z5178,Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z5907,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R Z6829 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3585,Z7081,(R u65 Z27 65)⟩,⟨(R u15 Z768 15),(R (R Z4611 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1824,Z5453,Z1824,Z1824⟩,⟨Z2755,(R Z6199 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z238 65),Z3760,(R (R Z7256 u34 34) u82 82),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z4829 u38 38) u102 102),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2084,(R (R Z5654 u38 38) u102 102),Z2084,Z2084⟩,⟨Z2979,Z6445,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),Z4036,(R (R Z7537 u88 88) u118 118),(R u65 Z446 65)⟩,⟨Z1376,Z5089,Z1376,Z1376⟩,⟨Z2345,(R (R Z5773 u100 100) u106 106),Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R Z6667 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z678,Z4363,Z7778,Z678⟩,⟨(R u86 Z1534 86),(R Z5241 u20 20),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2535 113),Z5995,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),Z6870,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z7120,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4678,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),(R (R Z5477 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),Z6248,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3813,(R (R Z7281 u82 82) u118 118),(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),(R Z4849 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2130 u106 106),Z5694,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6539 u34 34),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4176,Z7604,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1427,Z5127,Z1427,Z1427⟩,⟨Z2378,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2378,Z2378⟩,⟨Z3213,Z6728,Z3213,Z3213⟩⟩,⟨⟨Z703,(R Z4476 u100 100),Z7814,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R (R Z5268 u20 20) u38 38) u100 100) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6035 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3359,Z6897,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,Z7146,(R u65 Z127 65)⟩,⟨Z960,Z4755,Z960,Z960⟩,⟨Z2024,Z5506,Z2024,Z2024⟩,⟨Z2883,(R Z6310 u34 34),Z2883,Z2883⟩⟩,⟨⟨Z359,Z3858,Z7422,Z359⟩,⟨(R u90 Z1267 90),(R (R Z4868 u38 38) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2214 u44 44),(R (R Z5721 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3073,(R (R Z6563 u34 34) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4217 u20 20) u38 38) u102 102),Z7684,(R u76 Z594 76)⟩,⟨Z1468,(R (R Z5150 u100 100) u106 106),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6756 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z721,Z4544,Z7841,Z721⟩,⟨(R Z1654 u88 88),(R (R Z5285 u20 20) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2652,Z6106,Z2652,Z2652⟩,⟨Z3454,Z6970,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R Z7034 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R Z4592 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,Z5438,Z1786,Z1786⟩,⟨Z2700,Z6156,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R (R Z7212 u82 82) u88 88),(R u1 Z195 1)⟩,⟨(R Z1048 u22 22),(R Z4783 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2055,(R (R Z5621 u38 38) u102 102),Z2055,Z2055⟩,⟨(R u113 Z2943 113),(R Z6388 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3998,(R Z7519 u88 88),(R Z403 u88 88)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z4902,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2327,Z5750,Z2327,Z2327⟩,⟨(R u108 Z3113 108),Z6616,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4332 u100 100),(R Z7755 u34 34),(R u79 Z645 79)⟩,⟨Z1510,Z5190,Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z5955,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z6842 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R Z7086 u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),(R (R Z4616 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1843 u44 44),(R Z5457 u106 106),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6207 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3764,(R Z7262 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨Z1133,Z4833,Z1133,Z1133⟩,⟨Z2090,Z5658,Z2090,Z2090⟩,⟨(R Z2989 u26 26),(R Z6455 u34 34),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4044,(R Z7549 u88 88),(R u65 Z452 65)⟩,⟨Z1389,(R (R Z5093 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2351,(R (R (R Z5789 u38 38) u102 102) u106 106),Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R Z6696 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z684,Z4368,(R Z7785 u118 118),Z684⟩,⟨(R u90 Z1538 90),(R (R (R Z5249 u20 20) u38 38) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2539 113),Z6007,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3298 127),Z6880,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3651,(R Z7128 u34 34),(R Z87 u82 82)⟩,⟨(R (R Z887 u20 20) u22 22),Z4696,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1977,Z5484,Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z6256 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,(R (R Z7290 u82 82) u118 118),(R u79 Z328 79)⟩,⟨Z1192,Z4853,Z1192,Z1192⟩,⟨Z2135,(R Z5709 u100 100),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z6544 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4194 u20 20),(R Z7632 u118 118),(R u15 Z524 15)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5134,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z5805 u38 38) u102 102),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3222,Z6736,Z3222,Z3222⟩⟩,⟨⟨Z707,Z4502,Z7819,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5273 u20 20) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6062 u34 34),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,(R (R Z6907 u34 34) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3690,Z7151,Z139⟩,⟨Z966,(R (R Z4759 u38 38) u102 102),Z966,Z966⟩,⟨Z2029,(R (R Z5589 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2902,Z6336,Z2902,Z2902⟩⟩,⟨⟨Z372,Z3864,(R Z7449 u34 34),Z372⟩,⟨Z1280,(R (R Z4872 u38 38) u102 102),Z1280,Z1280⟩,⟨(R u108 Z2223 108),(R Z5725 u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3084,Z6571,Z3084,Z3084⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4222 u20 20),(R Z7693 u34 34),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1473,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1473,Z1473⟩,⟨(R Z2476 u44 44),(R Z5850 u106 106),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3249 127),(R Z6761 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4548,(R Z7851 u118 118),(R u15 Z727 15)⟩,⟨Z1659,(R (R Z5295 u20 20) u106 106),Z1659,Z1659⟩,⟨(R Z2669 u20 20),Z6120,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3463,(R Z6992 u34 34),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R (R Z7043 u34 34) u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R (R Z4598 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,Z5443,Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z6168,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3741,(R Z7229 u82 82),(R u1 Z213 1)⟩,⟨(R u86 Z1057 86),(R (R Z4804 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2076,Z5628,Z2076,Z2076⟩,⟨(R u113 Z2953 113),(R (R Z6395 u88 88) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4012 u100 100),(R (R Z7524 u34 34) u88 88),(R u1 Z408 1)⟩,⟨Z1355,(R (R Z5063 u20 20) u100 100),Z1355,Z1355⟩,⟨Z2331,(R (R (R (R Z5754 u38 38) u100 100) u102 102) u106 106),Z2331,Z2331⟩,⟨Z3119,Z6631,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),(R Z4344 u106 106),(R (R Z7764 u34 34) u118 118),(R u79 Z656 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5213 u20 20) u38 38) u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2527 113),(R Z5964 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z6847 u34 34),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7092 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),Z4634,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),Z5463,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2808 63),(R Z6220 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z275,Z3773,(R Z7269 u82 82),Z275⟩,⟨Z1153,Z4838,Z1153,Z1153⟩,⟨Z2105,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2105,Z2105⟩,⟨(R u90 Z2995 90),Z6483,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4146,(R Z7561 u88 88),(R (R Z482 u12 12) u26 26)⟩,⟨Z1394,Z5098,Z1394,Z1394⟩,⟨Z2358,(R (R Z5793 u38 38) u102 102),Z2358,Z2358⟩,⟨Z3194,Z6707,Z3194,Z3194⟩⟩,⟨⟨Z691,(R (R Z4434 u38 38) u102 102),(R Z7796 u118 118),Z691⟩,⟨Z1542,(R Z5257 u20 20),Z1542,Z1542⟩,⟨(R u49 Z2543 49),Z6019,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R Z6884 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3660,(R Z7136 u34 34),(R u1 Z101 1)⟩,⟨(R Z939 u20 20),Z4712,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2004,(R Z5493 u106 106),Z2004,Z2004⟩,⟨Z2859,Z6272,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3830,(R (R Z7310 u34 34) u88 88),(R u79 Z340 79)⟩,⟨Z1235,(R (R (R Z4859 u38 38) u100 100) u102 102),Z1235,Z1235⟩,⟨Z2155,(R Z5713 u100 100),Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R Z6554 u34 34),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4206 u20 20),(R Z7646 u34 34),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5141 u106 106),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z5811 u38 38) u102 102),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R Z3227 u118 118),Z6740,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z713,(R Z4514 u100 100),Z7827,Z713⟩,⟨Z1623,(R (R (R Z5277 u20 20) u38 38) u102 102),Z1623,Z1623⟩,⟨(R u113 Z2624 113),Z6068,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,(R Z6916 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3697,(R Z7156 u118 118),(R (R Z162 u12 12) u20 20)⟩,⟨Z1005,Z4765,Z1005,Z1005⟩,⟨Z2037,Z5600,Z2037,Z2037⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6360 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z378,Z3874,(R (R Z7499 u88 88) u118 118),Z378⟩,⟨(R u90 Z1318 90),Z4881,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2241,(R Z5732 u106 106),Z2241,Z2241⟩,⟨Z3093,Z6577,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z605 76),(R Z4230 u20 20),(R Z7734 u34 34),(R u76 Z605 76)⟩,⟨Z1482,(R (R Z5162 u38 38) u102 102),Z1482,Z1482⟩,⟨(R u108 Z2491 108),Z5857,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3253 127),(R (R Z6796 u34 34) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5307 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,(R Z6132 u34 34),Z2678,Z2678⟩,⟨Z3488,Z7008,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3561,(R Z7049 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z761 15),(R (R Z4606 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),Z5448,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3749,(R (R Z7251 u34 34) u82 82),(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4812,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R Z2080 u102 102),Z5639,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2961,(R Z6411 u34 34),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z4020,(R (R (R Z7529 u34 34) u88 88) u118 118),(R u65 Z434 65)⟩,⟨Z1367,(R Z5069 u20 20),Z1367,Z1367⟩,⟨Z2341,(R (R (R Z5758 u38 38) u100 100) u102 102),Z2341,Z2341⟩,⟨(R u63 Z3140 63),(R Z6647 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4359,(R (R Z7768 u34 34) u118 118),(R u79 Z660 79)⟩,⟨Z1530,(R Z5219 u20 20),Z1530,Z1530⟩,⟨(R u113 Z2531 113),(R Z5990 u34 34),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z6862,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7108 u34 34),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4652 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R Z5471 u100 100),Z1897,Z1897⟩,⟨(R u63 Z2824 63),(R Z6231 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3799,(R Z7275 u82 82),(R u86 Z287 86)⟩,⟨Z1168,Z4845,Z1168,Z1168⟩,⟨Z2121,(R (R Z5677 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u90 Z3006 90),(R Z6534 u34 34),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4154 u38 38) u102 102),(R Z7565 u88 88),(R u76 Z486 76)⟩,⟨(R u90 Z1422 90),Z5116,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2367,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2367,Z2367⟩,⟨Z3200,(R Z6714 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z695,Z4460,Z7805,Z695⟩,⟨(R u86 Z1546 86),(R Z5264 u20 20),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2550 49),Z6027,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,Z6892,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,Z7142,(R u65 Z116 65)⟩,⟨Z949,Z4724,Z949,Z949⟩,⟨Z2010,Z5501,Z2010,Z2010⟩,⟨Z2872,Z6283,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z346 79),Z3847,Z7331,(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),(R Z4864 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2203,(R (R Z5717 u38 38) u102 102),Z2203,Z2203⟩,⟨(R u127 Z3062 127),(R Z6558 u34 34),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4211 u20 20),(R Z7651 u34 34),(R u79 Z555 79)⟩,⟨Z1447,Z5145,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5815 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6746 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,Z4522,Z7837,Z717⟩,⟨Z1629,(R (R (R Z5281 u20 20) u38 38) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6091,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z6956 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3706,Z7167,(R (R Z167 u12 12) u20 20)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4772 u20 20),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2047,Z5606,Z2047,Z2047⟩,⟨(R u49 Z2920 49),(R (R Z6364 u34 34) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z386,Z3881,(R Z7504 u88 88),Z386⟩,⟨(R u90 Z1326 90),Z4892,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5736 u106 106),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R Z3097 u44 44),Z6588,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4240 u20 20),(R (R Z7739 u34 34) u118 118),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1494,Z5168,Z1494,Z1494⟩,⟨(R u108 Z2498 108),Z5869,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3257 127),(R (R Z6804 u88 88) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4568 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5312 u20 20),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2686,Z6138,Z2686,Z2686⟩,⟨Z3495,Z7019,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z7026,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4580 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1770,Z5435,Z1770,Z1770⟩,⟨(R Z2697 u100 100),Z6147,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u76 Z184 76),Z3721,(R (R Z7204 u82 82) u88 88),(R u76 Z184 76)⟩,⟨Z1023,(R Z4780 u20 20),Z1023,Z1023⟩,⟨(R Z2052 u38 38),(R (R Z5617 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6378 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z3938 u38 38) u102 102),(R Z7511 u88 88),(R Z400 u88 88)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z4899,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2318,Z5747,Z2318,Z2318⟩,⟨(R u108 Z3109 108),Z6603,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4318,(R Z7751 u34 34),(R u15 Z621 15)⟩,⟨Z1500,Z5179,Z1500,Z1500⟩,⟨(R u49 Z2511 49),Z5911,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z6833,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7083 u88 88),(R u65 Z28 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z4612 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1825,(R Z5454 u100 100),Z1825,Z1825⟩,⟨(R Z2774 u38 38),(R Z6200 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R Z7258 u82 82),(R u65 Z239 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z4830,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2086,Z5655,Z2086,Z2086⟩,⟨Z2986,Z6446,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z447 65),Z4038,(R Z7538 u88 88),(R u65 Z447 65)⟩,⟨Z1381,Z5090,Z1381,Z1381⟩,⟨Z2347,(R Z5775 u100 100),Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z6672,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z680,Z4364,Z7781,Z680⟩,⟨(R u86 Z1535 86),(R Z5245 u20 20),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2536 113),Z5996,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),Z6871,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7121,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4680,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),(R (R Z5478 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),Z6252,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3814,(R Z7282 u82 82),(R u15 Z308 15)⟩,⟨Z1181,(R (R Z4850 u38 38) u102 102),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z5703,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6540 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4180,Z7611,(R u90 (R u76 Z499 76) 90)⟩,⟨(R u76 Z1428 76),(R Z5128 u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2384,(R (R Z5802 u38 38) u102 102),Z2384,Z2384⟩,⟨Z3215,Z6730,Z3215,Z3215⟩⟩,⟨⟨Z704,(R (R Z4478 u38 38) u102 102),(R Z7815 u118 118),Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5270 u20 20) u100 100) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6040,Z2594,Z2594⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,Z7148,(R u65 Z128 65)⟩,⟨Z961,Z4756,Z961,Z961⟩,⟨Z2025,Z5507,Z2025,Z2025⟩,⟨Z2884,(R Z6311 u34 34),Z2884,Z2884⟩⟩,⟨⟨Z365,Z3860,(R Z7424 u34 34),Z365⟩,⟨(R u90 Z1268 90),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2217 108),(R (R Z5722 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3075,(R (R Z6564 u34 34) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R (R Z4218 u20 20) u38 38) u102 102),(R Z7688 u34 34),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1469,(R Z5153 u100 100),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3242 63),(R Z6757 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z722,Z4545,(R Z7842 u118 118),Z722⟩,⟨Z1655,(R (R Z5292 u20 20) u106 106),Z1655,Z1655⟩,⟨Z2653,Z6108,Z2653,Z2653⟩,⟨Z3456,(R Z6972 u34 34),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3538,Z7035,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,Z5439,Z1788,Z1788⟩,⟨(R u49 Z2701 49),Z6159,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u1 Z200 1)⟩,⟨(R u86 Z1051 86),Z4800,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2064,(R (R Z5622 u38 38) u102 102),Z2064,Z2064⟩,⟨(R u113 Z2946 113),(R Z6390 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4000,(R (R Z7520 u88 88) u118 118),(R Z404 u88 88)⟩,⟨Z1341,Z4903,Z1341,Z1341⟩,⟨Z2328,Z5751,Z2328,Z2328⟩,⟨(R u108 Z3114 108),Z6619,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4334 u38 38) u102 102),(R Z7756 u34 34),(R u79 Z646 79)⟩,⟨Z1516,(R Z5210 u20 20),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z5959,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z6844 u34 34),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R Z7087 u88 88),(R u65 Z32 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z4620 u38 38) u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1844 u34 34) u44 44),Z5458,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6211 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3765,(R (R Z7263 u82 82) u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨Z1141,Z4834,Z1141,Z1141⟩,⟨Z2095,Z5659,Z2095,Z2095⟩,⟨(R Z2990 u26 26),(R Z6456 u34 34),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z455,(R Z4122 u20 20),(R Z7551 u88 88),Z455⟩,⟨Z1390,Z5094,Z1390,Z1390⟩,⟨Z2352,(R (R Z5790 u38 38) u102 102),Z2352,Z2352⟩,⟨(R u127 Z3166 127),Z6700,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,Z4424,Z7793,Z688⟩,⟨(R u90 Z1539 90),(R Z5254 u20 20),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2540 113),Z6008,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R Z6881 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z88,Z3652,(R Z7131 u34 34),Z88⟩,⟨(R (R Z888 u20 20) u26 26),Z4700,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1978,Z5486,Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6258,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R Z7291 u82 82),(R u79 Z331 79)⟩,⟨Z1202,Z4855,Z1202,Z1202⟩,⟨Z2142,(R (R Z5710 u100 100) u106 106),Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R Z6546 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4196 u20 20),(R Z7633 u34 34),(R u15 Z531 15)⟩,⟨(R u90 Z1433 90),(R Z5138 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2397 u106 106),(R (R Z5806 u38 38) u102 102),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3224 u118 118),Z6737,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z708,Z4504,Z7820,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5274 u20 20) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6063 u34 34),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,(R Z6908 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3691,Z7152,Z141⟩,⟨Z967,Z4760,Z967,Z967⟩,⟨Z2030,Z5594,Z2030,Z2030⟩,⟨(R Z2906 u118 118),(R Z6350 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z375,Z3866,Z7467,Z375⟩,⟨Z1287,(R (R Z4873 u38 38) u102 102),Z1287,Z1287⟩,⟨(R u108 Z2224 108),Z5728,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3086,Z6572,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z602 76),(R Z4224 u20 20),(R Z7694 u34 34),(R u76 Z602 76)⟩,⟨Z1478,(R (R Z5159 u38 38) u102 102),Z1478,Z1478⟩,⟨(R Z2477 u44 44),(R Z5852 u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3250 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4550,(R Z7852 u118 118),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5296 u20 20) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u20 20),Z6124,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3464,(R Z6998 u34 34),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z7044 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R (R Z4600 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,(R (R Z5445 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R Z6170 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3742,(R Z7242 u82 82),(R u65 Z221 65)⟩,⟨(R u86 Z1058 86),(R Z4806 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5634 u106 106),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2955 113),(R Z6398 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4014 u38 38) u102 102),(R (R Z7525 u34 34) u88 88),(R u1 Z414 1)⟩,⟨Z1356,(R (R (R Z5064 u20 20) u38 38) u102 102),Z1356,Z1356⟩,⟨Z2338,(R (R (R Z5755 u38 38) u100 100) u102 102),Z2338,Z2338⟩,⟨Z3124,Z6639,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4348,(R Z7765 u34 34),(R u79 Z657 79)⟩,⟨(R u90 Z1527 90),(R (R Z5215 u20 20) u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2528 113),Z5966,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),Z6850,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R (R Z7093 u88 88) u118 118),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),Z4636,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z5464 u38 38) u100 100) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2811 63),(R Z6223 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3774,(R Z7271 u82 82),(R u86 Z276 86)⟩,⟨Z1154,(R Z4839 u100 100),Z1154,Z1154⟩,⟨Z2107,(R Z5671 u100 100),Z2107,Z2107⟩,⟨(R u90 Z2998 90),(R Z6494 u34 34),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4150 u100 100),(R (R Z7562 u88 88) u118 118),(R (R Z483 u12 12) u26 26)⟩,⟨Z1401,Z5099,Z1401,Z1401⟩,⟨Z2360,(R (R Z5794 u38 38) u102 102),Z2360,Z2360⟩,⟨Z3195,Z6708,Z3195,Z3195⟩⟩,⟨⟨Z692,(R (R Z4436 u38 38) u102 102),Z7797,Z692⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5258 u20 20) u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2545 49),Z6020,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,(R Z6887 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3661,Z7137,(R u1 Z103 1)⟩,⟨(R Z940 u20 20),Z4716,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2006,Z5497,Z2006,Z2006⟩,⟨Z2860,Z6279,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z341 79),Z3831,(R Z7311 u88 88),(R u79 Z341 79)⟩,⟨Z1248,(R (R Z4861 u100 100) u106 106),Z1248,Z1248⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z5714 u100 100),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u127 Z3056 127),(R Z6555 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4208 u20 20),(R Z7648 u34 34),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1437 76),Z5142,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2401,(R (R Z5812 u38 38) u102 102),Z2401,Z2401⟩,⟨(R Z3228 u118 118),Z6741,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z714,(R Z4516 u100 100),Z7829,Z714⟩,⟨Z1624,(R (R (R (R Z5278 u20 20) u38 38) u102 102) u106 106),Z1624,Z1624⟩,⟨(R u113 Z2632 113),Z6075,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R Z6948 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3701,Z7157,(R Z164 u20 20)⟩,⟨Z1006,Z4766,Z1006,Z1006⟩,⟨Z2038,(R Z5601 u106 106),Z2038,Z2038⟩,⟨(R Z2910 u88 88),(R (R Z6361 u34 34) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z379,Z3875,(R Z7500 u88 88),Z379⟩,⟨(R u90 Z1320 90),Z4882,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2274 108),(R Z5733 u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3094 u44 44),Z6579,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4232 u20 20),(R Z7735 u34 34),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1490,(R (R Z5163 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u108 Z2492 108),Z5859,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3254 127),(R Z6799 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5308 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2680,Z6135,Z2680,Z2680⟩,⟨Z3489,Z7013,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7050 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R (R Z4608 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),Z5450,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),(R (R Z6194 u34 34) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R (R Z7253 u34 34) u82 82),(R u65 Z232 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z4826,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2081 u100 100),Z5647,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2965,Z6416,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R Z4024 u106 106),(R (R Z7530 u34 34) u88 88),(R u65 Z437 65)⟩,⟨Z1369,(R Z5070 u20 20),Z1369,Z1369⟩,⟨Z2342,(R (R (R Z5759 u38 38) u100 100) u102 102),Z2342,Z2342⟩,⟨(R u127 Z3151 127),Z6660,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4360,Z7770,Z669⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5237 u20 20) u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2532 113),(R Z5991 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z6863,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z7110,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4660 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R Z5472 u100 100),Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z6232 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3800,(R Z7277 u82 82),(R u86 Z290 86)⟩,⟨(R Z1176 u88 88),Z4846,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,(R (R Z5678 u38 38) u102 102),Z2122,Z2122⟩,⟨(R u90 Z3009 90),(R Z6535 u34 34),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R (R Z4155 u38 38) u102 102),(R (R Z7566 u88 88) u118 118),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5118 u38 38) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2369 u38 38),(R (R (R Z5798 u38 38) u102 102) u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3201,(R Z6717 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z696,Z4468,(R Z7806 u118 118),Z696⟩,⟨Z1553,(R Z5265 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2569 113),Z6028,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R Z7143 u118 118),(R u65 Z117 65)⟩,⟨Z950,Z4728,Z950,Z950⟩,⟨Z2013,Z5503,Z2013,Z2013⟩,⟨Z2875,Z6290,Z2875,Z2875⟩⟩,⟨⟨Z349,Z3848,(R Z7333 u34 34),Z349⟩,⟨(R u90 Z1262 90),(R Z4865 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2204,(R (R (R Z5718 u38 38) u102 102) u106 106),Z2204,Z2204⟩,⟨(R u127 Z3063 127),(R Z6559 u34 34),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4212 u20 20),(R Z7658 u118 118),(R u79 Z556 79)⟩,⟨Z1452,Z5146,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5816 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z6747,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z718,Z4530,(R Z7838 u118 118),Z718⟩,⟨Z1630,(R (R (R Z5282 u20 20) u38 38) u102 102),Z1630,Z1630⟩,⟨(R u113 Z2636 113),Z6092,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R (R Z6957 u88 88) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3710,(R Z7168 u118 118),(R u76 Z172 76)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4773 u20 20),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2048,Z5607,Z2048,Z2048⟩,⟨(R u49 Z2921 49),(R Z6366 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,Z3882,(R Z7506 u88 88),Z390⟩,⟨(R u90 Z1327 90),Z4893,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z5738,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3099,Z6591,Z3099,Z3099⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4242 u20 20),(R Z7740 u34 34),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1495,Z5170,Z1495,Z1495⟩,⟨(R u108 Z2499 108),Z5870,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3258 127),Z6817,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4572 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5431,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2688,Z6139,Z2688,Z2688⟩,⟨Z3496,Z7021,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,Z7031,(R u1 Z6 1)⟩,⟨(R u79 Z749 79),(R Z4588 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1773,(R Z5436 u106 106),Z1773,Z1773⟩,⟨(R Z2698 u100 100),Z6148,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z190 u100 100),Z3722,(R (R (R Z7205 u34 34) u82 82) u88 88),(R Z190 u100 100)⟩,⟨(R Z1045 u22 22),(R Z4781 u20 20),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2053 u38 38),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6386 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z401,(R Z3984 u20 20),(R (R Z7512 u34 34) u88 88),Z401⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4900,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2319,Z5748,Z2319,Z2319⟩,⟨(R u108 Z3111 108),Z6607,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4320,(R (R Z7752 u34 34) u118 118),(R u15 Z622 15)⟩,⟨Z1503,Z5188,Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R Z5915 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R Z6839 u34 34),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7084 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z786 79),(R (R Z4613 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,(R (R Z5455 u38 38) u102 102),Z1828,Z1828⟩,⟨(R Z2775 u22 22),(R Z6203 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z247,Z3762,(R Z7259 u82 82),Z247⟩,⟨Z1129,(R Z4831 u106 106),Z1129,Z1129⟩,⟨Z2087,(R Z5656 u106 106),Z2087,Z2087⟩,⟨(R Z2987 u26 26),Z6447,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4040,(R Z7545 u88 88),(R u65 Z449 65)⟩,⟨Z1382,Z5091,Z1382,Z1382⟩,⟨Z2348,(R Z5784 u100 100),Z2348,Z2348⟩,⟨(R u127 Z3163 127),Z6691,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z682,Z4365,Z7783,Z682⟩,⟨Z1536,(R Z5247 u20 20),Z1536,Z1536⟩,⟨(R u113 Z2537 113),Z5999,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),(R Z6872 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z7125,(R u65 Z68 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4684,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z1922 u102 102),(R (R Z5479 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6254 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3816,(R Z7287 u82 82),(R u15 Z309 15)⟩,⟨Z1190,Z4851,Z1190,Z1190⟩,⟨(R Z2133 u106 106),Z5704,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3031 63),(R Z6542 u34 34),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4186,Z7617,(R u90 Z502 90)⟩,⟨(R u76 Z1430 76),(R (R Z5129 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2390,(R (R Z5803 u38 38) u102 102),Z2390,Z2390⟩,⟨Z3216,(R Z6731 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z705,(R (R Z4480 u38 38) u102 102),Z7816,Z705⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5271 u20 20) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6046 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,(R Z6899 u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,Z7149,(R u65 Z129 65)⟩,⟨Z964,Z4757,Z964,Z964⟩,⟨Z2027,Z5508,Z2027,Z2027⟩,⟨Z2885,(R Z6312 u34 34),Z2885,Z2885⟩⟩,⟨⟨Z366,Z3861,(R Z7445 u34 34),Z366⟩,⟨(R u90 Z1271 90),(R (R Z4870 u38 38) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2218 108),(R (R Z5723 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3080,(R Z6566 u34 34),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z599 76),(R (R (R Z4219 u20 20) u38 38) u102 102),(R Z7690 u34 34),(R u76 Z599 76)⟩,⟨Z1470,(R Z5156 u100 100),Z1470,Z1470⟩,⟨Z2454,(R Z5848 u106 106),Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R Z6758 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z723,Z4546,(R Z7849 u118 118),Z723⟩,⟨(R Z1656 u88 88),(R (R Z5293 u20 20) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2655,Z6112,Z2655,Z2655⟩,⟨Z3458,Z6976,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R Z7036 u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1789,Z5441,Z1789,Z1789⟩,⟨(R u49 Z2705 49),(R Z6164 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3737,(R Z7226 u82 82),(R u1 Z201 1)⟩,⟨(R u86 Z1052 86),Z4801,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2065,(R (R Z5623 u38 38) u102 102),Z2065,Z2065⟩,⟨(R u113 Z2947 113),(R Z6391 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4006,(R (R Z7522 u34 34) u88 88),(R Z405 u88 88)⟩,⟨Z1343,(R Z5061 u20 20),Z1343,Z1343⟩,⟨Z2329,Z5752,Z2329,Z2329⟩,⟨(R u108 Z3116 108),Z6620,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4336 u38 38) u102 102),(R Z7758 u34 34),(R u79 Z647 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5211 u20 20),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),Z5960,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z6845 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R Z7088 u88 88),(R u65 Z34 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4624 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1871,Z5460,Z1871,Z1871⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6212 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3769,(R Z7264 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1142,Z4836,Z1142,Z1142⟩,⟨Z2102,Z5660,Z2102,Z2102⟩,⟨(R Z2991 u26 26),Z6460,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z459,Z4132,(R Z7554 u88 88),Z459⟩,⟨Z1392,(R Z5095 u106 106),Z1392,Z1392⟩,⟨Z2354,(R (R Z5791 u38 38) u102 102),Z2354,Z2354⟩,⟨Z3175,(R Z6703 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z689,Z4426,(R Z7794 u118 118),Z689⟩,⟨(R u86 Z1540 86),(R Z5255 u20 20),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2541,Z6015,Z2541,Z2541⟩,⟨(R u127 Z3300 127),Z6882,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R Z7133 u34 34),(R u1 Z91 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4708,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2001,Z5487,Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6260,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3828,(R (R Z7292 u82 82) u118 118),(R u79 Z334 79)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4857,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2143,(R Z5711 u100 100),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R Z6547 u34 34),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4202 u20 20),(R Z7643 u34 34),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R (R Z5139 u38 38) u102 102),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R Z2398 u102 102),(R (R Z5807 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3225 u118 118),(R Z6738 u34 34),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z711,Z4510,(R Z7821 u118 118),Z711⟩,⟨Z1606,(R (R Z5275 u20 20) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2622 113),(R Z6064 u34 34),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R Z6911 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z148,Z3694,Z7154,Z148⟩,⟨Z969,Z4762,Z969,Z969⟩,⟨Z2035,(R Z5598 u100 100),Z2035,Z2035⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6354 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z376,Z3868,(R (R Z7491 u34 34) u88 88),Z376⟩,⟨(R u90 Z1315 90),(R (R Z4874 u38 38) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2229,Z5730,Z2229,Z2229⟩,⟨Z3089,Z6575,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4226 u20 20) u106 106),(R Z7696 u34 34),(R u76 Z603 76)⟩,⟨Z1479,(R (R Z5160 u38 38) u102 102),Z1479,Z1479⟩,⟨Z2478,Z5855,Z2478,Z2478⟩,⟨(R u127 Z3251 127),(R Z6763 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4552,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5297 u20 20) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u20 20),(R Z6130 u34 34),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3465,(R (R Z6999 u34 34) u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R Z7045 u82 82),(R u65 Z21 65)⟩,⟨Z758,(R (R Z4602 u38 38) u102 102),Z758,Z758⟩,⟨Z1810,Z5446,Z1810,Z1810⟩,⟨(R u113 Z2738 113),(R Z6172 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3746,(R (R Z7248 u34 34) u82 82),(R u65 Z225 65)⟩,⟨Z1075,Z4809,Z1075,Z1075⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5635 u106 106),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2956 113),(R Z6399 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4016 u38 38) u102 102),(R (R Z7527 u34 34) u88 88),(R u1 Z415 1)⟩,⟨Z1363,(R (R Z5066 u20 20) u106 106),Z1363,Z1363⟩,⟨Z2339,(R (R (R Z5756 u38 38) u100 100) u102 102),Z2339,Z2339⟩,⟨(R u63 Z3127 63),Z6640,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4356,(R (R Z7766 u34 34) u118 118),(R u79 Z658 79)⟩,⟨(R u86 Z1528 86),(R Z5217 u20 20),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2529 113),Z5968,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),Z6855,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7094 u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z794 79),Z4638,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),(R Z5469 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z6227 u82 82) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3793,(R Z7272 u82 82),(R u86 Z281 86)⟩,⟨Z1155,(R (R Z4840 u38 38) u102 102),Z1155,Z1155⟩,⟨Z2108,(R (R (R Z5673 u38 38) u102 102) u106 106),Z2108,Z2108⟩,⟨Z3002,(R Z6495 u34 34),Z3002,Z3002⟩⟩,⟨⟨(R Z484 u26 26),(R Z4152 u100 100),(R Z7563 u88 88),(R Z484 u26 26)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),Z5100,(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨Z2361,(R (R Z5795 u38 38) u102 102),Z2361,Z2361⟩,⟨Z3196,(R Z6711 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z693,Z4454,Z7802,Z693⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R (R Z5259 u20 20) u38 38) u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2546 49),(R Z6023 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,Z6890,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,Z7138,(R u1 Z104 1)⟩,⟨(R Z941 u20 20),Z4718,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2007,Z5498,Z2007,Z2007⟩,⟨Z2870,Z6280,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z343 79),Z3832,(R Z7313 u88 88),(R u79 Z343 79)⟩,⟨(R Z1256 u26 26),(R Z4862 u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z5715 u100 100),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u127 Z3057 127),(R Z6556 u34 34),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4209 u20 20),(R Z7649 u34 34),(R u79 Z550 79)⟩,⟨(R u76 Z1439 76),Z5143,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5813 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3229 u118 118),Z6744,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z715,(R (R Z4518 u38 38) u102 102),Z7831,Z715⟩,⟨Z1627,(R (R (R Z5279 u20 20) u38 38) u102 102),Z1627,Z1627⟩,⟨(R u113 Z2633 113),Z6079,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3413,(R (R Z6949 u34 34) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3703,Z7160,(R (R Z165 u12 12) u20 20)⟩,⟨Z1016,Z4767,Z1016,Z1016⟩,⟨Z2039,Z5602,Z2039,Z2039⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6362 u34 34) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z380,Z3879,(R (R Z7502 u34 34) u88 88),Z380⟩,⟨(R u90 Z1321 90),(R Z4886 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5734 u106 106),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3095 u44 44),Z6580,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4236 u20 20),(R Z7737 u34 34),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1491,(R (R Z5164 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u108 Z2493 108),Z5863,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3255 127),(R Z6802 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4562 u100 100) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5309 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2682,Z6136,Z2682,Z2682⟩,⟨Z3491,Z7015,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R Z7051 u82 82) u118 118),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R (R Z4609 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),Z5451,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),(R (R Z6195 u34 34) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R (R Z7254 u34 34) u82 82),(R u65 Z233 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z4827,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5649,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2968,Z6436,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z440 65),Z4028,(R Z7532 u88 88),(R u65 Z440 65)⟩,⟨Z1371,(R Z5071 u20 20),Z1371,Z1371⟩,⟨Z2343,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2343,Z2343⟩,⟨(R u127 Z3152 127),Z6663,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4361,Z7775,Z671⟩,⟨(R u90 Z1532 90),(R (R (R Z5238 u20 20) u38 38) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2533 113),(R Z5992 u34 34),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),Z6865,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R Z7118 u34 34),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4664 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R (R Z5473 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2834 127),Z6242,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3810,(R Z7279 u82 82),(R Z295 u102 102)⟩,⟨(R Z1177 u88 88),Z4847,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,(R (R Z5679 u38 38) u102 102),Z2125,Z2125⟩,⟨(R Z3012 u106 106),(R Z6536 u34 34),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4156 u38 38) u102 102),Z7577,(R u90 Z491 90)⟩,⟨(R u90 Z1424 90),(R Z5120 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2371,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2371,Z2371⟩,⟨Z3209,(R Z6721 u34 34),Z3209,Z3209⟩⟩,⟨⟨Z697,Z4470,Z7807,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5266 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z6031,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,Z6894,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,Z7144,(R u65 Z118 65)⟩,⟨Z951,(R Z4751 u20 20),Z951,Z951⟩,⟨Z2015,Z5504,Z2015,Z2015⟩,⟨Z2878,Z6292,Z2878,Z2878⟩⟩,⟨⟨Z353,Z3849,(R (R Z7401 u34 34) u88 88),Z353⟩,⟨(R u90 Z1264 90),(R Z4866 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2210 u44 44),(R (R Z5719 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3068,(R Z6560 u34 34),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4214 u20 20) u100 100),Z7670,(R u79 Z557 79)⟩,⟨Z1464,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5833,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z6754 u34 34) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z719,Z4538,Z7839,Z719⟩,⟨Z1631,(R (R (R Z5283 u20 20) u38 38) u102 102),Z1631,Z1631⟩,⟨Z2645,(R Z6103 u82 82),Z2645,Z2645⟩,⟨Z3451,(R Z6958 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3716,(R Z7170 u118 118),(R u76 Z175 76)⟩,⟨(R Z1020 u82 82),(R (R Z4774 u20 20) u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2049,(R (R (R Z5608 u38 38) u100 100) u102 102),Z2049,Z2049⟩,⟨(R u49 Z2926 49),(R Z6370 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z392,Z3884,(R Z7508 u88 88),Z392⟩,⟨(R u90 Z1330 90),Z4894,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2295,Z5741,Z2295,Z2295⟩,⟨(R u108 Z3100 108),(R Z6595 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4244 u20 20),(R Z7747 u34 34),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1496,Z5171,Z1496,Z1496⟩,⟨Z2504,Z5872,Z2504,Z2504⟩,⟨(R u127 Z3259 127),(R Z6819 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4574 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5432,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2691,Z6140,Z2691,Z2691⟩,⟨Z3498,Z7023,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33820 ok33820)
