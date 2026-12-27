import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s35613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 114360350015526) (lf 57349)) (node (lf 56628540153895) (lf 1135039058432458864) (lf 56628540153895) (lf 56628540153895)) (node (lf 8191291231262545068174) (lf 123157785346106) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788191944845590572) (lf 107758515617860) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 756683911430455428) (lf 3375473) (lf 118760409858116) (lf 756683911430455428)) (node (lf 1071961176664260774) (lf 954855485616750616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 9298167939321234718810) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1099008066416705644) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 10940022812) (lf 9002956967253887303740) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 8043645193033766928412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 122606955348004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 8707908112678497615880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10478164998020239958036) (lf 1135007172595253302) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1613893) (lf 9298113868637915480104) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 14966898758) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 91265639432228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3293515) (lf 8560226090190170095654) (lf 1204363)) (node (lf 22542605918217) (lf 7600815242275805528080) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448465) (lf 8265096213702441074752) (lf 14027448465) (lf 14027448465)) (node (lf 7584210991) (lf 1062958376529264710) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187979) (lf 3359103) (lf 134153975529546) (lf 1187979)) (node (lf 4094058517) (lf 954868679756480536) (lf 4094058517) (lf 4094058517)) (node (lf 1098997070629994644) (lf 860285394489851912) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2023667) (lf 972852292208590856) (lf 2023667) (lf 2023667))) (node (node (lf 117108525670533) (lf 837761900606865448) (lf 9003074065242245660740) (lf 117108525670533)) (node (lf 35738221912093) (lf 8855392004271011168284) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 122609640030244) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 97866467393556) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 188431) (lf 963875884313002048) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 7822284272944942678060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986815079) (lf 15571083368) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 753700) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1220741) (lf 3211609) (lf 134151828045866) (lf 1220741)) (node (lf 129204361732267) (lf 105562780467216) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953392339) (lf 119861129461846) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926084153425) (lf 945870277333106768) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 5301723147) (lf 927831143100301328) (lf 15570108508) (lf 5301723147)) (node (lf 11437512784544503480342) (lf 1135024762163740696) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571270) (lf 1044909887320743944) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985305) (lf 97865662087176) (lf 17248985305) (lf 17248985305))) (node (node (lf 14429642887) (lf 864785697394393132) (lf 14429642887) (lf 14429642887)) (node (lf 139100905906333) (lf 95668786282536) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564909264) (lf 1004413778718703654) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2105567) (lf 7969795161945964691476) (lf 2105567) (lf 2105567))) (node (node (lf 8191210140627507527822) (lf 15033983072) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 8265096202707324796972) (lf 14698537163) (lf 14698537163)) (node (lf 1621357445551800420) (lf 1004418177570586674) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227941) (lf 103360267517988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 129754318340146) (lf 13355901063)) (node (lf 12684992683) (lf 8265123208911926280208) (lf 12684992683) (lf 12684992683)) (node (lf 48933972369429) (lf 8265123242996786741326) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 1044950569250971730) (lf 7852679251) (lf 7852679251))) (node (node (lf 1225023081257508878) (lf 116561319460888) (lf 9002983983354093436978) (lf 1225023081257508878)) (node (lf 94902964506261946789871642) (lf 8264916049926136627228) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101272279) (lf 891794096455729172) (lf 15101272279) (lf 15101272279)) (node (lf 16980599019) (lf 7969795155348894924808) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 11677319203) (lf 12550643867) (lf 12550643867)) (node (lf 1441187619047702560) (lf 8855301938875533361192) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1876131) (lf 891806191083634730) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 7969903248337021779988) (lf 8657838145) (lf 8657838145))) (node (node (lf 15100813457) (lf 1008922877850550356) (lf 15100813457) (lf 15100813457)) (node (lf 44535523139655) (lf 138550143057966) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040960235) (lf 1004421476776607804) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 118753430536228) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 127554489745446) (lf 155655)) (node (lf 88859811120682653817520134) (lf 954842291477086224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 8265069188806141919290) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 1098986074036666436) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 3539313) (lf 134153572876356) (lf 1138699)) (node (lf 1466419) (lf 11543085080) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 122610042732607) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549875) (lf 7231790284410349322248) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161240211) (lf 963859940924637212) (lf 1044938474623041596) (lf 14161240211)) (node (lf 35738222026797) (lf 116558702215196) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605909) (lf 1826852) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 846758097832935444) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10805813397) (lf 927843788759089210) (lf 10805813397) (lf 10805813397)) (node (lf 11953940565910645915652) (lf 9298140890235679752232) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 13960208464) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 882798990016725028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3211601) (lf 9003056034351061729318) (lf 1597587)) (node (lf 11342766217) (lf 6862963493724590800912) (lf 11342766217) (lf 11342766217)) (node (lf 16175079633) (lf 9298239982621621616704) (lf 16175079633) (lf 16175079633)) (node (lf 16175194319) (lf 936859779543466058) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537279621) (lf 117658683621443) (lf 127557308317776) (lf 10537279621)) (node (lf 7852154901) (lf 14227767320) (lf 7852154901) (lf 7852154901)) (node (lf 65426781003847) (lf 891817738707189768) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880279) (lf 91268592222216) (lf 16577880279) (lf 16577880279))) (node (node (lf 116558232961156) (lf 11274838056) (lf 9002983999846767853648) (lf 116558232961156)) (node (lf 8389107757) (lf 9298140883638609985564) (lf 8389107757) (lf 8389107757)) (node (lf 778319) (lf 14966030372) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 111060607123476) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 1135012670153392192) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 113261241024556) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6912794663) (lf 16375513183) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 846774590507466788) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3178845) (lf 846770194608521258) (lf 1543577607)) (node (lf 8633913991695816810658) (lf 8855301925681393827856) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410819158163) (lf 123159932829786) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107241) (lf 114362027835472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956871) (lf 981874338628845584) (lf 134155988795496) (lf 9731956871)) (node (lf 12282290327) (lf 1135030259721961496) (lf 12282290327) (lf 12282290327)) (node (lf 9076798001593970114710) (lf 105013292859412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007257) (lf 111059801817096) (lf 2007257) (lf 2007257))) (node (node (lf 48929945329673) (lf 13087637548) (lf 48929945329673) (lf 48929945329673)) (node (lf 9298023808194401632412) (lf 7822239234749645635624) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9445746397715736690848) (lf 1004421475300212774) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2056383) (lf 7231970434992514236436) (lf 2056383) (lf 2056383))) (node (node (lf 4362346525) (lf 16913031292) (lf 4362346525) (lf 4362346525)) (node (lf 14027415749) (lf 8265123224305089069100) (lf 14027415749) (lf 14027415749)) (node (lf 1621357445551783976) (lf 1098983324385181746) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3309863) (lf 972885277557686308) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666164743) (lf 3178857) (lf 111063291478076) (lf 22541666164743)) (node (lf 129754989961386) (lf 774704900767711256) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327135158341) (lf 8265105231896812109908) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332403) (lf 118753631895640) (lf 8255332403) (lf 8255332403))) (node (node (lf 14026940559) (lf 123158389325848) (lf 7969876248729490063420) (lf 14026940559)) (node (lf 103916399648923) (lf 7895990175650529263644) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278219) (lf 945837291984273428) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 8560136001704948105224) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 963877534318641198) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253865320480) (lf 117659019165736) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892515) (lf 1044928579018416170) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 9002947938064399990804) (lf 17249050817) (lf 17249050817))) (node (node (lf 319523) (lf 1080981569252753494) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 116560447045686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1062954528037240892) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 127550328897572) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 7674692302657953431590) (lf 1138821)) (node (lf 100617059360903) (lf 85771570872336) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 117660629778496) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091565) (lf 1004413780866187334) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269899) (lf 3342709) (lf 127556637229126) (lf 1269899)) (node (lf 133603213631667) (lf 1135001672419213336) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311307415701) (lf 74773166325768) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549845) (lf 9002677715489687502856) (lf 16980549845) (lf 16980549845))) (node (node (lf 5704425491) (lf 1008895937198424092) (lf 7969939303522319876164) (lf 5704425491)) (node (lf 4094124061) (lf 131951865233436) (lf 4094124061) (lf 4094124061)) (node (lf 53332555767837) (lf 122608700391460) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245757) (lf 945837291111481364) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 846764701413228692) (lf 981886984287633466) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1026937276495052932) (lf 100067101294636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 14497079384) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 11945787428) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 108863060230186) (lf 2483101701)) (node (lf 127554691580040) (lf 7822194185559232315408) (lf 127554691580040) (lf 127554691580040)) (node (lf 1080987069898670224) (lf 123159127523406) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911055) (lf 1004421477716131914) (lf 16040911055) (lf 16040911055))) (node (node (lf 1417361) (lf 756694357259911184) (lf 14093615186) (lf 1417361)) (node (lf 7852040213) (lf 16107044888) (lf 7852040213) (lf 7852040213)) (node (lf 103367511432038939215151126) (lf 936853734980976648) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 7969741112153366380552) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 1008913530189774888) (lf 1098997064119582808) (lf 3691192343)) (node (lf 106115557187741) (lf 7084324435803647606824) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 134155384815652) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 9932865556) (lf 1007735) (lf 1007735))) (node (node (lf 1826977) (lf 14228414548) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 123156845821996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 882810542271004722) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 972875381952888868) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 972870984175124522) (lf 4765048839)) (node (lf 1417261) (lf 119856431841296) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 138553498501216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856721) (lf 1062963868517261392) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892706443) (lf 89620666875928) (lf 7969840214434912895026) (lf 13892706443)) (node (lf 1581239) (lf 8043537106642709839900) (lf 1581239) (lf 1581239)) (node (lf 53332287348761) (lf 12819005460) (lf 53332287348761) (lf 53332287348761)) (node (lf 1908953) (lf 9127559176) (lf 1908953) (lf 1908953))) (node (node (lf 10330573015638421454856) (lf 981879287706239020) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 516155) (lf 8264979106917989695528) (lf 516155) (lf 516155)) (node (lf 876647) (lf 1062972118746890278) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 9002857866071852417044) (lf 1958111) (lf 1958111))) (node (node (lf 6509830169) (lf 1008919577168183374) (lf 6509830169) (lf 6509830169)) (node (lf 1663173) (lf 8264961095818015064110) (lf 1663173) (lf 1663173)) (node (lf 15638241449) (lf 1004410481660166204) (lf 15638241449) (lf 15638241449)) (node (lf 3375405) (lf 1098987168514752548) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740061023700435124228) (lf 3342697) (lf 12617220156) (lf 9740061023700435124228)) (node (lf 11142328850567594852390) (lf 954848888546885656) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672078421) (lf 9298140914424935563348) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662547) (lf 1062972122102333528) (lf 16443662547) (lf 16443662547))) (node (node (lf 936836693155233928) (lf 756694358065217564) (lf 8560181066288524214332) (lf 936836693155233928)) (node (lf 138001394393243) (lf 100066027552796) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357961242) (lf 1044940126843371540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 9002893888271801679880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 12215148598) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 138549740404776) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 14966734898) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 972858889547218964) (lf 17248952545) (lf 17248952545))) (node (node (lf 1400995) (lf 1080983768276009050) (lf 1400995) (lf 1400995)) (node (lf 114912858300559) (lf 138550679928886) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 909834883244310596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 1099008059235991588) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 9002857875967457067046) (lf 1138823)) (node (lf 8486285992611741450374) (lf 9297861653864642740240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12396716473473078771728) (lf 138551351017536) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980484269) (lf 945864779774967878) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 3219847) (lf 118760812511306) (lf 11476885643)) (node (lf 1089971177395601554) (lf 12214255640) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 972894631594852500) (lf 9127321608) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023543) (lf 801715503818375176) (lf 2023543) (lf 2023543))) (node (node (lf 5704458261) (lf 1135014318951071772) (lf 9002983993249698086980) (lf 5704458261)) (node (lf 68723570860061) (lf 8265069172313467502620) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839366271999406669852) (lf 122609103093796) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653501) (lf 1098959680723779604) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778273) (lf 1135009371618508858) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 8043618180232095678508) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 778332) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 13556596772) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 118758665027626) (lf 4630814725)) (node (lf 58827026571307) (lf 95667175669776) (lf 58827026571307) (lf 58827026571307)) (node (lf 102157552558725185994768402) (lf 119860995244116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 1062960569982378058) (lf 1974385) (lf 1974385))) (node (node (lf 774704907479498884) (lf 837759150552727568) (lf 14496268376) (lf 774704907479498884)) (node (lf 65424633258023) (lf 1008922871206674456) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 972852292678778888) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798361) (lf 93467615510536) (lf 16577798361) (lf 16577798361))) (node (node (lf 5838921751) (lf 1134999476013858856) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 8043555127638289121320) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095537184) (lf 1004406082137194534) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 6936777493816350752788) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826971) (lf 14362894422) (lf 1826971) (lf 1826971)) (node (lf 12175256455500754599946) (lf 8265069181109560524844) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781927) (lf 891810589130145842) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 1098976173398310948) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 114361155321906) (lf 13355786375)) (node (lf 59927477723173) (lf 7822347307946563190800) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 8265096221399022469198) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837136) (lf 1004421478253002834) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7600842263877932630150) (lf 105564055535640) (lf 7969876243231931924530) (lf 7600842263877932630150)) (node (lf 1531963) (lf 7084324429206577840156) (lf 1531963) (lf 1531963)) (node (lf 1549287205854937112) (lf 1004400583371014164) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 8389615707) (lf 6936777487219280986120) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 1080958479508570156) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 7600923341861002149928) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 860285396771553322) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 9002893894868871446548) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805813393) (lf 1135020366734786638) (lf 10805813393) (lf 10805813393)) (node (lf 1941713) (lf 116559910174766) (lf 1941713) (lf 1941713)) (node (lf 8255283307) (lf 1004417078730031164) (lf 8255283307) (lf 8255283307)) (node (lf 3408175) (lf 1098992666072973348) (lf 3408175) (lf 3408175)))) (node (node (node (lf 92918464454791) (lf 3260781) (lf 108864805060676) (lf 92918464454791)) (node (lf 131403384971431) (lf 1134992876326060056) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 9298140915524447191126) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315731) (lf 129757338239068) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 819744752848519196) (lf 8560226102284798001212) (lf 5570453523)) (node (lf 138001260044443) (lf 7822257242551085383708) (lf 138001260044443) (lf 138001260044443)) (node (lf 1126021967331868874) (lf 1098983322371915796) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 70926889558109) (lf 9002956938666584981512) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10478164982626875818004) (lf 954870335600754742) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1614019) (lf 7896161319033439420456) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 13154902084) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 801731996492808228) (lf 3187075) (lf 3187075))) (node (node (lf 6778363941) (lf 1080987066810892384) (lf 6778363941) (lf 6778363941)) (node (lf 131405532717255) (lf 8043645209526441345082) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930605) (lf 945863680263340100) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473729) (lf 103365233573926) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 115459861659686) (lf 90117)) (node (lf 88858040197222780681601030) (lf 702640708586242064) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125297806) (lf 131953878499386) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314358828) (lf 1044942872669577284) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 92368171745412) (lf 3457393) (lf 13154091076) (lf 92368171745412)) (node (lf 1071961176664260750) (lf 963862685005709336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530437) (lf 105013293342740) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329415253) (lf 666607514057605128) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013723795) (lf 13087506460) (lf 972880879779774524) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 8265006121918684200988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817045) (lf 516132) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 9003056017858387312648) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361557) (lf 864793393975787578) (lf 10537361557) (lf 10537361557)) (node (lf 1459221260487139394) (lf 8265105207707556298792) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7852630117) (lf 13556768842) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 1062940778772611108) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3359055) (lf 8560262118987189125158) (lf 1335435)) (node (lf 57727112241189) (lf 7822176171160722800656) (lf 57727112241189) (lf 57727112241189)) (node (lf 132506252353743) (lf 9298113881832055013440) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 1062958370959122502) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611119755) (lf 3383707) (lf 115462680232016) (lf 11611119755)) (node (lf 7852236851) (lf 981890277923356696) (lf 7852236851) (lf 7852236851)) (node (lf 1761367) (lf 1004400582565707784) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 74772964999176) (lf 2023655) (lf 2023655))) (node (node (lf 85771907383428) (lf 864783498371137576) (lf 7969930297422576746566) (lf 85771907383428)) (node (lf 68723839311917) (lf 9298113862040845713436) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 118753631862820) (lf 794719) (lf 794719)) (node (lf 1153060609606910140) (lf 103364025614356) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 516119) (lf 981890282822516800) (lf 516119) (lf 516119)) (node (lf 127008023109831) (lf 8043645201829859950636) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 15839256684) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 15570108452) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1613957) (lf 3277145) (lf 6936777505910978658346) (lf 1613957)) (node (lf 102816082649227) (lf 7822284257551779889168) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092925651) (lf 123159664394326) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323242088) (lf 1004418179583852624) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 954852740864573456) (lf 15838576732) (lf 5301723143)) (node (lf 12282388647) (lf 1008926169741606936) (lf 12282388647) (lf 12282388647)) (node (lf 8191327264458147414166) (lf 1062954524547579912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105589) (lf 103363220307976) (lf 2105589) (lf 2105589))) (node (node (lf 14429905047) (lf 11543085091) (lf 14429905047) (lf 14429905047)) (node (lf 864795044787617948) (lf 8043564134837543878696) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1013431976446263456) (lf 1004417077253636134) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2056439) (lf 8560090972305744085012) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 16107462768) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 9298113870836938735660) (lf 14698504331) (lf 14698504331)) (node (lf 13282160193960349040680) (lf 1004421476105519154) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309861) (lf 1044938474622779428) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 134152364916786) (lf 13356032135)) (node (lf 130304812884139) (lf 9298140877041540218896) (lf 130304812884139) (lf 130304812884139)) (node (lf 51132995625029) (lf 9298140911126400680014) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 1062964968028889170) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512728584) (lf 117658683621400) (lf 1098976173398655026) (lf 10035389081661512728584)) (node (lf 94905178124558541550665754) (lf 9297933718055750565916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272277) (lf 909808494965243924) (lf 15101272277) (lf 15101272277)) (node (lf 16980599003) (lf 8707664918298619166728) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 11678277678) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253865320508) (lf 9298023796645367906344) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1925351) (lf 1004413778987139114) (lf 1925351) (lf 1925351)) (node (lf 2105597) (lf 7748569341049868779540) (lf 2105597) (lf 2105597))) (node (node (lf 15101075617) (lf 1135023667417153620) (lf 15101075617) (lf 15101075617)) (node (lf 61028331806795) (lf 9298167915131978907694) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846266603) (lf 105015977672764) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 1044953867785797668) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 129753513033766) (lf 155659)) (node (lf 100617059377319) (lf 1008885487810838544) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 8265096210403906191418) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 1099000917779185732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033385995) (lf 3195253) (lf 114362497499206) (lf 5033385995)) (node (lf 3959873587) (lf 954857684640038936) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 127556167467103) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 7674512142180183867400) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 1098981670956793916) (lf 14161436819)) (node (lf 35738222026781) (lf 117658213859356) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294557) (lf 122607492284452) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852565098911132447113276) (lf 882786895388770324) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914654638229) (lf 927848738104918074) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940565910645915652) (lf 8855446054063609479208) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564517) (lf 13959422032) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 936842186350477348) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 97867943788586) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 7084324422609508073488) (lf 15637749927) (lf 15637749927)) (node (lf 15101206673) (lf 116562057658446) (lf 15101206673) (lf 15101206673)) (node (lf 16175194287) (lf 1004417079669555274) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187973) (lf 89619861536784) (lf 129756331606096) (lf 1187973)) (node (lf 4093943829) (lf 14362001432) (lf 4093943829) (lf 4093943829)) (node (lf 47834326425623) (lf 891787499385962504) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 6567788562548890320904) (lf 16577880247) (lf 16577880247))) (node (node (lf 954848892909928580) (lf 13087604776) (lf 972892974407680082) (lf 954848892909928580)) (node (lf 8389107741) (lf 8855446047466539712540) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 127550328922148) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 114359142055956) (lf 1056887) (lf 1056887))) (node (node (lf 1319063) (lf 13825761358) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 116559775957036) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040927463) (lf 16376389748) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 882803388063301668) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3195229) (lf 8560136020396645777450) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 113259361976336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133604958691475) (lf 131956025983066) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507192107217) (lf 114355585384528) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11745239183) (lf 1008895936393117712) (lf 134156257230956) (lf 11745239183)) (node (lf 16577388711) (lf 7084306414808068325404) (lf 16577388711) (lf 16577388711)) (node (lf 1777753) (lf 81370236092436) (lf 1777753) (lf 1777753)) (node (lf 17248887001) (lf 114358336749576) (lf 17248887001) (lf 17248887001))) (node (node (lf 10330320810210796666888) (lf 927836092177694764) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1135011022429847708) (lf 7084387486198430908456) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 843877) (lf 122606687322150) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 7674692292762348781588) (lf 2023663) (lf 2023663))) (node (node (lf 6509830173) (lf 963883580894396494) (lf 6509830173) (lf 6509830173)) (node (lf 15906513099) (lf 9298140892434703007788) (lf 15906513099) (lf 15906513099)) (node (lf 16175145191) (lf 1099000916571226162) (lf 16175145191) (lf 16175145191)) (node (lf 3162411) (lf 1044942872669356068) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271621) (lf 3211625) (lf 114361826410556) (lf 13745036271621)) (node (lf 1433647) (lf 783712100156669976) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 8855401042256591503444) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 122610042765400) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715081) (lf 131952334995480) (lf 8560172059089269456956) (lf 10805715081)) (node (lf 138001394393267) (lf 8264925057125391384604) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978123) (lf 1004418175557320724) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 8707709954294892953608) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 1008913530592428078) (lf 14698111115) (lf 14698111115)) (node (lf 12953559201) (lf 119858042454056) (lf 12953559201) (lf 12953559201)) (node (lf 1990891) (lf 1062942977796333610) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 7969939277134040809492) (lf 2105585) (lf 2105585))) (node (node (lf 352291) (lf 1135024764781297750) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 117659958689846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250187) (lf 1062952873400983612) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 134148203970596) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 846767995585265702) (lf 1204357)) (node (lf 127005875364007) (lf 7822122127965194256400) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271053890756686) (lf 119859653066816) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175177901) (lf 936857586962661446) (lf 16175177901) (lf 16175177901))) (node (node (lf 1400971) (lf 3252619) (lf 129755660517446) (lf 1400971)) (node (lf 133603213598867) (lf 11677319192) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771093) (lf 122604673597448) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 747672307484622856) (lf 16443547861) (lf 16443547861))) (node (node (lf 1946361877) (lf 1008913529384468508) (lf 945863680062013508) (lf 1946361877)) (node (lf 8389107771) (lf 138548935098396) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057693) (lf 108858027065380) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 972858889278357524) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270363) (lf 1008908582051905594) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 7084387488397454164012) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 14496292952) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 12616957988) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 111062083518506) (lf 4630585349)) (node (lf 1400875) (lf 8043555114444149587984) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 131955220676686) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 111057050501194) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286277) (lf 774708755769425936) (lf 127557442535506) (lf 1286277)) (node (lf 1387172460931350548) (lf 16912449560) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 103367511432038939215052822) (lf 936823495659749384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896681) (lf 747672311108517896) (lf 16577896681) (lf 16577896681))) (node (node (lf 5838675991) (lf 1080956280485314600) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472891) (lf 94569274638376) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 12819152934) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 127553281785876) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 14227767363) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 131952938975276) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 882803389875388466) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 97862709297188) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 103366038880306) (lf 9597689991)) (node (lf 33538124898341) (lf 123154966773776) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929188018558074372242) (lf 138554572243056) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014928) (lf 1062972121565462608) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11745222791) (lf 107213658325016) (lf 846774592655032370) (lf 11745222791)) (node (lf 1499305) (lf 8264898035527627112476) (lf 1499305) (lf 1499305)) (node (lf 53332287332377) (lf 9932890132) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153056760913527000) (lf 127552476479496) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10330573015638421438472) (lf 981891932693938220) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 516151) (lf 8855274917277769089064) (lf 516151) (lf 516151)) (node (lf 942183) (lf 1099000915765919782) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 7748515297854340235284) (lf 1958079) (lf 1958079))) (node (node (lf 4362346513) (lf 1008919579315667022) (lf 4362346513) (lf 4362346513)) (node (lf 1941707) (lf 8264979110216524578862) (lf 1941707) (lf 1941707)) (node (lf 16175145129) (lf 891817742196850748) (lf 16175145129) (lf 16175145129)) (node (lf 3391789) (lf 972888576092618788) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061028098481635332) (lf 3178861) (lf 127555966140476) (lf 9740061028098481635332)) (node (lf 11142328850567594852366) (lf 981870486713761816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076821) (lf 8855446078252865290324) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662515) (lf 1099000919121363032) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 878294296783290396) (lf 7969903270327254335548) (lf 1204243)) (node (lf 102816351084699) (lf 7822239228152575868956) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 1044916484390510612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 7969930263337716285448) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521685) (lf 13087719478) (lf 51129505521685) (lf 51129505521685)) (node (lf 581699) (lf 7822347321140702724136) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 12819333180) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 9002983966861419020308) (lf 17248952513) (lf 17248952513))) (node (node (lf 1466531) (lf 1080983770423492698) (lf 1466531) (lf 1466531)) (node (lf 131405666967751) (lf 8265096208204882935862) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 1004413780731969604) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 93469628776486) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 7453367402570055188518) (lf 1204359)) (node (lf 8486322021408760414342) (lf 6862945479326081286160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513271053890756624) (lf 7822347334334842257472) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 9298240007368016167084) (lf 1004418178912763974) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624369291) (lf 3391869) (lf 13556744266) (lf 13624369291)) (node (lf 1089973376418857106) (lf 954863182198259736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098997070630109332) (lf 12818907144) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986896983) (lf 846751500763168776) (lf 7986896983) (lf 7986896983))) (node (node (lf 5704491029) (lf 774711505823563816) (lf 1098986069003305028) (lf 5704491029)) (node (lf 4362575917) (lf 7896161312436369653788) (lf 4362575917) (lf 4362575917)) (node (lf 12839492374438441861148) (lf 114355585286180) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527037) (lf 91269397528596) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 221207) (lf 12885426211) (lf 221207) (lf 221207)) (node (lf 12027664488512300269574) (lf 8264979109117012951084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099008067021611204) (lf 1826908) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326229) (lf 13959299108) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122437) (lf 3408215) (lf 11409260586) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 100065222246416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 123159530176596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 1062972121162809418) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 864780748316999696) (lf 127557845188696) (lf 1171471)) (node (lf 65424633258007) (lf 1080980466318344216) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 1004421473286946824) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023657) (lf 6936741458422261956616) (lf 2023657) (lf 2023657))) (node (node (lf 12282159251) (lf 1135014319756378152) (lf 12282159251) (lf 12282159251)) (node (lf 106115557073053) (lf 8264916056523206393896) (lf 106115557073053) (lf 106115557073053)) (node (lf 106390194929471084095471648) (lf 882796792805621798) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105595) (lf 7231925398996240449556) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 14631067738) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 8855364991469339918380) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15503777959) (lf 1004411580500721714) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 882808885621522468) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 118759201898546) (lf 11208351879)) (node (lf 1351112876580225060) (lf 8043735258429244735504) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 51133264076883) (lf 9298113889528636407886) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153054011731804368) (lf 115461539463250) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1187857) (lf 286744) (lf 9002893911361545863218) (lf 1187857)) (node (lf 33539064487979) (lf 94568469331996) (lf 33539064487979) (lf 33539064487979)) (node (lf 1549291054346960920) (lf 882810540257738772) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 8389615675) (lf 7231925392399170682888) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 1135001675037114412) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 7822284270745919422504) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 846770194809847850) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 7748524305053594992660) (lf 8658067521) (lf 8658067521))) (node (node (lf 12953329821) (lf 963886879429279828) (lf 12953329821) (lf 12953329821)) (node (lf 1941701) (lf 119858445107246) (lf 1941701) (lf 1941701)) (node (lf 7315742795) (lf 945860937725395004) (lf 7315742795) (lf 7315742795)) (node (lf 3440943) (lf 972892974139195428) (lf 3440943) (lf 3440943)))) (node (node (node (lf 92918464454789) (lf 3309933) (lf 111063828348996) (lf 92918464454789)) (node (lf 131403384971407) (lf 774711497837576216) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 8855446079352376918102) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 134155384815708) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 9002947960054632546364) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 9297996768450533867548) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 999919527894007962) (lf 1099000914557960212) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 70926889492573) (lf 8560262102494514708488) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127663781805736280084) (lf 1008906383028650038) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 8043735271623384268840) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 13154115652) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 846767993437601828) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 1080987068958376032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813078204559) (lf 8265006138411358617658) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408036) (lf 1004418178778546244) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506497) (lf 107763280150566) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 118758396592166) (lf 155653)) (node (lf 88859811120685952419553314) (lf 864770297587499024) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092566125265038) (lf 138550948364346) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177963) (lf 1062957271447494724) (lf 16175177963) (lf 16175177963))) (node (node (lf 92368641532038) (lf 3482023) (lf 127556503011396) (lf 92368641532038)) (node (lf 1071961176664227982) (lf 1008898681950502936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771155) (lf 122606687084582) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389566549) (lf 81372987424776) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 927831143905607708) (lf 8707836083671761879100) (lf 14161207443)) (node (lf 1548349) (lf 9298023790048298139676) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 1564708) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 9932406804) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186389) (lf 12483584058) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459212463387459588) (lf 8265123222106065813544) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315693637) (lf 14966931530) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 1098969576328445988) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3490127) (lf 1044926379995136038) (lf 1597579)) (node (lf 57727112241161) (lf 8264898028930557345808) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573265) (lf 8265123235300205346880) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194347) (lf 1098987173548294214) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286283) (lf 3506559) (lf 118761215164496) (lf 1286283)) (node (lf 3422855189) (lf 1008911876090232856) (lf 3422855189) (lf 3422855189)) (node (lf 48934106587207) (lf 882810539452432392) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023639) (lf 1062924286098178056) (lf 2023639) (lf 2023639))) (node (node (lf 954848892909928580) (lf 11274616867) (lf 972888576361168970) (lf 954848892909928580)) (node (lf 68723839311901) (lf 8265105201110486532124) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 122610042732580) (lf 778331) (lf 778331)) (node (lf 1139548161054703804) (lf 107762072190996) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 778255) (lf 1008911880586788928) (lf 778255) (lf 778255)) (node (lf 118211393151111) (lf 8265006130714777223212) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 15838576735) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 15838576676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 7231970447087142141994) (lf 13221666949)) (node (lf 129205167055019) (lf 8043645186436697161744) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211795902611) (lf 131955757547606) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323242064) (lf 972891875097378896) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301985295) (lf 963859940119330832) (lf 16375513180) (lf 5301985295)) (node (lf 12282388631) (lf 1135026961187029016) (lf 12282388631) (lf 12282388631)) (node (lf 9076798002144061571222) (lf 1062924286098661384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580633) (lf 107761266884616) (lf 16443580633) (lf 16443580633))) (node (node (lf 963870385950048390) (lf 11544059948) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1135012671898730668) (lf 8855220874082240544808) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1153045214564909216) (lf 1004418176765280294) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056431) (lf 8707664924895688933396) (lf 2056431) (lf 2056431))) (node (node (lf 2214830105) (lf 16107724912) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 8043744281021662281772) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621353597059760168) (lf 1044940128856637490) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3326245) (lf 1098981670956531748) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3309923) (lf 107764756545596) (lf 1122313)) (node (lf 15906218155) (lf 9298167898639304491024) (lf 15906218155) (lf 15906218155)) (node (lf 64327672045651) (lf 9298167932724164952142) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896947) (lf 1062972121699680338) (lf 7986896947) (lf 7986896947))) (node (node (lf 1225023081257508872) (lf 117660831105048) (lf 9003056040948131495986) (lf 1225023081257508872)) (node (lf 94905178124558541550600218) (lf 95667980976156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123159866687700) (lf 1004413777510744084) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980598971) (lf 9002812823478508863496) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 11677491246) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 113260972589096) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 1004421475568648234) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 7969930269934786052116) (lf 17249050865) (lf 17249050865))) (node (node (lf 1008911880453062800) (lf 1008923975214694486) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 61028197556295) (lf 7822257256844736544822) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 103360469106748) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 1062968266563715108) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 134151559610406) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 6420169578360718196752) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412305) (lf 113262583201856) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177957) (lf 909835989198389318) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033517067) (lf 3277173) (lf 118760544075846) (lf 5033517067)) (node (lf 7718002739) (lf 963864884028997656) (lf 7718002739) (lf 7718002739)) (node (lf 134704470319253) (lf 860268901815189512) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 7748299118475156291592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 981874339434151964) (lf 8707908141265799938108) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 119857237147676) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605853) (lf 107764957872164) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 891794094777729044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684894365) (lf 954865386523361338) (lf 12684894365) (lf 12684894365)) (node (lf 15369674949) (lf 9298167911833444024360) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 14093639762) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 972870983906312228) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3260753) (lf 103365502009386) (lf 1089541)) (node (lf 128104447402121) (lf 94567664025616) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948497) (lf 117661569302606) (lf 16174948497) (lf 16174948497)) (node (lf 16040943823) (lf 1004418179181199434) (lf 16040943823) (lf 16040943823))) (node (node (lf 11611119761) (lf 734172510832263184) (lf 134154378182736) (lf 11611119761)) (node (lf 7852236837) (lf 14630469656) (lf 7852236837) (lf 7852236837)) (node (lf 65426780905495) (lf 909832137216704520) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 6936723444023752441864) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747780) (lf 981891932425502760) (lf 9002984000946279481426) (lf 116558702747780)) (node (lf 68723570745373) (lf 9298167905236374257692) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 129749620613156) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 115458653700116) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 13826023502) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 117659287601196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577798375) (lf 860290894866645042) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 891810587452260388) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 8707709972986590625834) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 116557896908816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 138553095848026) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192074449) (lf 122609505894480) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892722831) (lf 1080953530431176720) (lf 7231970451485188653106) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 92369446043676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 122605478903828) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105577) (lf 115457848393736) (lf 2105577) (lf 2105577))) (node (node (lf 10330573015638421454868) (lf 954870334929666092) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1135012671898615964) (lf 102265856147496) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 876645) (lf 1044926379995160614) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 7969840197942238478356) (lf 2023647) (lf 2023647))) (node (node (lf 2214797329) (lf 963883583041880142) (lf 2214797329) (lf 2214797329)) (node (lf 1712331) (lf 8855446056262632734764) (lf 1712331) (lf 1712331)) (node (lf 15638257833) (lf 882810542942093372) (lf 15638257833) (lf 15638257833)) (node (lf 3309867) (lf 1062957271447273508) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 3228009) (lf 115461338054716) (lf 22541666230281)) (node (lf 25841409253391) (lf 864776894657298456) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 8265123246295321624660) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 1044953867785855064) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026940553) (lf 138549404860440) (lf 8707746011679214305340) (lf 14026940553)) (node (lf 103916399583387) (lf 8855220867485170778140) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398212635) (lf 1004421474092253204) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 7748515291257270468616) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 837769597188259894) (lf 14698373275) (lf 14698373275)) (node (lf 17248559293) (lf 123156577386536) (lf 17248559293) (lf 17248559293)) (node (lf 1925315) (lf 1099000916034355242) (lf 1925315) (lf 1925315)) (node (lf 2105569) (lf 945837291782946836) (lf 2105569) (lf 2105569))) (node (node (lf 417827) (lf 1008926174237950042) (lf 417827) (lf 417827)) (node (lf 114912858300615) (lf 123157516910646) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250155) (lf 1062972120223285308) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 1062977062656868388) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 8560136018197622521894) (lf 1335429)) (node (lf 6715398561535624495238) (lf 8043483056850111528976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1513262256791076880) (lf 123158187999296) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980484325) (lf 936857580520210502) (lf 16980484325) (lf 16980484325))) (node (node (lf 1663115) (lf 3449251) (lf 134153707094086) (lf 1663115)) (node (lf 837769598262853778) (lf 1008901980485435416) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470204565) (lf 1004393985495842824) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 765686706262540296) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190542357) (lf 1080953531236483100) (lf 9002956971651933814852) (lf 46731190542357)) (node (lf 33539064438813) (lf 7822347314543632957468) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556701) (lf 122608834625572) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 1044916484390027284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270359) (lf 1008913531397734458) (lf 270359) (lf 270359)) (node (lf 56630687948871) (lf 102266124582956) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443613413) (lf 14967046232) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 13153894436) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 114360618450986) (lf 2483200005)) (node (lf 32438747504683) (lf 8264916043329066860560) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 138552290541646) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 122609103241290) (lf 16040714415) (lf 16040714415))) (node (node (lf 1417349) (lf 819744752043212816) (lf 129756465823826) (lf 1417349)) (node (lf 1499191) (lf 954876376337989656) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1004417075240370184) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896665) (lf 8707610875103090622472) (lf 16577896665) (lf 16577896665))) (node (node (lf 5838659603) (lf 1080956277062393896) (lf 5838659603) (lf 5838659603)) (node (lf 103916399599773) (lf 7822194198753371848744) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555800657) (lf 14966636582) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007711) (lf 129752305074196) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 14228676692) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 138550008840236) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911015) (lf 1004410480989077554) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 1044932977064558628) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 107764085456946) (lf 10134560903)) (node (lf 59926403964965) (lf 131951059927056) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206032956583854226) (lf 7896161339924160348238) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837160) (lf 1098992671106433104) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 94568939094040) (lf 8560136024794692288562) (lf 13892706439)) (node (lf 1581225) (lf 8855193845887406506012) (lf 1581225) (lf 1581225)) (node (lf 1549291054346977364) (lf 14966489108) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056315) (lf 129751499767816) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 1008900885470511148) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 9297996775047603634216) (lf 516143) (lf 516143)) (node (lf 942187) (lf 12819185706) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 7969876226739257507860) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830161) (lf 1080977171206242382) (lf 6509830161) (lf 6509830161)) (node (lf 15906513093) (lf 105564793733166) (lf 15906513093) (lf 15906513093)) (node (lf 1080992019110461608) (lf 891816086688284732) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457325) (lf 972891874627551268) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740061028098951421958) (lf 3195245) (lf 129754989428796) (lf 9740061028098951421958)) (node (lf 11142328850567594819598) (lf 1008892084880637976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610181) (lf 9298167936022699835476) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 127550328922204) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 774708756574732316) (lf 8560199080687033729084) (lf 3422724115)) (node (lf 138001260109995) (lf 7084387479601361141788) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 1062954525352886292) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084829) (lf 8560226073697495678984) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51131384569877) (lf 927841589735833654) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 8265069178910537269288) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 12617244732) (lf 1597603) (lf 1597603)) (node (lf 17248821441) (lf 9003056024455457079316) (lf 17248821441) (lf 17248821441))) (node (node (lf 3020234789) (lf 1135026963804553306) (lf 3020234789) (lf 3020234789)) (node (lf 114912858267791) (lf 105565599039546) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930667) (lf 936856481008582724) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 6936741474914936373286) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 7674728331454972461094) (lf 1335431)) (node (lf 8486322024707295297670) (lf 7084306408210998558736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206735) (lf 7896161332227578953792) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 1004421477447696454) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3416479) (lf 127556905664586) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 954865381221548056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9002984002601856041108) (lf 9127583752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896951) (lf 882780298319003656) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980732527781374738436) (lf 878296496611885096) (lf 8707908145663846449220) (lf 83418980732527781374738436)) (node (lf 4362575901) (lf 8043735265026314502172) (lf 4362575901) (lf 4362575901)) (node (lf 12839492372788973043740) (lf 122609505796132) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606975724) (lf 6936723450620822208532) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 221199) (lf 12886237248) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 9297996777246626889772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 15570821224) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 14093533220) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 127554758180906) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 7822239221555506102288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 131955623329876) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926084186217) (lf 1099000918181838922) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154255887) (lf 10939924496) (lf 129756868477016) (lf 3154255887)) (node (lf 11437260579116744491030) (lf 1008923970718318616) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804116164759) (lf 74773166784520) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023641) (lf 7231889363602151653384) (lf 2023641) (lf 2023641))) (node (node (lf 14429642899) (lf 819749701120606252) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472877) (lf 9297933724652820332584) (lf 139101174472877) (lf 139101174472877)) (node (lf 106390194929471083827036192) (lf 1004410480183771174) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105591) (lf 7305712375291212873748) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 14631329882) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 7896161321232462676012) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9076870068535266164902) (lf 1004413779524010034) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 936852081955274788) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 11946131506) (lf 13355835527)) (node (lf 1351139265865949226) (lf 8265096187314162008080) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 48933972369477) (lf 8265105228598277226574) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011597586640) (lf 115455097012306) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1224996691971784712) (lf 1335320) (lf 9002902918560800620594) (lf 1224996691971784712)) (node (lf 32439015923739) (lf 7822194192156302082076) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622509781) (lf 882786897200971796) (lf 123709622509781) (lf 123709622509781)) (node (lf 8255135803) (lf 7453286321284087955464) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 1135014320024813612) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 8043645199630836695080) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1004410480452206634) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 9002902902068126203924) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813469) (lf 963886881576763476) (lf 15100813469) (lf 15100813469)) (node (lf 129756332376260) (lf 123156980039726) (lf 129756332376260) (lf 129756332376260)) (node (lf 7315742763) (lf 1004418178241675324) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 115454895603748) (lf 3506479) (lf 3506479)))) (node (node (node (lf 756683911430455428) (lf 3342701) (lf 114362363281476) (lf 756683911430455428)) (node (lf 131403384938639) (lf 864783491727163416) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 9298167937122211463254) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 1062977062656868447) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 837759151358033948) (lf 7969939299124273365052) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 105563585773596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331868826) (lf 91265840758820) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366109) (lf 1044909887320719368) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164998020239958042) (lf 1008913531129298998) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663171) (lf 8265096200508301541416) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 14966882372) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 936839987327189028) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 9298023806540972556346) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144620) (lf 972885278027612228) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522881) (lf 108862791794726) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 11140825126) (lf 90119)) (node (lf 88859811084653856798556166) (lf 9663873040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 7822347331036307374138) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484331) (lf 1062972120760156228) (lf 16980484331) (lf 16980484331))) (node (node (lf 92368641532036) (lf 3506545) (lf 129755526299716) (lf 92368641532036)) (node (lf 8781505959233624260750) (lf 1080956277062172696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 122609640030271) (lf 119311307530389) (lf 119311307530389)) (node (lf 13724936101522781798484) (lf 6567707497755597504520) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013756563) (lf 954870333855924252) (lf 9002983988851651575868) (lf 12013756563)) (node (lf 4362575931) (lf 113260167282716) (lf 4362575931) (lf 4362575931)) (node (lf 53332555816989) (lf 778276) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 801722100888141844) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684861595) (lf 13087752250) (lf 12684861595) (lf 12684861595)) (node (lf 1459221259480481796) (lf 8855419032465845207080) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693605) (lf 13959299135) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 11408850980) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3178833) (lf 8707908129171172032550) (lf 1335443)) (node (lf 57727112224777) (lf 8855193839290336739344) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178595473) (lf 9298140903429819285568) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194343) (lf 936859785985917002) (lf 16175194343) (lf 16175194343))) (node (node (lf 1417355) (lf 3539327) (lf 13959397456) (lf 1417355)) (node (lf 7852154917) (lf 13825064984) (lf 7852154917) (lf 7852154917)) (node (lf 48934106488855) (lf 882780300131205128) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023607) (lf 1098953083654012936) (lf 2023607) (lf 2023607))) (node (node (lf 116558702747794) (lf 11275624488) (lf 8560262142076933308496) (lf 116558702747794)) (node (lf 4094009373) (lf 8265123215508996046876) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 6376095780) (lf 778327) (lf 778327)) (node (lf 1153060609204256956) (lf 108861583835156) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 86441664369572614215221262) (lf 1080969474624847936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 9298023798844391161900) (lf 127007486173319) (lf 127007486173319)) (node (lf 7986798663) (lf 16376127604) (lf 7986798663) (lf 7986798663)) (node (lf 3391773) (lf 16375513124) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3490139) (lf 7674692304856976687146) (lf 1105927)) (node (lf 6862972516324592599178) (lf 8265006115321614434320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605361361107) (lf 138552827412566) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323209296) (lf 1004421478118785104) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 129757942218856) (lf 9731956875)) (node (lf 16577388723) (lf 1080987063388209176) (lf 16577388723) (lf 16577388723)) (node (lf 9076798002144061472918) (lf 1098983321566609416) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007273) (lf 108860778528776) (lf 2007273) (lf 2007273))) (node (node (lf 48929945346057) (lf 11543273516) (lf 48929945346057) (lf 48929945346057)) (node (lf 1135012671898730652) (lf 100066832859176) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564843680) (lf 972868785353195558) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056415) (lf 9002812830075578630164) (lf 2056415) (lf 2056415))) (node (node (lf 2214830097) (lf 16912769148) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 8265105209906579554348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621357445551800360) (lf 1062954527366152242) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3162407) (lf 945863679390810148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3342691) (lf 108864268189756) (lf 13745036271623)) (node (lf 15906349229) (lf 756690501989793816) (lf 15906349229) (lf 15906349229)) (node (lf 51132995624981) (lf 8043744303011894837332) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255332435) (lf 1099000918718709842) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956873) (lf 123156241842200) (lf 7748515319844572790844) (lf 9731956873)) (node (lf 103916399648939) (lf 7822203199355556839452) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 936830092729516052) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 846751502910849032) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 13087653934) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 116559507521576) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 93464864456746) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 936830092528189460) (lf 17249050849) (lf 17249050849))) (node (node (lf 303139) (lf 1008923977362178134) (lf 303139) (lf 303139)) (node (lf 43435743043599) (lf 7822284278442500816950) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 1044940129527726140) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 1098997064119549988) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 6936777503711955402790) (lf 1106053)) (node (lf 127005338443943) (lf 7084252365015470014480) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 116561118134336) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980517101) (lf 909835982755938374) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171595) (lf 3309941) (lf 13288308806) (lf 1171595)) (node (lf 102816619585683) (lf 1008900880973791256) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771141) (lf 666607518017028104) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980549861) (lf 8707529810309797806088) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 981891931620196380) (lf 7969903274725300846660) (lf 1220629)) (node (lf 4094124077) (lf 123155772080156) (lf 4094124077) (lf 4094124077)) (node (lf 68725987057749) (lf 107758515421220) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245805) (lf 936830091722522644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12684861589) (lf 963872585778118714) (lf 12684861589) (lf 12684861589)) (node (lf 14295801989) (lf 95669054717996) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 14966997074) (lf 15906709733) (lf 15906709733)) (node (lf 3440913) (lf 1044928579017981988) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3293521) (lf 107763548586026) (lf 1409359877)) (node (lf 15637749897) (lf 7600833256674315042832) (lf 15637749897) (lf 15637749897)) (node (lf 132506252353681) (lf 119860592590926) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943791) (lf 972888576562495562) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286289) (lf 878287698908119056) (lf 118761349382226) (lf 1286289)) (node (lf 7852236821) (lf 15033171992) (lf 7852236821) (lf 7852236821)) (node (lf 103366625961301253300994070) (lf 909801897895477256) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781943) (lf 7674593206973476683784) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1008898686447255592) (lf 1098993765584699474) (lf 1237015)) (node (lf 106115557187757) (lf 6862963506918730334248) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827031) (lf 129757338239012) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 118757188632596) (lf 1056863) (lf 1056863))) (node (node (lf 1564833) (lf 14227767331) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 119858310889516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1004406082942500914) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 936846584397053988) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 8707746001783609655338) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 117657408552976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056162730178) (lf 131956428636256) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303419347177) (lf 1044949469739343952) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 7674692309255023198258) (lf 11745222795)) (node (lf 12953510057) (lf 7822176177757792567324) (lf 12953510057) (lf 12953510057)) (node (lf 48934106603545) (lf 765693306889125908) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105561) (lf 118756383326216) (lf 2105561) (lf 2105561))) (node (node (lf 10330573011789929414664) (lf 963877534184423468) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 532543) (lf 7822257249148155150376) (lf 532543) (lf 532543)) (node (lf 942181) (lf 1062940778773078054) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 846758099980615700) (lf 2023615) (lf 2023615))) (node (node (lf 4362346521) (lf 981897979403911246) (lf 4362346521) (lf 4362346521)) (node (lf 15906463941) (lf 9298167914032467279916) (lf 15906463941) (lf 15906463941)) (node (lf 16175145189) (lf 882808887433527356) (lf 16175145189) (lf 16175145189)) (node (lf 3326251) (lf 1098986069003108388) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 118759872987196) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 10469212184) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076869) (lf 8855419056655101018196) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846332147) (lf 1062968266563772504) (lf 16846332147) (lf 16846332147))) (node (node (lf 14027071633) (lf 138551552344088) (lf 9002893916859104002108) (lf 14027071633)) (node (lf 138001394393259) (lf 9297942725255005323292) (lf 138001394393259) (lf 138001394393259)) (node (lf 104575551798932480008470554) (lf 81370236551188) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846119099) (lf 882780299929878536) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 864791194952532022) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231151776) (lf 131952670539816) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925283) (lf 12819251250) (lf 1925283) (lf 1925283)) (node (lf 2105537) (lf 9002956945263654748180) (lf 2105537) (lf 2105537))) (node (node (lf 1368227) (lf 1008926176385433690) (lf 1368227) (lf 1368227)) (node (lf 131405666967755) (lf 131953610063926) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 891820484734795844) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 1099005860212703268) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 8707709970787567370278) (lf 1597573)) (node (lf 8486322024707362447522) (lf 8264843985735028801552) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1513271052884099088) (lf 131954281152576) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 15906676909) (lf 1004417079401119814) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 3187075) (lf 114362765934666) (lf 11476787339)) (node (lf 1089973376620322978) (lf 1080959575597105176) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098997070630109380) (lf 860280996443275272) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1135041812513980628) (lf 9127100424) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677893637) (lf 1134996726765027356) (lf 972885277826285636) (lf 1677893637)) (node (lf 68723570860077) (lf 8043708243428550230044) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441861204) (lf 111057050353700) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719037) (lf 1062930883167944724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270351) (lf 1080966176089964602) (lf 270351) (lf 270351)) (node (lf 47834057990151) (lf 7822257251347178405932) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 1564764) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 13288128548) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 115460130095146) (lf 4630683653)) (node (lf 25841543503883) (lf 8855211853688846254096) (lf 25841543503883) (lf 25841543503883)) (node (lf 102158438020456222141603906) (lf 117661971955796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 1044946171204460618) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1417373) (lf 878301992559493136) (lf 134154512400466) (lf 1417373)) (node (lf 30239992635415) (lf 981901273039798296) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415315) (lf 1004418174752014344) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023669) (lf 9002758780282980319240) (lf 2023669) (lf 2023669))) (node (node (lf 5838659591) (lf 1080971124227833896) (lf 5838659591) (lf 5838659591)) (node (lf 139100906021037) (lf 7895981175048344272936) (lf 139100906021037) (lf 139100906021037)) (node (lf 106389051217826615441096736) (lf 1004400584578973734) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 909407) (lf 134150351650836) (lf 909407) (lf 909407))) (node (node (lf 1564827) (lf 14362632278) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694914) (lf 7822347323339725979692) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781959) (lf 891817741525762098) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 1062947375842476068) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 111062620389426) (lf 11208302727)) (node (lf 59927477723179) (lf 138548129792016) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056095482002) (lf 8043735292514105196622) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1085498367919587536) (lf 1099000918584492112) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13892968591) (lf 107213926793240) (lf 9002857882564526833714) (lf 13892968591)) (node (lf 12886393000) (lf 9297915703657241051164) (lf 12886393000) (lf 12886393000)) (node (lf 12691792317210438565912) (lf 860285395295158292) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8389615731) (lf 134149546344456) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 1008913530458210348) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 105564391079976) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 11409285162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 882786896999645204) (lf 8658067569) (lf 8658067569))) (node (node (lf 6510092321) (lf 1080977173353726030) (lf 6510092321) (lf 6510092321)) (node (lf 1712325) (lf 113261375242286) (lf 1712325) (lf 1712325)) (node (lf 1925227) (lf 1004413780195098684) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 1044949469739221028) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740061028098951421956) (lf 3244397) (lf 134153036005436) (lf 9740061028098951421956)) (node (lf 96218744414351) (lf 1080949679992307736) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 8265123247394833252438) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 129749620613212) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 878296495806578716) (lf 7969930291925018607676) (lf 5570207763)) (node (lf 138001260109979) (lf 102265050841116) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855771) (lf 1062930883168428052) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732019293) (lf 945830694713180168) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10478020867438799962132) (lf 927848737836482614) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 680003) (lf 8855364989270316662824) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 14966816828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 11140382756) (lf 3162371) (lf 3162371))) (node (node (lf 3020201989) (lf 1135026965952036954) (lf 3020201989) (lf 3020201989)) (node (lf 131405666967695) (lf 7822284280641524072506) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930661) (lf 1004417079266902084) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 97867675353126) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 8560199068592405823526) (lf 1597575)) (node (lf 1384489) (lf 92368640737296) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 8043735284817523802176) (lf 16174948559) (lf 16174948559)) (node (lf 7584211023) (lf 108858027245638) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537279627) (lf 3539325) (lf 129755928952906) (lf 10537279627)) (node (lf 4094058533) (lf 12885426200) (lf 4094058533) (lf 4094058533)) (node (lf 1098995421161226388) (lf 14966390792) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986667575) (lf 936823494652755976) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 819747502097350696) (lf 9003056050843736145988) (lf 117108525670547)) (node (lf 8389140541) (lf 8265096193911231774748) (lf 8389140541) (lf 8389140541)) (node (lf 12839492374438441811996) (lf 115455096930340) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513900345131196) (lf 93468420816916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778267) (lf 13087801408) (lf 778267) (lf 778267)) (node (lf 12027736550504384708614) (lf 105564659515436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 15570108511) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 14496235556) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 129753781469226) (lf 13221568645)) (node (lf 102816082665643) (lf 7822257235954015617040) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020456222074355730) (lf 138552693194836) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722695761) (lf 945870283775557712) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 13087408144) (lf 134154915053656) (lf 5301739535)) (node (lf 11437512784544503578646) (lf 1080981565829988376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 122604674056200) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985321) (lf 8707628889501600137224) (lf 17248985321) (lf 17248985321))) (node (node (lf 12282159239) (lf 837764099630121004) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472861) (lf 7084333443002902364200) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709622460577) (lf 909818390569893926) (lf 123709622460577) (lf 123709622460577)) (node (lf 2105583) (lf 7674647256766074994708) (lf 2105583) (lf 2105583))) (node (node (lf 1826959) (lf 15033720928) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 8043735273822407524396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 936846585403932722) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 972880879511109668) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 127555295051826) (lf 11208417415)) (node (lf 1351139265865949220) (lf 9298113855443775946768) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 64327403610195) (lf 8855401038958056620110) (lf 64327403610195) (lf 64327403610195)) (node (lf 1990771) (lf 122609640112210) (lf 1990771) (lf 1990771))) (node (node (lf 1225023080250851336) (lf 1597464) (lf 9002947954557074407474) (lf 1225023080250851336)) (node (lf 67623924949035) (lf 8043555121041219354652) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384981) (lf 1004410478975811604) (lf 14564384981) (lf 14564384981)) (node (lf 16980599027) (lf 7674647250169005228040) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 878301994572759086) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 891817740988891178) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 7748542319452104507412) (lf 8657969217) (lf 8657969217))) (node (node (lf 12953329809) (lf 981901280086278228) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 131953073193006) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 972882535489667132) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 1098993765584617508) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79174032212100) (lf 3285391) (lf 115461874925636) (lf 79174032212100)) (node (lf 855780147877691534) (lf 11274616856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 8855446081551400173658) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 1099005865245966440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 8560235109484052758588) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 7822284264148849655836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331803290) (lf 122606686879780) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366077) (lf 1098953083654471688) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478164998020038606868) (lf 1080963977066709046) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1728707) (lf 8855392010868080934952) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 13288333382) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 972868784883023908) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 1135030264486920288) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297862) (lf 116560715481146) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314407980) (lf 1004421477313478724) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3547567) (lf 111061815083046) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p35613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeba264c52f0991131e29784c6898b14bc262514786b2451a14ec1f305390a5e0f98296853707cc14d424f83e2093a1d8c37b07610eb61bd83ac87530dec1d443ab86f60eaa22ac37f08a9130629784c0898714bc26151498c524522280c52d0a0113f629684fc89f714b427d44ff8a5a13fa2a1c52b0a85150629585408a8f14ac2a3524b86f649a291fc37f247d48a60f892288aeb15d4925520983b648228bfc52f22fd46d60f991b48c0707bc30152878b2249c2942c62b0cb54a0e078805b04314a060a6927f90ae1e8644a87a08507085410d85b5050549f67d3927b8dfa3e8293cc101025506fe0df8754a4ef09fc06980cb00f91ece3d981a6a4eb00dc1c447e5912a1f92939c05b038149c63158654a4df2024447526d83b60dba935c75504fa0702934c0630b760ec2933c0d3019e00aa1c4c371071149962b3801f0431498e29187610a714986930845f08f211d47a95261a4c211b42348f54a4c33dac240911088a70dfc229525f86421444926525d86ba032c8bc525b83920c2c0ab817aa4b3072c42f817b0f5f1ffc3d7524d83ae493292bc15b0dba10d427852558dca0bf229ec5230a790e4601f8390a4a7189c3128576a4a31cf43a1871c88a719f422951019ea2440423590eea49f422479b846b216d114e0858452a49b148c3b0853923922fea925c567003e086a17fc35905fd1f3e3f887cea493040422a5247802e007c03e5245803601f2921d24308c6116c7e452439fb611bc7e3524180ae086a91fc52d0a5e113a91ec5b90b6a1d5291dc37f0202114a91cc6e505fd46ee3b291baa46f0dfc22952358b4601342e28073246721bc3c3c8510f0d48c61bd85af075948be0f785b1042d48b605e827486030d64180522b86b21b9418052298bde0274126428586ba0a12913c57f0b89489614092238c6618bc2bb5221894a13621c2c3710709487e2bf83889dff0d64337867306051e061ba85df0f0208f60f5808d04790e2e2c2838a901321444044ef790161e6e3f8879a9ddf3bdc77f84691ddd48762b185650de1452e2dd914aa437046c0bd52198b1e16c48ef52178eea10ac2a352158ed21c8a909c41103aa484605e920f90b21e46442879101c148363ba81e306dd482e3108355017a09ca904c33f240f1da41b743678eb20d3c0eb832306cd0d963ad8364a40b148c3ae84110a75480e0ef836ea4030dc42c28386a3ff477c3b18754a3b707848ed45498eea15228fec6bb0d9a1d5211dc08d047547ee79281492101152629581e30a9144868fd858b0b0e44828fdcfcd0b063f3a8fccf9504423fea8fbc10b08ad0afe1a982bea3eb00cc1c3806f23e71e1440151c3869e470a8f8c033070d47be1bd805d01ae0ec28f6c2c3229547ae2979155005605740e051e98fe61f5e45187d6a3cf05248f2cf0504423c6a8f1c85523c322743d3516fa2de208a8efc6e10dbe15da8eec1df23b7032c07851d99f3640041108ecaa3af179c31b421983de08628a5c1ef229547560ce80e0a3a71b8c39151d18c42191a8e7c62103fe09d2201c53101ae100a8e6c6e7088e13f28e5c52303ae470c29d91c98ff6216e42e885aa38f0d4c8e151c583be03c28e1c1d706d1470602080fd005546fe36e815b05c546f61ac86ed237718943aa45458a5615128dcc52d06b21bbc3aa51b78d221c828dac67d02160a628d9c66d0d4615da8cdc557233618028d8c5a900a20e7a3c2c8990f0946be0768080a35b18ac32c51ab808246a60c78122a34f1d9438e51a590ee1f028d1c6e30e39468641c88a30f39467e11381faa33b1de4400519b90e6225c43051998c7e176c2fe51978172060c0c481c0a32b0bb40e05193870e4646300918f900a21de4498876a31b063407580b89033206444b8800a3170064008807ea3130064008918781da01fa8c2c589006e12041c551838c9e19243aa51818cf61bbc14d517f8d62050c26246bf834e211444e87b28d671acc35f8754a2fb107c8bdc6290cb145e63158284825b1b8c27e4127825a004c0934087812602e2042c087001e02128bbc52b0a91180e2d8822b0592017c10d45ff8c0615342ff465d81fa048a32bc6570e7e19728bac5db0c0103f607e80fb0381100e31a8402a2e70d7414147278a6218d420347258e4a1cec393514383e6450a8b8c531080520564288814a2df228c440480d912e20623bcc779101945b6406889710d11f2e44b87caa2d7203c40d483781720084091477f8efe20da435c5a307391df63be886aa2d317142a98686901f1df440747cd903a224c41a478187761e043e651679032225c43948218eae191a13fc35d04fd1e063c08820a2cb12448b147c7912e1f1a8b1c379072145863ac875d0bf5457e2d285c4a2bb0404243812aa2b703948acc85922af22143c85155827a05040155153827e04ec015436f86ae0dba8a8c6e302c613f28a7c0bd01c5453632c858f0cb5452e031821aa29314b420f83c10805451e19881db06dd2fee1a7836697f303fc14c4b9b80f201ec0154b9997f20c6c1838b991736140c5cb4bf9a28a2fe41878ba30a062e925fccbfb0a062fe28a2cba1061e2fda8a1c0ff0ce60a620fdc1e703f545060f785650522087289fcf93054e414a89ed0750c7e41ca89dc05b00be070289cc041025544de22e846f1ed944d61b88477070944ce12b82591f0d) (ReplayFast.packedGroup 6 0x19129b4c16124554d9e0ae811f032149fe29e927f02a54d9639e87430e454d8e11a902ca6c31aa43aa535f8c460fa29aec6e905fe19de33b8754a6b7076c9acc77306dd4d5e3118272a6ab17149a9c77d0f7d4d463fd885b0a794d3e02c807ea69b17b4127534b817a18849125349864a0d929a3c0bd01c14d1628987590a754d0e11f873b0e7e0c040da92faa6832164441915710a61f5c05e862123a2226c11280e2a67f4bec99ec74506014cee0ab93398db60b9299bc7710a8d4cd62f28248a65318ac065865b265203c2999c59922c54cc63b892dea65b1d6c996532f8ee6196a996cbfb0e124cae43f87f4a65308b48bc52b78eca4ada993c23505c94c968a483c101aa034427d844900554c8e371932182c64b5a951d2a30c894c7e29e927f02a14a4e3ae929324094c763b392a8a63709fc142862f04991e3e3d0878ea6331f144055317a2b214f298ac7d70f154c4e12085f0a6232fec987d2a502a11e462898790a61b1bbc28047918396104490292b910b206743c844b3827212ca985c41125654c263b892a8a563187c9585307817a4c165fd9303a586038297fc6e925fd4c0606480f0a5ff05941498302a5f3188497c52fd81964bee11f9172a5f34b1c97bc8890c894bd63d487a102994bce0b684fea5e31c2444fc7af113d4bbe0ad86dd05c94bb602b8218a5d70f0427d52e98c5203348be83d322e14b9e12a8ff2a5cb4a4c29d51d5a3aa05f2971c5b104314b860998150a5bf07742a352dd82c613fa96dc44109f14b6630f83e889e7056428686d909e54b5e1e084fea5ab1c6c25052b983964ae2969c3c108054b461e092cf82da1bbc27f52cd822a05ea965c74b098d4b260e5853aa58f0724962c75f17f54b0e3c987faa583032c8b952bf97f6097c3ea87f8a57b1d845fd52bb8c2a1a5438e52b9a40a478c0be52b78c1e45f295ac0cb253d4ace3b08bfb239214ea958c0bf07d14abe4418646a55b055c0be52ab8dc613fa444c7fd11114aa60f0842b0a8d4a9e8f0879ea5474a8c29e52a58f461fea951c85b110d4a86411878aa53f18ac8b9529d8c6a45ca94dc62304e94a662159176a52f1dfc40352958a724a4e384929190fe2152947d15901c54a361128fa2a5170e1c3e7c8090f711eee3e787baa51304cc0a6526b8ef6214a92bc06d01c948b602980550381456e208915b240921960d38864a44b038432287958f2a222290fc629080948663148652a42f02fc07151f59f2a16247d351f188d23c928e5c8830c89471e3158280a37708cc17251b7821619f414d51979daa1614762519386ba49aa8c6c041232d45a61b89192a29f15f48b4428383de0a0a89ac35d2449229e1b891f4914b0d3c8e548a38a4a495a450c033243d227637091ba8f0302343c0489b86aa48b244cc52b242d225e0f7921886cb0d3c1b2438b86e20e2a44ac37123e108ee2ef823a91271dcc32c486b86e621aa446c761238d221601d918c90bb00ec8d748518ec646da1b4c34f06d109ce1aa8272877f0dd41df484783a6453a29dc5230a750e661b98398873f0dcc1cf42c186a60b02104c1e9041108160f48204840f07a4103420383d2080a13ac35504e90eee1ba83ba857b0d4c15e427186aa09c21b1c34f06c50d861a78360870f0dc41c347ff806e44d21c1c371070510ee1bb843a87370dcc1cd439d86e60e721d0c373074110de1bb8436887f0ddc21f443986ee10e2277c52509dd13ce29284f287d314a41f447b58ffe1ed23fec7ff0ff91f7e3ff87de8f2b1ffc3ca41a790ba069a3d6c85d0f59209642e88248fe32174423479390ba1e4a3d1c85d0f451f163f887c48f131fc43c4482f90a220ba441c88511051f5644287d48fc322543f0483d912a20f243fc89d1135211644e88448fd722743f547d3913a1f4a431c8a310c51dee451877a9073228c41c48239146208a3f4c8a30fd11f8e45187e290cf21fc446484f90fe213a421c87f10852136449884c9057224c415481d91262072420c899108120a644c882890c3225c4304777912e1dda418c89710611ce6453873890cb229439c486391421ce22abc8630aad218643085568f77219c2ab47b990ca155a0d3c7b9034d1ede3db81a68f6b1eec0d347b18f6a069a3bdc7b1034d00363bd800c8eef1ddc00647a78396148c29d8855113a1e9c0ab817b11361b6c383885311461fa415482e285c30d4417042e386a20b8a172c35105c913c629284f08963149c25844af8a4e12ba259c52709650fae29483ea87730dd41dc43bd86ea0ef21dbc375076d10f61bb843c8a73148c29c45378a4614da89bc477226d498e0eb9262a4ab0d6492a439186f20e42096c52d025949060f79240a4730d6491c524986fe49228f6c5bb23d948160ea9204a3871d848e1423d8bbe08f28fbc67d23ed46161b89184a4d307742a2518183e646028dfc351237d46c61b991b0a39b14b48e6517986ba45e28b2c59322c90a061ae8280850f0d7414344078a62101a123c1f1048d092e0f8824a849307c412444f98a5a13e21e3c37d078d2fe60f98bf8880314c420043ff8a620ffa202c53108090b361ad82cc889f0dfc227430386b20c0a17ec35905f90bee1ac82fa843707bc10d421783de085a10ec1ef043909360f8824c852b07cc14a429983e60a6222bc37f08ad11461bf8450842b07bc10a43af86f6)) (q (ReplayFast.packedGroup 6 0xd1a6d6c8670d0d32866508d049ab319c4080848d246d32861ac8357007252dc650829f054a35646d685951b92374c1a2825103f61f0c4048cd11bbe11641c44ddf86b60d7434b8565043a376e007801b0251374e01c949f1bce374c3648ddf290e0e2422c845d0d2e19c46ed4dc98072527c38d8de71ba6378c3648ddf08de521c1c44db7845251526d6cd590072527c7128e7f0b464fc26acc21f28ad3286a57949f1b9236dc6e28d59043e089ca2a8ca09ab3356401c94b103f535661ac835704a252246ac825328ba36b2a5bd4af296b0a9c6b754b39a1a0a9c6d854b18f7e1df4a3a54a186b20d6c1ae8215042e006ca5054af86b20d6c1ae94ad852e0a542b294ab803608726dbc35906b636dca428e24a9531d241ac875306b60d7412894a70ac617c410e8019048d529e1ac835d04a209541248d54a90f168c9c94de986b20d5c0fd82a5053e094467a94871bd152962f7809d049d155e2ab85c4a947177c1dd4cc9806200bc66454a18aca0a72409c77f1025527e1ad835d293b16ec031821ca937158c00c821ca933168c1cc5497896a525602c83aea92702342ef83bca92301648c3548f821619f414e5165808a4592a46c42701e1522e1ac835d28f152261ac835d2669521e0c78342a90b19cc14b5483804204a2a40c04526fd51fe2c99162a8fb1f0ca3dc809070d51e60498246a8ef168c026839ea8eb168c9135473896a48eaa38c4b528df16bc1d7546d8cd603e421d546b807a51a62469467820204a2a32c599091e0e429bfc59926fd518e24a9461808a458aa2fc5990721517638d8344a8b7164c1c854598ce24922a2bc35b06ae0b5aa2ac35b06ba015c10a521f884e487aa29c3510db6218aa28c313063e2fd2a27c30d02721a7c14582bf06ca1f8e3f187f2a89b1d7ca25c1d32609292ea258a4b1862103c5294a4b8822102c525544b94aa30cc2068c4ea89300e41c19319a63207eaa23c1f103de0a02a22c76b0ba6195233bc67b0ced510e0f0842f0ee245daa20c1ad22e14d7e062935ea87f1cf43a58654a78f141436c875903964d1419593c6a87b012c0198073287747cc1c2543982da1bbc27e5437818e032401554358eda49a2a19c7670a8d50c69618368a85f055c36d82e2a85b1d9c30c83370e4550ae35782cca8531db42a2542786760dbaa12c1d5081a4dd2a11c69f02720b02a10c28526361cfc8a3533b865a08d499d541f8a2605f2a0ec7e50fd9506e2898b80a83316341c45291a5221c32978c31925e1470604981f12381505e286850b18e950562058b1095bf2b7c5e5850715c52b7e282851315bd504e2fc870ca823050c264531f83a24c7a53cc50514f1503e0e88150a81b158c1264105821204140e0540b807e020aa04c0110032020aa03c1cf063e0d92a02c35902c20702a01c16106010fee0da839307f612bc21984faa803143c9ffc4d324994ff631a80d7080949be2c4838724de1a1a9dec13927794fee184823525dd4fe617293f517f54af611a83090dba056c95e93f785ca4fd63f587f4a7e7024c9f753f1a7260e1a9f7c5e504951f563108309046a09743e887d50fae1fe4139819725894da619c9368a7db075c95e53eb846a0c2412e87d10faa1f5c3fc82730e5a2fea9f4c16124714f9e0e9920b0ebe1f5c3f98368a4370564285921aa74f1b749d3536b90c64daa8eac1c70f261eb48ea53e5817e071c206920fa41e4d129b9c75d03aa4dca9f1c1390d3e069c3f382be8f6f1edc07053e1807602e29efc441098949ae29184d1026649ac29e47b18f621e840a553d3a7a6059c14a53c18c6a4f029eec27f03760b329e9d1b527a60a5a9edc5ed04994f660cd814aa7af044c0e2817a8e131b6438452f5a5ea06029d4d3a902f54f561538ed6a7a719ec27e53d1807a01fa9e7c28b237d4f3614582e2a79703fc14a53c98286131a9e3d2910e0d4f1622b849ea5cb1d6497243c3878611043a184fca7870dfc1be84faa783035c14253a7846a482c9d382e4a77f05840c853bd8d3e0afa1e1c44109f613141e19154a777100c914929ca7730f0c0b584fea76f00f403f93b58036048a9d8c3c127614a9e9538176a44b17e4912478f8f1e052a9d9c16703814a8695080e2a7631cec39f93af89fe4eb60da9170a757227c0be53a98f5a1fba9d3c7eb0fb14bc60ab86db25e205f2949c7a10f61472e2fc84110eb2481494988590e66472a9d2c041010d4e8e44f8706a743010405c47a78a261e9a9cfc15909e14e760da84fe8aaf1df42ab539b888245fa9ccc5bb00c60eba9cbc441075d4cfe197933ea72b08fc94ec0d725394e4e2e293918efa200a9c7c0d708614e362699262a61f4c3c1b4535d86b24d729c5c03d245a00aa773cee7202608847e05389836a03c29c3c32126f14e163d087f706d14e0e2db83aea5af1b8c96b5381838a04540a992a702f14dfe24a9162a567075c95952f381fe04a277ac24b048e17bc9794eaf89a204cc29e84af107a215a74fcef51d3e088c757537d8eea078c2a3537b908a21529bccbfb02fa4dde3d687faa6eb02fc07053738c3e4dc605f9224a6df42ac12c8f9aa6871d9c96f533fa68608fc1b781a9035a4cfa108c211051e00aa99cc773240547ae05491ea82bf055c99c415d82ba057c015536d82ca070299cc3192671481e0ef92068f6f455c3db536b9102) (q (ReplayFast.packedGroup 6 0x385e2748e1d094a14d470b4e1d9c8e504470e554580821d1c0dc80ff2a0600ac04991a9060154fe231953eaa87518c66a852b0a5a14c42498c39189230bc231850f1bee3134205860f1895518e66a859528c555063c48816aa7f116c6ff4c6398ae143c631553d89d25042a9dc48d298554e602b940aaa6f0b0c14b553580720e1aa99c52d0a6202541e355318a6239947218e2d1c3618fc1f08c32a2b707548ad552f829a54b69528bfaaa5738ec2748e64aa53196c30d47af8f5e1ce2a93c341024d5496010812aaa470b0c10a55218c1e0d32a8fc0ff02454d569aa81faa9f70f84a7d5505aa0a200a8cfc581233d54762c081faaa371794126526383ae1d841b491c924c55046296853107c230ba91fc52f0a5a120c91f45518aaa1544a0855198afe089c2e25317881a02fc0ea931701c5545e27684eb10c9545624b8128aa27089c6865511807a08a4a6354c58a5e14b4a62550f88c6116ca6e8dfeaa1b179430d550b8a5630eaa84c59928c1541e2748e24aa0b1df42e055038ce6540607f829aa2c30b0c8a14e558ce6395228cc80510ee201c42791610a32145c0e286fb07c945860e8916107c953fe295852f29fb310c2058c4498ab134c62a54fb80a216a41ce54f98cd610eaa7bc4e90dfa3132a7ad2810a7153ce40c838aa9e3176c41a877f103a201c1de8003071553be3cd811ca9db176c27483b6a47f114491f80130aba458aa75c489298153a629785312975539e2058c6ea9cb122ca6154e38ad6115aa70c52b0a5a2c8c638850718e912a62968531013a17bc1e343e78ce60a6a1f2c4ab09520f9c1f28864a9bf006405c54dd8a5614bc27240c38a5614c455c8ab508162aea060c0c101861dda538c52b0a5a29c2a6dc4e915595366297852d2979535e297852d0a620ea41d5856300320f1aa6ac2e70685534e022849102515346110943ca60b10340ea80bf260929ce53994d11586144c56254d18a0e14345644a71956e2ae42838a70a6af03149ab4ef79dee047226bc4d71083210440154cf8ebe187c0e9840f299b4abc1b454cb8ebe0d8aa64c52f15554abe95787f8a6e3202c3c49370a98f015c0415371a6e23432a62c10108ad51eea3d886ea98714bc29694bea98319c491f54bf82021142a5ec37f23ed4dc6401877d10161e2440087790b463294724804d0b8601c430f81cd26e152ee02c83aaa9731d6438654b78ece49a2a59cb232953141458e54a78dde05b4180541588524cc253cd415160d29ce5398a7914e9527e2448390a7234e442e154918eda4aa28a0c2c322820a62a43c5b11c7d51f6a3e82a705523a0aa3ece8705623a62343c6fd0d0d515617382c3052950663b586d30e96194aa08c43b00120e7a9bfc6e309f14de62b2821aa633092c2b18218a44f4d4c0fd4e7f8d4a139272ac2e7053539262d1804d073932362d18c8c9c7f0b0c10d4e278dca1c7a6e3c2c305313716358941099f34a5c1c44cd780725062663cd7919ae34146548cc699eb1dec3f94cc7998e334423e8d9699e307249bc4cc7998e3554130948a998f35bc66382a7054a33e2663c58d00720d641ab8cc70712202c3e28cf104a209541a2871b19e9331e6e282a506b20d5c6638dc69c4b03e47124cf18b1a00e443e81fb04461b1c6784dc584aa0a942c6803910fa0e2440587c503f6088c3638dc49c4b19ac21e4cd799ae35ca710c5950d2d335e6828ca919ad384e0a4807299af0aac14f8cd69c1b17743004de9a44e21bc40483829b6f00eca484d9d864a2e726afc1012271331e38d8267068932a66548d048f2f1ddc3cb487b998e21ec30047cf8b4a1f3a654cca919a20ac46568da69a6717742fe4cc9a52e10ea663c809230932b61ac835b290932a61ac835b279532962d1804d0b8601c4207839c90fb21f46b794af1a65325e8d285fc991b0134a5b487d9a0a36742c081e7191a325c652804307ae0f4443e83730b4632b40fd87bd0f821efc43b877d1952331c7138e490bb645d443086fd0cd6395471f85990912458a654ccc9192d21f664b83d107ae0f6c6528c8d1a0a36742c08d33293e38847098e0d0c7e176c2fe887d0f8a07ec10f822728aa32a2656cd9d1a0a34cc10f82271959331e2d18cc38c7e170a652cca5192d32c603892330b8532961c08ca51a0932862d185c4992f35e464b8c8d1a0a36742c08ca1044e4c64a594ca1992e32346828d9d0b0234cc65081fb043e32b6a2a8c9a994334146ce858128f9325e6828d3306b60d7464b8057043a158ca538d051b3a160473f8d331942368a64bcc8d1af234cc1288dc91a0a36742c0949f070e20044068cc71952325c12a8cc307a60f646568cb1011a177c1f083ba998f202c3e28d3304a237246468d051b3a160473f949f044e521c6af8ca104aa37a2652cd3307b60f44a548e24991b34140188039005a0a9c6db8c8d194a4dfc6634db79b6e34caa5bc3e1073952ce6828031070d367673f8d9ca963168c2e1549b80ae4f42a2ed16b077539fe699835b06ba08ac9174e259af233261ed8da2991b00d46648c8c9c13164424791629bcf00cc1c491f300e1378ea3e81fa9bbf20543dc4dd390061df49134dcd8f1201ca6e4c35906b60d74124949b048d36c607693d09a1b01340394cdb8aca085a650c35906ae52bc6508d0d1b6252cc14f82a51c12373466d871b031e) (ReplayFast.packedGroup 6 0xac486e4d6d9ada43941588f429adb0a9c1528f74993721f41108c9a9acb19dc14d4d538a6203340e04d51839e05326a5c1ef06f616ec8ef48e58a0e14e2471c8e311ca15da6a4c1c903a6073c5014d4589d2541c28e8d43909a20d26a0c4d30a223dc2550cd410236044c5504d4194da046457f4d3d886a142c7b64d39867a481a69bc62d0aed34a61e08d0ba762151c0d481ad09fe33263a29170997f072c3b09386914b1d844524cb78bf21d5c3224ca3817e103c30f83ea992b078c644c7750a89321e049824c990b1cfc3a2871c98bf1d8c36947fd8a5a4eca37dc1590df51e6e0e5817a8df7072c0be466790be1ff48e143979c7a12a46b640f58a5614b46248b0d0a263132060c2b10552342a045c08b29d634d41cb83d10ea21d0429785310b7e0f6c1eb86530182393472f8e351cf218fc1f084a518bd030606087510e8216fc32983930a5e14c4a9884a509d230b4a7f8e2a818314bc29680c1094a3102060c7510e8216fc329852b0a5a3994721863f0a6a31fa045c6c91a6a0dcca0885bf1afa15fc0608cd5040a54ec07a808b1a4a39c472c8dc303ce00e4335928b0bae176ca998e30811703d40608cd52a7635f466a86fb1a6a022c1b995110cce342c690879b094a19ac07c845d1991199e2bf8039070e200440588310f12199ca898cb71946236e252946c8df715fc69a808b06e614ac29795110df621bc404879b00720e2426984cf18851e6e6498d2108ba228237dd475193e3422333c45d08de397a255c18f012609849d040f5818233548b0808a818335f425580c101ea53646c0857f006e0e2440388430cce34d207ac0f5054a35c207ac0c101ea12ac6be8d810afe00dc1c4880710863474694853509b5030636484ef0116030402b8d7d1b021b2469a857f006e0e24401877d10021f2c29685310ce634940f382ab1bc208a41618e3f042a0a6414b856328ea09ac01082e7078e07d46b2823b1c6103d625580c11afa360469a857f006e0e244038843100220c404580f51ae25364333d2211b1d03d602b80f50df6199c1148013235d1bee1528d21094a53e235fc0f701ea3702333c52f0a5a19c422b44ab8116030402b8d7d1b0234d42bf80370712200c3be852f0a5a12ac33884570026020c10f947489571b246ca8d810d92043c24c852b0a5e1542060cd810d92043c295852f018212ac1cb84990aa330dc2688c3a895714bc296837f23ee12ac277cdc3054a3492255c52d0a5e0dfc8fb814919460a9464943978d923652060c6c91a6a35f46c0857f006e0e2440587890f362004045852b0a5e14b42988aab15522ab45538aaf11b60e5c2a88667018203cc07b80f51b82129e3398dc681830e5c1b98521023a03043bb81cb02b20ed42538c891976396403784ab081a1eda253c521094e129464386bf09dd199e2958aaf0a622a9c2968aad155214bc01b838910161e243cd86810ce2115c65f80f300de0474348840d278e2aca2a8c10f0a5e14b42838499023a19c407984568a3300ec8c34485a8c2335221ed4b3163d0f9624794dc82e70a94651408b8aa235240458cd519fe01043648d53054e0ab469b8d3901fe46a2045cd4b1b0234d464a8d3d2a9e15fc1c4880510ee202c3cd8801106220342428d452aa632142908e7b1a8213a421c843d0aaa199c1de83b701160f846a183d91aa2146408e817307ca18f437d85fa9cf7360464a8d3d2a9e15fc1c488030efa50441e683d31a86354431f85c0992b0f5c2428d451a9634d46a1953d07a235024dbc3e109d230ba242c5511a9214bc296837f23ee34dc64a8485136d3256297852d06fe47dc69b94c1136f0aa46a945519a6a1d04297874d0b7e132c2a88d3d136e360473d8c9502922aa455584a51a8a122436949b78a5e14c466a94e507a235146a084a5185a0f841eb8d428aa334d426594110e821d342df857f2a9e554466a8cff03ce15446a294c3091a1b4a2a8c3730a5e129422e89b713720e244008779106215441cf8861008e19843358d532a8a34daaa8d5511a95554e297852d01ee03d46a294bd1a6d5546aa78d350afe36041c488010ef25044295852f0a5a55446208c43073e141c023804d1616325405980af00fd554669a852f0a5a12946a2837f23ee34dc1528cfeaa9f00e467f543d80020e2273dcd35287a354c1e88d410a5e14b42cc8d4b293e351425284e9188139aea608d209b031164a6e84591b025304aa68e7b08f239aaaa6c47f08e639ca6c0cd812a9711cc2338e589b03397c2308e6a9a6b14bc2988d81249634d2aa4c0ff0255551e0079162aa87063c9d0553f8a5e14c49258d80aa53006c14c54118b461674a08543d899650f2a31c69106991e663c28798a87b1a043a0874d0b7e1b4aa08cd810a5e14c41d44e178446089c64a4205840a34226c2c093049508166cd8cd528c6081470b83d31b0908166d085812a7637ec01c838710021f1c02085951b421d443a387410372081438d818f04ce0d2c09180ff06060f642f29528840b54ec3a381b91bba0a7c6e0950322860c0415a82c30bca09940498d4504961694111826b0409387607f818f2271385e1ec8e16993f089c64f4e1789d2518c6d085810a5614bc29685312a8654fc6248c41185e385c92583ab29d2011c70e8dff1c8e32ec20682271bcd387629a84d11bee350c65a82232879)))) (q (q (ReplayFast.packedGroup 6 0x14541b287f70ff61e843d695c2ac7b397c264563b83561312b1cc37d06f2183c1ee555b85fa556c17f563782d2092ab1ac7450e7e58a2b0bc7590226144cb0b5633837603c2b12c7450e960a44b1282ccac63183cb11562f863a2e7ab16c065029558ae22184c4a39b058c8e656298c1e1c7244fc515113d589e270928aa9eb074426981190a1e53d2b12c1b30605588e3a2873f0d1a1c72b10c447078213e2b0fc041024558762f0861aac3717a46c256198e8a1cfc3905617838a14e442b88550f424784ae1d5c302994ea628a942f0632055c9d44d378c6234dab0ac75f2c252b661958ad8ac27073cb09561189be5842ac3c13103a2561ab09c113063a54ba105c20b04615846221960f898a13040a083acac1b0dfc1bd84c0ac1707cc1bf867d0aed58262688bacac0f2ec42058ba891af235446b857692af25544ab8576ac0b00ec0415603855e3f9a787c1f103de559a534cf0f1516046c5345601a2aa131aaffc60d2bed57f606c81c0abf70ce438f55e1898e578426055f9812e092aafbc42d0cad57d608c8acea50307440989280913f1c1c44f817a8f671fac3d952ed8fca0afa941d2ed250557ce34a8c84abe304540bf55ef8f261fbaaf6c60d0852195aaf4c02100360362940d2810a6d56ae0a182cca3c70cac8f144b1827212c2948c513268a0cac9485571ab124c6a92cc11302322c82787c1132ae13c3692c853a945f10442058a2e944b07440e68a249adb35b478695e91fdd36066c08fd91e1e0aa47d7547da8fa56aaa5cc87f297157ae02c8400abd30aa41588fb4abcf1d74aef55e5835213f28d0d1a102a1578e28983252499578609e8454abbf04c498f55dd83660b323c2c071001b1e1400652ad862a4ab2aedc31b2b294a9e0988113254d57669528d509e2b1d7429e4f0d9ada3c526becd7d1e194a9e0e292a70299575e18e9594abab56340e04c6b89a231aaae9c03907115746026957f29614a4e949814caa5b1d6c7d647e7839e044c18e952d029d1e8e3f381310f45573e08381c0ab9b16a41d047a38f460542ae5d387003601faae4c3390e45378e01c8de29d7b00c401c8ebcab4b041cad24ee3908a1fd2747ce8f054a3b8aad1c6d12b45571e0ac93ab0e1151f6a3e8e91054a3b92ae2d5a709fd1ebe98e834c82ff05fc0c98180832b00d40fd41538a461ebca0f414f82a606540a755c3833605eaae0d1bf1671478e289934523c606023d3c7590f4d56fe1d680d304fd289e0b28b9a9443289c5109311881628927e8c05f04353eb60e793109e1b3f4478682a91f5956f6048959aab77321c1988086ab7346dc16655b780aa1322adaca7f02262b329f0c33127c156ce55884d1188956c60b68302ab5f018c10c55ada3e601daaccc05f2b3156260679588ab5751f475355a9809655aaac6c1b52b1a09faad3c16d02c60d2a25cc06109720ebaad2c2e90535568e364859aab43015c02a82cca9bf003ca6f559f86060d0aacec2e7190d566e0c380b8aaf30104abc47c98f9220548d855998592086aacbc03322d156560eb935087e70fcc03183acab271f94a115591809a379aac7c779073d3a760178e9ca533078494c558d85da026498d558b85da0932ac4c09304fd561e0899585a50214f2ac1c14d033605daac0c18f024d4d463b0935127d955fe9198070aafb138c218557b8b4a4fc2abcc18f106d55de01080b8a5eb044c0e292f4aaeb02bc1a65573820a115aab8c11915b92cde59d8a7b09a22cdaab5c0332ad555be02c9230aadb467444a4bbb881a2eeaab5c07123e62252ab4c38b231e5542ab3c0cb04fd55961948c18aac72e7c18f8bb4973b558c18f83071739558e5c98313174d55860ec80f0aabf040c14c555d80b20eb29c8d391070d2d8e2d285c295972d8c1968acaaa530b0ca948e3eaab7026412555598e8a1cfc39153f18afe4fc2aabc4e328514f8e29393e2a4ff074493f526b83a249aa108c1f30421495e0e39256a2d316148b44d4588c63512343c5830d0d330e2bd8cc2a8931634a2454138eae504a9b9c40f26e5507e0e5941ea5f31d7c97c530783a64c1a974c42d25d11e9e18987a6aaab11d49e455538b0a0e0a738c5ab1ce123960e588e48df7141c37d52758afe49d2aa8c58522e946662bd9198a82f141ca0b554f83a64d1a3c8c32d0f214c2e0ea930aa39f0d548e755358b1a54d28cfc031233d527e2cc949ea85f0c64a175473890e51caa16c6e5285955160e49348a68b072c9a248a186e2228244cc1df113108ee0f5823a9a53107469453f384ca4fcaa2cc48d28b154f62719434a43f033490f51518a5a4542a98d5312a7a26641858916aa7b0c3419288fcaa63260c4d4831911fd544e0f981f129ff0d14a7cc34d02c20c0aa59c57f1129509e23b8388a79316241c453c7a636091a9d9c0fd02554e36281938ca70f00f4094528b8d624f228fbc5ab0b5a1d528d7c1db284d4376049808f22e53dd66248a51081a30ba7b4c16309f93d760ee85429e8700fc03f4f3f8e961d1433f92529cf71b9c73d4f3d80c20eaa73dc163089a13f273cc5e7078d39c62f0858f0aed399611780849cbf16cc1d64e4d80ba070271aca0709a629326f0cc511b2b30fc2698ab29b1f363c7a0829f1e25363e15582a11f6136066c082a50562437a6c0cf69054e3cfa6becd7d054e0a947ae4d7d9e7a) (ReplayFast.packedGroup 6 0x1752b95c5e323f95c8e1bd972298531d743ac8c28960314442818b00ae532e342868ad2a84f00bca1352bd83ae4af288ec58d22395b862f996e0ad630734b58562b8d5258aaaaac0332aa95c9e37192dcab5f16ecad753e986724fa2a8bc5252a2d0f0e9e183c2a64b4f0c99255b780b256dab76c6492dd95c966278c4b0a0e2c42b91c5b30aed5c862fd971fa31e0e0a43ac5fb105221d2b8ec1e10a8d5c6ea9a85df011a0f841dd571981da195ab8bc0130036020ab8ac22320152ef62d585930ba92a2e5458bc109a22ef2b89d28d08ea11dc79b4a8d899a134c5465711802a0074041570f8816270ab86c0591cbd31ce2d586368f771eec639570b9f3e42ec1119004ae13308457f8507183d5c16b6a8f80adf705449528360ac0f16cc1fc955ca49f015c77651f18e8a1d2c2649027836613f2426c84d10093f7e57981ff15cd3c467888fdf1e313c4623484811e214096b7d91f1249d3e067c090729fdb3fb479b847b1e493fb623f847d21113fa67cd90a9044640027c0cf9304463fe277dc1c91df53a8e7518f81044e08848124f838b6a085a635d7052d951eee3dd8abb157f133455f47bb89a631aa11dc5df0f7608ea77dcfe92d952e0e2678b829d63581c5d94ea19df63ac41118ea09e03431c76a82271f493ad675a90271fda08847804eb59f063a941118eb49f07089c7c1570796ca2db42058b6eae0b2224b60570396ae2cccb63c3211599528e7f492c4954f2a9c5584fe991125b1a77ec08d294511862308473225d3ace23c847108be3db2751ceb31d46088c77e4f819fd208947c0570183e209a28fac5891fdd3e0e7c182251fd944762c2857f1fd93be62c085870b1a4472776c5b504313a468fa858b0b1a4222746ceed1d123a342348e909ddb3bb4240846b1df13bb6778846d1dd93f7e2358fdeadff40e412a90bcadfb42fc2408f2ea51b422484084791e4940569468ed3202a3a5a946d6fd251a3ddab7ec227044240221dec801101a0ef2b7dd24f08da120483f5015844e088c7544ee9a02a3ba474d82231d59405680a8fc3044a3dea80ac221044e40521ddc81907753f1e7e38f0b08da3f3ab7cced51d2e5bde12a8eb8adeb30f4615840b18755bce76790052de308847cf56efa156095481a4fd7928a3f5c4d889bf09a62372b76c5ab2dd7163c2ea56e9a07a41cc1298fa2adcf58cc9c480f11aa659c2b46cecf1f3e089c85d525f953e134c60750219886133c5574f7d86165a3274fcf7d1d3d3f5e4df89b1133a497c4804f7d9fae08941138f7c9faf3f5c1109020a3af09e4b3750ed87f2475a827cfcd209e094c87655ad912a00ccad656ad83e65ab2b72c04d00963ff2b52c67d2d495b8e01a8e88a03f40841f0901eadc3161489056d9a2665b62b6fcfa3207a095486356dda05e09547ca56db9f2e095481856d5adaa2bf45cf831517e95a1625a84e4a26744cc81f82531f4929d653a9684adb340b483a82551f254abe3af92af258d5b5e3eb9356adab5b54190830b17295b5656d830915ed5a360ab8cf0ad0b5a34b4256d3820a1142b68c74b0b66583cb4456cf83ae073c557479b82b2141c3cd56cd89d226f2b62cc152d8a305ab65c75f06d15b268408de31f3d5b1e3af8644a3e347c479656c588163032b61c75d2545350608a8d40ad831d7c32156bf87821002b1bd2552c6e48e253ad68d039e072453a56bd82161272b5dc01b02dd5ae62068c0cad6f01fc118420980a20822966c51525995ad60d585448303044c0c056b3859208c2b58c1cf038a283ab57c1d70a795ab686f802aa4e71d4c3a8969124e60872b55c33d0c324852b54c0ff2c3d5a9e07f80b72c3d5a960858454ad4759c42644de38b1a378aae6c0512b995a8601d807ea753071c14593a8ab0707140899582ab0f1d74ac3569f83ba45dab49c26906de024c0d49692ad3b040424b4aa7954e2abab4dc31117e9573e204931ea1bf1d4c3a881032b9d289e0b48a269fb3437c14f8fd8ad333ef486782a721f50af609882bc9f6f16cc1d84f179e2e0aa47db56978ce60a62b4ac0cd08011e0616d87809e8b0a9c7a2565b8e8a1d2c225965aad271d1413082ff049d5a4602f9666ad1f1114262568d83ae072c0e88a6c849f17a4127568b8a0e144461c4c258a163092b44c5b307515a062ac968097d704cc0988beaac035834b005687860e0c7418f8afaac6706acb195685954a071458156458246127a0c0c31d2c8a4ddc0c0568381fe44e2b40c55b0c6d59fe18e8b12acfb1614ab5567b83920c74b22937702ed59e63a2874b0ae219fc225802a95df0c7418f8aeeaccf1d4c3a287510e7e599ab3bc091011e0702aeac7530ea209e413d95d4a32b1d4c3a896592bf24652b3ac1072ce70ba414a567180ba0eb2b37c5e9049559b614593bcacd713fc5b5566981320702b33d23d0439478e0e591e2a71306a49c45665892e040409156638052009c97f9252acc306d41815641ac821e72b2fc42926f9597609782ccacb71a3433f56598bd20922b2bc33318055956089811915e5594e2239438954f102c55353dd83e207bc0f993dcaca30c7490d564f89a62a22b26cbb109c6510ab25c949128a15daa7ac75929e90fce2d983f2ac9316ac2ea5647803a0eb2b22c1c9063a2feab21c1d5081a14f2b20c1590ef558fe2b2856b0c6d570e08a81cf064a)) (q (ReplayFast.packedGroup 6 0x3802bf0c03d269d5f7e6c997d71b5215f46458d7aafbb518464757db8a5214946438d85259e100c61757d98086458abebc3db1b495f563b685409c331de441894992fa238626abc82b1021341e2be82651a0e0e1c400880d2f9e355a683c0391a0d5f4e4148412af9f14a4292808d0bbe0efabe5c7670a815f062ed97c522ce17eabdfd7c52f821cdabc4c2270c7e14a42918413105e21bc2e448738a52148cbe284130a3720a440d4003800621cc28d4fdd8a52149c2918c5d0c521dac3294d8d8ed635a635286d290e7164c2cb8d690812195c31f88729ad3165c6d248738a5214942918c33189e34a4625481f8a4e148c26a451b8006164c69585971cfa15e46d485290a4a148c02183d11cea38dc37e97c5103e206c406884f105221cc28d841522ea05c406d825104aa021c6b44003800635ea0d2c18f2d51022629485230c7e350c2098df9104e20b43bc884f29321cdc6f7847f08e23374a398dfc800736a42bc81a50006022401b8fdd08f6322c1c188011b1a20c4be84fdd8aba15e473b8cef199e322c41388291cd21de440194990706387c23494731cb9022600185792f1202241c38d8d881220044018779105252646678e631c4639bc6adc4b52f920f741e097b2999f14a429197be8113149c29184750c860e22001c5790a521494bd888010ef22034a4c8fdd07660ee40018089011a341c6ad8ccf1afd356e156826704ca356a667c5792f12322c6c68d930aba156ca3984b52f924b3c12682b1199d5f26292852718815ec6a9a838308f6349a7eecd7f0af2322c6c18d932f925f2c7ee97b11a3d5f2e01c97891b195f262928527096a5ecc1e08c40af6714a42938c2caf635f443bf9201900e0e0a6ccc8110ef2207440083b900060e1a645c5270a4611d41c18643908213520d2cda9034a367c2c786430af222546628c9100724802321c807109e190c6628cbd08f61cda321c8010ef215742bc85290a4e00ccbc4864308ea11ec2408e691cba33bca3997b51c3d190e403884f1b4a1cdc6cc41a59b5206942bc85290a4e190c023805919160e0c40088070ef2213c1cd87371c3d322e3218059008e0694294852708f6322c400877907365f246894c8baa6a349a321cc8b27a2190a691c47519a711ec73446438c86341a39bc5250a465f2a321c2b119a5069669197b32f22019439b8199034a1cbc32188870f260372bc4c4692fa5348ebe78d2a9917036c645804700b214a429385232f66105441387790736344a645c0db0aba14a429385232f1211d4240846919165ecc20a882710521de4401920100020e6c6898ccb1a3e51cc6914c8b81b615e4294852319165ec41c3578981b615e4bc457d387124a5cbe8c5250a4e198421b4c8b8072322cbe7c58f1a595e262948523082a5e241c14c8b806e00b42b0855f0a42322c67980eb01ce03f4050802a9a871494293866108ca5f3c6a18436af9f149429186fd08ca145abe6c09500555f2601c85250a465f241c58807109e387cbe5c6fd0a2d5f2623d8e1eaf8f02548b857c58a5214942ed83b6a93314a42939498af87149429380f708715f064068848af7f18fc20957bd820200aabddc5290a4630c2bdcc76d25bd5ede3b88540af6b01341cd57b38a52148ca9a97b1af121052bc8c5290a465e42bd7c513064a4c2abd6c75d0a7508ee0f5823aaf571a243478d36af530d6c3538754af4f1a643a582c103fa0a12bd2c62b2e615e8e21380cb22f25e8603197a0af3b173c2e58576a27744ec10e4f3baf3a0ac41538f3aaf4316ec1d6579f8d5a131a9edc2ef27b55e7678582a91f555e6e31591792f275e4c14057998cee0a5abcbc019019e086c8bc46758cf219d43aa57958d521d5433c84c89fbb11ec2348fdcaf27033c1265791aa6a5e24209578fa46216bcb38806322f15e362d8821aaf170b4410d578990562012336c66f0cda1d52bc3c22901095e160e3832d02f958863739620af071b94181578183a60c8c5fd577f823e0484933577d8ed646b294dc0c525355dee35186a10aed5de63998704aeef1844a2257758c3e103c322540f83a6503abb9c6a509be1b4aa18c1d300da503ea1880e2a54b01b4a0792a523855dc695296caaedf138c64a576b8eba5daabb6c7630e395dae0ea84110a795da63448c5e80ef1a94263407580ee000403a547f808651faaf0c5590aba583caf0845500360eb2bb3c3a92d125d962db8754aec71dd48d75753a8a25d4abb0c61f0c422f5abafd399050a18d4b44575da88e00ac933805705095d6e0f78286aeb3005400e8080aeaf074ca51575583a62feaba9cc19060e3012ba8c41d08055d3e1be83790ada157c30d83dcae275cf41ff56fd8ce2113a8a2d14506360c1c5cb528dae265bf494656478ad2591aab1d5632acb0c6cab2574d928a2524015574b973a3e02ba4c5652ce13fb67f69083218a1204798574788fa41faba2c5590ac6186aba1c08100a601642025741881e5132b9fc2571f855cf61d7805d22e15cee84190b108d63cc2b9cc33b24055cde0e3832d2b8d5cd62f1861aab731d1439d86548287050c945917f2b5e56e29fcd13d20d51fae3a2873b0cb11f662e785cb23bd064e18482350ebe18840c98273032e06749fc41938fb21f5c3f587f305ca064c96257338116368297bc75f25ee0d8ab98c5d32e5f1dac32d572d8b5e) (q (ReplayFast.packedGroup 6 0x1e3e03681cd02261e3c92b5211aed6104490853af829e4e160e79384a75b174c32b53ab8b9a17442bb53a39e76436c1528f58a3eb15fc8fa539f83e25d6a9a9d17f22954bde3158754a5b7494c32a4fdd804200440914e6f8ed61962731c1cf03a6282a71bc49f09c9367e25291b09b07201443b8d329ab312946164d0b845a54e2669c4a528ed0eee1dd9534999f1d6c2fc977925ed33263488c5e95ab1604113919f26a63282543ca8702262b52645d76b23925b2a641c04125e531de285939e964b138c2a24845866648e241dc84510752af6b20814c93cb1a4c345857690970d743198754904f494c32d40038006342c41348298b5e0ea2413c4092faa000a0b5c16b19911cd601d97cc8e5f0cec9ac4501a7561c1a001d7bb0a02000c20493b08a03140442546eb83c2150a280c76d0005104e5878113155d0ff69958bfa80070ff4425841307fa000c29184090782209c25bc441187511361e093ae8827525c1fec40907fa150426e80030a4a34a461c43fd9a525f220cfc3c107b9066633786711ed102260b686ef05fd000e1fe80890a4e148c55e808907fa1494291852718ee000c0cc8b250232104c63e91511ab2320c0cf44138de6149c1fe85230112000c08c8199164a149463b845908261a5c33793208827000c2938523081216642ca85911fba31ec2098e0519ee356473184631ced104e31f8d9e833f149c29189e513ce149463b85210dc65eac2264199822a05c4293852313ca279c2928c7708b21cd4290819f03321cbc2098c7d0dc65eac0938c83089b1adc3aa44138d02104a1fecd292f9202262048089035a0ff442584e122ed0ff61fe840907820ffc1d1837b011234a40de8521000619b422c85230d4a1d54375844d07ba16544df857687fb02240dd81b500061a0439a819f03321cbc291874b0e8a0ff426384e1155e4c8496b8b0f18a2104e19584b68113104c20494730826022428084b507f239ba280c4092d7d12de28a93a3259911362cc9163002a15da209cc8b01110f1631883a30809022604484090a82212a044c40928e602241e084128113000c20483c50ce21d2cb06862d0c6202242bb4413800616642c8844d096e37c42098e02896f12dcbe28e371a2e18fcbc844b7901a200440d8829199e54d4695444d800616546d243c58e964eb426283f90a0102262918d29137d000e20484b7078a15040018409096e360c1e2963b0e7a4b6ca928da90a5211346154003881212dc6c183c52c761cf496d95250112000c6d4852922c6003c02285430356131c9188cd318554b6e96d93deac7714a42938c2d2a4b0f146948d8299a739b423c8cf29993059c015444d99a611d4bf143c58a52148c6188d83096e000c291840919920dfca4b844d137e34dca9283a31a8615dc1e293aeaa4b34dc1ff8405078a06ecbcf8576a92f149c2918c429993360c1e08409104e360a280c1b3037633242805473878245c29d6c4c3098206ec3a58404a73b150c352963aa5b706ac2a14d83909612dc20497d4896f342c2928523096e3122655c3ff08021d2c0dd84c8896f12dc65584091c32342c96d8d8308b25a12986c6e30a014b6e25b8cab1cdf10244134e1987fe10043a2939c904f13e427d8745275912de29485231a1636a46c184b7104d21ce0b6930c896f342c6c18cab0112000c6d486e309f213fc0db84590a4e148c2948c5d089a12dc37189d313a2148443986cb0e3a39c43aa4d839a1614942918d831c32137c6364e199a16360c29485231c32137c62c4e19881232ac6c18e1922e20ffc0da84b509f538666558d830e8a4b6c68585231875360e29385231a16310a6b3c76d0a8d342e27097c91956102468584e12f65350e37386eb0aed32ae293852919560f0461684e10a52148c65583c1186121ce294852310e63162683c0cd080932aebe48c8b8a4a148c2708c4890e739d423d847f1c065184679484b8a4a148c62448278d0a319240fc015004e04922d6c0112a4910662d686a90aed104e31f88728113207c0448c8b0c7e36a429485230826106422c84831cba5f44be98832883302242098c8b1b5215f40018d828827322c31f8da90afa000c294852308325e24209882d109e1cdc22c847f22c601146654419800636a420c845908fe0e44bee44199b5215f4645863f0dfa5f0441385290a461cdc42588290832036c41583d1195d20ae01f934e811336a46458d071c0236a46458d071a8637e4044867d1b660a9c68748279b52322c683863f0a52148c413882b1bdd209e645863f1b5215f400185290a46359c1c88413104e1de4a4c8cab2f12344a6b3c81f191618fc6d485290a4611642418e19104e104a415d499102220ac209481f9b52322c683863f0afa000c29485231b26104c4168843103e11642388d671b070e4465e97891a4d359ebf1881e9ab7011424591629a0f15f4667882910065ec2645cda92fae341c7028c8b08f639da645c57d1c0a322c7378409070620043bc883129325f447118d5b1cc5341ebeb97df1af60f4c6c185290a4636a42be94730706200c41484130c72201c4278801101a000c29284091a0e0edcbe785d72fb6186c6b386f30a2d51ce2be840908f612042348e3319de39746838d992932387ca3985650ad6525cbed8cbd1ace225440c97ce9b3314a42928d9899a7334c6fe57e388e2) (ReplayFast.packedGroup 6 0xb4c4b9828b0f5613a485c4f478ae200a479cc2d305313bbe00f856712563e7cb788227200a42ec71f86c720b60a9c85f4eb58b0a2252751c58d03f527ee8ce8388841316a410443bd811a177c1de49f786f20dfc93091191ee611ac89649d786fa0dfc9864575883e0dec1be98188847138ca22428386f60df4314842307fd06fe4eb81bf0aea267c0ef828312331dbc1b742838506007c2b382d505a2086c130956685070b54141490f921e27dc48c495d86560c9c4ae4283803e032c14182850ace5e2a498c2d501050a0e0ef873f13f60dbc14195d504f20dfc1be887305aa04bc0ef873f06de0c143a58029003e3a8c16881452c1a13842659605202a23cc469893125e93a8e014801f05a21b44b0681448507032c1ae801f04fe0b54168828293f7077c012856d06960934bfb836e93af15d40df899f3046481c19980250ada34e412692c10ea2032c98d81df06ba00a42b3816f03820b54acc499587b203c22bac1bf133e032c01280ad28420b4416a857492fb1dbc8d749379e723d1a496c2cb0435231e09988b789a24c7a3d5c37d06fe261c43989bc8eeb0dec1bf8131026625f46e289e683b722dc6e288c6837f22fc4cf87ab24120b54c0b835d0ae2007c012856d0ace1dd4315877303b6451c12686f12f3645cc10d82cb037d1dd605b9817304224b4ba784310ae200942b68017241a0cc4acd86f10ee924b62af856d0c360df41bf8937127624b448e85f9213e42d427490c29317137c44f48ef9d6a3a8c3818ee88f57267cc108025002e02e499f890305aa27ec4eb898b132a1eac9f2981f13ee278c49d837906fe491c477806d1ddd4f9600f85670ed25aac19e836f0e8a06b4bc58284932b267c01280170172262cc1089fb12060de41be899527ca59144fb861908620f724fbc9f713fd59160148379002e0dfc3b9861324e251143629644926324b42838930a7cb267c01280170172240c4fd898b132a60844eb93e50862429aa22c02906f2005c1bf85a6a7cb184c4e4833d26eb1a443924995b042275c99f87ab921e1eaa4c5d82904c260aa3d5c1c70f5605f44ca93e513151eae0e387ab23c2455c42a934526ea274a4fdc025002e02e416a933f0ae200a42b6920d2cbe098419e982b02de1bc43ba892a93df18ac309944493af0de41be840907ba184c4eb89fb081e274a4ebc40d0822275a47dc8fb1b8a242a3bac01f0abe159c00b852b03c61dd404085d5202a086cacc89eeb0570df41bf93c309f206d43a29172b0530df41bf93c309f206a4978c73b06dd27de28389f6a0bb417486282a71f4127be16591929227187cb61490f921e143428989ee921f244c282890ea5b34b6428a851313c14b66483850f1225227e352960c8d07046c342889e8b4f048c24c423b8632055c36d83510eae187c20780bf0a5214540be92f10a021e942fb87e91046218c341815f25b2328c2d3823ab04f1a94270960cb04b087c923582386fa0dfc9bf58218c6a0dec1be80d7080d607e2b8855f0d2d60761bd837d0c52101ac0dd12b222e11a489858198c520ffac0bc163278560561ec854692f30dec1bf8131026625e2393c0d70e4d25e64bc8dc513b93ec61568fb0b0274fd48df581187ce46dc083812cb01f15642b285cb25b5603633c844e9f73452c9e04f1980b25812783cf07055a3d1a783cfb91e320a8c7834fb985420abc7dc580ba782397c142580988425e82c03c67508a9569ead382f1243960160e585071e194b9628981cb25c952e602c940aa74718a4b864f3b9e764e8a9a4c51326920c94a5c87f4b00717842f18754abfb59dcafe57ebafd60dbac00c5952fff19c434b4f419ee63c4c1538f40a6db09dc9b6951aaffb488c2bb85e522e529de92c811b14ed2eee2f085e5258128de51b8bbb17995fee9ed836d0ea946865bb840d171512ce34f8133234212ca63dc4d318f55a3e09e97f0a23b19c422a4fcd8d4a5a3a77ccef9223a3f342bd8fcaaff31a243478576afef1cfc9604e278ed2389abfac24b048e17b417f45b78b6e1a941d857f38d4e0b32bf8c6a509895fbe3b58826afbb1794bee57ed84c64fbabf5c1ad05095fa601b8386afcf15fc2d29390afcb1d9432d40a3814616b2bf1c09304d15f7e39e874b0cb55f76a8d8249012e0a12bedd0ad214a11d483e57d781960a12be9c0cd0c52109c8b844f182b213c2be6c5e504ca321abe4c9e52ee55f065998a2d00da2a22ad5c6b12b555ef683182a51e6d50766e994b2a7474e8c7e753bd86260a2c9e7941d27794d4e3b38544a1af4d4c9254f518b9e5dea79cc2a7055a0ac479c4f479e8e0a9415590d69e8f3d4414f8f46af5b0724b6587fb0f26074c9ba55c78a222292961d2c301bd05f60ab831902f94dee28695c689e3072c28397ad26f613c2bddc55b0ad61a5abd9c495024d4c0e05f840f26054d862979360af6319dc14e579188b2049c7f6472f881e528a0edc1db0e5d059e0b3844909f5065e07e812881cb00f4bde40df81be065c07247b586a604c43da578988e611c479b57798eb605642868cf0ae8302fcba052a1817e4a8465153f786164b1c0ab93f6aeb707d474b56858e620b8a90ac6e5242959a6bd0928aac830aa47d3563b999a030469855398afe379aa92cf83245e196aa4bc5590aca1a5a98ac247012e59a292bc1ff017a188444d931501c5))))) (q (q (q (ReplayFast.packedGroup 6 0x279c4b9890b0ae200a414c837f27d245444c389bd02b61ecc9e7456d850627040128029003e005cba6806912be159e16a899e85071e74012856d049600a400f80172e9a259c4f38973138a15c414c81f7304e0a0c27189b911be26b409489b50232159c7a384351eb626f416c828b046a0c3cc1198170696410a2b3c01713ce007c2b3879d043a01a44e285d3085e5ada3cec069138a157c014801f004a005c0df97a508121e74ba695db1ee51e764e289ef00d107de4f3857100520a642af81f720b504962af801f002e020c7e48eee80d32714092892b00d2007c4f3856704361e741bd8973117e487c92e89ad12ce031431181ff04ea1f6c3eb87e50fe6508c44689b9304e27023cec01f0ace086c00b81bf12e6259c0ff80831d5104964f38973125601a44f3855f002e007c06d80811dde159c10d857100521b2409281bf12ce07fc14c8eb71d260a9c75541258abe005c00f80db01023bbc014837906fe3d840e989c1304e138c46f89b9136a2fac0a8869f1d1a1e740928839302e12c44de4fdb8abe199a7e4c6d1202901a67e4855f00ca3bbc00f89e70ace086c1bd86d1138a24ac46f897324ba01a44b381ff1ffa279c4b989c524ba259c0ff837b243e26b41be842d1fc2407c2bf8fda9fc30de41be901b07c240727edc1ff0b461704434929b0ef21f6cac9839e93cf157c16882d3133e3f6c0328eef0da21b3c4e2892b06f63f2490f80652612405493292850c5610242af89c12bb6279a7edc2d3002e007c04182d305a2267c1bd837f1b8a157c77786c90da21b3c4959015058649947ed84e31382271446f89b90ec218ac09995cf0cb53f6e0148017025251f27e9c8bf00da24aa333c7610ccd253e2af81330eea576c4a74fc9917e24ac03688de93cf157c014801f004a005cba689ad13825b3c05692fd1206261caf1830b139249349a8850713cd3e3613093da9ee710a44e04f638c2609a27b0c8bf03a6157c4f987610a7a3d8442c89ad22ae608442389669ec302fc206928f2c8525760ad815712b93d7e3ac8538957b149408a8abc9eb726e421a87aa91f71d0c39047b58a460dec1bf926b0f6a23ea006c00d00e512c621a84b091c7187c31088e330421fb27abd16d19413d5620886449e8f0dec1be837f1ebe3d8c1f08f5a8f37044c3cd46678cce5aba7a0c1d12b0927ce45f840d082226b42bac5751389279ec118409081658e44f948af838a073445749e3866223da4eec1d5242127360998d5092ef075494749698eb25e048e4964292bf0c8c2af924d0a0a144c4aec9bd302e240a485c34f06aa4bd2471c37b06fe25dc6e289cc83b70dec1bf81da8fdb0dec1bf895f1b8a25a22afc4cb113e157a397d2ed0fd9169e30f872e8abf132c4ae89e313ce50d4265802906f2005c1bf85a712ba278c485856d0ace157c2b888e300520de400b837f13ba049408a91371eae116c7a949e389963d04a2289e29e83132ca1a89c09a8b0dec1be8409081633e6b4a89ac89b7136c420c841070927de3ad940e93a71d7c323496b8c3e18844e9982112d5278e46f84cf1369277e3b7926c92f301b492b495d9372134446f495784423b024a9c1c902b205ea4a6c6d90eb61c1a487c1131205241eb7f8f9e91c306e43aa41f98072163448741f7920e0a940fb837906fa0dfc7aa84991ec23dac7b884e908c623820fbc37f03f207dc85741f986fa42620fbc379210208f448381f703f2005c014812908b20e2440088312a0e42e2487ccf92a0d241e11e837906fa0dfc7e48fd31fb6241c7df8327065235147f04907a4860dfc7ed837d1fa634941bc8fc9047a09442af80250ada36447f0930d2a0e238441a94f1092e20747f294930e363e3435b86c30c365fb49ed92f691ef058417d443f8a4e149421f48e186fa0dfc4ef98232786605c27c89e303521cec2a292d88f970ab41558f7288471dbc901423d847a0c142b8855f0ada0de42b3837d06fe108c3e594b706820cfcb93895712a6267caca924d0812140c1ee894d0e36125a3e5c5710abe0de41bf87cb0d2e063c24c47cb86f20dfc24b83051dde01940148017025227dc4a689e311c20cec4bc952d133d108e2b880290abe005ca22812b08461a5c7a3442386f2005c11e94451dde007c1be84230e36461c1ee4423802e00a4095857113ee253448388e1066e044c14d8f40847b3e7c1bc823d21d2378ca9a821f1002201441888770f9623dc4ae845920a2108c1bf90fd06fa43cc01491032a0e243c868918109f141461bf90fd06fa43cc1bc90e90de6608caa89103220a13a430c895292bb0dfc87e837d21e60de487485710052157c00b812b0d2e3d34379846b2aa2253430c910491ef491c77747cb86f200a400b837f220e0ac4a8a8f4c847b443c7cf85710abe00942b6856706fa0a7c15590d92a6a20043e5911711ee2574188831d304606fc4cf8953049632544ab8507224a08f482851179f3e0a7c15590d91bc602c488b50d986f2005c86c951f1ea9445ec128eeea21f3e7c777837906fa508488b93e5221d5086777837906fe4f9488851179f3e605cb668eef06f2445c9f2cde3043e491e0579246a4870de41bf92431fc14c6e4049534992f00c42c38c9703f54c361be837f1fa613a47ed52f5837e259a930c50d29253d1e4fb89b49ddf3b3c777837d21320dfc8578f4720b6) (ReplayFast.packedGroup 6 0xe4c1d984c709fe27a44f8869f0272545a482c963133e24140f981ef03e2511c8e3827f0e8a59844cb4909896207bc0f891c713a924160ea84b103e6242495993ed2606262406289cf0a0e141448293e913b1242625881f1060a24244c489a1127e09a42f99372934307c49b9825704b23e2a4cfc23b12c612c44e8895d125e25cc4fc861f0a5207cc0f781f11e1e511c13f88cb11821d2c3a280bb036a4f74181897b1326262c16a89a493170d4c0f981ef03e21d7c0e99059206a40044c3c2dd10cb0b7c15b82b910c925ce0f781f1238d25764b181ef03e2471c4ae496baf060d0a4b3c6990599257e3ad978092bb258c2588f0f12ba257c46088cd081a27524afc5610ad2087c0f785d51fd125764b18f0f043e08ec0f781f1002a27e4460927723b1230611d89630962257446088ca92bb08ec4b184b10822103c4e8494f917622e418588ac9183102c4604889ad822224a654949815e0d0a49dc30d127d00960e78024926324c447a830b127d24c6184832111f924ae4a089a9062e260a48ec959134e0c244cb490983e607c417d82fd036a1d149cf48a389c615022d3c1d30b4d20ee18697548963035c31a939e8477258c78794470476007439f81ef002a49a403f86d1123908ee4b1944703e207bc13f81ad0e7e08ec1e685468477258c78788bd12c6511c39f81f103de09fc0d68745036a151426584ff0e964f7449581f3060608ec48089710d3e26ec4d889850962142c41d88a2915315cc2b0856f0ad2592a11dc963288e07bc9e081f104fe06b4495873f0a8e1d140da801d037615cc01384ff08aa24c44ed8909038e258c0f781f1238e27a445481f304fe06d4a2387450606263c9e089cb081202ec7878023002a02e41ec825104d208ec18289eb289a5aac4d049318e9658f2495c73f1649247680a8231124d243e0f882690be64dea485d1e10fea0d82481d10b1f820a9c86948f383e607c419a88f691d307c4471c61904d1237e0f78ff891a71d5c2fc8704917f0734036814a915f5a1415f489f85f606a497882fc8e1b138c24d40c582da0312385c70d0e521c2a446c2d5010921ae2d8822d2481217e25a939890730bfc17d87ed8bda36123edc1d70816187c01247b5819a52323d5c225044e3dfa3cfc4df00ed1b0626889cc8d6b1ad436087548f3b36c4076918900aa014c8c647818afe0144a3d85c3081621ac8ce83868eeb3144587850d189115c62d28581044617122b6c58d0afe3e8a1bfc03706fd159e79797891e61157e3a5873f0da5117e35185bc86ff3bdc1c4437d84a61e021bdd13f20ed0de600b86e90dda5e72139c5dd2b2d08f623a845f222507de238846f08b644520edc50b0a2a144464041bf8c525cba0d1c1cb0392071c52340c583e607c4377830280d322d445d88cf1172513c46240299a920d82012c75f2999007e0e797711aa1005e46f801703ee031401280690abe007c0df899f047a074478a885710a6215442f87a10fae47843ae80290342066c0d181310266238c3f689dd04e64a8c0ed82572b0602bc3da402985aa07442af80c52b0a0464087931f1fa6499406d80650ae200a41bc837b05a20a6436886c91afa3cec6b69015009a54e211ec1f71381007e062802500d2157c1bc837f0ebe576c18d81cf12d61dd4a9794a3021e04642fc89e113fe1a4424f401783ee0314012825100d2157c777889f00ca0df400b875f0636253c7d640178abe3bbc00b801f04790df62af8eef03ee031400b8025003e23a4aed823d9262267a0fbc23d09c65244c13856d03ed08f63b6855f003e005c777929900fd03162af801f002e102411e8eef018a1bac03f423d881201a42af837b06fa08f4062876d304e138c4dc890b11be22fc4da8133081e07344d68d2908024b7c4de80bb157a240a062c9c1018a01a211ec409024a08f4204837b06fa33e211ec06908162702092c76d2e3903166a289f2804b031411e8024818b03142af806906f60df41bf8dc5304e262c6558973136a26b44e088df02621d742058124847b03142af837d06fe139c27c93c3302e608c39d81a90a8e1eac48189c91382237c1889616804b00942af823d00d2159c27189c1129226e446f875d13e602dc099890f1e81159e2af8567047915d60ea841126950a0e3ae8f40804b00a400f8025002e02c4ba640c58abe08f406284e3304e0a0c2b6d8170acf005c014812906f20dfc4dc88df136a26f408c84351ea63db4364847b1edd0a0e21581f789c6240c00b80290252609c2af837f1372237c4da8133115e044c69e814d137a1eac3cf982312ba0c448f092cd1391031606289c0824b04647a040c580d21d74204855f018a3f6c45f81bf133e5dac0ea896726820b5449540c5818a06fc4cf82d524ca07dc092891c83ef0b543b7855f08465ce469c8125060a23cc49d961711a503162048fda80d3237c03485670aea26b44e2879d12ce031414189e712e604c40fb855f039e15b44e4831f0eb6501cb09952f0ff6240c08c885b015a26d445f84e32c8627022b6c1cf0aea26b429489e712e604c44e2879d12ce03142b88029053220e448193e90fb60c1c4c340c581760314c0e89ac85070a0c4e08523004a00a400f80172e9a279c4b98571053204c40e8856d139220e448193e90fb60c3c4c348399216157c089929302aa05644eb89bc8fb7)) (q (ReplayFast.packedGroup 6 0xae6034823b05720b6e11a81f10d3240b215cc23b00fa03144c183650eb6054c34c82510ac215bc15c861b282a264c1b3850f117a1fdc3fd898d02c620f43c980af117201a40f981ef07a60f64983942509f613fc29a898908821d0c3a2914907fe263c0dd83fb059a04e44b641538d3241c2062c2db03e607c417e873b05f60584062836502a64aa4382851307d1054e0f981f105f6058411d815306ca1d6c0aa82fd0daa1a6467887090be65b62384d32d039e234216dc23b03e607c417d816105b51c16486850512210fa628689ec82a7054c15cc3e90475054e0f981f105f6058403e88ff06ca03144d1850d115225bc0d4815505fa1cec36a869900d20d540f783d90a8e434c8249013134a0ae4137875902a51a661b2823b04a201f40f981f106460cb449588f711fd0d9611d807d03e607c44d4836506120c844cc88f7122d0d9611d806903e20d9449c88df03fe2604454936313310d9611d806903e607c434c8999046a410c14583648d3307c4816807d135207cc0f882fb02c2245c0e483610ff603144fa8525115226040aa807d1352245c0e4806906aa009c0f7801511da048c0988113034e09b478e436585a62602189c50d27ad0aee3fd87932a9e01a211dc23b05760c4c4ad81ef05a624f446a8131063e0d94a0381cf061a3e4c83b87f7054a1b1c3d0962d04610c4e11d82bb004e005418980b7122e0c74091836311d90c4e05b831286cb07cc89f4313863e0d940e4875b121e07c413481f3227e55143fa887f03921d6c2f9934906261c121b2c31f061a1d6c0f882690be60b4c47c869905160d9447e87f5018a21fc48687090a0a07cc0f882fd05f623cc39d81a9302a244234cc1d3039e22ac05688d0862707cc0f886d50db60bf44c989910162184c69488b9132e5d044c442bb847601f44a082bb0626260c479807d11fe009c00a88d902460d8e0898f22862701f418982d312dd0c4e145830d83e6414a15dc07d128222b403e8941135223cc19588fe847701f411d82bb135225044c1831300fa248c05888c285770c3405882bb047601f42b985610ade15a44ad893f119e1d6c6ba83630ff61fcc46481cf11ad0c3615d823b00fa0c344ad893f1166233c3ad81d32eaa35d4466430d80fa22b446142bb847601a41aa81f303de07c449c891b12420c343ad80b111623fe46ba902d20a602f40e9883b04de0b743fd87f3034e514c09782bb0d320b3448f48cf92762502466c7fb0fe62326034835503e607bc0f88ff9205a414c0ff826f04da0b7449e9453034e231634c965c917b26642828990861b24e41868920915b02dca9844b1816e23f211dc8a905ae01f603481f3004e07bc0f8801500fa02c416a823b115a246c4ad81ff0962278c47a88bd0656044c0918f1c896301f405888ad00d208ec16a891b03fe07cc0f7893f09620a2c807423b8ac215bc03e93390162186c168823a915b15842b7807d267202c430d83e8915307cc0f781f105fa0bec3a195dc8f633fd47bd8255202d0fa60f896d8847707c4b6c893c80fb0b5403481f303de483403e88a91176232411d88cf14020754208875d26825dac476806d09a2495c4f595ab130108ee4649759115222ec906807d047623341f489f1018a265c0f988eb00da0c4c76c82d1051625fa1f4c1d500d202f429183e911d601b4475806906aa07cc01380150d8e0b44a3e897f021e048c09887b111e6056c4cb423ba41a01f44549759119208ec45681ef118a3b9a456c513016e22b211dc0690c421d640f780bd03aa10449a580e10be61e4c47788870475232645488bb241a01f445889331272232449088e3016e23c2471c3190a26055c95c48c9882201a40f981f113c6484c9a288f0917b15cc2b0856f0ad2235a454c8a9117a232449348a9938e005401188a9017207cc0f889e3002a007404088e32eb62482471c06903e20c5c11a8eba919715842b485d4919301b446e48c583e607c4189832b1172278c456407d93fa01f40f981f106260cac4c989e3122101f6465801d03de005446488c500fa3ab2464c92f00da239a462c92f00d207fc168897a918700740f780151f263fe403e88c184423b0a45dc1f11ec501a64b181ef03e2559c03448b5916a24fc19388fc916b0c3c18888f4896312c41898329127d12c64ad830f13310fa60f7901485b709440118015017108ee2df864680d3258c258823b00d225cc218406992c6267c0348f0f118224242068973119901a64cf895d12c60b6c0f981ef03e23c3ca2391c704fe22c43a5861d0e8a233405d81b503764f7418182d511721d740f888bb03ae01a44598309206a3e6c12a94a280d322ec0eb88b9116a148c1f488e3118a233c03492b32b2a141428784cb118523160eb8353068222b414581572bae4acc9f184cb0a22141c46288c391864f7c46448e386a607cc0f781f1219e411c4c3901087d302dc4a742db92ba258c0f981ef03e2511c13f874b0e8a06d49ee830305b6248448f828b20b10b6e16d82d513390b6e4cf81d50a46258c25881ef03e224141f482db27da4c0ca23827f0e96187405d93dd131625d216dc90503e607c482c82db20690fa616c835f03e224244b983e9060a0c3448e88e314010fa605f81d503de07c4a23827f0e9618743a281b503764f744bf8761069e4fb495995950ff6132c41283eb07d2) (q (ReplayFast.packedGroup 6 0x279e05787470e821c8c307852b0a62292a4f2cdd71b7a063c1528ce493c734642748d2093c3399c1538dc093af275c73947b38f664c9a4edce3109d239624ecc52f0a5a530ca6c96fd2c75275e1538dc293ab04cc7a049d39cce0ac469040c1818233ec66682a719b127460eb94a2818303046e582a51a61273e25094c5092d2736a6c8db493971a4492847078d0a145438349c99e2e0ac47a249c58c0a18342bb49c18c0e185449749bd89a2102c62a49bb83a2044c28993d927ad26e62d585932d120eb4b159546887703dc235843a8d531aa409e84c290e705b437794a705fe02748da88728627056418949b583e626b682c90ad054e3e6a475c8eb004607cc0138015135a3e9c7c882a923523c124d6c9ad23525ef24d6c2a7056246a479048eb935a23ac49349b18ebe4c1a4d6c01d03de005403f89ab8d8e08c24d4c1d501c1269e36497ca934b3a5c9ea8ec0934738348b39492934307cc089899f9e6e3c841538f0493334784bc249978ba608c24c9c2a51e552646271898f8ee210a42a0498d8b221a5a4c5c58f0c3526265458a8d151e133c5e3498780c239324c2c50d2e6d260e3ae92c8813b02742f7824a93033f141548fa892ff03540154151834205424bdc50516d525d6ad784032f4125ce20793108d53130494586a905310e766ef839c92df13742a281ab27bd25b608c84cf026657641b047c98ba606fa2e4c0450202122c09442098f9208222e3c5c90a96171a4b3c02f1c25258e2d9976492bb058c0599324802f005cbf7495b802e5ff24acc0172ff1255600b980e92a3005c7a8494f802e5f22072c01701c9252e00b93aa9283005c4f24735802e1cd249fc0171a85106600b8418927b005c96d416b802e05aa413c017104d24ee00b975c9273005cbbf4931802e47aa0aec01702b91f6600b87d8925f005cbbd492b802e5eaa491c0172f39248600b96ac923f005c513491d802e34da48dc0171e7d245e00b8e70922b005ca1b4911802e4702487c0172445084600b8210921b005c9c54909802e494a482c0172269225e00b889691ff005c8ff48fd802e46ca47cc01723bd23ce00b915291e3005c8aa48ef802e2e6a015c017005515de00b85768e170c94aa2932b0e1522be3fb87f30fca1fa445748b782661d8445b45ff8dfa17fa476d6411f2123ae36388e9843e07bcb88901491cf0cd409148e393565c3c4df48e1839e5bea46fc7450cb523660db88e091af07cc0f797f2847b11c411e41f988c607e2468c62113a5233e1828f06919b0c94bbc48c98ee64ba2462c1d719150d4eaea8352861b1a8418648c3aa26008a451c76d114522f601c8ea29177137c7e648b99936341245ac58d23e922ce3b991ac91631d9c59248ad83ae398a455c1d32d9522a6270939c90cb1a84bb4483b8ec230a23dbc0931f19000e0018ce68e5b000c6c54709800637d2382c00319651a660018e4e8c47000c7254575800636fa2b9c0031a3515be0018e508963000c7144461800639021fdc0031c290fa60018e448777005c135806924cd0d9e0e58f0c86cb15ccb3c4355838a4b320c0c1cf03010d4e2f49194861b1594b0842df8656585a16ec75925210aee13095ba856f0d4c9f1426f88f2118211dc5b524e508e60e4965082bf07c40a9d6ef1f3501f62c285fa804701a40f8815f04724d8c0a9823902be008c03e806906aa07cc0f780b70c1e08ec13793650a4a056c15d88b3017a075416e894b0c461034a1287b70f1604bc3eb87e9059a226c8df82b712790b760a992b700f9054e15d802300fa48240a942db82b64e9a0a9c1f102a6057c18682db047201a41aa81f303de07c44598959128202f431081d30ebe4b148168ff91aea1fcc16e82df0ef62194431812f12ce24f216dc23902be01a40f8936282bf057c15dc0af004509b6066917082bf09b4183815e847701f43b28023016e183c8e9895082bf08ec136815f11760c3c4a042b983a61e2c8ab87d70ff2226c396836884df008c05b941512a909b60f981f100fa49540af826d127e183cb6c426d804605c40f981f100fa4954258415f804601f4904815e847701f4904802282bf008c03e826f268610240af81f303e2495411d88b9132e074c136426f82be07cc0f8807d24aa08ec45c89971326074c208826d85765b2a11dc30702bf008c0f981f100fa49544c1830f016e2502062c75d0ae9008e0af8023002a02e4062931d00f908e60f981f100fa49544c2415384d2186403e40c5818a01f430c9701018b03140f981f100fa495403481ef02a624fc47a895502ae072c11d830d1ff20b7c137826d051624f411c8941240e0b3c461891a847707cc0f8807d24aa22d211cc52300d20d540f981ef0ec24fb43fd87f3034e23144314153818a07cc0f8807d24aa01a411a899303e607c403e925500d208d411b8239116a07c4b6c81f300fa49547c983d307b6183c1ec906920ca265c835840b0775031603e8023002a0314903815f017103160a981f303e201f492a815f018a25020afc8e900f9054e12881f303e201f492a88b506cd0316498902c80fb008c00a823b04a20ae405c80c5047601a40a9930900fa08d44c2407d8ac215bc11d82510c360ae4062869906ca01f40f8904d0bf2265c48a89a702be4fd4aa241538572054c0628365047601a416d88fd0a26264a1b3c1f12059) (ReplayFast.packedGroup 6 0x4dca6181a708fe257a0d3ccfb1cae11f40d341b188ca118c72b81a787aa382a09bce671c8611ec1ea8dfa815b17cc00687470e8214ac2968531026a5384390860f060a02b409b8b1f162a2c7459084eb0816187c4e8970906662be41a88531162a187c2958b1f08161d742978b1b0a424dac34f82d115e504de006813529c2183c2f9852d2a16141c0e589ed18de1d74296852f18ce04dc443885b0a7a134455b41378a5a14c462b861f0eba191209ac00d0a5614b409a94a9163d04d6295852d0a26143463640ad801a38f468c82b1054e3394b418dbc80fb187c205875d256245bc7aa400d801a04d403e8e3d13ce0ac468c407d826a00344f380ad07a604dc09a87410e8e0f4c38e83cd034e02bc6978d1d1a621bf44f5807c826f0ac41cb82551d0104d600689e7298204d4233847d1c5a0f446fd413583620034182813507a61c6c7108d190ce6279209ac1b1298200344f380af016602b4298813500fa27c409b82e3056e54aca9983cd2f76394c19f8a43081a306a15bc9f10a62095415b97bb184654cc15d8d62856f0c1419c833f17ee290c60d86dd02b60b94af79424826f04d403e800d1a320f3468e85350d92349203ec00d13ce02bc0d8830502e214ac296853114ba31646368c750a3e0ce419f884f1816308443c86dd02b65d0409b8d191a5e54cc1e885d700fa344209ac1b1001a02b412883050de65eeca998d191c7609546b1959d13c900364f380af016606c4182852d0a62003415b83b5086a04d462b8a5b13e202fc20686f30eb23474bdd944b07ae0f6460f8d111a5e0aec01b858507120ef46804435801a27641da800d056e0ecc05781b10a5a14c469889e318ae296c4f8840d0dfa34741ec8d2e876b003415b89e70a5614b463684e9026a27644e942b793ce119c73581a793ce27a4aa64135801a0ecca6089e2801b279c295852d026a0034287850902322b0a006c9e7026a02bc05681b10a560adc00681a702322b220d3c52b067e0464552400d8a56003421a830503a6069c05f80e122ae1fe41b041a7860a14ac2968531034d0036182852b0a5a14c43cb81d3001a069e6308c6506720a946048111b0260d82006c52b0a5a14c47ba80bf06ea148427683b503a60d3c01a81e703ea044408c83610ff61e4c0d380dd009200323cbc52b086b046450542b793ce04d423980af03620c14295852d0a62140c15b8a63067e29147ba9594856f140c2968531185e06c418280bf081a27bc28189e70a5a046455181b10a5a0cfc5624135815e06c4295852d026a0adc4f88c6c856f04d44f380af015a06c4295853109d613b409b82e3056e0cfc0fa82d517010ade2978531183a306c52182a503ea075405f82b716b60b4c5f342e3860a0a949f687fb0fe61e4c3f491bf05c6509452f8339147d0b8e62d8339180d04de1828a5d18ea0a9419c833f1816308417181d327ea0d8209ac9e7006a079c1ba80af015a06c40b8852b0a5e1484296853113ea297462c8c6d18d207d41da84ed16fa27e46108435026604dc09a8797023927e6297852b18d214b4636833118164ef41678bf293eb1bcc05780ad03620c1429685310a0a1d644f58c5714b607d405f8b7b28960b5460f49f3817e187c91249f1860a14b42988c5714b631c405f840d067e307c4f7c7612895279e4f78cd492bf279c4af49e993de279c23f846708fa399c91f8e0a93cf33ec232847b19d648fc66f495f88e233b221ac34f017e257c0e98cf4815b27bc4f389e90a1202b40d883050ea21d1c3a0852b0a6202cc05780b7146a2ee45e78435067e2e94ba08bcd0c1e1c74a608ceb08e611f472c8dfb07ae3824bf249ef831e06c24f4c0ad0a5614b405b8bc8815b279c0d8852d0a1e140c4f480ad13de2f2c19d8c2693df0d0419f8ba293d314bc2968c7906822f12056c9e70a0606c405683410a5a2eba056c9e7099a140c28781b1060a14b45e59595015a27aa4f3c9e70a5a30e24f3c9e713d202dc5e149e98a5606c44f389e9060a14c41a0833f176e2e843b080af260a28c24f4cbc1068231d24f3c5052a1506e66e084a51b7506c629680b713ce27a40d881b9178614145df41b98a1e140c5e541b1837206c40c880b313ce27c44f489ef13e6143c2818741036214b418d836f184d27ce0dc81b1032202cc4f389f113d227bc3a089f30a0a0c6c1b78c2293e714b41948c7093df530c6ee8dd907ae0f341ec8dd11bae37b423184e929e238949798dae93d327c405b852b0a5a27cc21a89ef1bb20f5c1e68dd113d2375a21ac52b0a5e14b45e38bc9086a2f024f7c9e713e60ca44f749f393e2279c0d881b90322530c05b852b1bba390c4fa83cd07b254ac3818bcf04b234824f8c9e7036206e40c894c3016e02bc29589eb13e237744fa89f317820ca463a49f58a5614b45e48329190127ce295850918a127c64f380af13d614ac61d89eb13de14ac29685310a123dd24f7c52b0a5e14b463e8c81086a31d24f5c53113d6140c2828c5b081a297a4f5c52d0a6227ac2068c6293d7296c2878a6293cf06c40dc8191298602bc3a387410a5614c439185f307b20f4c30783db13ce292c4f549ed8a5a14c4a738c5693d714b42988e2b1bee390c274846318ae31bc9b98a5a93cf06e40d887470e821c8c1ed83d307b20644a61852b0a5a279c7158df71c8627a6274846318d9)))) (q (q (ReplayFast.packedGroup 6 0x34afe49e1801a600a4edc00d300d276600697fa832f00340cb49d7801a4c524e9c00d2f61212e006884a93a30034b6949cf801a5e524e6c00d1ac9257e00696768ceb003433a466d801a19b2488c00d2ecd2436006913a92170034b9548ff801a5ea245bc00d2765227600691f68cef003433b4879801a501240bc00d1221041600681049027003448647bf801a4d723ccc00d24591e5e00691928f0300348c64777801a22723aac00d24791d4600691fc8e9b003447f46b3801a1aca3a3c00d23051d0600691bc8cbb003432e40fd801a03f235fc00d0ea9070600681c08473072418e890b04711a7e00686752ae51336266869f16fa13445bc469f89a62e0a266ca81150613345424645801a060c32e4531801a261c1d6452f801a07bc38787150c0e48f42bb452d8eda13846b4400d801a366a295c057045a4b8a290c3252565147e2088b7489df15942ae85d489db2fb40ff8bdc89d716a443044b38f7e1df4a5844a982b26012242d021099a134c55544359822134454f43b58c0a196211bc2370eed0e5eaa08d9e85cb1174a2442e380ae0aea039c0310096088403942bb8456521a0dcc021049905ce00793b4826b095470641178b5e0ec207ac4a51b3e204ca3640c1955a2abc2828ab2801b0034a9f8116811700f4091400d82e6045c3a0874d03721b4c00681170586022c2d8822b279606e40b980c10baa0b8c3a080f5228e0b5a006c08b001a539408b81b90b6208ac0b980c10baa0b8c684852b0a5e14b44eb89e1026a129415d8c40801b045c0dc8173076a0032060c00d0aba164c4e7408b811636840b9800d0d8e126c21980c085c71d1c3a09628811705cc08b81fd0e821d342df808b0da50ade36384a0840b16c42ea41b983fa1b1cb9941b1a9c60f1a0b9c11702e6069e11480572c0905ce08b86d102e600343a887470e8214ac2968531034e120c1e883d707b6194c38e80f5015e292c72b8e431c5653dc72941a7822e1b446d081fd1a6a069c0d8800d08b215fc1c188030efa324c64f94748363003422c86d11b4215fc1c188030efa5044a8c8d08834f045c0b98e0b1a220a9c15882ad1b6a33540d28dd082e707f43629732822f045c364817319fe06c4a748d150b52045c00684591a4a06e468881a71b4215fc1c188010ef2367c690953b199a00dc17193f0837305cc0d894e91a2a045ca758d21094a14ac297852d1882310c4f18535079234720d8c17319fe045c00684590a5614b4649804b086a34940d88d11092a53ac6668d2101ee00bc0a486910d8e29cc15b8171023b01cc3cc811c836305cc6498cff022e06e4a0881b1283906e63638da082e705cc6d081a78d8e045a0b9c117001a0b9424782050a5614bc296853102e6069c6248c410226134458683d7015e3dd472341a7a9d600342df87510e8214ac298869101ea0f441eb83db015e194c5258e4309d238aa0b9c117040a0b940b986730116088c29785310372069c1d5801b1e7229fa0dcc52d1559069e08b82e5001a53ac24781a70372386c1e8839707ae390a0dcc4e905ca532425283d11c2105cea75800d091e00d404584590a5614bc29686bf02e60a946e18dc1090a06e46dd8c41188646c428394ef102d121629694d729b636f20b9d4eb001a123c24294e909de05240b94485811613bc2b88869054a1de46e08d9f1b750b96102811701160b9421ac6c9022d081608b800d0b7e335424a808b040a063c34880f485cb15c443788092a6a00340878499054a2732102cda10b0215c4437886d101221dca9a8dd105ca381c155820485cb096438191751c1a0b921f2c50515a10ef602080af024503d6295852d0eea03d4283850516250ed624b94d91b5634241538d70818314b429780c1297a274c67543978a5614bc1cb83e11c6238b429a84a518850e5e295852d0a6230c4617853513b50b966f984a91ab90aee2828c42834f0f444ed41378bba466a09ac52b0a5e04d463e80ad158104d62958c5109a22aca08bcdab1a120a9c15682b11ae235dc0d28cd48187286450a8505142d02b62688c46801b537405681352e663684a0880c3026e0034295852f0a5a0aec0328397034e0b54169970905ca049c53a8cd52caa045c0898b1f1636134425988b70f0237fa1cbc0ad026a5ccc6d082e38446342215dc135015a5ccc6d081b1026e04d46d0941101860034295852f05ca049c66a8113163e2c6c2688dff283a32ea15bcda103625cca061c0c3026b1b1c05640c387ae0adc66a94dd05ca04dc09a800d0ea25f9406182e31c8d030e15d82e50292030c65a42e5826e003453842e38a5614c40899259163e102c58a40c3826e003429585350186044c58f42bba8be02b20d3c137001a14ac29681a6856f542405641b183fa385c1128c92834f2b3c5be850716f504de05681a70b3204dc2338484834f543c09bc0ad2982003409b8dfb08fa049c6754137815a53042cc813728c233aa09bc0ad29820f94aa540ad8e821d1c09a871d07a602b209ac00d026e04d4a7041378a5614b40ed81370a06142459641378a5a14ac0ed8b290a1e2c9a056c00d0a5614b40568137034e06c40ed85110c1e31fa0d8c52d1619069e28185090a162cb43078b2a826f02b4295852d026e142c2888c48826f02b409b800d0a56069c2058b0e834f14ac29685311632140c58b41378362) (q (ReplayFast.packedGroup 6 0xd6435f87418e8233e26a0c7431a85326e53f8b6d159a35045b349319936275a1b2c92f0da5005e3b5865b002e1d4c04f893112420d942724d5d8e3616546abc9e10c35351604f893085df17b41774d438be21aaa69cc0a111e134de0e08103162d34d637795b09963006465842ef85de0922698c34b03be10b4aff80a101564e2446f932f01e20c0cb3180c903e600aa697c42d0cae32049c4860f11be0d3416782310ee6077c68e48df8e76237a573c11315cd349650a82149a431d0c17582cc9a3b1d544864d1ba9560a6268acdc9035a345268cc0ef01d2070268ad5f90ac62432688c3450522297a685c05b0435272e4e58cc89a131d8c47f4d018c5609ac034835d0ed633fe49786be99f71d5410d46a9a36a1aa22f1c5e319f31ba42bb46ada6c21ab42bb4cf58ad60932676c1d1140933ae33a849e99cf4bfc18186ed0aed33963b191a299bf041491b46ab8d5e1aac2bb4cd9927e05ac27f4cd584d601a4319862f1282157a666c76304d601a435b884b12b117ae2f586be99771adc36186be996b1db494c4cb38c2a32aa658c021028932ae135806906ba179413c8c54993f1c6c62f4c9b85da070221ac435182929de92c8a771551324e38987190d7d322e35e86cf0d7d12fe03084be990306bc0de80f098ff03c40de96e698fb025c06c4c798046247c1804c75806615fcae84c6f815e24ea634cc3b2d162c22633c5bd11f1316e04997f4925b16e44964c238ec61c7a4f2c761030106460da81ad032124ee49d895b864e2bf249dc32306422c4a3dfc02301961efc4ad487992760c8c1908b228f7f18ac95a93890f7e5f32108c0cb06ba02a40b093e910f2084450a88f1088d24ee611832d15fd0dfe23b8149284e0dfc40580090f12259a3ffc09318b64e8203ac1490ffe47cc03a486b8c56437401d893b06ba008cbe689e502ca23cc081886b05fe1cec32d43c7812617bc9149439078d319602c97a130152b2e565832106462b5a631cd57082d31863a28023007603ac03c891f12420bfa62dc0930f02062402f881698af25443a34b1b963643ea62ac61b188324bc3a64c298afe4e422e1c5810b864c6c4374c2785865272605c04b0b4a32c202bc03b00ae361404985631816091a541ca832f413086541956e983f1d5410e4c1d80b25a82605c023005608740b2828f1071302607f802a8bfb10b430686051246005a048c42d012218a49c48657003a0f7473c956f09ea47c4984862b2c3602bc31c8c090bfa1b446054bc78dfa1c0c83b45fd8bfa40d481d9037178e40c22fecc1d2106430c858845d0bf9307660e846f0bfa42ac84990b5178f14d42528bc68bfb17742fe4c1da0fa41e429a8bc7094a41fa2fec5852e3e17f2605d0af20723e7c85c90bd2102118c2c68d832ba530260b696d9085a195c1a587450e7e1b1c38e450182b21b6428048ed981223b2603c0532bd52f9e2cc84892ffd2e0e5c181190236280a5c1ca090226284a5bcc8f90e392cae49f8af282df05bc5164b2191e21322548c93f09f126ee39e874b0cb113de00d96a0888f040c0a2401d803a02c4732401d845e0074042416f97ce2ea200ec22f281655bc02a8b8300362de4087945b0b260f4407586d1003a17545de86c70d761b342b2849b09ee115c3cc874909fd0076a2d822f07ae55bca05805517061b4459080eb07b6007405785931a16014c59580191736006c5bc810f0b961dac3638659076a126c3a2875312123214b058799088e05bc17e83051376301c5488c0985625ef2603c907151a2fb25f9d6db21252fb67d0903b04aa430a5f3c40d17612f3605088ee8bff46942ff4bcb9146292a5bcc22f16f12f16050802a976f1db41eb8540974b0ed42bb4ba3981a103c60b4b79810a502c057817307ae1b4437583d107b602c45bc940b00a6015c59580192ade164c5cd8f2f1e4e3c1478f8f311e6a3ca429a825507c22ee21dac62507692e6e9f7824b2cde158c73785d497071e7ca2d4b7987ae0214795940b015e05ca5bac91b0cb12cae8bc8bbd05092c965b48b6d09a229fa590c6eb010926ee590956f2816015403b83d7214a0f5cab78065164a311c5558c4316164d1442b88550f4247844dd4b25964a13445598a6f0a26429a592cc5121161294851949f215a429c37e83db21552c86057808496370ac47a54b198562441a58bc67705312bce2f583c689ef06dca05805500a655bca2d807709361a7c27b88d895a3287c2068b6495935ae45204ac594ae30d42068c50958724fc27f4ac18dc605ba55ec35906f21afa55bcf9f1e5e0a9482d4a919f4e3e947d08f9f0dfa2f3c0568a90954746dc96794bc951f0aac1568f36951b14d43ba4a8b8a26141458640818b262a1401f8a310792108420380d501012a163149648897f12fc9c14427884e45ea541c3d32fa529c63b585d324e1297ea7c82fc9303076443c4937926e26047844a319a0e5d0a121c4192c0105a61218169267a45ca513c58f2e59286617391b6942b017c02d81c09403042c33e8dc693ff15f48af49fda85604ec22b49f9916e27d60c181c093e300f432e44ed86ba0d6c276887c93df56bc4f6c2d3293927ae04c81c093d33e9c86482271dad261e07580e70c8a070244bc58f112e5cd2006c00d130d258e00689628f3b00343ce46b5801a1ad24f3c00d2f312796006936c93c7) (ReplayFast.packedGroup 6 0x1dd63ba8a8b1626141c6264c63aee6137c24497f0951b2dc45b68513159905ae0b584fa92e32c04b844927a8362b3a14ec2f7020e0a7217ec30102ca2c5c17e48c986b623cc01581c1020e0b32045c091002e0944493808b03e207cc216860f11be02bc1a583032e224e22045c0910c1e1dac6ee81df124e0244128842d0c0a4a1404580f12bf2318a045cddd012217f42b288c9002e02bca0497172aba022c1ed8091124e1dac21692852fda3774128834b002e15946eb932f0c1a1814464863901b62a34954868b2ca6157c73c84cb1bea3fa46cd849f2c1625c479d4a8d84a237744648927085a4cbc048876b250a5fb41a580170aca375c1688dfb0d9219cca218d351be639e47f4970b151a37b26fdc927085a02443b592852fda0f4c98497911bda30fc61d8df78a262c226facacd14fe2dc416f8b6c9be729fc5b88b4716da2d9c09894f49bdb401c853903b2136372c8474ddf8eb24a526eec0910c1e0944aba4dd9826223826dec3db198d34c6288850f15ad318e0578d30939f273cbcf8576965715fca828382938f29fc6de813316d125c66b688ed0b4a2cac7824927860a02442f9801704a218e406d86510b1e193c3248c63271258cc1e980af0c1e1814974834b261237440f881ef03e601a4b2388d706061b544df892712e224044e392e503fe366a631c0910c92193c2c7801704a2318c057860506965c446e8c92f1579368e7ca9089054e41526cdcfff1ffa105c7f94d7786b207026bad1f91d89318e3078091885a024432b4b298046256438f487590ea096443a825520952c165828ea48a07140c5944b05960a3afa595c039165530a69738f76981700e42d28b2b844630a21dac5810769229e4538e9504ae3a6a453c25504b23aea43ad73f1f1d0ed601883b48fd7089460543b5844e5742048c42d002e094406d85cb0b9e5df404883b52b5e1fac3a986250c52586c72f96892e1a591c7d296d91eee003c023801b2dce4e24b7c972303be0764186834322c644e4b128eff2dba3c14b708fa72cfa120445381131fbd0ed60488fa5012210b4bbe82510c720ed41e8809d1f0e5b745f685dd1ba21b1c7d343b5812210b4bbe82510c72036c3f5961b1f2e3e647c3841702a50246216977d002e036c43a80912b5e0ed41e887eb2c0e3762582c2531dd50ed6048842d0b9e172c3b597d324620ea4b23800f160a458c18683b512452c1604897d32ade10b4bbe80172b5e21d406d8dd88fd710b4737409190ea2c145958091243e10b4bbe85cf0b961dac12880170c72036c3f59093226640fc32c90752712189405780a1082e427c1e88e791bb213f46eb8ddc81231dac1288017085a03ac6d180910cb12cae216977d0b9e094400b809317352c1643a842d215521d6216977d002e036c43a876b22f648c400c8047001e591c2e583a92ade56bc12a85cf0ed6094432c8d751d721894b918ff3061a08848b1967d205d21d6216977d0b9e172c3b58251002e487c6bb8875160a025404e81ef1bae48bc59588ff1cf224249c496d9015e366c27e4b0581b609446bb887507a2497404e8b0504a2497404e96f690eb09542c385cb0ed6094400b842d0c72036c32c977d2c362fcc0a996d92066176c1f080af18c621d47f986f31bae0d326bbc76b04a2005c21680eb0cb21d4c048c0911aed3776b058d35068537668438ed52016146e2c682212b51105e1f084170a363bf2631d4fb07c2318a6ebc1df2505372e2ef8dca90eb21d420b4dd18b0a11ec37e97209b9702341f0945d29f52c1612a8ff318ea2bd602582212cf9170e2f68248842308442e18af5062e2c126e1c5ed0d7d37065ab959516d936fe5ab866716d936f65ab88e114fd36363b586d30e9e363269bc35905e634da6c6c76b0da636346de4083810650243cc82ed048d36f63a189109b5f5e841d48f3d285534beb3495aa98eb5b7484347c99f2641cc76182270f912bee7c99073044e3b0a325cd551b46095468245c386120c8c57d421186420cb418a8bfc802f34bc99c80db0c72087c12880170ba608c4afb82d31b5e1f2410893892e625e9446f961b04760c040ec96d4842318e406d87c903fa21f43b593390046192c07783db18ea55942f297cd27e6024c10885c29b5f5274bd197a498eb5ba463a82532dd23af48188eb90b02574263ace971f2e31d47ca47c99f2641cc76190670b0200c4ae8460ba17a09647cf45c384a25b54ab286e50c161d5462040179a5e4ce40118639043e094403c807b0ba61dac07580ed01ce5c6499487c92e62237c1ed93f30e96189c2f096e918f208a46d785c32daa55944ac860b18be4c2400b486b9f2641dc1588f228b873e4c2e1906480af21ac02b4dbb9aaa094c6824d659f36094c81a4d2f84a234bc16a8d649a5f1dac2e9971924e202bc6974db58afe15ec8434daf8b3a16942d183ad1ff936ae01b8f049ae303ac6b84a17839a285a6d0c5ad2a85366e33e959e93a30f2c29f92ab13a1362e04c958a9b070934bcd85b12f2d1aae17382970ad6321a122c24505ce1aac1664ceb8cda33aa2f8c5f10aed27661ab809313b135f62c78d5693b3586c4ec4d778f3258126bacd850ab62e6a6b8c0e701fa23ba573cd7115ce2aa26b8c119023629aa6b4c5890b1a5b847f84d65815e5482072c0e5198e04126b1cc850e99350e2d7979e99f3))) (q (ReplayFast.packedGroup 6 0x4192715c463225929e653c8b0e8cb71d8c32d4479af12159c23c90c49443157430d49739c56421228fca21234228844b9851e9c5b243c1424e2b9ff6088c7ca4e29884209b26e5d091201242a481e8dcb2139389600992449c433ccc7d182a520bd372635b89e11281276613089d88fff37243ff4abd8ed62af2297c6150a5d275626889d48e0f0cac38348f5927623d2355c2610d55345613b8d14826b161c09a49059c2a24122fec67b0bf90206040801c82d3033c0b449c59c2e271270dc40f25610a7633d829c917704f445d4e17802a23aa70acf0f11d530860fe8c2099e3103cbd6468386561a0a667c323199d242e0e7952e8d630c8467841438d62050a2f0c5e11215384e48485bc884f0ac42138f328c17182c8374e1181b20702705cf971f323ddc7cd8dcb1f0d38267928f95054a41522f8c01511d617c26e8d0891f2a0ac47924dc5855a0a8c7d94d8fad0e363a6cecd35068d363ea288c189b0720041c44d45953e044c57e4d11921223fa66cc67509892eee08381c097532a345b692b316ad2ca65668b71064a2d5a571cffd04423e5a56cc2d5068d26869bb817e89db13b45b64981a93a08c24aac8f10989253e22084fa8be324242f8494980f623bc4788105099125163b289550caa18944ac855e91af3b4480382211f4100560588014885b48c4ab79300802b10b400a4755973e36744b646ad8d5a1afa048c7d90ea1005e3b58954802b024400a822b0cae183c98480152f4a0054048822b0cae08a4bef88df271207f443e80170ed60b4c68e89e10eaa076446b8dc4812302442e9801491db043c47648f595c62b645d34091812208c400a4091885a0242474d0df0529235e4a28e07129e375a048c657002a01ec03c801705aa5cc431383d3128a57fc057860f19b2024200ac017002a2cca460cf9311823fe23dacbb10cce2e7a3a3c62b1f05196e49783650e1e1afa2fec2eb052d10be50a8218884f088c78d40a9813e02a401541ff85d6273200ac1ff06b6087c353842f0b96109c3bb85fd002a1d14324864d2c66235c4ac91a6802b07fc353835b084e1ddc21785cb0b9e342462080230e2200522fec6a706b61ddc2e585cf05a21daca0497110bfa31043ec8909165218ac927966f2c4a2522213c42d0ed6087c0ff842f0e8e109c2e582d1002e46b43da97a125064b8c05781e10156006c32d834d0da20b0c09187bf9b1e41ba3dac42f043e07fc3a3876b0cb21894474963311ae248c8d6961b084e1a9c16696250cfa1b443da96d128861efa474c21f03fe10bc3a3876b0cb218948d694092e22493c9d1966f124658943da87bf0da2510a3dfc42f03fe005c32d86d10d8e42fc7cf82ad20dd1ed616883448e8f0b44353876b06b6005c328864913c21d1c2fe963307b60f4c05788d72612248c33786770cea0b343688975092e196c3df45fd8ed61a9c1ad89e10c925c4449186772b425812217c1ff05a21a9c3b5835b002e17f43bb88e90cae1954adc8409085e189c3da8b290abe0c14265896c91d3183c2fec42d0bf923561a689810689196e265928b1bad17f62fe876b0cb618a400b81ff250a0b4480a81fd015e2e7c6ce8ba88bfb1dac32d801703fe195c94288df05a2087ca049711249e4fbc2fe96251a225d2a3dac8e912b107fe21687b5043e005c5dd81ff11aa0d5c99c81df0da21b1c4a2821f200a3e7c85f8221054e0ac4767905b1e5e5024b8b96731025235670488d483ff195c307821f17761ed4b8586c9002e23d4b26801724ba2ed45c88b8f03fe2eaa47ac0170a6602bc6e248d5802e2e7a00ac027002907fe0ff868520191ed621687b4802b005c00a88d5015e23d409189a0974b05046a247b58996510c3b58e09043e005c6c185cf0b96381c6eb8b9f03be1ed418689451749360e26594430ed6005cbef865b0da6189431388e91282381a5ddc76b03de549495a862b2efa2eec942914d1ba2360a704c21f06be0b5a3dad21f1e321ed2703cbab2c9e2ec26cec31d15b52e4e18c8b9286170c2c6ce4dff8dc61afa3d5cea10f56408c1108fe29bf704cc9874ae3863e0c745714de7890211b48734dd7951258245d84dc595122ed45d882df15b525ae4b5834c97532e7c5c78a891752073c94d91e906c13206a1c84531a6931be0fe8217184321f43aa4a8b8d1e24224b6cb9f2b2a2ec23e4d5ab2b5e37123dfcbb515122e7c56d95c3175502465da8b9f15b623345d7408b839e25b202bc73b0e8a194a00bc0910c1e022c99c80910f92015c3df93f32aca005a3dfc64f0b1e194492e85b10f7d005e045805701220f6c83287c90ca241ac7c99339002e18e406d92b5205a375c2c68ec31902036c2d795af2dce3fe40f081d90442012c5468b5716da29fc9ff8de68a5708847fc405781221f24324864f0b1e022c99c802300ae18140578dd10421015e02b92b50a560244328808b1516302e1e98a82951730840484a83a05a41ac7fc90671b9641a23e4c091151631bc9f98c0b24ba022c048863901b62a0c3e44c6f9516022c00b863901b64ad4b748c0b1f263b0c3e48581006256bc3f58ff89517022c99c8c6f0122015c1ed808b0076005c31c9065298e2a2a6eec77520e12a2e7c98a8b2dd1015e07680eb0116024412893f300ae49726ebc3d320ce105c8344c0b81164ce4ab2429185220b5a545cc0b1ff1) (q (ReplayFast.packedGroup 6 0x25ca560c21718421b940fe887d042e08546928c210032006c5604f73862a0cb460241b98bda0bd40dc89d2881b2c3c2068b0695a714545694ba996522ea27b7c1d5241d25a65ab8b7116da287c599896916c93db600d946e8a630fd4298471f91f21c7a7b1c00d038214c4068802a93d7025c4f54f61802655da7adc95f27413d5607f89cc9ea75a2432a46b58e221ad27a8d171146203541d74b9585ea1bc22f8c6a30be12c1659d866716610c6656d83191729229e4538b049e971dac00a88eb157a27327a3d07720ea1bf48384ceb89be33ac9e24dc3a916370c6434ac9959230527a2c6e506853d062de8cf89e7f047c0c1800d0055282e0e38a0a940707540e58a0287cb144c1f24d43874a00aa346c68d0d2a15da66cc99122c510666a1857708323362227c675089d398e9458e628aa3293461d840d1855121624285509e7b164ca3045ff8b0e17fc0fd4f3bae7a20a279cc3d92fa93ca60d685449e3b3d741a646f18bda1bc266fcb6f0bf22dc2217cc21085d12f625e8cde9b83040c14c44bf897e101a568cad116d91a86b818dc08be31d0c35085f09ab312946ac8c43081a293a78cc6bf113a18da78bc40501aa4b8a5e2c0ab1789192ea45864a908329fc5b684d316cd136642084d89e2b164c102406f806601ba788c6070aed3c3e2fc8c509cc73f442634ded8bf21d5c4c24dcb839e5b2a6cdc1f506fd359e2d2941c99cf28549714ccfa3861fd443f8323199e14d4a094c9fa2963f4403b4a618a1a29822dcd399098345fc8a584c1098616e47e84c678b265cb2595c0cb2bf12c6e083830095bb040c14d4ab7853246d4b474a31923a0ffa281c1db0a1e140a4e3c9c718320cac57e4a218ad628824e3c31f2cfd26f660c8c150a0a304a4c3caa7022629e2104c4a5041125ce58d8fbc92273c447e348e1990a319a467c40b122521e643c82ad053e436a43ccfcf05463eaa213c8cf126d0ade43c8bc317420c9456e40838c6a3eda040d4572c0a0154042803b130e021405880852c0a03b407582b71ace109c3b7836f0f3200eca6382d12cea56341e88083010a581402c80ed01d6359c04080550076531c70588e128ca267a470c0771cc6375c0fa8b24884f238415b94650996581402c8081010a039c07680150076531c05783d10802109c5b68b6f16ca102c6df4427884e3fa2470c0850162581402c805500ee0adc04083db010a03ac3cc80e701da005406d803b298e02bc1e884011cc6375c59284351fd229e41908f812b1a020c67396df1c16088c6cd42b7810a03ac15b80ed1acd0ade04280b1056d0ba65928df4856f021407596050f320adc3b7836f05a259d417486c9133d0ba604280eb2c0a1e6415b876f06de0b44b3a82e90d8e267a174d605010a03ac3cc82b70ede0dbc1689675156e581404280eb0f320adc3b7836f05a259d44cf86b712e50ade15b86d12c0a021407680e700b20adc26580af00ca23841748b3316ae5b1c4e342e9856e00ec04294c701da039cb028059002a02bc47084e50d92127c7f482e9133e3ac4b5f94bc85d300eca63808501da039cb028059056e02bc47084e50d7a1b24174886b2e0a24ec372885085d3581404280eb0f320b5c1a182e92b41238636484cb002a137c7f68c3b181e30f4584866724c6102cb4596bf18550adeb02805900aa01dc0428065137a1b1c94680af056e30ec6078bab186e2c2455484d102660c8447049bd810a00eca6380af137a5c2cada8f2e937b5814042803b298e03b402c801500aa01dc5928fe916561d2c35b8a31251a12844de8aa6965700ecb028059298e015403b8dd7086a2c944b9831b1f0125ce01d94c72c0a016404280ed00aa01dc59289731bae03ac3cc80af2b1a020c64f8bf317da5b7c2d1846f1655327e64f83d327e637b46e58e0b151a088c4b98fe91fe63ff4b8d8ffe9e1b3c7c78282551e6938f6011818f103d31564f08d572c323152614cc292015339e71e96de965725cc7f48e3d1655232635388c882cb05946734f098c7e3cd2783c18d030e07026a0c74b1a813bfe0ba915a855f3cac15790ac950f18fc5434ef7a8923c92739ce731e092eee654810382062eea3f3c75f0fcd3bbe16b876d0d4e1b4a55fc59513c21c3c30d47bb957e1eea775c58126a93b9e79284631e593a067938e8121293b66b4b86731aef041c0818d77052d3afe1588f9e8f2b1e54bba4ebb85563aaa756cf971f3a236c7c84eab854a414a752cf9328924192751c6730d2d3a865548113161137fe3b48dfe8bd7027419794a48bcf179c2f545518aa22aa24decc3d137a30ea74dcaa11e5d109e5538a791c9a044c2138f049d2b2bcc73c88fe9d27044c0a74e8d82263cc2740c2b11f2d39ce1578fa69ce30a8c1568fae9cd715c42c092269ccf52e40404e4d9c9a3e8a3cbc84b2b321e5a732c7111c81398e8529099200a42ec7cf908d29f645b42b84e598d1e1d3272bc0ff2d79109e11184272019394e3d088be9ca33cac15890ac9c9f17b42f48cba9c9b3ccc15890c89c970d6c35389e09b931b0c6e4499f91da267a4e7d2cb139d391e03b8dd698f71d8c3904ac79f724ff22adc5630ab6175255fcc7b157e2b1a63dc4cf18f53916288850f16250d2696783489c873cac23f90ac9c831d0c39d86d29c7b18fcb8a8fa49c771d2c3a2867f123938c683b8f230902) (ReplayFast.packedGroup 6 0x40dc8064a0383a2280a083c299052e041c915427b84f657e27e0c2a31f213efe48791728d5b1cf43564f138bc60c0258cc10305291f2e58c87cb2c063c4a60fcc1f04613a6674c8ee89ca71d7c1b494310fee06847294f4f9e9e3f04158910a9e9b0d6c16389e096333d3458c8fbea09745c42008631075d41261588e96a08f19f4085903aa087006c60f4567961e2c2c2688a6e88f311e42b390bf08fe42e27c1d14b0e4e3e0a721ce43214d34762fe96751a393f8620195af1fc140ee068891d22e140e61ff840100b6599a81bcf1b05623dda818d0b11e6211b48624f719ee244c4236912a958752fc0b18ac2a0534bfc1a3500f87b6070a7f2d7a108063f927e7c2a720bd3f2e76383e11d9122d611780808387070c45a80809d573c8c7558f92916b0b5405b83d9038608a48078619138e09941338c0a830b062c0c287988b17162c45a8fcf0afa3f2a811c5a51bd315fc6f45021858e0bac35f440581a210127a4cf49056243ba80fd08528923e8a80ed07d28923e6a1acc3590529403e058900e8b5b16b493c8954a03700ac06897c6a01f30740e14ebf9d7e3cba7f7c5b329293ca60688735080134863b3971c95b3090ca4e49058456081244fc4971bc2115a121d29d048518debaf80d301ae0eaa295ced705463b02131c89f06021ba414c4243920a5e842ac95be8387070c3688243286a02c430c82430386163c29582630eda182464a86372dda08141a382d711fe5ad4690463791d6163c11585cd15b20d642f187511e5218dc79fc41d2fa93ca63b68f2904fd14ae30c82430386163c12886c71e7e081490689c70a553f8e1ec88a29e7f090c0e186190d8e4834128821f201d3bc677882a71db52a0e8fd8ec485d33e9c80682211dad090e05880b70386186454182670046163c30483d9014e02d41e982d5144e13bc10286d11462090c52591d905d12a0e133826504a202dc2c783d907a63cfc5138205138e2a0a79fc21f0d8e403a71ac1891e7d37d66f18dd08a573e4c761852b1fdd3786b4e84a094a7294c6bc4ddfa0d642b41568f9a94a7512468241c39fc6070c133920c921b4054399c2c3133d0e8ea5689e704fa23a20e1c26703850b76486823083873f8c21186090c2e18640118fe30be60b443b782d5125e46bc1b781c3035606b41d182dd0812292c7dc873309960d9452984111bc22ac46ef8b1094a7281c71a84d112820f145274733a03610446298ab105be2c4216ec3a300461ccc26582dd06c90e8e529901d16d90b7634084cb125e37d46f0901f09a6134416e8acd16122c2c036894100ee3b2c1d18430a03f0b745374de189962acc5898b711bc202b403681132fe24f7ca2c8e849beb284416e8a568e6737d43998a53203b2c3c5578c511bbf01b4578c32b1d851cce80d873300da377c3ac95df24fe044c5784ddf98a6579c5f8473395622acc537851306565b0c3998ddea037284452b82df140d34c66988926a02f0eec13f4981859e2602809d08d21762b547675011a36a267a7fac4e31fe9403e4e38f9320ee3a9415884591fff049c7914ff58eda0d927f7d06520ee3a9423a906e9fd741fc844846521053fa6b9d84672e8d27f62b294bd13f93a0e01980371d053f9e242906e988307c41078279188138ae1bd8e2b1f220a8c7d34f8d9f1a30fa4f6c9ed04613f8e05b8fe29d770b0ca5642a185423aec7c84fe38c32099c12889c71fc53f969cc917f29393f8e7c990731d8641941138de297ef2fdc1888afe9fc310041ff80d51dd92b0e91d94bf0aca2b0a7efcde320f1384650a82c91c21241694e97a1120a5d2413f4d67a0fa42a47658d6720013f6e10e82d304313f6611882d312193f4e22d907e9f9b42147628f9515aa41e27e4ca4b1f8f3e6c85482271d953ed666a83bb22e53de67d08de321053ade7d090c1044e3b4246ccfb1025223cc07f82cc85ef0b1416382f711b20702753cea71d6d3c0e60b8c53064a2c4275bc2ad1e0608848144ea7855a089c1118eb69d333a9c71582a31d323de41128fb483f307e487f4fc598a631442058c349f0756bc10a8f8300b6101a7e1d143236a12627dcca1f16de10445b64faf87464a2a4bfcfaf0d7d0346068897e9f6f0c1c57b4fb3855e540473848fb8e7a23ea4bcc1cd12f13a9e7748e2b1d4d39c673896989b8b56ac6e2917e9eb30aac1568f589f630044a414faf984218da7d6cc2b181e30f4a678a4c9f573eec86682a721dd19ee9e58bf90cf6500a17bc1c105ee2b727d4c8f305993e3e371980c8b1722d42c58581223d3b9652b8c53081e30d2715c29f055a3b9411390e4965b13841d54a3b987e2c242868c3883f343d486a90eb03f23f0a0fbc1f7165925ce54c806d147507de0fb8e2b08f625ca715c1f71c564462493c92716f93e362828c389f172aa45b3806d1499273e0fe914b10fa131c39e89ce965b606c11e911b08ba44ba593c16309f514265968509164d0a76a50829c9f0b2df43338b5a9b8b5a94a5391b692073714481429d842e349414e8c209d4f3a9c7f782251f093a6675382a31d310bf617e82972c7e279a17ec30105fa06d4b1f8dc09ce339c47ec4dc59b8a3fac14f90e29f033e047c582a31f613e2e870829f1fcd3e0688390d1054e3efa356c7430e961d3c3564d779aee0a627bfcc3d149a3dee2088c3a92e7119488842af855e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181c30a8b190e321c4c0b98c1e963302c416a80af271208c41a181a518825e0a57ac0b12ae92b863aa81249383389c272498785aa049402080b1015e547c58b872521d11d5602080af0ea921cea7e8c2c8f7723d482696d48eab03a4077865c8e3f17b41254125824a08ac3aa82d50b9a174436882d30d761b3401180150162315405780b10046036c38f88f50f765f6424d91b5084d1eee83a90651ff23b0c57a8f928eab0b5405881250da255d45708479263a02bc1ec83d307b64e2495584a116122aa46078c3b18d22792374cf9f1e5e0ac485f44b983c2033421280f085f3008c62f8e411382308a16ec015130d06e658c8d7702c21ba48678300824b02bc092876305a606e405882312c320b7417c84271d760d64372904285f31d8c00a820f258232cc6e342dd87b61c92157cf491f7506e609280b105aa0d0c372876305a608c461081b90d560abc432855f05324b04a5542af85a606e4355823114020be409280b105aa0d0c372876318420b74b1986bd055e2b642648ced09c90abe1ed871c83730be409280b105aa0d0c3728763046207bc9c497830126475c35f89c10e39049617c90e70eaa02c409281df059e0dbc8ee91c504624e2439d94ad17960c02092c0b10eaa439c17c812511ea08c4b198a012fe21bac0dc849d090a1f2a0dcc01507b64fe424d87bb0f95049635e86cf05a602c447a875521ce0be400a8231271204947a781b9295a21cc68d82af1e2644f481441b98b1608c48da821f002a036c0dc82790c6a1d1458d906b1d864094bd08eb1144212e27a7d389236a23d41e884fb0eea3d3a092c2f90249346e2ac855d1a351d5687382f901620d3411882c303be47743aa50e991ea0dea873c4270162439616a834ca1c730541908b0ea1c30c8458442dd83c2476c16e4f13ae8a543478941b983724b02581c5b3259d2c065808b028b6716cc8765029982e2c4462588cd18a50be61ec82f89c630b0c6bb490b8ebe242a5f5c2c505e6070257bc6ab15b11d561b68d1c85f30b5417c44b995ee31d217cc42b05f10fce130902885f308c45f582f930120f5c25087cb090a1aa421342f9816208c416987550b7612e456c83f305f234623aac0af099602c45f58409043e036c1eb872511ea38c43aa50df9c825db25f5c0b117d543763a287b725812faeaba8ae1815e2b825e3c4a1093e12d45514ba78e022f1c8654b95a1861bfc8624b938cee2e5435f4aab97262e9a3c2c373009a1e12470c71d24a2238209ccbeb155604e454c50dbaafe171216ed38905b943661738b189de3378c77840998132393c12650d5938e48e47db50d392c60eba7f8cc0f114a30ea7dbcff1063a3eda6e3c0230b361c7a43dc5dd10f5336e1618cdb1b8d1a86b8386a0a1a30d34b6c50cf9b0a316c2b58d7685f3522c35e86cf19160be46e14d699ad24482789c0231e253d16b40964899eb1c747a28724984b008c47c8c7a86cf14441b342f381320bcc67a8adc9607309458144f5820613d27b9cec31ff2012c7b94ff1ad362bf27b9d0651d8654e4839487b8b0621ea6e0c95b2c5e2b6a67cccdf16651d563aa856d12b64194761959120cd256e18d895a95ef56445f9406f806650ec0374abf8a0e32fa18cc3191ee62c4c18b8af686330c645da44f59b8258fc1ac41098d861adc6ab409b8212026a0d8c7430e762afa04dc09b09ea06c2552caa516d915f62c0857d0af63fc25aac2c3245d21d643a910c962f0d34570c3430dca5db256fcadf15c12a965b58507159922b64568b16948f22b455281cd148d04360dd810d01a1282e0e28a0a8d3f33e47aa41f9afce07e2194c30f06522d5222bc69f2bd2115a552c8ad162e2a9259ec7590a792ce659c8b3b0a0a2cf2822c2552089317683e8c5d214915b62b68f950b024212222c021088a2552354d28b0d5136ee052811e9ae736ec6b950cd853e3c8278ed7cb0a923c72824ce851f57412476b4ceda022127a43cc8791f552c5e0ea8cec82bb23ac015815d01710d661ac8b16a0b742fc82d82a71f3d428685090c509d242da698c86518be1a8c30a8d30a13b4514774509b88f6118c85b4f11a53e342c1404d499ca23e6a425c08f01b11abe357884a9a6323ac7884a6d9a9229b262ec4771e552e3629185270a523172569cd3115a62e3284cc68b104d423e1ea908d8c26070a83fc959125e212a828c041025140e6610821ca0273e6c83582ab1e5503d67fc80f520cd38b68098f9e9c4f04a4a3390509bff42c423490c49a2b184c8074abb82664a9255acab51576103c504415d82ba0432284c1b70a11140e3ab850298c31c9c81c4b9d9c2a38b20ffc73b03fd0596013816492bb385c4ae412182422e72604c3571bfd2f3e1998e26979706d468a40178ad2005a13dc5e904f52f260f98c08938723ac00a89c2926723ac00a893281cb009c072439d86e60e72122c1f1048927e62048bca8a03143428049f381ce3182322c04113f114260d486448a07103c4f941ff8e8a07fa21ec43d0a061422570cbcf179214345704bb9a59e1b8c9dc951a95872b0c2ae923a8bc7178ca014a378e7e5102517ca37145e28d42078bb8a0d35864b0e4bfd864e0cac5e1412186360c3c1948bfc823f048408f802aa0ab3d84b0f4b1b85322c6c14b505181f613220dcc1b90d7d35966b2906aa09b49542f29636a06f) (ReplayFast.packedGroup 6 0x60643068493090e116426588eb0d7a1e042b2858b20b63f649ac901512d1162e3b5858b303218e4475869f1e8239c474c887915a20e0c16a880302421df42e389b68f03183470989c48c0b54f40db8189030623ac052811f142a010471a818f26ce204c0b0849309961e041e98a210c0a23a40fc840091d3292c74f8e7117f20b441698968914f1d147b48e788f03058424883dd2a7a06dc0c488eb014a047c0208e35031e4d9c2498487114e4ff420281f9013a1d143c09403027e23a4ad18e3a914f292c4539439239a3eca453ce7915e6322a3d8c0410f6105861e686d102c11ec601080a502451e762898a6083f323ac0db81ad0376023c06a811f1eb505861ec84932af21c942439055164e06249b38183036e1e7447580410d7a1b3c0b08093005628540fc926d065308c416b41f9942a04fc7d481c104f62e4a0b0c48720aa55e40c493670306138c0db879d0812124c24884cb11d60104194808f0776034406c957d142a0584b6c90151665058631c82d505a619ec0b081f8865329f424884930b36121c82a8b272af206249b3818309c606dc3ce8409099623ac020810f0382029401588f3142a19ec0b08e99114e55f431c832905aa07e2194c72509be138c20483290f61229e71d840686531c94271890306522ce23d8cee916da2dc453f8b690eb227520fcc72505ae048410f896d0f62229c4818879006607e253ed055036e23ac02080a51c6926de88490f921e243d44db90fe94a73d1c5d38b948f9f06dc052881286ef41d4816906d20ca414c7fc907303d617741bb866b0b0a1f3c1c148e791ce3f4c84048e788c611bc8574509836a1422467c62f1eb122e674f8d66836f06dc6d388a99a0a32a4a5a40738ae248cc03941b7a8ae06dc3648d90836f52046bc821f036e22a445c41b7919e522c1ad91431ae6522c0db8357031e25aa45cca5308de117445c48cfa90235e410f82511bc6341245cc04128ce396a454c459092a294a3a9c491024d1b9e05784f729a51b2e3a9873f0e9619246be44538d52114a35cc0cb1f2519de33b847d08ee42e233bcf2f08de3cc2328c09721d90bee04b827b0e3e1d420b0c1610cf60bea327c3ff04f61002302c6cb0d7235f218bc015062e29f2276d66509410bde33b82f68447088c73544c181fe239c9e54351822657d218bcb6116be2d640e888ce85971a4424d4249996227aa0d7c7430e7a3084165415b8e7a0b1c1ac412f8ba60054042812f002a23ac3028922825f056c30281af0dce1924327866d0cea0f6c328812f0c1e0054bea83d3303207dc24b8551187e30ec61c8505214d06be00a88eb18ad056e32885d31b12193c0d791771b2213b429a8d96825f056c1ed812e82b716bc4e2412f8b5e192400a88eb0c261aec55e864f0ad6130412490cf025e22e45998b4d168208d46aa412f8ad6192400a88eb0d762af436386510c9e163c3a880910cea106436a893f115204bc0fb8497187630fc5ff8bd9149a2eac61c852303aa0c5c0ad8350a19f19242d7865107a63cea260c35d219e18dc33a84c0a2230aac87b510f8b32123cbec4f1584563c52886c49525e504262ca8108a03722ec80d510b84d60272883c03d22b908b611680808967160411384b3233d44162c084b3032939ce0b98053001e14240c487988a6306342988f0690d721ac5478e72a1e72854bc650ef89264e1a84dd2c311553d663709312849f243c12740e181c226a452342af9eb20aba7f5c68912790cfea0a833e998f1b94ae4433f9fd64d0c1eb909b296e43bc9a19105067e0c1484d90f30ece52dc66383cd2e4e138c27086c9190a113c8128a4d181e30acba08c3c998f43cc663510588564d0a84dc3d926853fae20e9342909b21341c44dff9fd6426c6ff5103831e1c9287ec24d048e158c2f4835d0e992e960118ba4a1e7063c9a183d9296e43be3648724a1db4f6c13d86bea1d7138c6078a4d2eae30f225fc1bb097d12f625e81c0a1d312845544ff185a602027c6cff11f1a30ea17bc2f71aed439e2ae85592a5143568da943927a5433e9e0978e92af3e444ab8ff69cb30294479487d83fa21f40f78e58a0b718acb0e4ba397462902826c0811d9d410e0938f2e9133313c9318c168847063c2114283884622642998041021e077c1ab818f2356049c32e80cd11760b445928282913322645b64f93810203c25a3c48728cd0a0e00a8a7f16de2d1c5b28b6d0262102c1414f4f8e3e1afa78cc5e71e3117862f0898a91b7236c94b8cd687e70fcc1a64b218d4a2c827a4c34d1d553c4e2c98de09b8f13843754ceda11251247d34ad3a5564b3c1a5492795a6249a3d9c64d0d650d461a880bd0f65062e00a8a1e825704ac67695112e165b22095c8b52d925bcc36390bf1f3e3644156905b20de0aec1618a0101fe59d40078a15092e062c0954cedad1a5b224b7c44112de15143a195e499671afc16389e68fff09dc3ff4c55976628b42088bb0988330ac2078a4c8c2318440e14c2380a60362570cae11da5307e82f8ec1044e3e42086c1b502192cde59b8b0485970b2c10b45a7987a303c61585a714992c6e5b58b670a162b3258cca1512592bd65b0926317152b860a48f32824b04944c38ae10da202bc1ed961f1bc2049a570c12515c22bd416a80af27120104a8f90d506f52bd6057812515c2261c16a82d315ea)) (q (ReplayFast.packedGroup 6 0x4760178149023925765c18aa900da0d424a4c22513fd247e11297e68f03379c880426f8f0209bc23f8467225913ae7748f7287c30dcc275439d87c2176c1ce490b80960894ab542c98592349212bc25704b2411212bcf8904ae3eea25fc09d13ae170cb2c84bf0d7d23e63528dd684eb188413a42b382260c7415948d585a617f46454205843e08147428e6711f10816485821f19a23cc446a8f3323ca07bc2d882050d761b4409786c71ac63cd479b84790dfa247c24d8c3e923f1b1c500899e9217164c47ccf3311ab235478248e39fc2292a46cc5a319423bac43480012b1d235610f8227118702047424103836606ac0dd8103058a48ac14a48adad1e45fc14c4873836e35c2322c1b70c89194635c9282837b06f432841f9819a07e23aac1b70ea9093e0db8e7283e307c4127474f8e9e2c62222c0130889205e0db8816903f1c7c77a47fd8ece468a124c50f0491056e3a5815a897f1d2c25f474986664852350c4dd12dd19fe52385331159072e0e58a0a83ff1d240ff4049802a0122325c21b0aca07bc2ac8fbf042902e602080b90b5b06240db89f48af333ac250435b86b638422b4c91d1ea1158640f85ac8a0700ec79444c9808238d2262c1ef139d114671e88d8874752bc1d143ad83e6411a150c30505410dde2d78f3a86bb270c9919321078234a44ae8c530e8a2c9c0b38c4f06ba1d6417c843308820c5c52a8c45080e07541c98eaf15610d7620480af14964c841e0874502ce51cc18bc0b301a10c3e18792ee85f30f0471442dd92b25db213cc6912ed909962658cb4849307442698f5e848b27ac125413d9666071c281875716662d943c8898516da34a45b54105820a138479c41058ece18542f281f1020a1d149f9907f020a1d1409e41058ece1854a4485e503e2041499a86e519fd041630a8f39291207c412281050a7e099409e86e511f2546c109824884cb0914bee86e5027909163b386150bca07c4387907e829707140e381c9140904f679c81050a7e52243b385e50e42362c18283d50812185419f804903e217cc49788b11916049c32889d1204a04f419982d10492546a09ec61d21d5041608287670c2a0cfc79c9489009217940f885f326fa052c3908305125e138c2968c8b2f9a4fcc173890f0c6a19fc09e83cf2f22169a0a5c6e52f9904f65dc8f6108a104163688f38809304140248cb4820b099409e950d020a22d4024814b05f222d42f281f10e320d9209ec10504ca185409e8081015e439209ec2650092157408288b50296020411485e505a6157c72097d72fba0b74aad4105a7e604142f2826516560c5c4ca81ab11aa18540ec834306ba04f413c824486bb09942f28b2b06ba0c5e0ef8994820b041490385e504ca2cac18b835da912052c1abc12505ad0c5e082861504ca052c834813d266a1b9463d413d850a084c655410584ca0f6405793f32f9a0f4c8ee92cf11ea3772024d49107b2012430a93f30092052c30c81f1015e0d7406597cd01260f6c082813d23ba132c1e98403062e053c27790150d410c5e0f885e5125e5f3437293f306ba052c13c8c9318f504f61ae814b0249041604080eb123e23bc6b881c1027a041471b404984ca4fcc057814b0bca262ca8685790b2e0d5c1ec84cb06ba036c2f990a72182420c7d090c52a6a00e440587890f8a0ddc09291dd1da23adc1e98af52b5a01c4158919f08060124565890b062d0dde07281a727810d5ebe680af0eea0f4c96742dd8496008414c414b8b2a09940a5950c829f032c5ce414b83e216543b185e50e1e41fc9f940e5829e020403d8079072202c40a58015154e238c75888731a7203ac07380af14f2028401580e50986132c16e8fc5065a192c0408229116a01940e087fd0206055448f877527020d2c4eb837685bb052c0408079002a01ec4718d3907220284075802b01ce039426184cb015e29e4553806505ba5b144db87f70f423a4a16ec0b1002a3ac40a5808100f6238c69c8873029e0d5c0ef8bcd2412481c199802105ba275c6b88f0c829f020416a808105a6005455396c5136e1fdc3d080b1002a052c040807b11c634e403c8aa7116a019435284c5075a397c2ac85632e8a053c2618cc90cb6519c6de414f8996137c0a781192de9131635284c709921b245a39010872313141c88561007e052c69c814b0d4a13141c885592aba517c01f814b098e13245a3808105a64042262c081098a00fc058814b116a0b5416988bb09be0c3414c8cc9129215a4461960f293e39024a4c8bb015e34e4091834d18c61b0c21344c58d4a052a261c4c50b6e130a439c14b019631944a4414b802a2a9c4b496c502961e843fb89b6829725a400a8aa72d8a073c439813300ca052c05782dc936f372c8e18c4e92d30b5404049498102032c70a835d014203ac352894891d33d948888fd4914f18fc64b4879982a104460b43a78c620ffc1d3826d2d4120de80a82311665204e9e085bb27f91e061378f708d3f1b44097449d893a1212302c21f0101162e27b8230890f128ca364161808220dc0b0849311d606dc020818f03124d9c0528e352a7a121c39296190c1e101452588510dbe1b947d94487814a058424884870c0a162c1ee876b0da2486445386528b1718140db8189030623ac052811f142a063c9b388132a7a010471a8161090e0f4c59386d10922) (q (ReplayFast.packedGroup 6 0x30f42fc824d175630ec05880b718823b446948a3a83cf013c32b947f1d8a005431c8ed5019230fc7658e970b0e335c402887703ce3ae4049876b275a5df42e7917d1736154413097d50d8a294a126c4110bf229340588baa809f093461f830f009e30ec2898ed0809f0f6476a830f049a30fc20489b3135e327464c842b085210745268c3d1856071c90b85f90eae17d42fb861f017e1e2c8ab879317561fa441187f9110e328caa28647181e168c906832f17fe055ca1794530ef60a34256804f0f7220541cf424d836e1024379830f07b205c476a824d0a6610ac214841d0ece293461e8c2b1da2071c90b878b10460f5c70d8ec52aa6201c402884f10ee145caa884e709d209447668f61223a32144ed424d87b23b5418781710de630ec1eb83cd1d8a465c7648ed1070631a4283880525564b3ca78887702aa2ffcaa883151d860f8c1268e8481933b2c0648b09067e02bc17040c99d96106ca1981e3181e5f2c2658aa91d9603243f38c3c883706dc0b88c3b05c2005405893892c665bd45d592d71aa630e463481df02b232fc60742e1987629342a88411187a183c3b2917a849b06dc18283d91daa0f3476485db07ae465c7629553100a21dc300825108123a5cb7c81350126105c76082e717fe0934170856b0fde1e4c06f8a4d01d203bc56e4417854a3a5a1f1c0412a923b04a838d5f1d990e160938e84861f0f6458484091daa0c3c2158429083a0cfc5268c3d18563b4461f8aa90bf202fc3ab8703039a2eac071976322ae303c3fc8bfa861f3b441c28c3b161210241f18505187e105c76a841b2412303c76193ed2b2a0ce43f984cb17fe1fa49fd93cf061e2f645f4823304864a2a20dc2591d2d0f8e5848c3907c614741eb884f1d8a465c90043e3870a39ec61d8ed50de61d6438186fd1dae0f8c61e85f9082f02dc5d543e39876102400a841f149a30ac0ea9217262e455c3fc93ed181e1dcc4c682d505a249c4adc884118de40521c2c4e5090a3b3a1bac2790d221b8c36f889e86e706dc1a982851261096e1e08406848b087c0409014846f4ff404e864e83eb18a49fe8f1683cf09546994117808a547a079c1b7048903263b884090c1e0324b1a8658819306dc204860f2f961dc470b80c90e461a2454586b481931b1402b402982e2044c4d08028818f30ac046c40f187901c60db81c3021101be0db807104a201bc06582fa80e3094403780cb01ce03a406381b500e23e6c7d28fa30c7e15ec04697f501920b0c5e540c981ce3a5c7d180c9018e036c7bb87eb015600bc5e48f04811b031c06580c904a203cc11980cd002a0c140fa825b04621f445a296d716ed01c603a81e7018e032c07380c904a201bc0798b2b0bae0274123823301d21cb4066801501b601c464c8ed51da63b2c76482590c7e0dd476182e703ea3b041188ea9168a2ddc2d28b6326ae0f8c434886f10da1f7c430882f10ee19a4332841b0bf61d6439c40758b0e16048634071836e09440378b2b0ac6039c06580e9035a06d4046823700e2012c08b900a80e303a4037808d046e42ac01880c70196039c064825101e6036c03880750f0508de0658251018e091c07380e901b6096411b906b05ce07d482c900112160a944d6907d1e56063cbd942378c7e031c06580c904a203cc00a81f504622dba0fac1b71656158c06581ad036a045e7ec8650811b031c06580e70192094403780f3048e431c12c907305ce0234026804b212227bc80440f3843e4c6480a408da0be036cb3e8e21054e42140c78127092a432203ac779006209440378b2b0ac6032c04e80cd01b6089c038878910e201d484f8c8d2ce2424a03ac2270c7e171a037c0e7019603a406d81532df2023403796df00ea56bc5f9804d01e600c41138581076a01c4320863f0f064dc43bc8c8d213e54d41e88c7481e7039cb7c808d019601d4ad78bf3009a0dcc07481ef02a601bcb6f801501b63e947c3863f0af607ac20b8f9907a202ac63a8915006622545ef80f3046e200203ac0e72df203a40a9806f2dbe0234b6c801501b6405461481e90b4a012c03a8fa51f0e59f431f857b1986177463a893512661fac434804310c224540178f05034a04047c8866b1f3901d602585a501b600c42c090da80df06dc04680e72df203a40a980cd019606b40da80db19ce30a4025806f085a2fcc1e88e0b0062088403887830ef253ec8198255213d01be0db80e72df2023406581ad036a339c61496d918ea02ac057806f0da2241a037c1b70066032c0d681b519ce094406480cd01b601bc3c28127034a048c080845912d60e141418801106208847c88ead1f3a121c08b406f80ea052423b806f03ea012c7bb47859e0a146c78d408d843e039cb7c80e902a65b6412880cb036a036c05580af13d65b7c11881ef122a03cc4c08bf3009a275463a83d113ae079c01885810f0a574431f903f011a427a4c0c981046127ae0db80e70d8e04924ebc153019a032c0d681b51f4a3e1c7cc89d7045610b470549d7adb2094406d96df046218fc20b8bf313032604613896a93ab59f4ab5858d1f4909ee0db827b1e9d274605e89a8939f2aa408d8a66936f4e146a848a989163cf20a5c14b2d6229b20dbc1b719a234144548da7195a0a946b746e78dce1d4a4c2c04b006615fc2d290da84af095c827496f81a21002356c6ad12a9) (ReplayFast.packedGroup 6 0x2eac2be820f17b2032c184831b04be073c554425f9552097c2158dc684bf5b2c3fa87d30fee1e841af8c371856187c13292e100ca10ac98e9561187e0adc2fc825f044e31aa18dc01518790c2621281e10d710b06344868f121e1b1c35b882f05ae197473286e504264272107c57d00d22f6405886bf06121a040658015187a2aa45d58dcb0fee1fd43f2887f05a62fa409897a70d8e1b2418d823103fa083c160873111a630fc432868f121e21f2184cff1034e5f5c490830517560c841848b0917fe027c4f94921834e5f5c31787450e7e2eac0328681002a30f45f48aa91bb2132c94c8c3b199a333c61f47af8b420b0235fc1250afa2f6405887af135e02bc065807900f603ac35f81a727825f5cac480e5124236023d7c9af015e0d7c8ed81a723b6032cbeb95712b121ebc4f949af81da0492319c31d06362b6a2becbd9181e2aa403480b103be032c16a80810ede0dbc86e86b905a215f421580af079a26544d789c92fae18cc4d949c9819643742be886d18421f9c4d992c1105e0bb4bb6834a936718bc16e8f312b8a076a4d7c1df05aa0204065876f05a20dbc86e899501421ae41e680af0856102400a8a6914ee0d44b2a89b3135e5be461d8b090292561a4d9d57111ae0ccc96781da935f02048eb8c2106921fbc64f84852d1922c63f3886c8afb01040cb4137826e1d9c1eb910f0a810d5e81889eb1e5a119479b426f93fe09bc7598f36827321dc8cc4137826e11641ab97d8826f04dc09c833f07aa0f3c30786190be6013c6e087670a8e06b42a08357009e4c7445884e122c6169c007904a82731d9c09b83d50a82132c307833f009e228c2708c0f16122aa461e81392c2904de3b3871d0e4a15f4027833f0dca0d0c1288357263a23ac5bc859d0dc21b541828c8523461bcc16b85cd2eee3fd409b457da63a15f42df804f135e10a420e88b11f5926be3b386d10a8115f63b3871d140a013c392833f0dca0d0c1288357263a23ac5bc859d0daa0c1464291a30de622c409bc14b024e458c6078b09135e2ffc5548c3d1366004c089874d1e6e04449fb8d6d1392198c2be813691630e3c1ab931d11d61d9c66c88a309c622c41ea89cb05a606ac8d1871d16f216c42d784ef0f3e1b94a15950113fa1c32502c42900ad04466078c3902222ffa4ffc26f1ee23cdc2328f6a86af18543b385990e3a1c943db835693eb0cfc09349f1858617f24f5d03108ce11fc85b4357809e18542cc87250ece1c74372833f0b2657b41828c8523460e342ae931d07ae0f442a38127035a45cc8b8835709ee0a6c4cf4357824e16642c9835704623aec4cf43578b32164c1ab89eb13df2dcc5bf8b5b2e82288a4f5c1270b32164c80a89e7a1ce267a1abc1271c860d5c58d820508fe27a21abceb71e62430c54390c0836f06dc1ab4103836e040a164c1b7059123560db88d4897f06dc25f42fb836e0bea0c2c1b7030914c60db8530897b06dc25e4109836e04222f0c1b70bc1278e0db90f293c306dc78c49db836e2e92092c1b70249261e0db898693af06dc68e49d5836e32ca4e9c1b721a527360db8bea85ef06dc17b41b9836e06e23d9c1b70f650bce0db82f289eb06dc27a49a1836e43624c6c1b7172526060db8d62813306dc04c497f836e408222bc1b708ad13260db84c892db06dc4bf42fd836e0bf24b1c1b71fb1257e0db8f4a92bb06dc7aa4419836e1062227c1b7089d15e60db8578926f06dc7b1442f836e10ba49ac1b715b924ce0db8d56836306dc0d84931836e393a488c1b71e0d179e0db85e6921706dc6ae4091836e024245bc1b7192522760db8dc88cb706dc32d4873836e24c2438c1b71a3121b60db8cfa905f06dc65d47ef836e322a3f5c1b71a491f9e0db8a148fbf06dc4f8400d836e00323e8c1b712c51e660db89e68f0b06dc4f14783836e27823bbc1b713b5065e0db81968ea306dc4e9474d836e27323a0c1b712bd19d60db86748cdb06dc3364739836e2442381c1b71aa51afe0db88b68d6b06dc44e46b3836e1e62332c1b70eed19760db874c8c9f06dc3594647836e197207ec1b701f919060db86be838306dc0e04601949a30ec6078aa9186e121455d8b668bf7056455f45d7a7be1104813443d80da2a7a0edc43d282e076c638851318d9161e24793328a5f3c147938f3315aa3a12290c3111e451476193811b1e4512b60dd96a283c72eac5d68d3d175d013e0f19433263a4d4c1ec86c9111a0b540f19557067e1384bb687fd1f1e12b4093851d009e0f5c812404f92ba013a28ecf371e623a147968b1b08ca01b455444ad824e2e0c79b8f311e5a11945264487af262e72185c1b70a5d0846108830a885b0f04393430b95b60c2c555441b836e376c06c819687c75d4c49b4349836e1d42196c7430e810c564398080861f375c4b6428d847e09a2126c28b115d079e0db87730c5645e4bf580cf21d9035628985208193137c35293de811b079c04686131756183c61f804f1da203245848a3b0a260cb461d8ec307a64df41a440c99da200540278ecb266230ec2a885350a0a18a47678c3928e60f0496e8b271c320354a3888de811b0f6c762808d101a200466b8e96811b013c06483d31d923b4461f808d015e012458492611d71023602783d31d9230f47658a4d188202342018efd27e63ae20f3c04f019230fc7658ed503ce)))) (q (q (ReplayFast.packedGroup 6 0x1c2404005800200142948527007603e41cc8e610d3233cc076810111d60edc1cd8047231200aa1dbc0010732001c34c439981f2001404d839908c251ac0014399800e5262116c46f1cb9001e00583a108d60f3400340f9801600041d080f91cda119423e8e6881f3002c000847708ca34ac005847708ca000466b88010ef221f40d38d4c8017000407c87091c0610e4a4c400181f2119c00083bf1036203c005400188ce0f3423583a10002001e3bc8801045a001c717422d9022207429485251b3215341db40079c7238cc2c2846f0705000623383cd0a521494293850110fa0e6c1cc80070002152c1c38801101a0ee4657822d1a7d119e235856f116a119a235c3a101f214a4292852707b20f4c38483e90c4612c4237846b0a9a152c1db916b073111ae29485250a4e36643ed839b000e0ee2234c70f0c9d119e07c87090e0a1614ab6850088c700c411081fa8873204440e83bf87b20f342348e04874310e41d080f901360f641e68e051be25f1440d880f29320efa21cc3a108c615fc21c949888c7118c3bc88012a6a1cec6954463874214a429285270a020e6c1cc80070002011c2a58387100220341dc851913660e8221cc7791b322004a9a83cd1a2d0e8621c877910020e8221cc09b29321ae21d0c0f90e1254d42b940f9800a002604d85992fb20f5c2448460800b002400280f907ae0fa207cc0050086161c04d40058012001404d8dfd0742337424980f887430e8400480051bfa1c2429497c31066203c39d84391c0603b47248ca688731cec43e8d3b0a52380c7249787194d0e86002845901f210fc2338e0081f300240028dfd0e120e8407c8833101e21f469d843913e6329a21cc09b0a4e51dc1dfc6c51c050e860878db301fe118a004c0050012116c31183d71c0100260048835103a20cc40780050a52002c1ed83d70ade188c1e894ed0961002ea4c866b1c050026002809b0a52149429397c3087210dc00580090aaa154c1d08811103a0efc21f94810b5a1c22231d051087f33741eb8002800b14a42928527087e11742318439086e001442644638a52149c419877f101e201c1cc839b0a9650f221fc43f08c639a421f846308d611642ba80f91066203c4f545758aea14043bc8801296621222baccbd19de00ec49092f30ae9248607684f713f510fe21f88010ef220c4280887d29325f0c490443f8a4a149c4e4843e8a9f153c1c449fba1de026a4e4c833101e140443e89c92932248649089eba93221f404d89eb0d8a33cc34c8d4d13e703b4a4d49eb8e7612024e4c833101e21f4280809b08ca24844e486c519812726232809b0d7200dc2328833101e21f407689c92f0e35324e4c87d045a0f641c58d4e924332e46a3822d1cd92136004854f13f60e6a424c73b1ce92066364809a8e7b11dc2378cee8e771b1404d47378b2a1c5430387d10aed1cc63e680f88d431db45969269024d175e350873d0e76175a380c4672f851afe621841d18591ae636286988cd721f42808d3b045a329a2bed48101351206a4c8501198110fe21b84390a9e00141c440f98cd603e421f447f8afe0e22232c6bf24e9026e04d83d70e59026e6d4809b08b21194700847f19ba343c15695811b9d11a6be28df088cb026c22c8da908f61ae469382ad2b02379204dc46908ca00cc40c809b0e5a15f41e684811cee248471944819b5216241c48807109e2004406857d0a4a148c42685171c721c04be78deb095635aa04dc46908ca00cc2be8da90e621cdc24089eb10625f4404d82b11a591cde2348465006636a42c48d828e6315f46d48cef109a33da234c72d0afa36a470287311c011196396857d1b5211a47028e0108ca1cc6bdf85ad879a37c2232c469194e380440c8da908e211fc2328dfd19ba16b46fc4469903236a4398847b08d21ae46918cbd1cba16b69e8910700aa014c2d647318e5a15f43988e771a4e00e449089fc8e6315f46d48737006e2134662857d1b5200dc42688190e6239f41168d4f0076212471189c910f9212640c934e8e6300ec6d48037109a15f4398934f1c451cde40c89f30afa36a46968ccb19221cdc9e8949b1092016467e877910fa344a4f9c72d0afa36a401c884d19ee33141278db09033206439680ed193920666bd8da9103227cc4ff847b08d21ae472e8041168d27fe019872d1b52248442689fd879a38ca426c589109927ce019872d1b52348c49089f3079a38ba4f9cda90a4e148c321955493d714044e4d19d2309026e6d485890712201c427872d12421cdc72e8e331c3e026c73449b3879a32ba426c84d0e6d26be0198037191d120624085270a4655540a484d6924353ccbe248d38a52148c5c6844118b121f629485272b992196359807e903315f46d2409b896a0fb41d58b8d013614fc00647db8a52149c40d880d101e2004a1e839a8e634f2435fd19d29311ae623d848119dd15f61ec872c8a0314a429397b4884b2064be2431b801a0eaa184c1c70a010b0620e92de856f31bc1224265801a48c212fc5bf0489083e24296f283af02c41078b67002a30f42be825f04ca075c0e78ab884cb2aa400a857d041e5b2c3fc888304be2eac1af806917b230ec13296f51856199c30f87db0996121465b85bf0d4a30fc62f808105810996b6587fb0c6a0be461c8265015e4382132cc3b0f5a02bc3cd8b0884bf) (q (ReplayFast.packedGroup 6 0x34c2088c13f05b602bc904833f0cfe0b4c00488eb0ba2173436886bb0cba586419c83db060a11e496a899f0512435408842db990a04fc3b182db05a600241be42db8dca57ea0c9c7e704610026004910280ab01549e8400987b602bc308813f11d6181c30a8009032608ac3b1816106c9064e0c78615015e064c09f42c58dc64ee20c9c8fb2c3230942e682312fc216f2004c009008206240cb400987b6183c0578611017617cc4759209067e0b14020818f03260f64be68d65149607e406b80d1020219fc6ff8008858b1844307813f043e02bc19f83d918aa41f485690a708f64072102d7c11349064e02093e926d203fc1dd93f2827f064c0c79619040a00140c98189040a1854904876303260b5c68486e512ba081435380b7015e23ac19f82c5059a06ec09f8041014a2322162c6a7112e352c62f816100822702102d1030327482416b87330326482436882d710d60ce435d8205059a46dc8bf82cb015e0cfc23c8600840b482416b82c5133d064e3b1820507360cfc90480af10d60ce40c68733060a09141d08c850e3a195436a86e30f6e0a044cf828905ee02ec0c98a1d16962d845ae82db167d064e0c98b8717162d4c95e8b448327532c3f987e903262d4450d84112899064e0c991bf16850e86122899f236e0d5c1ed849f16cd0e6e90482d686fb1e644cf4205933e21ac19c91b706ae21ac19c91b7016e02bc904837d17422cc424f97c1040a02047d5437d867e482405780b710d60c1419c8289236e45441d081d306c21fcc3f4839b06fa0b2c36882d70c0a24321d0ca2b146a28a4519981327d90e6e19c8b97060a0a248db91bf22a22efa1bed5c1165d0ade6ff82919f16023212bcfe91dce5cea129c4cb1c8d091e1fa81c0846b168c7fe41bf837e31445878515187506fe7228df7187d03e600a841f07ae558c1a685d31ec244e479194df000a29c410f876b0c7229a40f280f92c36024c38f824b048e31f447f97bb1a6e109a07ccef904ae5fa4401877d0b8e21d2051c0050ed61a3c00a88eb1fd5001600280f90c26028a07cc76b0d6e1e0c36386c90b2a005447586891212196a051c0050ed61adc36386c907b216542a080f9046a5e9416a93f30d2e525cc00866f0ce606fca7f80a32c1e3f9a11ac0f907b21dac00286c90d6e1e0c2ca85410d8e08d416886970cde37cc68082b6846b03e41ec876b000a1b2435b87830b2a15041e9801507b61b1c47588df2e5e209c0df8d010c4e19c433995632c362a44a7f906520de026c0a0c45d20d903e63b580050b2a005436383d911d64262051d75311ee271a002c3d907b6001204dc5511f1900265ec8bff17564fac60740058d3e184c3b5801511be5cbc0df862b000a0b4c004809b04625a84127899e813740e4b48801900b602e44cf400985a60054475862b2c36189c3b5809b046240e468d8ebb2d22016c00494de8137005447596a1231613dc611805529be0a5430680099222178a002c69f0ed6184cb97862b2c36005431388df037e0214002800900170b0c6374009848a20dc0048b41046a2d34122801511722714568937d0521001600a869f2e5e0214309862b2c36237c0df8005048a20dc5a08009046a2d3418181a9266e2b4445c40098c7240f48178ff31d723e1c75e891e800b1a7c3b586132e5e18acb0d80150c4e237c475959918de3bb4168801900b6537c05c860f0c1a24442f183e28007061c2984001800220646c940018012000469586c7013500060008c9d0006001423b814901f1002600080030012052464e40098006001423b80370a4e148c26b847e80031cb46db80011afd00166bd800307ae188c29483db07a200242b784b129da1f343804003800610fc00180050312002c04d400580061ec404d8005001752043848041013651a4a8f8df91b661cc41df4005800a010404d85290a46063c0c18023001a1324a3481970afa37e43848e0107ea116c3508c58800b00046f783d707f5000e000809b000a19c40018041091a48ec00580a304a61d040a084bb1baa063c93c42538082026c24686712476001c47581011bb600aa0a0c09b091a19c491d8041000214a404a809325e61d0425d8d131b7235841be8e0e8147077493c400b8136123408080a30016062489c40a381361234338923b000e23ac08094590082000404780d10056234c02e846f1c3d002e04d848d001606cc322400b81361234338923b000e23ac02084cb0002148c0e084bd028212ec4788561102e344c70f80a3031e35842378dd504a62f02003c101008249e471e8183031202a448a81410381000e0028003000e002c39e85250a4e148c62184b71891002e07685290a4a149c25c83a11859001e0038c8f00160014294852507360e8661784410e7a30aa1cdc00119c2000c1f68ce307b233dc2128eb48017000c29485270a461afa003c001183a3382002c001000a33840058c1d000a33a422e85270a46001a005c00519d2117400185270a4603b4003c9af001500162938523000e00143218cd68733010400d8123045b018400d80410306062449b40f98a4e148c26b8cd6800f15cc29385231a3e11740038c910066002e26a85250a4e20fc4218831100e153c21b4007800203b4bf08d12800b11741164001800200141d084810ef22004005800707d21a6438288a108de188a003c001000a) (ReplayFast.packedGroup 6 0x18a4b684055802a23ac4848629246201844dc4053a31601549e8805301710ce68da849a865b432c12a904085fb005447586750aee24fc2f691c708ad0b6e01896e2853743ec1588fbc83c700544758345065a53fa061c0c30f3a298c2838a64830b00f49e88185024506668558f9b04a20964abc906a829f05847b09138820f09440cc93a5120d040eadb96a081e700ec8c595bd110a0b6a010c68f0276040c08386730dca54dc0a7829b00424d34b6c82972a0603cc0f082690671041e3b1810302761c8a081c0f3035204ec33981f30e2a1c3c024810706020b0ca8189d5122e09140f0800901d61032079c13b0012005433983e901e61c54387804903c60bf408182c705863d343208c73048a0fec0e083012a0621c42a380e7081b08c4364869119350fee02481b5126a265463c808081e704ecaac80f31db219cc49a86e51a1103ce0588673036a04ec079922b2a06041c16183fb263a0ce2079c1bb0ce60fa449880f287f704ec12896d900de0fb64e68ed887d3053c0658e308673002434886c914d237144c48f2e83e3463c09a41e383e6247406682f682771c4438d827903c61c5c47f86c90ce61a3c0f98909121e04ec08591b708a62c0c22a413b8e221c6c13c81e303e21c5c364917f07d204ea0f8c7110e361c5c36482790d1e078c47f81f10672241c00480b107d907c633982e71caa00840f843ed94d2410a0f1c0090e221c6c13c86c90ce6450caaf9485236a4354bf8833705ce0fb44838adb14d2078a1f6c7110e3609e433987170d9246d4aaf97f106720fa694c848487c709e427243b78a7e079219cc71b02750b8620e854084871034508413b8ce6002409d83371ec20a6438b871103e6090c3478d1084871a3c12186910ce6002409d83371ec20a64a6f833305ce1c5c388830503e61a9c47f892b121e0b8404a83cd0e6a3a542f385b313c232044b688b92c4e292a170c673053244e496796a504ae0b0cb5082d313de1b1c80a42438d220e82109cec528923a5a09dc6730e2e1c4418280092a060a6c7b0833d02760f5c10982430852107419c869105c10ce62c886b50ba90b8614d8e25236e0b84a9b901485c3095c4f7424384260024339829b02760f341eb8f6104c219cc14d801b052e46dca8187170e2207cc12182e1058e275419c84310d8e247412b82450d2a2d9a19cc1f30cca189c4ac42438e2e1c4433981f30486233c35787270aee4a1c21842e198420862109c67305360a5c36382c30b1504ee004867305363d8419e8261052e04ec00d95a503e6084c2cc83d1026e3504150891d00d207943c242138ce60a6c0109811052e07cc10983dc8477378c7d242138e2e1c4447f892b1d29064600a88eb1211023e00685b680d309ac034890e80130cfc90480af11d6002405b808f032202041db82d70d6e1b1c3b186910d1e1a2419c823b08120b841f186410cba1b841f683e90286084c24343edad1a182c58243e9899a262412296d9042651e2170c19105c108ee004823b0dca0f8c417423b8672023c90480b701020edc00486c703221a4419f823b214a41ac8548ecb1f364dbc8a2822714f6134c59d423ba412023c05b83b70ec6064419c91d3015e0024475868f0d221adc16b833f07c6190432e83e927763ebc2e196d904750fa636388eb128a292a1f1c3390322556219cc08f015e482405b83b700121b1c0c888eb128a1a2434786910d6e0b5c19f8339054224ac4879659028610c452590a502a626221dfd68d120e2c121dbc6c900110e862cc97d88323023c04080090e361c3c38a80b7015e23ac904833f05ae34247258689000a3334363830b12560f649f98245106e147c6b241879e0a3cd412c8f22811f00240478187031201043488196830f0e840048187016e02bc19f860f0e361a4462a83d90d92381c474408f876e0e8400481870e36087c05b80af067e06b40c8808f07b60104307860707b20efc22c81f9145e40721dfc5950e1e1c54475841b11fa24ac320423b931208ea1d0c009030e02bc19f83a10e36183c1ec8d650e1e23ac417892b14950eee339813e8773521409f43b7830e002405785950e1e1c54475860720fd0e8600481870b2a1c3c38a80af11d64fcc2f2907e830f00243488186873741847d282a51e690006000936a86fb0004a29436580021dea1adc00110c50a8638b87110c81061e150818700121d8c663835b0e220b4c3cc813e86b700240c3882e85c31d8c66342a1830e3ec417082a086af063cb6c42e1816e002405788eb0ec61a3c35b882f198e43f438896d88543376c05b8009030e02bc19f86c91c0e4f4434786c7105e08c46a58e2c847742e45cc906e8333063c305418d9e6a11f4861418780121a440c681870b5600242c887450e7e1d2c05788eb067e029411d82a107ba179c73c81990aed0a862c897d884771ecc2184187830e063605788eb125600220c3c7450012061c3178ccc830f55640c68187015e0b8411882a104750b86aac818d015e061c16dc6b32d410a8611896b30e820d6a144c2891b563e52144c039006a3c9209fceab0542433478241118b4a4e4a004c009133e002409f82d3236a0d5c1b282db0c1e0a2435e8111015e0cfc4358339116e0a5400d82e11e8608c4a56863514950b862048009015e0cfc24f82e086cb0b6c00483d91a910a2608882db015e))) (q (ReplayFast.packedGroup 6 0x24b466480cb02c1079e35b82a10d121a3c48740c382e63f7443693db0c9500b63b7821f06de49b40d6802d018609140b481731fba086ca06864a82d30ee443540c3805a1dbc1b781df24da1b1c10f80c3043e020446082e910d64f2c044c2ad1f8100b63b7836f03be06a4936802d1ec2098a016c21f011208443b7802d06925fac3f6402d8432586c04486d10ede0dbc0d581a90e8a0bfc8da97f1043e020410888c10d8e1aec906802303ce05a4b768bbd236a087c04096f305d235d411e802d0532395c242402d8cbe0a4c015802d24de0ab437f8fa484331dbc1b781df24da537a108c76f06de077c93680c3a9be5e32044c76f06de06a410f82450112085c10a85630032006c12582628113087c122876f06de077c0d4926d241a02040b482110432086c00d826323ae0d640449239018608b210cc211043e09143b7836f03be483404086a30b6a30848dc86e5043208b6b978fc884331dbc1b781df24da483410f808101873adc10f808114e62b7c061806d1d863a5c12c83d91da9084610f82451f060f34563420f842e1facad38c6e83cf079c8e341e98232046c53741e590da437410a41e38ede078c218836b2aad078e906836f03be10c207ad06d20a603d483741d98006195a0c5c9112db1050e2a384e4815307649b38023015104f60fe824481f32dbc5b88a1f027a2b3206cc049258102e607f94548137165c6ad405d8c52189c312899715a2091436886c72de6026c17489a500ba582c3548ec71ab23b3204dc6290abe174c56882e900ba2b8c2af86290ba62b44174805d0c4e189404d8f77054e3fdcb0586a91ab2400a04dc55f0c52174c56882e900ba1924313874b0442026cb078d591f39026e3148ad104425b9447589090cbe0ba47d285830b5207a41ce8f990c5619f44cf8f911ab60a8c8fc88c1112a026c2f588011f0e17741f0409b88ea18a42a896310c560b5c0c781e5068e05cc7ee962501b2205a02ed6f30b9e23ac48485cb075201541868d7508ea154201dced504423e9200bc6c707ae22d400a83d9084202bc3aa9791130e3d1413581d70da21282005c351139d000e005824100ba00ec05c80a30852000c002876b0812005447586b70d92005c93886550c4a586c4a0809b048a20dc5b68b7116ce143c5f6409b8ed6195400b87471cc60b4424283be80bb0014538803b0172002c051876b048210a41e6841f07ae000c00a88eb002e50fc32a95b90c4a1b2416a894101f208c405980a525ba3f6cb0096fd0136376c12b403b801602e41208015010a223400a80050ed649c405182d309ee014cb4b805c801702e41208429083e0f5c00184090ed6001400a88eb002e50fc93886550da61894642800b05aa0b4c0a182310076462c029859b0732582c02e41438996586c16f821d2d22537c48896d90f69002e3b58005287e1b4c26592710caa586cadc8015010a050c80a874700160b44a7f8e2a8287062c5a08b6d16e202f40ea89a922b22cf205cc2410852000c3b58409002a23ac32686c70172050c8e383490d760de46e14143800a1dac00a88eb0b9e172c5bc85d306921d0c1bc822d1b86016c68582d10b9e172c2e9876b0da238fc73181e302425b6418740b9800a1dac00a88eb0b9e172c20f82410ba61934363842907ae000c36883490d760de449f814301660294b0082110102083cacc8ebb05be02e4488813e8423125c33a889e841f174c22781f7041e2d9a0a1c8eb069224fc3f686d116f210247b094df10ba08640a1875106965b6456f890282870b440a1834d04225b644608b3684830b74363832905ba193405380b5016e10a41e6841f07ae000c00282410d761dac00a88eb0b9e005c5bc85d30c822af4b00934d04d20d1c168836b245e1e6417e8497024e267a120c5d3000a1dac00a88eb0b9e005c5bc83e7157a09041348f1105a20d1a120c01511d6001400b85cf0ed6190449f8b7904c209044c689230cf2125c0ed890287cf173c00a88eb12a209042f843298da20b7605380b5016e10a41eb800305ba00143b58655002a23ac2cd89090abe0ca41cc867d133d0e665908e3686530054475915d0b36547c48d42dd802a23ac00280172b721dac32a862505ba50fc05380b5016e10a400189410d9258040df848521710b7e02d884a845b1dac00a88eb0c5649c48b98abd1b85018633b8f2508e6420202ed5b90caa586c52f94ff02423aaa001c41f081a006c00c801511d6000c82884c902e5000e00186c90da20f5c20f842907f6103402e8061002a3074bd080050ed608b425a84df204a0e6419489110caa40541188c8517022df454082df159d0e6620482d305a240547c24329800a1c941eb90250852102480a832905aa4d6c5548b4916fa249c1a89280845b000c368841f000a1dac7a940038732107c36380a30d6e1dac1f483cd07f61034030801b002a23ac20d94970d2e0ea4af092cf07ce1094001822d0f7d109620f842907f6106cbd086c70146005460e87ab0462249c85c441b8d8e1dac1f48015000a23ac349893c881b00143b58e5f246219521fdc015183a132c20f97a107321b1c11883fa8733107c1eb876b002a23ac1cc43fb8996107cbd08429000a1dac1f486c70ed60054475893d202a1a4c42043999b1a172c2e7864d246220a41a486bb2c1e24fc00d8777073215e21f4c66d0ce2) (q (ReplayFast.packedGroup 6 0xb4c45688a321aa159c0898a72826b12241d040b9806200047cd907d06b231747958037215211fc401877d0172069c15d40b980023cac83e803706b231741a890ad214a3b2c0a48031215222842bf8f9b1f8e202c1bf94d1054a404ca24878902e2400482c813b04a20c3c161834b05ce2b62018c3510d8e42b2000c00107b6057c4d680312152057c85690ab000208f409a8f9b0b020cc424590a3214e1984343888b0efa328484580b91d96016408b81a5015220aa05cc0312152057c85681352156000419890a70916428c330868711161df444887c51f360ab48cf894920d6054c05c90008663000402292f282bf5204000c031047a04d47cd835920fa512412890a70002057c9b7815320d601040c787b709561bac1de83dd034a14240938101078e02742f789ad09fa204c34687748003429c83e81351f3600c41ac8cd710061df44038867007208f48548d870be60de485683310b3e16848a785c70df21bd40004379826a41f47cd8031047a42a466b88030efa0de482c829f20d61c6c03886390b8d0de609a8f9b20fa00c48548cd710061df48b082bb8ae2400211ec21f033302047e3413586b2429409a907d08de429a09ac359214a52048568471214d00c61ac90a5026a428c018845908ba0de2018c031214d018e03182ba80631b1c4d68f9b215a04d41ac8031055a41ac24b8e1c80630d64018812f290226b407f815b0b260114366951f0f06403c004861a806300c4a4090ac806342ac09a90a30cc200c44478686806320547cd90ab0dfa1a0445a8ecb006208f431c80150ba626ec0cc85ff23b226b416180ff0e8e257a11ec13521460d6434088b50b2601148528f15200226b46ef89b501fe056c6cf908b0b5e08f4633898103320b4c2608bb4826b3e6c1cb86c7215a22a485390ab0dfa0d64852847120fa335c4028877055a0a9c09a906b20b2286481a439782020d642c7812f0d8e356c0e189ad1bbe19f45fc815b05a6033a1bccf3d20f90dde152905886b30d4436490ac86a33e6c3408e510d0226b40d28dde861f0c3c76543318d0241f4bed83299ba611fa187cd0d21150c3622c8fed249237fa17fc6890c2a181c475891d0aee0c2c234845e85fb09144718fc685ef07a475042f19f4a0bbe153906085d723bc0738bba85bb301c7a142a3885a10c2149c4e128690a1601c8e8284c700dc01a8e9c84b335247958f9b04b202dc05790a7214a12241e890a3164e425c27482ab20d603cc7658149155909667cd8f2b09320a9482c86c7140246d47f888b884af02047654241a43a1ad211ec015024a319a116c051072e259a10dc64105d61d3210cc2c315ed08460d887150cda1cda107d47f07a2010c1eb8593150a0814136917106ee23ac45d80d0840b2a141ff42018da205720f6c49b22c505760ae812f00065df20f1d7c11d8506f6040829082bb1dac002927080bf177c1138255114d01767ab8cd2805b1a1479b4017801233d2008c02d00be0dac10f8081202a1b443b78545043e00b4040805f202a1aec02e80cf09de1dbc00881bd03761b44b7986c705d20dac00b83490bfa255c0f191d903da05742d782a9054e094c782806f2af107b6277855b119606ec2c98c670832094c24283d100de28c44fc41e381d20f5c1024017843e020480a84ef0b562ef40ae83f7002e10c20aec21f0102405436896f30d8e0ba46ba83711d2205744ab81ed0cc60a9c74b8f771f0e3e94aaa85dd100220243dc83e104023e5c63f897282bb46d45fc88ad09390046008805d80be087c04090150da20574326854900b9057610f8081202a1b44097876f0006196202ed0150b9e0054326805d23b1004602f821f0102405401686d12de61b1c17486bb06d6083c00882191aea11d410d81e302ba13bc00b80cf1aee08120aec76f1342005c21893c102ba12fa0f1c08108560a440f193c10421086e02f821f0102405401686bb043622dc2f0421b805a017c142821f010240541a482ef06d61dbc17b86d10d8e086410782050eaa267a102c21f01025bcc1748d7508ea0814b7c957923ce43a210cc3d7041d0046016805f043e020480a86d100220dac6444211883a3d12008c0ab0022083c02f821f0102405401686d12de61b1c35d836b0862156c27793c1049635dc06782052df201041eb91e7251a43a2102c21f01020812107c05f043e020480a802d0d8e087c040901506d603c42778d77031755e44cf415d8662191c4cf40cf8bc2163cb2488b6818709ac25081d71222537a02fc21f005a1dbc1b5805f0662034c0ae81b50186033c4cf415d843e1dbc016836b01a6017c199833103de278c45887e70dda1bbc10d80cf0ab2087c0408c1f133e27a409382a71fea1dd47d040d38bfa59d445840cf843e1dbc016836b00be0ccc107833101021b1c36480cf11621bbc75b94290ee9033e36486b70d8e0ccc198836b043e02043b782f102da190466a8eb72852076a02fc02d06d6087c3b783a30422002410c899f041e087c36380810d925a34004802d06d61dbc1d181ef00be06d40dd80d30196342c06788b1243a525c059802b0892057202fc6c90d6e1b1c004914b03de08b400780190036017c3f39601013250a494f8fb50212062c4c4422d8436192c2b18c868433087c016836b0ede063c108c3a303de0d2c56081e7133e05cc09380c32f1a) (ReplayFast.packedGroup 6 0x41440cb946701f60fd4b4783b121ae023ca1582d70ede1b4c004949682870294061809f031e008c0c1818900821aec0a1960111e2091c132414382861b1c06183d7013e063c0c984971f020f34551419382861b1c04f818f00824bcc7c041438d76027ca1a8143014a05860c78023008202dc7038dd7099258020a1c0c30006030c12883d9031e5b6406180a5013e50d40ef824b0ffe0d52061c0af013e030c09480cb02c2050c16b818f03124d9c7ae8023030601041bb8e59038105860c7818901864d9c01181830f9e06240c1818f018604a401181931b75050e3b580052832194c3458693032104a605781290012174c0008041031e06240619367013e3d7401180a50992292c20280b70ba608dc36596d918a904a60c780c3004602bc09480410312060c0c7802301864d9c06582d702c2000404f8f5d0286292a0b0c96f01a2025447981c082870294065809f01861a7c02081890306063c0118f5d26ce000416b80b711e6070418b893905f60d5c0b74129814a1322090d1291faa0ab487b40c38186032e0c789de818704840c480cb0186027c7ae80410012525c35b81971bb60b5c22886511fb6035c0f240cb831201040cb8fb10252048400494970d8e032c27b81890082065c7d8818f02420024a4b86c70196027ca3381292d1e030c7ae814301ae47bc525848522463f5487b8ef3224e559456a41438312048400494970d8e060c4b140cb831e008c0c18189062a032c4b14121813e0104a3381292d1e063c9798f5d090a3e02061c1890082065c09480c3000a39ba04fc0af016e027c0a186c922061b4436780410242063c011818900a613942a383d7079a2b0c0cb82b705a608c45e596d906a5050e090809f03121b3c1ec8142824302bc05b8160813f02dc04f80af02c1027e364818f0046060c0c4804125e604840dd8007013e0c540e081250196108c3e481b68243063c02092f3016e060c13b883900121b24367926d02420dea0ecc00503b109de0c781891232138405b805300824bcc0c780230306062473f86d1014a23c40e080d7168e389c25697a104ee50ac16b427785a608c44f6827715b10a1e05d819d23760a1a1bbc8eb01a207921b9c18f04d10d660278cf486ab10c49e08d84806700cc01c8e9686a7294c5da42eb8e9e0baa044c089227d07cebdc81f280ff0c4403f431386560c4a1a8c45d11b509ee20889d0812f025c13d41f58ba607d2164c1b3059106ee0d581ba869700fc04043458d22339216dc03905b50aee0da82ba804f009c22240c3802a030a198c4dd0bad0c3e18287ba85e7518c58b42ed839e394a175c797085d06ee0dd89da857706a4179416791d6102452583c11c32059c2ac838d07ba185c15d8745264213e4a6f939685770f04a399713036a253a0b3c3c102ce588448e903b089a0e3c49f83dd016a5d1214dcf6f268a06744cc885482f33e0c9e0414d90ae21543d091e1029a066c0bc4283aa8a0c949bb835484b33f841224257868a00241a1413982721f0211ec8e7216242e422e908283e7228c09341e58862292c00041df8bd217b41a4415392ae0a9c174410d9f720002081d69511d625ba07ac55f0c5a18c44a040f194ee07a45c18a6918722c246f68c3e81a704cc00f40c38c5618a4af440c1976a2ec406a8b9e81331d6c1fe894c81271cfcb49406f816201ba03fc157279901be03782d505a20044599406f83be0b5403f804900de024c128801505a21dbc008836f05061edc3558099036622c49e3884519be0e6a04cc7b7010203c41b981c106a621cc0f282ed01321fbc23c83d7018502a61528e8480ff0b540ef896900fe01bc07896d906da5be412882d100221d54215842107ae31d414480a9133e036c36386c92dbe241c4c293f1164a30a42ce8c9e8153005427a80d32acd01fe4b481df132a033403f937d0002094400a82d505a20044b83407f92d2077c074899480f31ccc81b403f83e6054a018c03116da25ec5b8403180da030200ec03128ca0072018c03f020600c405b93b6807f040c02980318062040c245849100fe00fc0408079015203d426181ab0376191a07ac1032a2201fc04094bb006201e405484910916116401f951f01e9040e081801d803a04340768000821b01fc65a8390803b00c41eb88a300fe00741ed810d03330f5c000410d8812195c525410380fe00741ed803102063c8c08683d705350436204865713f1040e01884e300fe3c8c07280ed053502e61ff896f01fe38ea03fc3d70062008c08680b900fe0e3401f83d1123a301c081849b0896110c068904a82070f44603874b007e122c71d810301fe3fbc281407f81720434018803f0046120c1c683d11c76301c040807f02a703ac05082ea817300fc1e88c0701710436018803f00465194a40949f0b320f446038073074e5254081874b0219040e4aa80a102050436011901a817338a403f4073946210043388673021900c6018945f10d500c609380af007e572a000c0b90062066405c825702a6000401890a91f3616047958035047a02e491a908b23da01cc800423d817200047958359214a052412b4153a0b23e6c0008992817300048098f9b02a60d4485680b90b32000479583770ce604ec34b415f803620bc66a966682a73e6c1ac800106a242b405c82591e56122485390a520260a9482c86730276))))) (q (q (q (ReplayFast.packedGroup 6 0x4141bd80ff0252587a024c03f07b203c4065900f000231541ef809b043e041483b906520e63b0c2c494b3100204443bc8ff91c92419c044886b184e0b0c5008bf90c6a288436f87ef009104164ad80092ac901260fb84971efd00fe1ec809b007e049436383db201e01bc02480db043e08c4057938903de042438d922b00425b542b68ec320ca55ac09f804d077a049c83382112cb60c2a01fc0f107a60004072826d201e1cfc3a580af01d6039c04d87df007e267c485813e81e3524407881b907b204144d380f0820b0424078c3db01360b547f181c30be604140788767067e072cbe584cb13ea3fb40de85a71a522c2461c8be91552056495341cb81e23f8c4fa8fed1fc603c40e18767067e06f420e85f30b4d06f618280d90e4103c63b681c31fc606f4694841d058207cc1a688f501e23c8a0dec1c3039606f41a641cb83863f8c2f981bd11ea049c79181e90b4d06f61ec97b8820b0b4c04d40cb85aa026e0f08619013607843b380cb0d920f642a040cb819623ac04d81e10c0e18540028105026e072c7fa833f024e06f20f0c0051a2a042468a80050bc25d140fa8a2101361db406580850a5a078435e89330b2e0adc91d81bd9fda06f20f0c1e1013507d604d80cb11d6138c44e81e1992a3bba0dcc6c9211e5f52090cf05044e3cca07cc01105ad026e04d83d90001026e002809b0812032c5258fb907a6096204dc4090196163c34f8a4b0da204841e7809a8197005480780ca81b35b5437288f48197032c0378081009200542f983d9271200041ed80af039603643a283012daa2bec5b78b5716662d343ea8b4123b64a74b8340d980de02041ed8049039602bc06580db01b2405441b9703159a13ac22c81270a39036606c806f01020f6400a83db0092072c05780012712032cad78d0701f25d14915931d2daa2becb8340f9802a0f64037808107b601240e580af0002032c328821703c20b0cb83830f15f5032e1ec80af00de0d341ed80cb0102348438c8713116e03e49c480810092005417581cb2c66000480a87032e0d03e61ed8081009200540d681cb22e600040d7901503725c1a065c0af01020f649c4873f002a0f6403783430e96242c3a2804901960c0a04dd08d03ea03e404d81f91f71026e04d8409015e02041e981f927122ccc5ab8acd2e0e2db413685fb0e8a59aa07cc4090dd6423420497cb1eba07d42f980f901023d74846809b2f9623d478e8afa83f3026c2f983d301025a3475b85351e7210241228fe112ea0bf475896c5189e30c4057875f0c3e5b3c87192bf1112089c7e541f5a11a10242f081cb144e5f2c02482371495072e2c796ed0d3e289c2ad89050da2070c4c5809b07b20d2400487130dca5b54605412f86560d8a067c1cb1406285a014c00507b63fb4133899f060a032c0fa86d10d76128478e809b025e033c00482d3161243545548c0f18d200a20fac3db05123a447f68dd10712200c3be880b0f1220043bc83d30002099c0798e4d05123fb4748899f209207d47408219178e09141188b6683eb329464682271f31032e1ed83d304ce036c1a5806f024a02bc9c482d7069a2b4c16382c3263a032c06782451549078e4f285352b05077e207921683131384bea418596ca287c2078b6e818b046c566409b8be6325403782d505a2061404d908d002204340f28b6f07963e0c9e08b41143e03145b6409b830a0b54040806f192a0f3c1ea859701360bf40f28121944e081204dc59700de23ac64a82d505a206141ea810d0c1224bc3b791af0c320f3c7dc8189071e078c0ef9481013605cc7ee86d302d61ab4b758b2502420cbc12041e38ede46bcada41df951a3d9a0c4c76f235e049c00589271ecd0436008810c830b0b44309801105aa18e40c2860f031106ee30c88eb05fe0fe410841b987a638a20cbc18f1b4104be09785e080c319dc030908283270f441eb83fe831317cc002806f01f106165b78005030a2dbc3b58015000600048bd8ad0830b50545b741839d0a105c760416f8a2a57c20b0c5130535050e12793d08283174cad781f48127024c4494091802a23ac368812f028205840a1876522fa05bc000864d0121050e0b081430da204bc0a085d3002a060c04081e283070c6409781830c9a005447586bb1579060e00a800102de45ec3b988f482c31b4409781410286174c00a920d08520204be597c111ea3b0a0a1c6d10012174c00a812f028222d436397c11daa3b0c76b86ff17690506b6c8251028208046c2414183be5b62083cc872db103ee837814120c903d627b818481a30c9c79140cba1063e84768851b200d030e52e8a130a0e296a04bc55d0ad615947e884c4811f551477184f2801b027ca1a80cb011e06240c187e7015e030c0c780230082029408f819728ce025c006938f0012102416f821d07e215642b29497164e5f641868f8c801b0b4c00640978006030a047c0b7015e060c0c4804110ca023c00689970462030c1ec80af001a027c0c7818301a20b4c35d86cd014a10c40b093c106ae025c62d40d1813e50d204bc18f031203fc0ad867b012e06e2047c0c3015e027c1ec83d7020e04aa006c0af013e030c0c48081028650d4001800d0862063c0118041016e0f341eb808f01a207e4080823d0521023e20380f5032d003605280c3013e063c011818303120104264800d25e6) (ReplayFast.packedGroup 6 0x1eb458890291a52313c289817d25a2300a0dfd00b201a1bf480340eba18e432437e90c081cf04c434e835b0cd20afa072c157255a05dc08a8516819f172485a407b816201ec067806f2ac60d2c0578f48819f005c00080cf263a0392067c0cd01ce4c7406740e7801203ac3ef40cf801206fc03786b70d223f5c6e082f7019e3c8a03dc08100f603ac07380af0c8d06fe07380eb010201ec05786470696267a0c5c18b037d08162c68d9a83e307c41c541f98ba607620fbc0050cb107d60e881d5140d07ce0b180b3078507a69e081e483c34aec2b441c7838e074c57e41438812228a04ac01b11760eba028d08520f2168c00080291b6a421c31f85c110d21de43e38f950286036c1da8ec5034e01447fd8f25138653ec83d80950629050e84280291b6a41e42d18001210e18fc2e088690f8e1de40f08f9502863c940288ec5156247ec3648dd080a33e5401490870c7e168c04081a7043e3fec882805129f6081c1288c75221641ea0a1d085005236d483c85a30002421c31f85c110d21de40a18001210a00a4843863f20f23b142598c8d04a241ec04a800d27410786014865683970a6455b8f6c836f2ef42af40ed8e3a17f439240e98d921b0c93440d98f023c8a024c0170001008625081e1093d005e05880490012005c20480ed0cce132c024806f07b200849288c5f0d9a33d2010c42b07b201bc02480ed0812005c45280210ec61adc348812701b2190415086e31e4607a463440d9881203b400b8667085601243488e07024e1a048e187f30fae1fdc3f084cb08420f5c00a861d00c22c240e58c3d15520acc12a8efa80430c1406c87252ab220ba00bc42b002a313c07480ed009201bc215801700421d7c0048aaf18762c3c0db811902aa59ea0dbc009024e2ec455789bf18762c3c4ad811904723c8c624896b03ce0b1440f4017802e0122076c42b01da01bc60a40ed80de03b454f40ef85e64dd2076c049001201243b183d900de03bc67a86890d1e03b43538691024e2a840db82a100d204ec1a1842b03ea14440f941f595fe2c04162881f1a6906de39180d91e4503be07790b900921d8c03783d90d9233d2077c0490ec601bc1ec84d303e633d2076c04900de03b407784d3036e07ce0378691181d03be024806f01da06dc34886c90012049c74d40e980921a4400bc76300de0f6400b404980de0f642158409015e0d3402480e901de1d54b6c813f07da21aa0f7cf0f1761078626f94bc83b7313c269889883af139cb9483e50a0e2b5a0e5cc2b26ae075a0e1cfa521960ac479a41bd849e02c4b5041bb80822f220dcd48f2d1e0a52016c119005906c632085b309fd04360d8876f021a49b4093410d8d8e04343688de1032f0034b0f418b82ce1dd2086c3d70316024403786d1192a0b4416a810d0317062c0cb80290d8e1b44168815d07ae51fc19c809283631b1c435419783161dbc90186c70da20b4421391b504de126c03e418ba2ca1dbc90182d50b26008c64a80290d8e17241eb800d022e083c5ba81e4825f0cbc9f041299dee3c12092c8c11d4904261318f0a81e33a241528eda81a30cdc39240cf92560a82042d39503c901f60828c3b010a2c2403e8085024e29340828aa9019e30f407880d117b2042416a861902263c8c1688311024a104403692570e922f92092c749169d04260688bd900fa02140938a4d020a2aa461e81131e460c9c70389dc81a301f45268085024e2aa409282d50212049c59a800b01a104960938aa905aa4cfc084800b0a422d3a084c081187a01b40658eff1d8503c603e8085024e29340828aa9019e30f409282d501e22f6499f81290212032c5c040f19552049c16a8411025e049c5548109170201b492b80f0824b04943c8810917fa3c8a092c12f178501f65268c3d082204140428305024a0ccc197807d031629a48f18bc2831730f40828085149a0c140928333065e01f43c88c3e80fb2c8c56d91cb0bf201f40ed4125824e2c241688c3d155210440c58be502621e3c092418b860a30f4208875d1552044c2548be91552044c14582d501963c8486a8b7a825310449a288570f420b443d38be5022604c445f812585aa2d3a042c97d010a0492046c79503bd021604282d516cd0216554821f00da02140464105809e30fc082897d020a1dbc1608c2b187a2aa408281250ede0b045d585f9018e07343ab80bf2eea221c3c980e305aa3e2a092c2d505a20044511410596122aa408981048213044c5914105824e0b547c588c281e30b4416a8a3d01962d2203ed2cf25a20ecc03e8b14819701b446140c185aa25f4168809b81f22dba038c15703920c74098828b115e2fec394872b0e5e01fa024c0c115b500a60028028807f4b3c96e83428053012480783cf005200fc04d86c70212032c118403f80920f3c1ec803f01e20b740f24049805200fc47580f1038606c402481e500e21c6c17f87372fc20eea024c04901e200fc01481e500e206ec065c3d901e200fc0f2802906160bfc33886c91fc9012604d89ab00530f6400083d3007e03c45258049201e0f6420180292af2267c3998c2718c100a601f8049201e062c01f83db0092403c1ec809b019608c416986d1236a125c0cb8028819700fc024900f01e501261ed80f1007e079401f900f0092014c4354049807e03c41ec80cb201e000462a804910d6)) (q (ReplayFast.packedGroup 6 0x5b2c3fb87fb0f421eb4003840b002a012403796c5154e02c40578eb1160e0c840f14007802a012400b800701623ac2003c023000e0944057806f005203ba003c06f0092005c01180af21c6005453c96c5154e073cb6587fb0f5a1fdc3d08c3b022a01dc62195f102ee142c0cd81551892007c955812d09960f4400380608047005c00a804900de5b1455381cf2d961fd43e9825103de0054024806f2d8a3f141918251005202bc12e823321a1005e0378049002e008c4ce88dd137e0c148e180af0fee1fec48087a10f5a078a00bc0cd00f6005cab080db0eba01bc0998afd01622e7c0138507020e304a013c02700de2a7c57e8a750a7235140a6402780de02840558a9f099610d426986a52c02303c01380e48267036c8e187fb10b61d740378029016204cc56d81b111ca578c5d78bb507820be4371803f2ab106c605080ab0162132c6eb8e0711f206c2099c0b10266041e17c862d00de00a49688343020d04ce06d91c30ff6216c014801703a22c34537938d1612071493187750266341caf99623123904ce06d81c5014202ac058813309be01bc01483e30dca0d0c9ba4133872629bc8e187f7107a1e840eb8b0b02661b04257810f08660b2a0ebc0cd002e0f141d280950055071605080ab099607142b341d1a3861fec3d687f70f42012419085fb03c62ab20e2c6a50363009cb0080e5874a2f1206dc06f155e305405880af039e372c5d88b0f21c61fec3f987ad0fd2036c6248159082605da06dc3df0092036c20a882d109e2ec403780af21c62c3c60a8aaf039e005c27392d317ba4b44600933b01c905f664385e91b8505b60eb8b8907ca2e1207ec0fd032d059e17b80610251058603d882a80b3016403d93d081f703ec752415780721bf423d81f0819707e401640c18c7e00b2051c2e920920ac48f24057800a015c8d395b9000a015c8d3801511d61f6202bc6c7000a000c05180572ed9026e04d8a56817700148bd409b813600043b58005002a02ec8be8ac4817707e45b88ab300da026ca0a8991162630fc08a93af013b132cbea409b881207e45b8841f186a02fca188ab28117073454f4077899e4a22016c08b162200b46278077182e470c3fd885b017630f4558824902f9022e0168c4f00ee02ec61e851103b62ac203bc0c1162202ec61e8171023601bc52a80bb05aa2ac409380cb16dd00b601680bb187a026c04e8b1100ee305c037833d065e0b4452a82f718a6300c9d48bee80ef2ac40168305017630f403b808b09c2311203bc02d060a026c04e8b1103920d843fa887f0fee1f84128876d005202ec61e89c30472022c6258c450d4a055c62987fd0dc64d4c0f381a9035606c403b4157962202ec61e875b0a2a081c14186850e0e1c2c024819d0566176452a9431192e27da04ec305017630f419d8ab102ae305a04dc02d060a02ec61e809b182e0274558815781160a4c622409d962200b404d8c17005202ec61e89c3069a0d0c11c8c4b0ffa05b4967813b03ce02744b5409b85a20b5404d402d82c2055c58880bb187a2ac40048c530d9200340164161817630f455881571622002462980c1182e0c7ca009435189d055e01480bb187a05c408d8157063a0cac1888c1718a6300c5e7920d189e2ac4364812709a63cba0abc0bb187a046c0b88ffe8177059c588816103a202ec1958c5300521d2205dc1c50176055c0b3972520e107460e280bb02ae059cb928b1118060c4483841c5838a074405d81671622055c55897252af23a320e8c0bb1896059c588830502ae313c37d87a50fd2071452a972502c20cf41978c5318063e843ac8309054e46fa0e2c06f02c105f60048c5282cf03040b0c16702ae313c05d8c4b18a614140b08c17138640a405280b701662ecc19192b3249a292c2658ab109a2311447886a51176350c263416782ae313c60b87610176312c0048b112e4a05643588f7d1766300c348861901a1058660b8157189e02ec62580af162202c42fd8bb282af138ca9e8c951562305c0ab817d18a5055e2718c951146270c348841d026e3784014872504f2272c1ba86e10dbe07fc697894b05ad02ee05d8c530dc600a413c40bb82ae02ec60b817d156102eebb780ba82af54f405dc15701b6079405d8c531386055c627816106ba4b4458887a7180502ee4e1815702c200040b38c17038a0cf4904815701b610c405d8ab082cf059c0e8831f18a507460b38305038b1b8c42841679386055c62781612b2a059c0e28c5307824dfc22095b2838b059c0ab8c4f03aa1d845fd87fb10b6270c0b0934506ba2c420b3c157189e07543b08bfb0ff61e4ca128c3282c3036c0b38a4a82af295400b806f182e05846298d2102ad058652a8ab1009202bc103415780de305c0ab80af063a2c420abc06f182e313c0578b11156207443b08bfb0ff61eb43fb87a103c6012205dcbb3189e2c440e289c30176059c0b089a918a61e3437191e1064e044c0bb885102ae595a0b3c0db081258841e093b102ce38649bf86e30fa211040f040bb817606740d080bd17be18d4108840928e508460e2816118a6302419381130f1e05dc5b787a9059e1f94bd38bee82fb081c3ad86f306be3c0c0248a55289605f405f8c32840f073c3ad86f306be3c0c5fd87fb0f5a1fdc3d08b1102de30f40a181e3189d05f60e7875b0de60d7c7818bfb0ff6) (q (ReplayFast.packedGroup 6 0x3b540178fa500aa431c03a8f0101220ac4155839b00ae432c83a8673027642f42cc869717ce116485a88ad246a03dc8498093023a011c025900b058627c492582df105d024e0018fa51e6a0ac486582ab20ea0e6c09d90c300ae05c41eb80012faa062a048c0371e6a3b540a490bd00af3e9479a82b10d92432a02acf350d8e024201bc39b034e402c0408037217a087c02a81612126070c125949f2d2e42d415a820880ab020410f8054806f22d4040821f1e6a3e9401b880b0f8a015c0ca40379e6a3e9401b946501230ac4865405b859e095a02acfa51e6a421c02a944900af0aac83a825101e501560c69086806f421c79a8037230a432c36290c71b6a0e1a01dc2f1055a03fc8d5907480330064b5d4005807e437a001c1f90102000c0ec86d102ba00ec0ec81f9245e263c1688005007607e40ec92e30c06016c488821d04c248bc16181410002015c1518259048623346ce81da800b001410081d8800b00ec0fc81d9245e0b0c0a081fd00021b1c02b80050122024c52982a3186a041c60c8be10ee25a7c05f81c705720adc06e403b83b200ec08681f900760c042a48773000207643638057000a0dac18181f70176276411c82a305d2026c1e8805511ae06fc70586fd04423b5204dc1f90472076436382e92de635d423a8181047a12840b9827901f900eebdb800103b207e401d82390d9a02ea01dc05701360764363800505d2235c0df86fd007506060ec86c703f20034250830c813730646288761013505566978dae829706f402941398b4a08d2063c00d1fba0742061c57b027207ea050c0811da101fe3638d752de611d4174407b807e00242768041094101de01f8ce480df00fc024c0290e4900fe364868f0d225f640048691024e018403f882f0d2205543488315001200fc0a5868f0d1207bc014807f0ec61c8c09d830500d2064461e8bd90e961d7c5fd87f30fae01bc03d80a103364a6c9ab81fd04661b242a281a903565e0c166804900e201da037c6910d1e1a240f7802900fe1d8c3918305032201a45ec8c3d017a031ca26403f8d1e1a240f7802900fe1d8c0378723060a1a4418a8069032230f45ec861d00121bccb7a8c3b030200fc4d8807a807f0c1428392c7255e4be43fd87f30af620943eb89b1018602849af93570766268c128803e83031a440aac315181d01be3488315181e098c03786910d121a3c0348191187a2f640f7800903924b1c3fd87f30f5a1f5c0c080a126ae08cc09382111e4605ec92d813b02aa5e0c024418184c601bc34886890d1e064461e92c70ff61d7c0f791d503020a6a131c69100122c22037c6910d121a3c0c88c3d00d22f640f78315001201bc03d8aff162a074c183875f0c66103c131942d163d098e909853a80df1a4418a86890d1e01a40c88c3d17b207bc004831d064e2fdc0378c1b05f6103ca168c3b2426260a03fc07f0fd21fcc37287110d220c54004805702960acc61e8307258901fe37186e50e221b5434883150012049c15983071e460c4403f831705a63fc41318ec2862f595454d431580ae01f2159c12705650c4654e811315f10c1e183831d15f101fe03f93cf16390c3e2cc848f0d2d0c36040826c8617003409340558b260152184c0292b45022e0e9808a859306ac1644303800a26ea180c00511650a6610f82988223089408842ff8462091a17ec24700010bee03e8ba085f33144208810684ef486c57e424f85ee00b41248f370d0a093a0a7c18f029d070613b81c085e710444bb976a826700b47bd813285d721e409642df8c6a599a0ddd7e303750a161428f3285bb091454182dd2176408c80242dd848a2b846f485a51d52052478d42db97c62bc457542cb8da21b244f442c788124ff4b83429781fe0c0a14ac295052e006c9bc42c584965a5a160c0ff032d0afe363822b190a0a0215bcab316e201b408342859e120002084c28505b60422159caa117ee3c8a0cac075032908ee8a08eba83e708ec8434007800e2e8a04dc0070135062e003818a802b00540f94243800e090a0fac00703e90a8e0038ac483d3001c0f4412f800e04ba082c0070209021600380848543001c16e4185800e061203ec00700f903d600380f4829f001c0a740c3800e030a0f2c00703c902e600a80b880e70054039429b800e2ad214cc00705f90a4600382a280a7001c0294283800e12aa079c00701e509e6003884a84ef001c1db426d800e0a42132c01511c1098e0038f8a84bb001c62a414b800e052a12cc0071591038600380e0849f001c620411f802a047a0b5c01502d5092e00384f68493001c7724247800e3ee2120c0071ec108f600385508473001c5684237802a15a210ec00729bd086600389f88423001c5c141a3800e068a103c0072f8107fe00a894a83e3001cb5041ef802a24720f3c0071449078e003918a83c3001cabc41db800e3dd20ebc0071495074600393a0810f001c04341c5802a23ca0d8c0070861066e0038a0880570054015414d800e2832099c007149904b60038a40820f001c52b40e5800e287a06dc007140d03360038a2c8163001c52840af800e28e2055c007149d02860038a5880f7001c5094077800e28f2037c007148501260038a3e804f001c5244023800e283a00fc0071421005e0038a44802b23ac003c015005a52440378049002a005c55396c5039e) (ReplayFast.packedGroup 6 0x41c016841123861fec3c980df020e00b42088c190cce2acc0a391c30ff61e4c0ae8085180a14ccba980e1033a0b4c1268bf0810b306401681070a66470c3fd8793010a09ec5f0415d820e00b420882b702a1055e1e0809282a300b484d810680cb31440838001056e01b416a82d318322fc48e186670fee134c6ca87e500ca0f5c8fd4065826201941c084a10d8e0b7457081fd0f5e50720a0c1cf06d21fdc3d08151281d034e0048ab302823064a9e8c3f005a034c1498c4681a7046426780d282830024bb18029006e0b5416880f902810106014804106e609a40ae834702ae1b442d8804100420b040918f1302c9057601482bf0015055e140827f202e1d140da8296826700a401b8001005a18fc7d1803b0d923932001c0030265055600182ea829f000c12740078006001a0a0c00319f100b6001802c8257000c0db411d800607a2082c003020901f6001807c822f000c61e408580060212081c003030904060018b6e81fb000c5d940f780060a42079c00304b903be0018f4481d7000c48240c18006091a053c0031075026e00181d680b3000c54b40278006009a02bc00315d90086006817303e200340cb82410082547c0b9830b091a125422c802900ae1b2436380a7006e026c7bc901f00b20f34060816b046200840b68c95083a055416b405980b20002060c5bb032e05ccb4783ae814f1b1c014830b092a3be402b8fcd00660e1c4008779014e03047cb9091044e3b1a067c2452892407c1118ffa81833f7c7cb40a78d92125409586c7091a116406780a7203e42cc0608fa2819f1b2424a812b091a11643638e971d9a084c060c351048a458460f40a795aa334c7ce409b843e16e412240598006030202ac05900aa3e8c01d8e4c80ab000c1eb80010052015202cc00300520f5c1e880010136015c05380eb019e016412e40eb8006079409b80ba814f000c01b80c101d50166053809b07a20f5c02180590202356c2458103005615741d2923a80b30f5c1e880cf0136000402c855f0325016600180591fca0a6417f40cf8a8628dc2a0409b87ae026c02183d122c6126c06783ad133d033e00180430136458c1eb8219000102ee001824881470ac402d409b800611e41eb8001071a30f4726807987b601d631f803680c73b5c37e8ed080930124014800901de1d8c16880ed133d01260f0804880b7018c8648075133e21ac02d80790c0a27a203cc003005200dc7d38b6f0c7e00041e68fed19da094419687b70576286427f849f21422dea02dcfa710d6267c03a805b2111018e03a9089133e21ac7d3806300b7087c02d8de280c71b440148fa710d6267c03a90891e6e42fc946809b1dae052403194d1065a01e4355409ba51a4224171900d19ae20043bc809b000613bc7f881ca813742fc84a8d9f0942114c85b406380ea4a3485f8fa7133e3a448448f3700ca0524a139449100e028c42180631402425491090b680eb01d479b899f1f4e0f5c1e8809b0176403406786d101bb0b4c19c947e80b700a4128832d0d560b9c02d40cf800622d476b8c670da2425435490bf045a2a8c85b40bb800600044cf822b0b62018c39986d12faa0b1c10b409b8006000445a821f01461b447f097d508f20864b7a40758332000c01480370182432202ac0c1006d002e01f805500ea279c00180550052002c2cd8245026e0f5c17e400b80ea0154010826106820cf405a80a7066e09442c9800a80eb0084a93405586820084093833700aa026c4cf405580420d0405a916304c20cf4053833704a2049c005c02900aa1bcc6b4828901020b5c35381c5059a46dc8128087001601d2043c2e91aea0e2404388070aaa36b204dc2c305290086001806f010201ec19e834104ce098401f8345006e0b5c05a81e501760014010875307ae243417e4021807e1164379825100425aa401d8da31f0e00cc04d40bb807e1b4410784ec80f7138c09b807a804300844cf409b8bba021a049c003036102460ee93be8113000c0f240878b0a46441c540759e4a3c7c2c28383231e383201ed16500521b1401e803b1f4e01d401b927b006e3a5c7ca82731f0d01d6128814f2db100f601d800300521b141418a530e4a45940008fa71f2a3e8401682f908f6138c61f403b8d9200ec30286e7007a00a40068057024e547c03a403b805200dc3648041001a015c3a981272a3e00ec03ac4592892368a01dc2c10d92368c82e803905060b2c1538157205500e6044837b053e418a01bcfa5007200dc02a84930076432a02ac05521961b2401c405580aa3b5401b803d25e60bc201cc0551daa42f401c908700ea05848494075a17a00e48438037019e42f425280551daa22d48638fa500ea00dc302805711b100e601c90cb1f4a015476a8037010251ac10f90b500ae0b9201ccfa50072015476a8475010e402c04088b5043e431c2d28328810f00dc02a95111da9015604380651e0200dc02a805703e5021e01b8057000601548438fa52a6a202c3e286c71ad2432c45e8463043e0bc480590e71209015e006804104a2078404396d880ab00dca4090cb1f4a003408b82ee806f00dc86380551f4900de79a803721960ac47d24037806e16fc7808fa5008e00dc8438f351daa378c128839b0122129c1208171040a015a048cf35006e3b540178047210e55ec80540578d9242f2023cf35006e)))) (q (q (ReplayFast.packedGroup 6 0xec02a803724fa0f34011402b804200a401b803b24fa03d43928064804f00a401380370d8a00ec93e4027829600f41e69165006e1b1401d802380923e847ca8fa71f3211ec0199568802f0694024804f002e008c16b91b5043e1c3401397d5286a09bc1eb82f70251009e00b81a5004646d402782d7043e59d4368809711aa13848128027034e07c47f786b30a7e01440528e4c804f005c0d28023236a1c3404b830909c2013c16b88d50da21aacb3a80190462009c94e806904fa0834015844712220fca015c145005607040a78000804f1db44eb853f0265008e0d280490eda013c00b80191fe20b0c1699049040e02dc13080b5068e25fc14790170046025c27197910619008e02797d51dde107407740178d8e005c02786c9009250d40d2802305860b4c12280612b6a04a2011c2d71f86087c0b340178d922eda00ac02d002a012405b80cc802b001c00b80230822132c84d8007114a14cc00a80090061008e2998049016e375a00bc533009202dc7034007800e01ec92f80a0800f008c0968017000e2d5c040843d137a3b42011c07b0996008c9cd82d6804701ec0038434802f02840038029001202340118077002e0554013875d00de0c1407084a8811b0234004807b0142001c0248155173e01bc2658337012600b40378305007e1d7457e8bf509521b7408780d309e1024e2738a7512e2303c0378305005a481442a91e104ed01ee0038155000e01ec037800914ea02840498afd0a0e14dc0ac830510aa47846a2817a812701ec046c02900ee304a03dc00700f602845ab89bd025a00b421e915a80f72d5c046807b15fa001c0aa809302c60474044800101ee4bac42f904c8127028409681d5014e001c0aa853d10b2455c07180bd17a901ee096800702aa019400381a30142029c29e885922ae038c05e800102ae024c0ce80a7034614f442987e902e22f5431a80f7015a303c968807b17ea363c9cc86db050d02b60b880a7138e02b2050cc15000f001c5ab808d887a04b2003c049173e001c05b8afc800f00b400c80650eae04b4045899b01f20dc404685850bea028428685151826303c1c18d29066220040038c0d1822187c0ef92a1072a1e2c43088230d36386c1be83b3259e2fd2046c01900ca1d5c096808b011a303420e8d291146304c60786d902b21a0a07cc0f92faa0f5c0408ec481f3020476884e300320194607851515fa012405b8b9e81c3044c06d40b3854a3b7a015c0b3005503664898a8f01b1037e0248b32817f0b54168804901f22cca033c0bf0c3e1d7c0e9834f0ff61fcc3fc8793104a220c0ef83eb2eea019c2d185f70bea155c2e286d710d20d6c3bc869b073d034e219849a819300fc8d1409f8c42211c4688225113501ee22080c9036613ea038c33d00dd013ebb7810526fa3254364804f07ae3fb2027c09f024d006603780190c32012400c8071009e0f5438d833f2f2101c603d8baa80330cfc03d8127003200fcbb689f1133d006603d89f5007e5db437086df0032001409b81ff116a4a341364019807e1d9c19f87fd2eda1b94027853f09c21b4409b841d00e20eac00c831a80e3166c132404faf96138c0c4833f024e04dc0148767009e00fc38e8f8f2049013e09b802900de01c4130833f286606b4027803f190a45cc5ec8037022e094409386f30016087c0948ced04222a8415893e710f63e52038c029067e01c205dc7d1046e1ce2056c11b06cd029609c8de8813b012403a80fc812f1b448878054805702940154049805200dc02480650bf200b2038c03f0ece0d62024c00904a200fc02482f7001209440148071006e00fc1208f05133e061c12a815b1e3e5354173876902f901c600480210092049a032cab300ca2ed408a8c19012e132c0088c51020e00b406f893b2e823cfc61a4065820e00b408a8c1911561fec3c9807117c2019405d954e80cb00446288065005a041c08a8c1900e22f8404e82d317e204c445587f3039a0d3c05e8365002203846284071813a0b4c5f88115183200446288107005a034c5898cf100e230d49ca8c04813b2dc408a8c1900223144083802d013a102405682ec813b0044628809d012d045604b84cb0022325462840e182b234a462640df8022034c62840ad8226019204bc0df180a025c05680e100223144069920d16260cbc08980c71d0903860088c5103c604bc90640df815a25a40568097020e07341688bf10f460b6404b801118a22fc4145966d188e13840dc8ee0815b025c08381cd002231440168c190ebe4ebc6fd8141188e037c20484dd2fa9025e04b8c19015a0ada06fcc3f022a0192056c02d0ebe004462882d317e204c44db961302322c4ca9e8c3e80cb034c589401180ca004404bc2d5056d0046559802d0eba041c20880110996025a008cab3005a1d7408384110022025e17981a1263d004655980ad0d4a01943b78533020e00b420882d516e20b445f8897917c2037c0008089002205e408e83ef01ae4bec1e080970de2190206fcab316e200b4083841100ca0b445f8897917c214cc042d29d011101960328c19020e00b4208815080cb00b408381d5082230648e187fb0f264d1c5f08533023a041c0ea8085156600b42088c190cce05248e187fb0f5a14cc3c980e1033a037c15b934717c23654265820d00ca029408f40df962623d40bb40859832) (q (ReplayFast.packedGroup 6 0x2bec8f682ab0a5d003e00480150d8e0084007801d0016082c8da803b009203ec1558f2f1e4a44dc094403b8d92005600e803b007a013c00a886b0046002c03f8056809f002401ec03b0052003c135801d043e08ac1608d690092002c0848a8f055e07ec7618f230f7a1f0c15887c710124064a13804b04061f2c15a803d009d00ee00e800b00762bec15689e8807700240148049001e0074005821f041608c4106803b0376031a01dc03d007500c607e80cd17222e7c54488ab0fc60af2007c01d001600c4029800f00b21b1c435802300fe002202cc031003a014c007801880a700c400e80530d8e2d5402bc0490016015c156908905d2512202bc04900160492029c031003a016407f802119b6015c0294059809200c400e800b021221ac06795230036129a02bc00b1d4e0022029c00b1dd20022018c01d006211640078c83001608c436382d30079003e22c8a010586346c02980d901fe4bcc007823a80a701bc7514031858200c2027c0490d8a00eea2482ae8063012410f801d289200c41558f2480630124752401d803a063cb54801d8076012400e86c7006219cc00581090d860114b4b94850bfa2adc00d886d13a620dc12280cf0a5e0cd406240458586006201dc01d0d8e00c4339800b046227c4a9b82e70d8e002c11884a700360b0c50080490ce61b0c41788ad20723354041852f05ee50d404240318d920072015c32f017d0076024800b1ba241240518de30242087c00580a32092479400ad0e701d5002e00a8021003a002c01c401d8056008400ac00b002a007415583db002618141eb82850061005600a800b1e4a0aac832402b80565a9c029402b801621aa012cfcf2191002e07a800b07ae009401586050026388400080790063032c080402b9fe20b12012c99f00160f5c1e880170542026c000401f851237449468388802b01243028de28017002c07a80490c0a378c704400b84961814004800b05a65a5a005c0f50c0a01246fa4007800e0044016800901b602f400588810fae473c1688a98801700b406d801100161f743c9827a801700b406d8411001200443ae91d10b7e188409e889a800f00b400881f50012001cb6587fb0fe61fe43c987d71106002c06d8411013d002e0088009005a001c0fa96cb0ff2220c3ae800b03fa097c8e8853308220914368808908121b1c00987fb0f5a00a401b808100925b846ba96f30066134c00a8087003e067c18980b080170044016800703ea5b2c3f987d70ff61eb402486210a6600a413a889b04e20674119802501e609a4182800b016e0be4a0f801e804b004400381f5005a5b2c3f987d70c42226c0048667004a132c268825f2b5e0b240d784c70155006612280098032013c0248b330056006400480c102022db40728065159a4d143d3803b1699006600c802b816e037a00cc00916522b3453f8009000e00640728b710202073c962804500ae00c40818b671a5200ac5b54031800e00c469497510766023c5b540318ff2220c00380310201015e53f8009000e00640728b710202073c96287f911061db427188a305c21024018c925125200c45b2404580122ca4072801914fe002403280110202001c0e792c50fe61f5c9058acd03d618843b68929008a138c170810300c62d92022c101039e4b143fd87ad02de2d9a00cc00900322db408080e508222ea200cc0c11b7e00545b6400994fe01140048007020200640f3806f00ae5b2c18287fb0f5a2b343b1802901921e6c5b5405780322db2022c04900de0cf4599403ba67e484c008c03b16820b545ea8057005201141af8049015e2e3c02c8ae52f5e004401f80d11f6e4c2c283807717b5015e02b8059809202dc5c7405795ca01140578bdd00c22f640a184e30eda074c02b8aef258a016401d896112ca0b84549976117ae018e03392ae80c3011405781d300ae2bbc96287fb0f5a016408d851502fd0166032805780322f72028c5a106b500c60338030808b00ec0658b408077087c01d403d884e46d406c403b80762a4c5a0806d015d00ee01e804500761dbc040833b16820dac1688051048a1b1c82496a9134901460408215053a05cc0c1404580a200f4022808100ae3b0c0308e85022605d402c915b01b50186b5480210a55015e040803b1682015c0a68a6b0eba10443b7810d06de018412281ab118e56bc3cf8ae880a300ec4be803c808b011401d832f0676013c028406195ce0e12028caeb17a600ec0408a950226230c16893cb17a20a2c7604045807648344be808100e20b6a01ec049171d00ee0578b41007601b4549403b80762f7400c8be1000e074c016803d15ca55143fd879303be2f5c694841d17b600ac4518bd8807b00ec5ee801917c20204014803701d2018a01dc02d000e00ec5ec803d2b8e1044057403d800e00ec5ec8ae50012470c3fd80af17c2216c28792048077001c057803b118a0054572403b800e02bc20880d5005222942838be1068a2f6a018c61f104100aeaa287fb0fe21eb419285150db202644a9846d18ed004e363802b10d600c435d86cd0da200ac06e86d10056164c095821b0026042c0f64031933e00ae015859322ca356c022948107ae0f44bea80010172026a015c02b0b5e3cf404a8045016e048a015c0490b5e3cf404a8045024654f40798198804f03cc3da4023804e00ac09980210052) (ReplayFast.packedGroup 5 0x340098251007a00ec0138475045e0096019800b003b45a42aa926e8033003436886c7005200dc009803d0b0a087c45a822b003d0036023821f008600ec00c83db006e15ec169800d003a3284434886f0ef21e1c012802b009a01744b3800f0b9200e2012c229004a367c00791b50b92527c4cf40198086087c01e800d003a168ca0e93f10056052c144400d85a600b4021802900ea00046db823100ae16ec56c8019001a09840b44047804600e402583db008e0b4c36486cf11da002c07680648097010c0118039043e00f42b6828927e25fa4abd85530b462004012801d10624e6442f84a30876003a006c00d032e0254093401f821200e4015801f004a1ba4405804b02923732003c26b000d002e005927c80230214008405784d627b202accd50021014e31b8010809f4bec008404380163e8a020c00b1a0500f60058f948077002c7cf403980163c1201ac00b1f4100ae0058e96804f002c7d3402580163dda00ec00b1f2d006611f8010802f002c7cc401581ae0042007cf9d0017005400b8049003a0084007800b040e269200bc01d0042005c0078038802f005c00e802100460054007800b134a089c00c8025016e09840138c9502e602149714027802a098405b8021004a003c00589a5044e0064093817300824b8a012c00f0016054a00ec017003a1b1c007800b004a307c11380a8802f002400ac015043e005c0108049001e378c6d14015802a0096007899f0d8e388200bc0150026005c0108019801e009200bc013002a003c7104015802a003c00b80210071005e00a800f027d00560058049043e003c00a801700423bc40108049001e467c3e188092966368a00bc0150092087c00c804900160424a8e87c31012003ca598e08802b16fc00a802100a900560148015013a066200ac3d104c20f5c2df8029002a0a94142802c802b012410f800f0016009c00b8e871dba005401a80c2804f003c01b902b20ae017c00040199bc6006200ec00f133d0066007800b01e1005e007800b1d1d0056007800b01663a2a007c019002a003c0098055002e02fa00dc36d06d600ac1d1401985aa005600a800f0026007200bc00f002e004c00d8018802f025c3398135115a1664021910d0026005c02286c307ae0f4404485fd017601ca00ec04505ad005600a800f0026002c11882c30092280404b82c1003a19cc25394852abe006c1e8824101220f5c7f28253004d006e253801b058652140148269051a0bd4b33882e803b003c0098054802b003c009800b046201544f882c3002619cc2cc80150276129c0af8696802b00fc187400f80160074024801500421b1c007821f048a))) (q (ReplayFast.packedGroup 3 0x11b41548029006e15ec02480fd00ea00f414493c9173e033401881112135000e0018021000e1b1c0014007801a002401d8043007200b4040802b005200bc0a480750002001c1eb803c800f000c01f800d08ee0c3426d84d90d1614cc00384a3011201540088015009e014c417825b0de100263648003801a00a401b82510012004c01e80270006008c01d847501020092004c003004600a401b800500160192001c029006e016c12880390012004c36888b5007a0a249468ebf209200740a486fd09b614cc250807d181e000c4524009801a267c435804500120b5c00d8244801b0064363800c803300640118029006e) (q (ReplayFast.packedGroup 2 0xc0038029006e012407e8b9f019a022c54496cb0fee1fcc3f28003009200a407e804300ea00044a380cd128615ec31d863d0082087c1698b9101ce002401e83c9002e001401a85db00ca1bdc0288556801304c4004806b21350026abd87af27e1001e021802305a61b2404b800300b600e44cf91b5001e) (ReplayFast.packedGroup 1 0x305aa0004001c049010200ac00182068003000c10f800100261b1c115822f1d221b44063801e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35613 : (runProg 6 (evenMask 217) (s35613,get4 s35613 0) p35613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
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
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h92 h100 h102 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R (R Z7313 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z926,Z4726,Z926,Z926⟩,⟨Z2025,(R (R Z5668 u36 36) u100 100),Z2025,Z2025⟩,⟨(R Z2778 u38 38),(R Z6555 u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z190 u100 100),Z3826,(R (R Z7526 u24 24) u88 88),(R Z190 u100 100)⟩,⟨(R Z1177 u88 88),(R Z4930 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,Z5865,Z2156,Z2156⟩,⟨Z2965,Z6712,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4150 u36 36) u100 100),Z7722,(R u65 Z441 65)⟩,⟨Z1497,Z5143,Z1497,Z1497⟩,⟨Z2347,(R Z6176 u82 82),Z2347,Z2347⟩,⟨Z3196,Z6881,Z3196,Z3196⟩⟩,⟨⟨(R Z697 u6 6),Z4466,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1712,Z5297,Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R (R Z7184 u82 82) u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,Z7380,(R u65 Z28 65)⟩,⟨Z973,Z4776,Z973,Z973⟩,⟨(R u102 Z2060 102),Z5734,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z2815 63),Z6594,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3880,(R (R Z7545 u24 24) u88 88),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u26 Z1294 26),(R Z5005 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2188 u110 110),Z5978,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6759 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z503,Z4206,Z7768,Z503⟩,⟨Z1514,Z5175,Z1514,Z1514⟩,⟨Z2401,(R Z6212 u82 82),Z2401,Z2401⟩,⟨(R Z3226 u110 110),(R (R Z7082 u24 24) u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z735 15),Z4530,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,Z5366,Z1791,Z1791⟩,⟨(R u49 Z2596 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3434,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3726,(R (R Z7410 u24 24) u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1053,(R (R Z4849 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2110,(R (R Z5774 u36 36) u100 100),Z2110,Z2110⟩,⟨Z2876,Z6631,Z2876,Z2876⟩⟩,⟨⟨(R u15 Z315 15),Z4018,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u15 Z315 15)⟩,⟨(R Z1366 u28 28),(R Z5046 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2236,Z6019,Z2236,Z2236⟩,⟨(R u124 Z3109 124),(R (R Z6793 u24 24) u88 88),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4270,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1546,(R (R Z5212 u36 36) u100 100),Z1546,Z1546⟩,⟨(R Z2501 u110 110),Z6264,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u127 Z3251 127),Z7102,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4576 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),Z5399,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6428,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3491,(R (R Z7244 u82 82) u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R (R Z7499 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u70 Z1110 70),Z4894,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2140,Z5828,Z2140,Z2140⟩,⟨(R u49 Z2920 49),Z6663,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4096 u76 76),Z7626,(R (R Z377 u6 6) u24 24)⟩,⟨Z1468,Z5084,Z1468,Z1468⟩,⟨(R u124 Z2274 124),Z6135,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3152 127),Z6813,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4329 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5265,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2529 113),Z6315,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),Z7147,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4660,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1978,(R (R Z5472 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2727 113),Z6516,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3566,(R (R Z7283 u82 82) u110 110),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R (R Z7317 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z941,(R Z4744 u76 76),Z941,Z941⟩,⟨Z2030,Z5683,Z2030,Z2030⟩,⟨(R u102 Z2789 102),Z6566,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z194,Z3832,(R (R Z7530 u24 24) u88 88),Z194⟩,⟨Z1235,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1235,Z1235⟩,⟨Z2170,Z5934,Z2170,Z2170⟩,⟨(R u124 Z2992 124),Z6738,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4166,(R Z7727 u110 110),(R u65 Z450 65)⟩,⟨Z1502,(R (R Z5150 u36 36) u100 100),Z1502,Z1502⟩,⟨Z2354,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2354,Z2354⟩,⟨Z3201,(R Z7042 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u70 Z708 70),Z4482,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1736 u36 36),Z5306,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2549 49),(R (R Z6374 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,(R Z7192 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,Z7396,(R u65 Z32 65)⟩,⟨(R u92 Z1004 92),Z4787,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u102 Z2070 102),Z5751,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2840 127),Z6603,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z284 70),Z3951,(R (R Z7549 u24 24) u88 88),(R u70 Z284 70)⟩,⟨(R u26 Z1298 26),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2203,Z5994,Z2203,Z2203⟩,⟨(R u127 Z3056 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4215 u36 36) u100 100),Z7826,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1518 26),Z5186,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6220 u82 82) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4550,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),(R (R Z5374 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2610 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,(R Z7216 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R Z7440 u110 110),(R u1 Z90 1)⟩,⟨Z1071,Z4856,Z1071,Z1071⟩,⟨Z2116,(R (R Z5779 u36 36) u100 100),Z2116,Z2116⟩,⟨Z2886,(R Z6638 u110 110),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z331 79),Z4030,(R (R Z7565 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R u92 Z1375 92),(R Z5053 u76 76),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2241,(R Z6102 u82 82),Z2241,Z2241⟩,⟨(R u124 (R u92 Z3113 92) 124),(R (R Z6798 u24 24) u88 88),(R u124 (R u92 Z3113 92) 124),(R u124 (R u92 Z3113 92) 124)⟩⟩,⟨⟨Z580,(R (R Z4276 u36 36) u100 100),Z580,Z580⟩,⟨Z1550,Z5240,Z1550,Z1550⟩,⟨Z2505,Z6276,Z2505,Z2505⟩,⟨(R u127 Z3256 127),Z7118,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4588 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1951 102),Z5408,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6446,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3505,(R Z7252 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z149,Z3793,(R (R Z7514 u24 24) u88 88),Z149⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4905 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2144,Z5839,Z2144,Z2144⟩,⟨(R u49 Z2930 49),(R Z6675 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u70 Z383 70),(R Z4108 u76 76),Z7692,(R u70 Z383 70)⟩,⟨Z1479,Z5096,Z1479,Z1479⟩,⟨Z2300,Z6147,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6836,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4348,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5271 u36 36) u100 100),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2533 113),Z6339,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),Z7157,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4682,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,(R (R Z5610 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u113 Z2739 113),Z6526,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R (R Z7287 u82 82) u110 110),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7346,(R u65 Z20 65)⟩,⟨Z960,(R (R Z4758 u36 36) u100 100),Z960,Z960⟩,⟨Z2050,(R (R Z5711 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2794,Z6572,Z2794,Z2794⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3849,(R (R Z7536 u24 24) u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1274,(R Z4951 u76 76),Z1274,Z1274⟩,⟨Z2177,(R Z5963 u82 82),Z2177,Z2177⟩,⟨(R u124 Z3003 124),Z6747,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u26 Z469 26),Z4174,Z7754,(R u26 Z469 26)⟩,⟨(R u26 Z1506 26),(R (R Z5154 u36 36) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2361,(R Z6196 u82 82),Z2361,Z2361⟩,⟨Z3210,(R Z7047 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R Z720 u110 110),Z4494,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1762 u100 100),(R (R Z5342 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2569 113),(R (R Z6382 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R (R Z7402 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4792,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2081 u100 100),(R (R Z5764 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2849 127),Z6612,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3982,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u26 Z1308 26),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2212,Z6002,Z2212,Z2212⟩,⟨(R u127 Z3063 127),Z6774,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4240,(R Z7845 u110 110),(R u15 Z518 15)⟩,⟨Z1529,Z5197,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6232 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4562 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R (R Z5378 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2624 113),Z6410,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R Z7222 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R Z7479 u110 110),(R u1 Z104 1)⟩,⟨Z1076,(R (R Z4863 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2131,(R (R Z5785 u36 36) u100 100),Z2131,Z2131⟩,⟨Z2897,Z6647,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z341 79),(R Z4050 u76 76),Z7583,(R u79 Z341 79)⟩,⟨(R u124 (R u92 Z1427 92) 124),Z5068,(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩,⟨Z2249,(R (R Z6114 u24 24) u88 88),Z2249,Z2249⟩,⟨(R u124 (R u92 Z3117 92) 124),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u124 (R u92 Z3117 92) 124),(R u124 (R u92 Z3117 92) 124)⟩⟩,⟨⟨(R Z590 u28 28),Z4294,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5254,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z6288,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z7127,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4634,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5439,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u124 Z2688 124),Z6496,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3527,(R Z7264 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3800,(R (R (R Z7518 u24 24) u88 88) u110 110),(R Z164 u36 36)⟩,⟨(R Z1151 u24 24),(R Z4914 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2148,Z5846,Z2148,Z2148⟩,⟨(R u113 Z2946 113),Z6684,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4122,Z7702,(R Z404 u88 88)⟩,⟨Z1483,(R (R Z5117 u36 36) u100 100),Z1483,Z1483⟩,⟨Z2318,Z6158,Z2318,Z2318⟩,⟨Z3175,Z6847,Z3175,Z3175⟩⟩,⟨⟨Z671,(R (R Z4430 u36 36) u100 100),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5276 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R Z7163 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4698,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2007,(R (R Z5616 u36 36) u100 100),Z2007,Z2007⟩,⟨Z2750,Z6539,Z2750,Z2750⟩,⟨Z3613,(R Z7292 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,Z7352,(R u65 Z24 65)⟩,⟨Z966,Z4767,Z966,Z966⟩,⟨(R Z2054 u38 38),(R (R Z5716 u36 36) u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u102 Z2799 102),Z6579,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R (R Z7541 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2184 u110 110),(R (R Z5973 u24 24) u88 88),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3018,(R Z6751 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u26 Z475 26),Z4188,Z7762,(R u26 Z475 26)⟩,⟨Z1510,Z5168,Z1510,Z1510⟩,⟨(R Z2370 u38 38),(R Z6204 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3218,(R Z7052 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z730 15),Z4510,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),Z5358,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2575 113),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3413,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R (R Z7406 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1027,(R (R Z4803 u36 36) u100 100),Z1027,Z1027⟩,⟨Z2105,(R (R Z5769 u36 36) u100 100),Z2105,Z2105⟩,⟨Z2859,Z6623,Z2859,Z2859⟩⟩,⟨⟨(R u70 Z294 70),Z4002,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u70 Z294 70)⟩,⟨Z1356,(R Z5038 u76 76),Z1356,Z1356⟩,⟨Z2224,Z6011,Z2224,Z2224⟩,⟨(R u124 Z3105 124),(R (R Z6779 u24 24) u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4250,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,Z5203,Z1536,Z1536⟩,⟨Z2477,Z6252,Z2477,Z2477⟩,⟨(R u63 Z3247 63),Z7096,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4568 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u38 38),Z5393,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2635 113),Z6415,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,(R Z7226 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R (R Z7494 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1094,Z4876,Z1094,Z1094⟩,⟨Z2136,Z5819,Z2136,Z2136⟩,⟨(R Z2909 u88 88),Z6656,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z349,(R Z4078 u76 76),Z7592,Z349⟩,⟨Z1447,Z5077,Z1447,Z1447⟩,⟨(R (R Z2266 u36 36) u60 60),Z6120,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u63 Z3127 63),Z6807,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4302,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5260,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6298,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z7136,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4646,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 (R u70 Z1966 70) 102),(R (R Z5466 u36 36) u100 100),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R u49 Z2705 49),Z6508,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3538,(R Z7277 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z173,Z3814,(R (R Z7522 u24 24) u88 88),Z173⟩,⟨Z1168,(R Z4920 u76 76),Z1168,Z1168⟩,⟨Z2152,Z5856,Z2152,Z2152⟩,⟨(R u113 Z2955 113),(R Z6696 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4138,Z7715,(R u1 Z426 1)⟩,⟨Z1493,Z5131,Z1493,Z1493⟩,⟨(R Z2342 u110 110),Z6166,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3189,Z6873,Z3189,Z3189⟩⟩,⟨⟨(R Z693 u6 6),Z4444,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5292,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R (R Z6362 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3318,(R Z7175 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z882 26),Z4710,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2015,Z5658,Z2015,Z2015⟩,⟨Z2768,Z6547,Z2768,Z2768⟩,⟨Z3617,(R (R Z7309 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R (R Z7314 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z938,(R Z4733 u76 76),Z938,Z938⟩,⟨Z2027,(R (R Z5669 u36 36) u100 100),Z2027,Z2027⟩,⟨(R Z2779 u38 38),Z6559,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3829,(R (R (R Z7527 u24 24) u88 88) u110 110),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R Z4931 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2164,Z5883,Z2164,Z2164⟩,⟨Z2971,(R Z6731 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4152 u36 36) u100 100),(R Z7723 u110 110),(R u65 Z446 65)⟩,⟨Z1499,Z5144,Z1499,Z1499⟩,⟨Z2349,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2349,Z2349⟩,⟨Z3197,Z6882,Z3197,Z3197⟩⟩,⟨⟨(R u70 Z702 70),Z4470,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5299,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2546 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R Z7186 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,Z7389,(R u65 Z29 65)⟩,⟨Z974,Z4777,Z974,Z974⟩,⟨Z2064,Z5737,Z2064,Z2064⟩,⟨(R u63 Z2826 63),Z6595,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z281 70),Z3881,(R (R Z7546 u24 24) u88 88),(R u70 Z281 70)⟩,⟨(R u26 Z1295 26),(R Z5007 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6760 u82 82) u110 110),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4210,Z7777,(R (R Z506 u76 76) u90 90)⟩,⟨Z1515,Z5177,Z1515,Z1515⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6215 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3227 u110 110),(R (R Z7084 u24 24) u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z736 15),Z4534,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1808,Z5368,Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3437,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3729,Z7412,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1063,Z4852,Z1063,Z1063⟩,⟨Z2112,(R (R Z5775 u36 36) u100 100),Z2112,Z2112⟩,⟨(R Z2881 u24 24),Z6632,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z318 15),Z4022,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u15 Z318 15)⟩,⟨(R u92 Z1369 92),(R Z5047 u76 76),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2237,Z6022,Z2237,Z2237⟩,⟨(R u124 (R u92 Z3110 92) 124),(R (R Z6795 u24 24) u88 88),(R u124 (R u92 Z3110 92) 124),(R u124 (R u92 Z3110 92) 124)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4273 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1547 u90 90),Z5217,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2502 u110 110),Z6268,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u127 Z3253 127),Z7104,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z758,(R (R Z4578 u36 36) u100 100),Z758,Z758⟩,⟨(R u102 Z1906 102),Z5402,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2670 u36 36),Z6432,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3495,(R Z7245 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R (R Z7500 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1111,Z4897,Z1111,Z1111⟩,⟨Z2141,Z5831,Z2141,Z2141⟩,⟨(R u49 Z2921 49),Z6667,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4098 u76 76),(R Z7629 u110 110),(R Z378 u24 24)⟩,⟨Z1470,Z5087,Z1470,Z1470⟩,⟨(R u124 Z2280 124),Z6139,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u127 Z3153 127),Z6816,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4330 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1628 u24 24) u28 28),Z5267,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2530 113),Z6320,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7152,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4672,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1980,Z5505,Z1980,Z1980⟩,⟨(R u113 Z2731 113),(R Z6518 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,(R Z7284 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R (R Z7318 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z948,(R Z4747 u76 76),Z948,Z948⟩,⟨Z2038,Z5689,Z2038,Z2038⟩,⟨Z2790,Z6568,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z212 1),Z3843,(R (R Z7532 u24 24) u88 88),(R u1 Z212 1)⟩,⟨(R u26 Z1236 26),(R Z4945 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2171,Z5943,Z2171,Z2171⟩,⟨(R u124 Z2994 124),Z6741,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R Z7729 u110 110),(R u65 Z452 65)⟩,⟨Z1503,(R (R Z5151 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2355,(R Z6184 u82 82),Z2355,Z2355⟩,⟨Z3202,(R Z7043 u82 82),Z3202,Z3202⟩⟩,⟨⟨Z709,Z4484,Z709,Z709⟩,⟨(R Z1737 u38 38),Z5307,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2550 49),(R (R Z6375 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,(R Z7195 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R (R Z7398 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u92 Z1005 92),Z4788,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u102 Z2071 102),(R (R Z5761 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2841 127),Z6604,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R Z3974 u76 76),(R (R Z7550 u24 24) u88 88),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u26 Z1305 26),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2204,Z5995,Z2204,Z2204⟩,⟨(R u127 Z3057 127),Z6766,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4216 u36 36) u100 100),(R Z7833 u110 110),(R Z510 u90 90)⟩,⟨(R u26 Z1519 26),Z5187,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6223 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z7088 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4558 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),(R (R Z5375 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2621 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,(R Z7217 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3743,Z7441,(R u1 Z91 1)⟩,⟨Z1072,(R (R Z4860 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2119,(R (R Z5780 u36 36) u100 100),Z2119,Z2119⟩,⟨Z2888,(R Z6639 u110 110),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z334 79),Z4034,(R (R Z7566 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R u92 Z1376 92),Z5062,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2242,(R Z6103 u82 82),Z2242,Z2242⟩,⟨(R u124 Z3114 124),(R (R Z6799 u24 24) u88 88),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R Z586 u28 28),Z4282,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1551 u90 90),Z5247,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2509 49),(R Z6280 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z7121,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4626,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1953 102),Z5411,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u124 Z2678 124),Z6448,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3517,(R Z7254 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z152,Z3794,(R (R Z7515 u24 24) u88 88),Z152⟩,⟨Z1129,(R Z4906 u76 76),Z1129,Z1129⟩,⟨Z2145,Z5840,Z2145,Z2145⟩,⟨(R u49 Z2932 49),(R Z6676 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4110 u76 76),Z7694,(R u70 Z390 70)⟩,⟨Z1480,Z5098,Z1480,Z1480⟩,⟨Z2303,Z6148,Z2303,Z2303⟩,⟨(R u127 Z3164 127),Z6837,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4356,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u92 Z1644 92),(R (R Z5272 u36 36) u100 100),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2534 113),Z6343,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7158,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4690,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,(R (R Z5611 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u113 Z2743 113),Z6527,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,(R (R Z7289 u82 82) u110 110),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7349 u110 110),(R u65 Z21 65)⟩,⟨Z961,Z4761,Z961,Z961⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5712 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2795 102),Z6574,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3854,(R (R Z7537 u24 24) u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1280,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1280,Z1280⟩,⟨Z2178,(R Z5964 u82 82),Z2178,Z2178⟩,⟨(R u124 Z3005 124),(R Z6748 u82 82),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4176,(R Z7755 u110 110),(R u26 Z471 26)⟩,⟨(R u26 Z1507 26),(R (R Z5156 u36 36) u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2364,(R Z6199 u82 82),Z2364,Z2364⟩,⟨Z3212,(R Z7048 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z726 15),Z4498,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z5352,Z1765,Z1765⟩,⟨(R u113 Z2570 113),(R (R Z6383 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,(R (R Z7403 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1023,Z4794,Z1023,Z1023⟩,⟨Z2083,(R (R Z5765 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2850 127),(R Z6615 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3986,(R (R Z7554 u24 24) u88 88),(R u102 (R u70 Z291 70) 102)⟩,⟨(R (R u26 Z1314 26) u28 28),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨Z2214,Z6003,Z2214,Z2214⟩,⟨(R u124 Z3099 124),(R Z6775 u110 110),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4242,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1530,(R (R Z5198 u36 36) u100 100),Z1530,Z1530⟩,⟨Z2454,(R (R Z6238 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4563 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R (R Z5379 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2632 113),Z6411,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,(R (R Z7223 u82 82) u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R (R Z7490 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1081,(R (R Z4864 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2133,(R (R Z5787 u36 36) u100 100),Z2133,Z2133⟩,⟨Z2906,Z6648,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z343 79),(R Z4056 u76 76),(R Z7584 u110 110),(R u79 Z343 79)⟩,⟨(R u124 (R u92 Z1429 92) 124),Z5069,(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩,⟨Z2255,(R (R Z6115 u24 24) u88 88),Z2255,Z2255⟩,⟨(R u124 Z3118 124),(R (R Z6803 u24 24) u88 88),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R Z591 u28 28),Z4296,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5255,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6292,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z7131,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4636,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5450,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u124 Z2691 124),Z6498,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3528,(R Z7267 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3810,(R (R Z7519 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R Z1153 u24 24),(R Z4916 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2149,Z5847,Z2149,Z2149⟩,⟨(R u113 Z2947 113),Z6688,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z4124,Z7707,Z406⟩,⟨Z1490,Z5120,Z1490,Z1490⟩,⟨Z2319,Z6159,Z2319,Z2319⟩,⟨Z3177,Z6864,Z3177,Z3177⟩⟩,⟨⟨Z684,(R (R Z4432 u36 36) u100 100),Z684,Z684⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5285,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),Z7166,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4700,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2009,Z5634,Z2009,Z2009⟩,⟨Z2753,Z6540,Z2753,Z2753⟩,⟨Z3614,(R (R Z7293 u24 24) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,Z7354,(R u65 Z25 65)⟩,⟨Z967,Z4772,Z967,Z967⟩,⟨(R (R Z2056 u36 36) u38 38),Z5725,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2801,Z6580,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),(R Z4984 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2185 u110 110),(R (R Z5974 u24 24) u88 88),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u63 Z3030 63),(R Z6753 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4190,(R Z7765 u110 110),(R u26 Z478 26)⟩,⟨(R u26 Z1511 26),Z5172,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2372 u38 38),(R Z6207 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3221,(R (R Z7054 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4513 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u36 36),Z5359,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2593 u82 82),(R (R (R Z6388 u24 24) u88 88) u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3420,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3718,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1046,(R (R Z4828 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2107,(R (R Z5770 u36 36) u100 100),Z2107,Z2107⟩,⟨Z2860,Z6624,Z2860,Z2860⟩⟩,⟨⟨Z300,Z4006,(R (R Z7558 u24 24) u88 88),Z300⟩,⟨Z1357,(R Z5039 u76 76),Z1357,Z1357⟩,⟨Z2230,Z6012,Z2230,Z2230⟩,⟨(R u124 (R u92 Z3106 92) 124),Z6782,(R u124 (R u92 Z3106 92) 124),(R u124 (R u92 Z3106 92) 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4252,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1540,Z5204,Z1540,Z1540⟩,⟨Z2478,Z6255,Z2478,Z2478⟩,⟨(R u127 Z3248 127),Z7097,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4570 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),Z5394,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2636 113),Z6416,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R Z7238 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R (R Z7496 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R (R Z1097 u6 6) u24 24),Z4884,(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z2137,Z5822,Z2137,Z2137⟩,⟨(R Z2910 u88 88),(R Z6658 u110 110),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z353,(R (R (R Z4081 u36 36) u76 76) u100 100),Z7596,Z353⟩,⟨Z1452,(R (R Z5078 u36 36) u100 100),Z1452,Z1452⟩,⟨(R (R Z2268 u36 36) u60 60),Z6130,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u63 Z3128 63),Z6808,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4310,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5261,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6307,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z7139,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4650,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R u70 Z1969 70) 102),(R (R Z5468 u36 36) u100 100),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u49 Z2706 49),Z6510,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3539,(R Z7278 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z179,Z3816,(R (R Z7523 u24 24) u88 88),Z179⟩,⟨Z1171,(R Z4921 u76 76),Z1171,Z1171⟩,⟨Z2153,Z5857,Z2153,Z2153⟩,⟨(R u113 Z2956 113),(R Z6700 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,Z7717,(R u65 Z434 65)⟩,⟨Z1494,Z5137,Z1494,Z1494⟩,⟨(R Z2343 u110 110),Z6168,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3191,Z6875,Z3191,Z3191⟩⟩,⟨⟨Z694,Z4454,Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5293,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R Z7177 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z887,Z4712,Z887,Z887⟩,⟨Z2016,Z5659,Z2016,Z2016⟩,⟨(R Z2774 u38 38),Z6548,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3618,(R (R Z7310 u24 24) u88 88),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R (R Z7315 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z939,(R Z4740 u76 76),Z939,Z939⟩,⟨Z2028,(R (R Z5671 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u102 Z2782 102),Z6563,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3830,(R (R Z7528 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),(R Z4933 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2165,Z5890,Z2165,Z2165⟩,⟨(R u26 Z2984 26),(R (R Z6734 u24 24) u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4158,Z7725,(R u65 Z447 65)⟩,⟨Z1500,Z5147,Z1500,Z1500⟩,⟨Z2351,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2351,Z2351⟩,⟨Z3199,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z703,(R (R Z4474 u36 36) u100 100),Z703,Z703⟩,⟨(R (R Z1734 u36 36) u38 38),Z5303,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R Z7187 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R Z7392 u110 110),(R u65 Z30 65)⟩,⟨Z980,Z4780,Z980,Z980⟩,⟨Z2065,Z5743,Z2065,Z2065⟩,⟨(R u127 Z2834 127),Z6598,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3885,(R (R Z7547 u24 24) u88 88),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u26 Z1296 26),(R Z5008 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2191,Z5990,Z2191,Z2191⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6762 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4213 u36 36) u100 100),(R Z7808 u110 110),(R Z507 u76 76)⟩,⟨Z1516,Z5179,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6216 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u110 110),(R (R Z7085 u24 24) u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z739 15),Z4538,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1809,Z5369,Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7434,(R u65 Z70 65)⟩,⟨Z1064,Z4854,Z1064,Z1064⟩,⟨Z2113,(R (R Z5776 u36 36) u100 100),Z2113,Z2113⟩,⟨(R Z2883 u24 24),Z6635,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z4026,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u15 Z320 15)⟩,⟨(R u92 Z1370 92),(R Z5050 u76 76),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2238,Z6023,Z2238,Z2238⟩,⟨(R u124 Z3111 124),(R (R Z6796 u24 24) u88 88),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4274 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1548 u90 90),Z5219,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2503 u110 110),Z6272,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3254 127),Z7105,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4580 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,Z5403,Z1911,Z1911⟩,⟨(R (R Z2671 u36 36) u60 60),Z6438,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3496,(R Z7247 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3773,(R (R Z7512 u24 24) u88 88),Z141⟩,⟨(R u70 Z1112 70),Z4900,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2142,Z5834,Z2142,Z2142⟩,⟨(R u49 Z2927 49),Z6668,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R Z4100 u76 76),Z7631,(R (R Z379 u6 6) u24 24)⟩,⟨Z1471,(R (R Z5092 u36 36) u100 100),Z1471,Z1471⟩,⟨(R (R Z2290 u76 76) u100 100),Z6140,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3154 127),Z6817,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4331 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1629 u28 28),(R (R Z5269 u36 36) u100 100),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2531 113),Z6332,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7153,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4678,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1989,Z5591,Z1989,Z1989⟩,⟨(R u113 Z2733 113),(R Z6519 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,(R Z7285 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7319 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z949,Z4753,Z949,Z949⟩,⟨Z2039,(R (R Z5709 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u102 Z2791 102),Z6570,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3847,(R (R Z7534 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R u26 Z1242 26),(R Z4946 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2172,Z5958,Z2172,Z2172⟩,⟨Z2997,Z6742,Z2997,Z2997⟩⟩,⟨⟨Z455,Z4170,Z7730,Z455⟩,⟨Z1504,(R (R Z5152 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2358,(R Z6194 u82 82),Z2358,Z2358⟩,⟨Z3203,(R Z7044 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u70 Z711 70),Z4486,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u102 Z1755 102),Z5309,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2551 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,(R Z7197 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3692,(R (R Z7400 u24 24) u88 88),Z35⟩,⟨Z1006,(R (R Z4789 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u102 Z2072 102),(R (R Z5762 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2846 127),Z6608,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z287 70),Z3978,(R (R Z7551 u24 24) u88 88),(R u70 Z287 70)⟩,⟨(R u26 Z1306 26),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2209,Z5998,Z2209,Z2209⟩,⟨(R u127 Z3061 127),Z6768,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4236,Z7836,(R (R Z511 u76 76) u90 90)⟩,⟨Z1520,Z5189,Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6227 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4560 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),(R (R Z5376 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2622 113),Z6406,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R Z7218 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,Z7442,(R u1 Z92 1)⟩,⟨Z1074,(R (R Z4861 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2121,(R (R Z5782 u36 36) u100 100),Z2121,Z2121⟩,⟨Z2891,(R Z6640 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z335 79),Z4038,Z7578,(R u79 Z335 79)⟩,⟨Z1393,(R (R Z5063 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2243,(R Z6104 u82 82),Z2243,Z2243⟩,⟨(R u124 (R u92 Z3115 92) 124),(R (R Z6800 u24 24) u88 88),(R u124 (R u92 Z3115 92) 124),(R u124 (R u92 Z3115 92) 124)⟩⟩,⟨⟨(R Z588 u28 28),Z4288,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1552 u90 90),(R (R Z5248 u36 36) u100 100),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2510 49),Z6283,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z7123,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4628,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z5412,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u124 Z2682 124),Z6494,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3524,(R Z7255 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z3795,(R (R Z7516 u24 24) u88 88),Z158⟩,⟨Z1141,(R Z4910 u76 76),Z1141,Z1141⟩,⟨Z2146,Z5843,Z2146,Z2146⟩,⟨(R u113 Z2940 113),Z6679,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4118 u76 76),Z7695,(R u70 Z392 70)⟩,⟨Z1481,Z5099,Z1481,Z1481⟩,⟨Z2304,Z6152,Z2304,Z2304⟩,⟨(R u127 Z3165 127),Z6842,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4422,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u92 Z1645 92),(R (R Z5273 u36 36) u100 100),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2535 113),Z6348,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7159 u110 110),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4694,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2004,(R (R Z5613 u36 36) u100 100),Z2004,Z2004⟩,⟨(R u113 Z2744 113),Z6528,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3593,(R Z7290 u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,Z7350,(R u65 Z22 65)⟩,⟨Z964,Z4763,Z964,Z964⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5713 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),Z6575,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3861,(R (R Z7538 u24 24) u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1282 u90 90),(R Z4962 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2182,Z5968,Z2182,Z2182⟩,⟨Z3008,(R Z6749 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z472,Z4178,Z7758,Z472⟩,⟨Z1508,Z5165,Z1508,Z1508⟩,⟨Z2367,(R Z6200 u82 82),Z2367,Z2367⟩,⟨Z3214,(R Z7050 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z727 15),Z4500,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1782,(R (R Z5353 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u113 Z2572 113),(R (R Z6384 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R (R Z7404 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1025,Z4795,Z1025,Z1025⟩,⟨Z2084,(R (R Z5767 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u127 Z2852 127),(R Z6616 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3998,(R (R Z7555 u24 24) u88 88),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1341,(R Z5029 u76 76),Z1341,Z1341⟩,⟨Z2217,Z6004,Z2217,Z2217⟩,⟨(R u124 Z3100 124),Z6777,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4243,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1534,Z5201,Z1534,Z1534⟩,⟨Z2465,(R (R Z6240 u24 24) u88 88),Z2465,Z2465⟩,⟨(R u63 Z3239 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4564 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,(R (R Z5381 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u113 Z2633 113),Z6412,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R Z7224 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R (R Z7491 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1083,(R (R Z4865 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2134,Z5817,Z2134,Z2134⟩,⟨(R Z2907 u88 88),Z6650,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4058 u76 76),Z7585,(R u79 Z344 79)⟩,⟨(R u124 (R u92 Z1438 92) 124),Z5070,(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z6116 u24 24) u88 88),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3124,(R (R Z6804 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z618,Z4298,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5257,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z7132,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4638,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1962 102),(R (R Z5454 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2696 u100 100),Z6499,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3531,(R Z7273 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3811,(R (R Z7520 u24 24) u88 88),(R Z166 u36 36)⟩,⟨(R Z1154 u24 24),(R Z4917 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2150,Z5849,Z2150,Z2150⟩,⟨(R u113 Z2952 113),(R Z6691 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4126,Z7709,(R u1 Z414 1)⟩,⟨Z1491,Z5127,Z1491,Z1491⟩,⟨Z2339,Z6162,Z2339,Z2339⟩,⟨Z3183,Z6866,Z3183,Z3183⟩⟩,⟨⟨Z690,Z4438,Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5288,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2539 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3300 127),Z7171,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u26 Z875 26),Z4706,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2010,(R (R Z5653 u36 36) u100 100),Z2010,Z2010⟩,⟨Z2755,Z6543,Z2755,Z2755⟩,⟨Z3615,Z7296,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,Z7355,(R u65 Z26 65)⟩,⟨Z969,Z4773,Z969,Z969⟩,⟨(R u102 Z2058 102),Z5732,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2806,Z6584,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R (R Z7543 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1287,(R Z4995 u76 76),Z1287,Z1287⟩,⟨Z2186,(R (R Z5975 u24 24) u88 88),Z2186,Z2186⟩,⟨(R u63 Z3031 63),(R Z6754 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z481,Z4192,Z7766,Z481⟩,⟨(R u26 Z1512 26),Z5173,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2373 u38 38),(R Z6208 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3224 u110 110),Z7057,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4514 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),Z5362,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2594,(R (R Z6390 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3432,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R (R Z7408 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1048,Z4831,Z1048,Z1048⟩,⟨Z2108,(R (R Z5771 u36 36) u100 100),Z2108,Z2108⟩,⟨Z2870,Z6628,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4010 u36 36) u100 100),(R (R Z7559 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1362 u28 28),(R Z5043 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2231,(R Z6015 u110 110),Z2231,Z2231⟩,⟨(R u124 (R u92 Z3107 92) 124),Z6783,(R u124 (R u92 Z3107 92) 124),(R u124 (R u92 Z3107 92) 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4262,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1541,Z5207,Z1541,Z1541⟩,⟨Z2479,Z6256,Z2479,Z2479⟩,⟨(R u127 Z3249 127),Z7098,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4572 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),Z5397,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2645,Z6420,Z2645,Z2645⟩,⟨Z3488,(R Z7241 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R (R Z7497 u24 24) u88 88) u110 110),(R u65 Z127 65)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4885,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2138,Z5824,Z2138,Z2138⟩,⟨(R Z2911 u88 88),(R Z6659 u110 110),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7604,(R (R Z374 u6 6) u24 24)⟩,⟨Z1464,Z5081,Z1464,Z1464⟩,⟨Z2269,Z6131,Z2269,Z2269⟩,⟨(R u63 Z3140 63),Z6810,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4312,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5263,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6312,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z7144,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4652,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5469 u36 36) u100 100),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u49 Z2707 49),Z6512,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,(R (R Z7279 u82 82) u110 110),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3817,(R (R Z7524 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z1174,(R Z4926 u76 76),Z1174,Z1174⟩,⟨Z2154,Z5859,Z2154,Z2154⟩,⟨(R u113 Z2958 113),Z6703,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4142,Z7718,(R u65 Z437 65)⟩,⟨Z1495,(R (R Z5138 u36 36) u100 100),Z1495,Z1495⟩,⟨(R Z2344 u110 110),(R Z6171 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3194,(R Z6878 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R Z695 u6 6),Z4456,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5294,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R Z7181 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z917,Z4718,Z917,Z917⟩,⟨Z2022,Z5662,Z2022,Z2022⟩,⟨(R Z2776 u38 38),Z6551,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3619,(R (R Z7311 u24 24) u88 88),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u1 Z8 1)⟩,⟨Z940,(R (R (R Z4741 u36 36) u76 76) u100 100),Z940,Z940⟩,⟨Z2029,Z5680,Z2029,Z2029⟩,⟨(R u102 Z2787 102),Z6564,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3831,(R (R Z7529 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1181,(R Z4934 u76 76),Z1181,Z1181⟩,⟨Z2166,Z5930,Z2166,Z2166⟩,⟨(R Z2986 u60 60),Z6735,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4164,Z7726,(R u65 Z449 65)⟩,⟨(R u26 Z1501 26),(R (R Z5149 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2352,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2352,Z2352⟩,⟨Z3200,(R Z7040 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4476 u36 36) u100 100),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5304,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2548 49),(R (R Z6373 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,Z7395,(R u65 Z31 65)⟩,⟨Z986,Z4781,Z986,Z986⟩,⟨Z2066,Z5746,Z2066,Z2066⟩,⟨(R u127 Z2837 127),Z6602,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3886,(R (R (R Z7548 u24 24) u88 88) u110 110),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u26 Z1297 26),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2198,Z5991,Z2198,Z2198⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6763 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4214 u36 36) u100 100),Z7824,(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1517 26),Z5183,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6219 u82 82) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u110 110),(R (R Z7086 u24 24) u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z741 15),Z4542,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,Z5372,Z1810,Z1810⟩,⟨(R u49 Z2608 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3452,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z7437,Z88⟩,⟨Z1070,Z4855,Z1070,Z1070⟩,⟨Z2115,(R (R Z5778 u36 36) u100 100),Z2115,Z2115⟩,⟨(R Z2884 u24 24),Z6636,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z4028,(R (R Z7564 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R u92 Z1371 92),(R Z5051 u76 76),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2240,Z6026,Z2240,Z2240⟩,⟨(R u124 (R u92 Z3112 92) 124),(R (R Z6797 u24 24) u88 88),(R u124 (R u92 Z3112 92) 124),(R u124 (R u92 Z3112 92) 124)⟩⟩,⟨⟨Z574,(R (R Z4275 u36 36) u100 100),Z574,Z574⟩,⟨(R Z1549 u90 90),(R (R Z5237 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2504 u110 110),Z6275,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3255 127),Z7106,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4586 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z5404,Z1923,Z1923⟩,⟨(R (R Z2672 u36 36) u60 60),Z6442,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3498,(R Z7251 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3774,(R (R Z7513 u24 24) u88 88),Z146⟩,⟨(R u70 Z1122 70),(R Z4904 u76 76),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2143,Z5838,Z2143,Z2143⟩,⟨(R u49 Z2929 49),Z6672,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4106 u76 76),Z7691,(R u70 Z380 70)⟩,⟨Z1478,Z5095,Z1478,Z1478⟩,⟨Z2295,Z6143,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z6835 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4332 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),(R (R Z5270 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2532 113),(R Z6335 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R Z7154 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4680,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1990,Z5601,Z1990,Z1990⟩,⟨(R u113 Z2738 113),Z6522,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,(R Z7286 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7321,(R u65 Z19 65)⟩,⟨Z950,Z4757,Z950,Z950⟩,⟨Z2040,(R (R Z5710 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u102 Z2793 102),Z6571,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3848,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1273,(R Z4948 u76 76),Z1273,Z1273⟩,⟨Z2176,Z5959,Z2176,Z2176⟩,⟨(R u124 Z3002 124),Z6746,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z459,Z4172,Z7743,Z459⟩,⟨(R u26 Z1505 26),(R (R Z5153 u36 36) u100 100),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2360,(R Z6195 u82 82),Z2360,Z2360⟩,⟨Z3208,(R Z7046 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u70 Z714 70),Z4490,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u102 Z1756 102),(R (R Z5317 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2568 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3394,(R Z7199 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R (R Z7401 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u92 Z1016 92),Z4791,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2076,(R (R Z5763 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u127 Z2847 127),Z6611,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3980,(R (R Z7552 u24 24) u88 88),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u26 Z1307 26),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2211,Z5999,Z2211,Z2211⟩,⟨(R u127 Z3062 127),Z6772,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,Z4238,(R Z7839 u110 110),Z512⟩,⟨Z1528,Z5196,Z1528,Z1528⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6228 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R (R Z7090 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4561 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R (R Z5377 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2623 113),Z6408,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R Z7220 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,Z7451,(R u1 Z103 1)⟩,⟨Z1075,(R (R Z4862 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2130,(R (R Z5783 u36 36) u100 100),Z2130,Z2130⟩,⟨Z2896,Z6643,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z340 79),Z4046,Z7581,(R u79 Z340 79)⟩,⟨(R u92 Z1425 92),Z5066,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2246,Z6111,Z2246,Z2246⟩,⟨(R u124 (R u92 Z3116 92) 124),(R (R Z6801 u24 24) u88 88),(R u124 (R u92 Z3116 92) 124),(R u124 (R u92 Z3116 92) 124)⟩⟩,⟨⟨(R Z589 u28 28),Z4292,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5251,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),Z6287,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z7124 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4630,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1956 102),Z5414,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u124 Z2684 124),Z6495,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3525,(R Z7256 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3799,(R (R Z7517 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z1142,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1142,Z1142⟩,⟨Z2147,Z5844,Z2147,Z2147⟩,⟨(R u113 Z2943 113),Z6683,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z394 70),(R Z4120 u76 76),Z7696,(R u70 Z394 70)⟩,⟨Z1482,Z5101,Z1482,Z1482⟩,⟨Z2317,(R Z6155 u110 110),Z2317,Z2317⟩,⟨(R u127 Z3166 127),(R Z6844 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,Z4426,Z669,Z669⟩,⟨(R Z1656 u88 88),(R (R Z5274 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2536 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7162,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4696,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2006,(R (R Z5614 u36 36) u100 100),Z2006,Z2006⟩,⟨(R u113 Z2745 113),Z6535,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,(R Z7291 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7351,(R u65 Z23 65)⟩,⟨Z965,Z4764,Z965,Z965⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5714 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2798 102),Z6576,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R (R Z7539 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R Z4963 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2183 u110 110),Z5970,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3016 u90 90),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u26 Z473 26),Z4186,(R Z7759 u110 110),(R u26 Z473 26)⟩,⟨Z1509,Z5167,Z1509,Z1509⟩,⟨(R Z2369 u38 38),(R Z6203 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3216,(R Z7051 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z728 15),Z4502,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1783,Z5356,Z1783,Z1783⟩,⟨(R u113 Z2573 113),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R (R Z7405 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1026,Z4796,Z1026,Z1026⟩,⟨Z2104,(R (R Z5768 u36 36) u100 100),Z2104,Z2104⟩,⟨Z2855,Z6619,Z2855,Z2855⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z4000,(R (R Z7556 u24 24) u88 88),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1355,(R Z5037 u76 76),Z1355,Z1355⟩,⟨Z2218,Z6008,Z2218,Z2218⟩,⟨(R u124 (R u92 Z3101 92) 124),Z6778,(R u124 (R u92 Z3101 92) 124),(R u124 (R u92 Z3101 92) 124)⟩⟩,⟨⟨(R u15 Z530 15),Z4244,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1535,Z5202,Z1535,Z1535⟩,⟨Z2476,Z6244,Z2476,Z2476⟩,⟨(R u63 Z3244 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4566 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u38 38),Z5390,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2634 113),Z6414,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R Z7225 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R (R Z7493 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1085,(R (R Z4867 u36 36) u100 100),Z1085,Z1085⟩,⟨Z2135,Z5818,Z2135,Z2135⟩,⟨(R Z2908 u88 88),Z6652,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4060 u76 76),Z7587,(R u79 Z346 79)⟩,⟨(R u92 (R (R Z1441 u76 76) u90 90) 92),Z5072,(R u92 (R (R Z1441 u76 76) u90 90) 92),(R u92 (R (R Z1441 u76 76) u90 90) 92)⟩,⟨(R Z2264 u36 36),Z6118,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3125 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4300,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5258 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R Z7133 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4640,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 (R u70 Z1963 70) 102),(R (R Z5465 u36 36) u100 100),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨Z2700,Z6504,Z2700,Z2700⟩,⟨Z3536,(R Z7275 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3813,(R (R Z7521 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z1167,(R Z4918 u76 76),Z1167,Z1167⟩,⟨Z2151,Z5853,Z2151,Z2151⟩,⟨(R u113 Z2953 113),(R Z6695 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4128,Z7713,(R u1 Z415 1)⟩,⟨Z1492,(R (R Z5128 u36 36) u100 100),Z1492,Z1492⟩,⟨Z2340,Z6163,Z2340,Z2340⟩,⟨Z3185,(R Z6870 u110 110),Z3185,Z3185⟩⟩,⟨⟨(R Z692 u6 6),Z4440,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5289,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u26 Z881 26),Z4708,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z2013,Z5656,Z2013,Z2013⟩,⟨Z2764,Z6544,Z2764,Z2764⟩,⟨Z3616,(R (R Z7307 u24 24) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,Z7374,(R u65 Z27 65)⟩,⟨Z970,(R (R Z4774 u36 36) u100 100),Z970,Z970⟩,⟨(R u102 Z2059 102),Z5733,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z2814 63),(R Z6587 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z275 70),Z3879,(R (R Z7544 u24 24) u88 88),(R u70 Z275 70)⟩,⟨(R u26 Z1293 26),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2187 u110 110),(R (R Z5976 u24 24) u88 88),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3037 63),(R Z6757 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z492,Z4202,Z7767,Z492⟩,⟨(R u26 Z1513 26),Z5174,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2374 u38 38),(R Z6211 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3225,(R (R Z7068 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4516 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1789 u36 36),(R (R Z5363 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2595 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3433,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R (R Z7409 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1051,Z4842,Z1051,Z1051⟩,⟨Z2109,(R (R Z5773 u36 36) u100 100),Z2109,Z2109⟩,⟨Z2871,Z6630,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4012 u36 36) u100 100),(R (R Z7560 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1364 u28 28),(R Z5044 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2235,(R Z6016 u110 110),Z2235,Z2235⟩,⟨(R u124 Z3108 124),Z6791,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4266,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1542,Z5211,Z1542,Z1542⟩,⟨Z2498,Z6263,Z2498,Z2498⟩,⟨(R u127 Z3250 127),Z7100,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4574 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,Z5398,Z1897,Z1897⟩,⟨Z2647,Z6423,Z2647,Z2647⟩,⟨Z3489,(R Z7243 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R (R Z7498 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R (R Z1102 u6 6) u24 24),Z4888,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2139,Z5825,Z2139,Z2139⟩,⟨Z2912,(R Z6660 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7617,(R (R Z376 u6 6) u24 24)⟩,⟨Z1465,Z5083,Z1465,Z1465⟩,⟨(R u124 Z2271 124),Z6132,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u127 Z3151 127),Z6811,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4320,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,Z5264,Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z6314,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z7146,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4656,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,(R (R Z5470 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u49 Z2719 49),Z6514,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,(R Z7282 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3823,(R (R Z7525 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,Z5863,Z2155,Z2155⟩,⟨Z2961,Z6706,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),Z4146,Z7720,(R u65 Z440 65)⟩,⟨Z1496,Z5141,Z1496,Z1496⟩,⟨(R Z2345 u110 110),(R Z6172 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3195,(R Z6880 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R Z696 u6 6),Z4458,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5295,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),(R (R Z6367 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,(R Z7183 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z922,Z4720,Z922,Z922⟩,⟨Z2024,(R (R Z5665 u36 36) u100 100),Z2024,Z2024⟩,⟨(R Z2777 u38 38),Z6552,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3620,(R (R Z7312 u24 24) u88 88),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35613 ok35613)
