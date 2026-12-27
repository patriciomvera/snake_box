import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s28458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 90068884532266470469812234) (lf 100067101294636) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101141137) (lf 14765514844) (lf 15101141137) (lf 15101141137)) (node (lf 131957302001836) (lf 108864268189756) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 13624500363) (lf 963877534855512118) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 12885426228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 122610311200856) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 9002893914660080746552) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 109960827043856) (lf 14295408773) (lf 14295408773)) (node (lf 33539064504349) (lf 9150666030031676768320) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1099005860212703240) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 8707908148962381332554) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 14630469660) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 120952655151112) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 129752305074196) (lf 15638257863) (lf 15638257863)) (lf 3195187))) (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 59927477723179) (lf 8265105209906579554348) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605092925651) (lf 891813887665029176) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946281) (lf 111063962566726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 94567664820356) (lf 1008922877850550356) (lf 94567664820356) (lf 94567664820356)) (node (lf 9076653869361651826838) (lf 1080987063388209204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1044912086343319560) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528305946681) (lf 8117459208518689669180) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101165808402580) (lf 819747494782369820) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581247) (lf 9150548940839411433544) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450662432) (lf 127552744914956) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3260675)) (node (node (lf 15100813457) (lf 1080956277062271016) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 1004418175020449804) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 9003001981259928535060) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 7379562416274619760686) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995625029) (lf 1004423676336767044) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 134154512400466) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 9663905808) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136902151184567) (lf 123157516910646) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626206978123) (lf 720904) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315186360) (lf 7453376426261984362564) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 981886983751221386) (lf 117653515960348) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1153027620231119008) (lf 8043744303011894837332) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 8117450174931155845132) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 88859811084653856798556166) (lf 105564391079976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 1004413777510744084) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835670185) (lf 891803991590617126) (lf 136904835670185) (lf 136904835670185)) (lf 3293511))) (node (node (node (lf 79791760605864921497911300) (lf 11274838056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 133603213598867) (lf 123156980039726) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785989) (lf 1004418179181199434) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724918087124272316468) (lf 8560280139982768406578) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161191059) (lf 1008885487811067920) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 7896107289032050409536) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 909834881834975240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 8560280149878373056580) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 954873077803057180) (lf 270351) (lf 270351)) (node (lf 1026930679425286276) (lf 136355548954736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 1062926485121859596) (lf 15906709733) (lf 15906709733)) (lf 3162407)) (node (node (lf 1384489) (lf 9150593959243499175976) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339945998) (lf 882798991828877354) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250187) (lf 103366038880306) (lf 16846250187) (lf 16846250187)) (lf 3424599)))) (node (node (node (node (lf 548869) (lf 3178857) (lf 548869) (lf 548869)) (node (lf 129204361732267) (lf 7822284272944942678060) (lf 129204361732267) (lf 129204361732267)) (node (lf 123159128375440) (lf 15570108511) (lf 123159128375440) (lf 123159128375440)) (node (lf 7449731119) (lf 120958896275516) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957195) (lf 13087801408) (lf 1140957195) (lf 1140957195)) (node (lf 93696104730989123407855638) (lf 1080973869248479284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 1062970465587028060) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 8707773031077955321912) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 113259361976336) (lf 5838921751) (lf 5838921751)) (node (lf 35738221912093) (lf 7896134315027861192776) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 6789149493632830849036) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 1062970465587003480) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826959) (lf 16107044892) (lf 1826959) (lf 1826959)) (node (lf 8486430125394151096454) (lf 860280996711710732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 7231970434992514236436) (lf 16577781959) (lf 16577781959)) (lf 3506485))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 12684992683) (lf 123156845821996) (lf 12684992683) (lf 12684992683)) (node (lf 120410953375891) (lf 990896933999181884) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657395039200723052) (lf 127556637229126) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 1117010368419266646) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813353) (lf 7379562420672666271798) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882121) (lf 1044916484389896200) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 8560199080687033729084) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12349341846) (lf 11274616860) (lf 12349341846) (lf 12349341846)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 7453313345080875483148) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326211)) (node (node (lf 417827) (lf 7379517376979811090472) (lf 417827) (lf 417827)) (node (lf 15638012101) (lf 1044940126306500620) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 103365233573926) (lf 132506789404841) (lf 132506789404841)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 900827137522073616) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260774) (lf 105564793733166) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1062972120760156228) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 16375513176) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971784712) (lf 7084324422609508073488) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12953526441) (lf 7379562422871689527354) (lf 12953526441) (lf 12953526441)) (node (lf 138003542139091) (lf 16375513096) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 7748542345840383574084) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 1116992771199516700) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 123159530176596) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 8117459182130410602508) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 127005338443943) (lf 9150485872852442087464) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315628107) (lf 1004423673115541524) (lf 7315628107) (lf 7315628107)) (node (lf 9150634525732254580904) (lf 103365502009386) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260747))) (node (node (node (lf 1138699) (lf 927848737299611694) (lf 1138699) (lf 1138699)) (node (lf 133053390676114) (lf 900819985864507444) (lf 133053390676114) (lf 133053390676114)) (node (lf 117112149942421) (lf 1004423676739420234) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724918087123332661300) (lf 7748479288848530505784) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 14161240211) (lf 100065222246416) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 7822347334334842257472) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869909) (lf 909835981346619400) (lf 6241869909) (lf 6241869909)) (node (lf 2105535) (lf 9003056050843736145988) (lf 2105535) (lf 2105535))) (node (node (lf 516111) (lf 1117002666804314140) (lf 516111) (lf 516111)) (node (lf 47834058006599) (lf 81370235961352) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 91269397528596) (lf 16443613413) (lf 16443613413)) (lf 3424553)) (node (node (lf 57728185999369) (lf 136350717116456) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197967) (lf 12819300408) (lf 13893197967) (lf 13893197967)) (node (lf 1941613) (lf 129754318340146) (lf 1941613) (lf 1941613)) (lf 3277145)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 102816082649227) (lf 7600959372857044434988) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 15838576735) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 108864805060676) (lf 16175194287) (lf 16175194287))) (node (node (lf 3020136461) (lf 13422362659) (lf 3020136461) (lf 3020136461)) (node (lf 135802102669491) (lf 963886874261880884) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 666609712007053320) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 8707908139066776682552) (lf 16577880247) (lf 16577880247))) (node (node (lf 1761431) (lf 117657408552976) (lf 1761431) (lf 1761431)) (node (lf 12886450362) (lf 7896161336625625464904) (lf 12886450362) (lf 12886450362)) (node (lf 1827023) (lf 101164465455116) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 8707908158857985982556) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830173) (lf 7379481348182792060968) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964805) (lf 14966423564) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 7748515297854340235284) (lf 1908841) (lf 1908841)) (lf 3522871))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884139) (lf 864786790262145070) (lf 130304812884139) (lf 130304812884139)) (node (lf 8929188018558074372242) (lf 891820484734795844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194349) (lf 120959835799626) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956871) (lf 15033983072) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136297) (lf 8855301946572114755638) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769417) (lf 11408850952) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956283625) (lf 990895278289256508) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959660571) (lf 11543085084) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 116562057658446) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876647) (lf 7453331359479384997900) (lf 876647) (lf 876647)) (lf 3383707)) (node (node (lf 15302230184) (lf 100066832859176) (lf 15302230184) (lf 15302230184)) (node (lf 6107521035) (lf 1099000914021089292) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803301) (lf 115459861659686) (lf 136905372803301) (lf 136905372803301)) (lf 3227973))) (node (node (node (lf 11208417415) (lf 1116999919636250640) (lf 11208417415) (lf 11208417415)) (node (lf 32439284441139) (lf 109962840309806) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 1004413780866187334) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880243) (lf 129757942218856) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170764) (lf 8264925050528321617936) (lf 87970662170764) (lf 87970662170764)) (node (lf 1116998273120780456) (lf 105565599039546) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138003542139035) (lf 101160975794184) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 945863679793578052) (lf 16846250171) (lf 16846250171))) (node (node (lf 85835946946058649289785356) (lf 12482723868) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 123159664394326) (lf 1663171) (lf 1663171)) (node (lf 1089999768121016514) (lf 909804096448970764) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3391773)) (node (node (lf 100617059360903) (lf 9150512894450206359592) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241689613) (lf 1004410480183771174) (lf 6241689613) (lf 6241689613)) (node (lf 7449960491) (lf 11409227818) (lf 7449960491) (lf 7449960491)) (lf 3440975))) (node (node (node (lf 9597722763) (lf 11677319203) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834773) (lf 12214255668) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206549) (lf 1099000918181838922) (lf 134705007206549) (lf 134705007206549)) (node (lf 136355885498596) (lf 8707709980683172020280) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 29139004465171) (lf 9150449830861283524624) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150620029082) (lf 116561118134336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 990902974870536200) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 1044943972181147718) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 1008919572671741980) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 103360468844552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007269) (lf 103364025614356) (lf 2007269) (lf 2007269)) (lf 3244331)) (node (node (lf 15637749927) (lf 864785690750517292) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092016033906830) (lf 14966882372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144620) (lf 108863999754296) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 1053944578930204810) (lf 109962706092076) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 102158438002440724053245970) (lf 882810542271004722) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 120959433146436) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174300680324) (lf 1117005970372755534) (lf 79174300680324) (lf 79174300680324)) (node (lf 135801968418983) (lf 1008923970718318644) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 828739301008310280) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150697582724241866934) (lf 8560172059089269456956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 123154966773776) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 9150539933640156676168) (lf 532543) (lf 532543)) (node (lf 12987084341976450695256) (lf 111060070252556) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3162371)) (node (node (lf 1319057) (lf 819747494782468136) (lf 1319057) (lf 1319057)) (node (lf 48933166964745) (lf 1004410478438940684) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500509225) (lf 945837291514511380) (lf 66527500509225) (lf 66527500509225)) (lf 3440955))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884109) (lf 8855256906177794457646) (lf 130304812884109) (lf 130304812884109)) (node (lf 51133264076883) (lf 945863680263340100) (lf 51133264076883) (lf 51133264076883)) (node (lf 17248952557) (lf 14093582418) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706443) (lf 864770297587531792) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023593) (lf 109963377180726) (lf 66524816023593) (lf 66524816023593)) (node (lf 12691900407449987498056) (lf 13153894408) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058410315284712) (lf 8560280145480326545468) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 11677319196) (lf 14698111123) (lf 14698111123)) (node (lf 869299194305118368) (lf 8265123242996786741326) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942115) (lf 7305793435686459179020) (lf 942115) (lf 942115)) (lf 3326217)) (node (node (lf 1368103) (lf 7600923341861002149928) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 801722103908155412) (lf 129207314768011) (lf 129207314768011)) (node (lf 136904835899561) (lf 129753513033766) (lf 136904835899561) (lf 136904835899561)) (lf 3162439))) (node (node (node (lf 22541129293829) (lf 123151745048604) (lf 22541129293829) (lf 22541129293829)) (node (lf 92487031319405306755432466) (lf 117659421818926) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045637) (lf 1004423676470984774) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 828760193877082162) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 864770297587728400) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 123157785346106) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675210) (lf 891816085010481160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 990899676335767620) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663780156267462668) (lf 1008911876090232860) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 131956025983066) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 8560235083095773691916) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 1035927981531660455) (lf 9150548923247225389096) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1695823) (lf 1004423674323501094) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 134151828045866) (lf 15906726091) (lf 15906726091)) (lf 3162451))) (node (node (node (lf 11476787339) (lf 426019) (lf 11476787339) (lf 11476787339)) (node (lf 64325524332597) (lf 900825483422728244) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269653364884) (lf 1004423677276291154) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136355885383892) (lf 882806687940509752) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 10182981059645083369476) (lf 7896107262643771342864) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738222026805) (lf 119859653066816) (lf 35738222026805) (lf 35738222026805)) (node (lf 123160135155924) (lf 129749620555784) (lf 123160135155924) (lf 123160135155924)) (node (lf 1958079) (lf 8707809069770579001418) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 14227767324) (lf 1269911) (lf 1269911)) (node (lf 113812943986823) (lf 111057050353672) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274535) (lf 115458653700116) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 1400875) (lf 7084369473998944649260) (lf 1400875) (lf 1400875)) (node (lf 16175079631) (lf 14094426194) (lf 16175079631) (lf 16175079631)) (node (lf 1080994218402152620) (lf 127555697705016) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3473761))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 90068884532267569981440010) (lf 7379535393577343860780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174882961) (lf 14764728412) (lf 16174882961) (lf 16174882961)) (node (lf 1957999) (lf 111063291478076) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716799950966136852) (lf 954873077803057204) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 48934106587207) (lf 127550328922200) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896951) (lf 891813887195267128) (lf 7986896951) (lf 7986896951))) (node (node (lf 116558232961156) (lf 7896134284241535614992) (lf 116558232961156) (lf 116558232961156)) (node (lf 33539064438813) (lf 131954281152576) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 81373255860236) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 8560280157574954451026) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 1080987063388209180) (lf 1564823) (lf 1564823)) (node (lf 127008023044231) (lf 122610311200776) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 134150351650836) (lf 15638257831) (lf 15638257831)) (lf 3227955))) (node (node (node (lf 1597587) (lf 3178869) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 9150548925446248644652) (lf 59926403964941) (lf 59926403964941)) (node (lf 118211795902611) (lf 909828286174543928) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926084186217) (lf 115462009143366) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171471) (lf 1117009268907638868) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 15033172020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1062926485121237000) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926621024345) (lf 8560181066288524214332) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10738647188) (lf 864783491727163420) (lf 10738647188) (lf 10738647188)) (node (lf 1564859) (lf 117661166649416) (lf 1564859) (lf 1564859)) (node (lf 17248821469) (lf 129751768203276) (lf 17248821469) (lf 17248821469)) (lf 3285391)) (node (node (lf 15101075617) (lf 11274715176) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745161) (lf 76972190007308) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205353373736) (lf 93469628776486) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 7822284274044454305838) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045651) (lf 1044942872669577284) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 14764703832) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 7822176171160722800656) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 9150666024534118629430) (lf 12416639145) (lf 12416639145)) (node (lf 51133398212635) (lf 14764703752) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410180968632) (lf 891820484265033796) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 33537051025429) (lf 123151745187868) (lf 33537051025429) (lf 33537051025429)) (node (lf 1597507) (lf 8265105231896812109908) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 8560172032700990390284) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 88859811120682653817520134) (lf 7822320299542938452008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738821) (lf 945837291984273428) (lf 6241738821) (lf 6241738821)) (node (lf 9150666052579048063176) (lf 8707755006783841157158) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342663))) (node (node (node (lf 9740205152082650513412) (lf 13087604776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 102266796662930) (lf 131953073193006) (lf 102266796662930) (lf 102266796662930)) (node (lf 134705007206611) (lf 111057050468426) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724918087124272185396) (lf 7231970454783723536440) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 12013723795) (lf 9664102416) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 8265042170506912530496) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 107758045659144) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 8707854102468317904964) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 963880277192015900) (lf 221207) (lf 221207)) (node (lf 8412670170696942895236) (lf 122608700391487) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 8560280119092047478796) (lf 16443580645) (lf 16443580645)) (lf 3211559)) (node (node (lf 31338833174537) (lf 123156577386536) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339913230) (lf 891806191083634730) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846250155) (lf 107764085456946) (lf 16846250155) (lf 16846250155)) (lf 3490135)))) (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 102815948431499) (lf 8265006130714777223212) (lf 102815948431499) (lf 102815948431499)) (node (lf 131955221397648) (lf 15571083368) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175194347) (lf 127555966140476) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957921293) (lf 963880284506996808) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 13422362676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 1099000919389798492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 1062950674377670712) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237139) (lf 8265096187314162008080) (lf 1237139) (lf 1237139)) (node (lf 33538661785629) (lf 8043708267617806041160) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843423) (lf 8560036924712169029644) (lf 1843423) (lf 1843423)) (node (lf 17249018097) (lf 1098999263142838360) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627507527822) (lf 16643981340) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 9395757068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 846758099712180244) (lf 16577781927) (lf 16577781927)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3342709) (lf 1409359877) (lf 1409359877)) (node (lf 11611234445) (lf 131952938975276) (lf 11611234445) (lf 11611234445)) (node (lf 133605092909203) (lf 1044940129527726140) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657395039200723048) (lf 129755660517446) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 14362894422) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136309) (lf 7822284278442500816950) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332425) (lf 11140382728) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775554793) (lf 8707773033276978577468) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12349341844) (lf 864785690750451740) (lf 12349341844) (lf 12349341844)) (node (lf 11806208975238779568160) (lf 131954818023496) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 843877) (lf 8560117989505461846028) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 11611218053) (lf 7600878305864728363048) (lf 11611218053) (lf 11611218053)) (node (lf 127556839325892) (lf 1062926485121916940) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835915977) (lf 107763280150566) (lf 136904835915977) (lf 136904835915977)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 927848735286345744) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 7600959373956556062766) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 1098986074036666436) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 127558113624156) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971768328) (lf 7379472327789397770256) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 136902151184553) (lf 7600923351756606799930) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733439131) (lf 1062947375842476040) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 909834882774548548) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 864793387331960860) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 131955623329876) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 8560181039900245147660) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 100616656707719) (lf 109962437656616) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241738765) (lf 1044916484390510612) (lf 6241738765) (lf 6241738765)) (node (lf 9150666052579047833768) (lf 107763548586026) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391821))) (node (node (node (lf 2885787659) (lf 1008901980485435427) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322962) (lf 954863182198259764) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134704470319253) (lf 1044946171204460618) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641320661) (lf 846777890921480248) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161436819) (lf 102264245534736) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 8265069192104676802624) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398294557) (lf 108857557303304) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 8560199086184591867974) (lf 2056439) (lf 2056439))) (node (node (lf 778255) (lf 13422362652) (lf 778255) (lf 778255)) (node (lf 98531217821735768226848834) (lf 1564680) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676933) (lf 93468420816916) (lf 15906676933) (lf 15906676933)) (lf 3522857)) (node (node (lf 1333122668064743462) (lf 7379481350381815316524) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 16040714439) (lf 12819333180) (lf 16040714439) (lf 16040714439)) (node (lf 7315742765) (lf 134152364916786) (lf 7315742765) (lf 7315742765)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 7896107278036934131756) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 63227757748243) (lf 15839518828) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040943823) (lf 111063828348996) (lf 16040943823) (lf 16040943823))) (node (node (lf 95117487743115) (lf 13422362691) (lf 95117487743115) (lf 95117487743115)) (node (lf 101717107859607) (lf 1008922871206674484) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 747674506507681800) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 7453367414664683094076) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 8265123208911926280208) (lf 12282159251) (lf 12282159251)) (node (lf 105565801365676) (lf 8043735289215570313288) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843297) (lf 103363488743436) (lf 1843297) (lf 1843297)) (node (lf 17248952513) (lf 9003056064037875679324) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346513) (lf 7600842277067709333544) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 860288693293219852) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 882786896731209748) (lf 66528037642313) (lf 66528037642313)) (lf 3326265))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 12684992653) (lf 900815587817979950) (lf 12684992653) (lf 12684992653)) (node (lf 8929206032956583854226) (lf 1004411581708681284) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194345) (lf 127556905664586) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 16107724912) (lf 11745239183) (lf 11745239183)) (node (lf 35737953542185) (lf 9150449851752004452406) (lf 35737953542185) (lf 35737953542185)) (node (lf 103972048137830297584173128) (lf 11945787400) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 141303956283577) (lf 1044938474623008828) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107144219) (lf 900815587817930780) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 8043744299713359953998) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942183) (lf 8117414146134136815628) (lf 942183) (lf 942183)) (lf 3178761)) (node (node (lf 125355869667460) (lf 7822257249148155150376) (lf 125355869667460) (lf 125355869667460)) (node (lf 99740291233317385788735498) (lf 765693306889125908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388489) (lf 11140792358) (lf 132506789388489) (lf 132506789388489)) (lf 3260741))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (node (lf 30240126951443) (lf 113261375242286) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327403610181) (lf 945864779774967878) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 134155988795496) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 8855220860888101011472) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 9150485882748046737466) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 1044936275599491080) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 8117513256112264724548) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 900825483422728220) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 131955757547606) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 8117477196528920117260) (lf 1876069) (lf 1876069)) (lf 3473693)) (node (node (lf 127005875364007) (lf 113260972589096) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315431437) (lf 891803992060379174) (lf 7315431437) (lf 7315431437)) (node (lf 7181262891) (lf 120957688315946) (lf 7181262891) (lf 7181262891)) (lf 3457359))) (node (node (node (lf 10403029131) (lf 11677491246) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299827) (lf 900822184887795764) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470204565) (lf 115461539430482) (lf 134704470204565) (lf 134704470204565)) (node (lf 136355885498580) (lf 9002857885863061717048) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 46732801187861) (lf 105562780467216) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 8265105220901695832128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321693) (lf 1062960569982205960) (lf 6510321693) (lf 6510321693)) (node (lf 2023647) (lf 1062958370959065158) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 13825064988) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 107758515421192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876165) (lf 107762072190996) (lf 1876165) (lf 1876165)) (lf 3309867)) (node (node (lf 128105521160359) (lf 900814488306352172) (lf 128105521160359) (lf 128105521160359)) (node (lf 15101190345) (lf 13557555274) (lf 15101190345) (lf 15101190345)) (node (lf 132507057873069) (lf 111063023042616) (lf 132507057873069) (lf 132507057873069)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 1053944579064422538) (lf 8265069181109560524844) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102158438020455122562727954) (lf 891810589130145842) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 127556503011396) (lf 16040714415) (lf 16040714415))) (node (node (lf 774698310208405636) (lf 13826023502) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010591510958326464662) (lf 14362001460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 882782497342062600) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 8707746011679214305340) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 131951059927056) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 116561655005256) (lf 516155) (lf 516155)) (node (lf 12986944728738600517664) (lf 115458116829196) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3187075)) (node (node (lf 1581217) (lf 864783491727261736) (lf 1581217) (lf 1581217)) (node (lf 57729259986953) (lf 1004411577950584844) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 8117513229723985657876) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522875))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 1062952877763674252) (lf 100067235512366) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972369477) (lf 107758515585092) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248952553) (lf 120960372670546) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222791) (lf 900799095143366672) (lf 11745222791) (lf 11745222791)) (node (lf 11511308765289750364200) (lf 9150539923744552026166) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12691900407449987481672) (lf 13288128520) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 9445854497302812360888) (lf 8707854098070271393852) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 105557411659804) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151800) (lf 9150593980134220103758) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 7453367388276404027404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375377)) (node (node (lf 30239724216359) (lf 7822284270745919422504) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212802) (lf 882786897200971796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803273) (lf 134151559610406) (lf 136905372803273) (lf 136905372803273)) (lf 3211591))) (node (node (node (lf 40133315338245) (lf 136352529055772) (lf 40133315338245) (lf 40133315338245)) (node (lf 102816619585683) (lf 119858445107246) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 1044943972181205062) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 846774592386596914) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 900799095143563280) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 131953878499386) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 103359999082504) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 1044942872669519940) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736230924) (lf 1116998268757737500) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111478853765) (lf 136354072559706) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 8707809035685718540300) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 1035923583082487942) (lf 117659019165736) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 61028197556295) (lf 1044926379995160614) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 828755795830571050) (lf 15906726059) (lf 15906726059)) (lf 3195219))) (node (node (node (lf 13624270987) (lf 548916) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 954868679756480564) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 1044950569250971730) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 8117450199120411656248) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 8043681215233716191248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026797) (lf 8855446067257749012544) (lf 35738222026797) (lf 35738222026797)) (node (lf 15034196186) (lf 1044956066809085960) (lf 15034196186) (lf 15034196186)) (node (lf 9445859000902036996286) (lf 990902974870650954) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 1008923970718318620) (lf 1269903) (lf 1269903)) (node (lf 127008023060679) (lf 122609103093768) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 9932832788) (lf 6912794663) (lf 6912794663)) (lf 3506479)) (node (node (lf 58827831877675) (lf 7379517379178834346028) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101190289) (lf 14093639762) (lf 15101190289) (lf 15101190289)) (node (lf 1080994218402152620) (lf 129754720993336) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 155653) (lf 155653)) (node (lf 102816082665643) (lf 7822257251347178405932) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079569) (lf 14967079004) (lf 16175079569) (lf 16175079569)) (node (lf 7584211023) (lf 115461338054716) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 13087752250) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 963880277192015924) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 129749620613208) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 9002902921859335503928) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 8043708236831480463376) (lf 1237015) (lf 1237015)) (node (lf 35738221977645) (lf 136352327729216) (lf 35738221977645) (lf 35738221977645)) (node (lf 778331) (lf 8559955859918876213260) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 9003002015344788996178) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826967) (lf 1117015860944044060) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 127550328922120) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 801722103438393364) (lf 16040911047) (lf 16040911047)) (lf 3309875))) (node (node (node (lf 873778601320824964) (lf 3195253) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 59927477723149) (lf 117659287601196) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361361107) (lf 101161445818424) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323242088) (lf 13288276038) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 14228676692) (lf 1140973579) (lf 1140973579)) (node (lf 1515577) (lf 16107044916) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1098955282677071880) (lf 53332287348809) (lf 53332287348809)) (node (lf 66527500640313) (lf 909830484728037436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101165808402580) (lf 900812289282998300) (lf 101165808402580) (lf 101165808402580)) (node (lf 1564855) (lf 9150566955237920948296) (lf 1564855) (lf 1564855)) (node (lf 15101304993) (lf 134149814779916) (lf 15101304993) (lf 15101304993)) (lf 3293443)) (node (node (lf 319523) (lf 6863008542915004121128) (lf 319523) (lf 319523)) (node (lf 13490512069) (lf 122604942458892) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803303) (lf 97867675353126) (lf 136905372803303) (lf 136905372803303)) (lf 3473729))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971431) (lf 8265006131814288850990) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 1062957277017636932) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 15570108504) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224988445433233416) (lf 9150341744470226436112) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136901614297257) (lf 131953610063926) (lf 136901614297257) (lf 136901614297257)) (node (lf 104575551798932480008470554) (lf 15570108424) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056315) (lf 8117459212916736180292) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 426012) (lf 51129237069845) (lf 51129237069845)) (node (lf 565315) (lf 9150548947436481200212) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 8707745985290935238668) (lf 1925351) (lf 1925351)) (lf 3178773)) (node (node (lf 100617059377319) (lf 7896107275837910876200) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315480645) (lf 81370236518420) (lf 7315480645) (lf 7315480645)) (node (lf 9150666052579048063144) (lf 1044926379995103270) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162443))) (node (node (node (lf 9740205152083120300038) (lf 11543085091) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 133053390700723) (lf 136351119769646) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510330785941) (lf 122609103208522) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434528969722038816768052) (lf 7305757431078695960632) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161207443) (lf 7084369458605781860368) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 9150485886046581620800) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321755) (lf 990899676335603720) (lf 6510321755) (lf 6510321755)) (node (lf 2105583) (lf 9003002007648207601732) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 981894675969933340) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 105012755791880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 8707854071681992327180) (lf 15638241477) (lf 15638241477)) (lf 3227943)) (node (node (lf 57728185999399) (lf 9150666016837537234984) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893198023) (lf 945860936517435434) (lf 13893198023) (lf 13893198023)) (node (lf 15772246187) (lf 11946098738) (lf 15772246187) (lf 15772246187)) (lf 3178841)))) (node (node (node (node (lf 155659) (lf 3260777) (lf 155659) (lf 155659)) (node (lf 129205167038635) (lf 9150449846254446313516) (lf 129205167038635) (lf 129205167038635)) (node (lf 131956429406352) (lf 15838576703) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194343) (lf 129754989428796) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946296333) (lf 1008916280780783688) (lf 1946296333) (lf 1946296333)) (node (lf 101717107957927) (lf 1008919572671742004) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 1062977062656868447) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 1098979471933505592) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237127) (lf 116557896908816) (lf 1237127) (lf 1237127)) (node (lf 106115557187757) (lf 9150512912042392404040) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827035) (lf 93467883945996) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 1062977062656868440) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 94569274638376) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 12818939916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 8117414150532183326740) (lf 15503777959) (lf 15503777959)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 15906218155) (lf 136350985551916) (lf 15906218155) (lf 15906218155)) (node (lf 133605361344659) (lf 1044938474623066172) (lf 133605361344659) (lf 133605361344659)) (node (lf 1657395039200706664) (lf 134153707094086) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301985295) (lf 14631329882) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558569) (lf 7896071254737473241142) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526963769429) (lf 1062940778772611080) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554745) (lf 9002920938456868274236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 900814488306286620) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 136352864600136) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876645) (lf 8707691942095406694412) (lf 876645) (lf 876645)) (lf 3416479)) (node (node (lf 15369347241) (lf 7822239234749645635624) (lf 15369347241) (lf 15369347241)) (node (lf 1663051) (lf 1062972117002059788) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 108862791794726) (lf 136904835915945) (lf 136904835915945)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 954870333050617872) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 7822320302841473335342) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076869) (lf 1099000917779185732) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662515) (lf 129757136912476) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956877) (lf 8264916043329066860560) (lf 9731956877) (lf 9731956877)) (node (lf 16711688377) (lf 7822284280641524072506) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 882806686598234120) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 8117477227315245695044) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 900822184887795740) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 8265123247394833252438) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 8707754992490189996044) (lf 1925315) (lf 1925315)) (lf 3326229)) (node (node (lf 127005875314855) (lf 7822347321140702724136) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315480589) (lf 1062930883168428052) (lf 7315480589) (lf 7315480589)) (node (lf 9150666052578913616040) (lf 108863060230186) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359055))) (node (node (node (lf 5033271307) (lf 1008901980485607470) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286643) (lf 1008906378532012084) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206597) (lf 1062960569982378058) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205973) (lf 8117414170323392626744) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7748434236364146507923) (lf 7379562399781945344016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 113262583201856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241869853) (lf 1044943972181000200) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 8707773038774536716358) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 963883575726948380) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 778248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 97866467393556) (lf 1941733) (lf 1941733)) (lf 3162411)) (node (node (lf 10920940896786378440712) (lf 95669054717996) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13893165199) (lf 13154902084) (lf 13893165199) (lf 13893165199)) (node (lf 7584194661) (lf 103366441533496) (lf 7584194661) (lf 7584194661)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 1053944579064430763) (lf 8265042159511796252716) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 102158438020456222141603906) (lf 16376127604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 115461874925636) (lf 16040943791) (lf 16040943791))) (node (node (lf 95117487743109) (lf 13423370312) (lf 95117487743109) (lf 95117487743109)) (node (lf 135802102669479) (lf 1080980466318344244) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 9395339272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 882808886963765308) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 119856431841296) (lf 14429642899) (lf 14429642899)) (node (lf 12685099180) (lf 8265096218100487585864) (lf 12685099180) (lf 12685099180)) (node (lf 70925010313305) (lf 107761535320076) (lf 70925010313305) (lf 70925010313305)) (node (lf 17248821441) (lf 9003074085033454960744) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509830161) (lf 9150368779262130241576) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 882810539720867852) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 8117450179329202356244) (lf 66528037642281) (lf 66528037642281)) (lf 3359035))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 15906349229) (lf 1008901980485484590) (lf 15906349229) (lf 15906349229)) (node (lf 8929206034056095482002) (lf 909834883244310596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419347177) (lf 129755928952906) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892722831) (lf 16644595832) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023605) (lf 105565330604086) (lf 66524816023605) (lf 66524816023605)) (node (lf 12691792317210438565960) (lf 12348489736) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905641238713) (lf 1062952873400926268) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107389979) (lf 1008901980485435420) (lf 6107389979) (lf 6107389979)) (node (lf 106115557171361) (lf 8265105228598277226574) (lf 106115557171361) (lf 106115557171361)) (node (lf 843811) (lf 8707709956493916209164) (lf 843811) (lf 843811)) (lf 3211529)) (node (node (lf 15302197380) (lf 102265856147496) (lf 15302197380) (lf 15302197380)) (node (lf 129207314800843) (lf 12819005460) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789388457) (lf 120957419880486) (lf 132506789388457) (lf 132506789388457)) (lf 3293509))) (node (node (node (lf 13356032135) (lf 109964249595932) (lf 13356032135) (lf 13356032135)) (node (lf 63225878454323) (lf 116559910174766) (lf 63225878454323) (lf 63225878454323)) (node (lf 48933972254741) (lf 108858027212870) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315699) (lf 134156257230956) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 95667175669776) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 109963645616186) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 1098979471933243400) (lf 120410684874907) (lf 120410684874907)) (node (lf 1130536563082215610) (lf 8707809066472044118084) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 85837127663781805736280084) (lf 927847081589604380) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 136353804124246) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 8707773006888699510796) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 127005875298439) (lf 116559507521576) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315628045) (lf 909818390569893926) (lf 7315628045) (lf 7315628045)) (node (lf 16040960235) (lf 127554758180906) (lf 16040960235) (lf 16040960235)) (lf 3490127))) (node (node (node (lf 11476770955) (lf 109964249595956) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 954865381221548084) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364932) (lf 115455096979538) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1117027414004498644) (lf 7305793459875714990136) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10182981046450943836164) (lf 7600959357463881646096) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 9150548936441364922432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 1044950569250865160) (lf 6241820701) (lf 6241820701)) (node (lf 2023615) (lf 8560280150977884684358) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 981901273039798300) (lf 1564833) (lf 1564833)) (node (lf 118211393167559) (lf 122608700391432) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 108861583835156) (lf 1892455) (lf 1892455)) (lf 3457325)) (node (node (lf 15637881001) (lf 954857684640104492) (lf 15637881001) (lf 15637881001)) (node (lf 16174932169) (lf 13556768842) (lf 16174932169) (lf 16174932169)) (node (lf 132507057823917) (lf 12348751928) (lf 132507057823917) (lf 132507057823917)) (lf 3408225)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 7896161321232462676012) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222074355730) (lf 1062947375842844722) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8855513644349823500462) (lf 129755526299716) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 94567664820362) (lf 963886881576763476) (lf 94567664820362) (lf 94567664820362)) (node (lf 9076653869361651925158) (lf 1008926169741606964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 909804095508938760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 9002893916859104002108) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416376981) (lf 136349106503696) (lf 12416376981) (lf 12416376981)) (node (lf 516151) (lf 8043744296414825070664) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537184) (lf 9395961868) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3219847)) (node (node (lf 1843361) (lf 900812289283096616) (lf 1843361) (lf 1843361)) (node (lf 57730333745221) (lf 909804096918732812) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 9002956945263654748180) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 7084387489496965791790) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 122608700555332) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011731837160) (lf 127557442535506) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 1008885487810871312) (lf 13892706439) (lf 13892706439)) (node (lf 106115288719529) (lf 9150548930943806783542) (lf 106115288719529) (lf 106115288719529)) (node (lf 1794139) (lf 13556596744) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 9003002003250161090620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 109955995041820) (lf 14698111115) (lf 14698111115)) (node (lf 9445602264933595545760) (lf 131955220676686) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892581) (lf 7748515293456293724172) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 56628540203047) (lf 8265006128515753967656) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 891794096455729172) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803241) (lf 7305757421183091310630) (lf 136905372803241) (lf 136905372803241)) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 1597468) (lf 40134926016521) (lf 40134926016521)) (node (lf 133603213631667) (lf 8855446057362144362542) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 1062958370959122502) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305913909) (lf 8117414167024857743410) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 954842291477315600) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 136351925076026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 990895278289027080) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 1062957271447437380) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 12885426204) (lf 270363) (lf 270363)) (node (lf 1026937276696404162) (lf 131956428636256) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693637) (lf 990868890010189836) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 1035927981128999046) (lf 119858042454056) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 43435743043599) (lf 860290894329774122) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 882798991359115306) (lf 16040943819) (lf 16040943819)) (lf 3277139))) (node (node (node (lf 11476885643) (lf 1597492) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299797) (lf 1008911876090232884) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002017000365523092) (lf 1062964968028889170) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147507) (lf 8560172056890246201400) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981059645553156100) (lf 8265042144118633463824) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35738222026781) (lf 9150593972437638709312) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832845012) (lf 1062970465587003400) (lf 14832845012) (lf 14832845012)) (node (lf 2105473) (lf 1062960569982320714) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 14362001436) (lf 1564827) (lf 1564827)) (node (lf 118210990497927) (lf 115455096930312) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 120956211920916) (lf 16040927463) (lf 16040927463)) (lf 3522863)) (node (node (lf 90067113590792198824411146) (lf 8264961094718503436332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174932113) (lf 1564760) (lf 16174932113) (lf 16174932113)) (node (lf 131957302050988) (lf 134152767569976) (lf 131957302050988) (lf 131957302050988)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 286725) (lf 286725)) (node (lf 96218878664843) (lf 7379562415175108132908) (lf 96218878664843) (lf 96218878664843)) (node (lf 131956429406408) (lf 15570821224) (lf 131956429406408) (lf 131956429406408)) (node (lf 7584210991) (lf 12617187388) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 900827140743299136) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772796967) (lf 1008916274136809524) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 1044956066809110620) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130803) (lf 8117477220718175928376) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175955) (lf 8265069165716397735952) (lf 3691175955) (lf 3691175955)) (node (lf 35738221977629) (lf 7822347338732888768584) (lf 35738221977629) (lf 35738221977629)) (node (lf 778327) (lf 91268860657676) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 1044956066809086040) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 15033171996) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 129749620613128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 8117369114535909539860) (lf 16040911015) (lf 16040911015)) (lf 3424565))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 1351139265865949196) (lf 9150593961442522431532) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 120410819158163) (lf 990893079467360312) (lf 120410819158163) (lf 120410819158163)) (node (lf 1657386792662171752) (lf 120959567364166) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973575) (lf 1008923977362178134) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558581) (lf 16643981364) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769431) (lf 9932275720) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943288) (lf 8117477222917199183932) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12349259924) (lf 1008898681950502940) (lf 12349259924) (lf 12349259924)) (node (lf 1564847) (lf 9150593976835685220424) (lf 1564847) (lf 1564847)) (node (lf 17248821409) (lf 7231952416195958210572) (lf 17248821409) (lf 17248821409)) (lf 3318163)) (node (node (lf 352291) (lf 7084369471799921393704) (lf 352291) (lf 352291)) (node (lf 15638012103) (lf 990868890211549196) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 101166210285606) (lf 132506789404873) (lf 132506789404873)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 109964249595939) (lf 2617319431) (lf 2617319431)) (node (lf 855780147877691534) (lf 9150449847353957941294) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 1062957271447494724) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 15838576728) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784716) (lf 92368640737296) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16711622839) (lf 136351656640566) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 15838576648) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332411) (lf 8707755023276515573828) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237069837) (lf 864791188308672540) (lf 51129237069837) (lf 51129237069837)) (node (lf 581699) (lf 8265123246295321624660) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 7453376395475658784780) (lf 1990887) (lf 1990887)) (lf 3195157)) (node (node (lf 96218610196615) (lf 8265042157312772997160) (lf 96218610196615) (lf 96218610196615)) (node (lf 5033730061) (lf 990873288258060308) (lf 5033730061) (lf 5033730061)) (node (lf 8855486620552901755048) (lf 8707908129171172032550) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244363))) (node (node (node (lf 9740205152083120300036) (lf 11543273516) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 133053122240658) (lf 864791188308672564) (lf 133053122240658) (lf 133053122240658)) (node (lf 134704470319301) (lf 990902975072010314) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724904574675183108148) (lf 7453331383668640809016) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013756563) (lf 9150404794865009737744) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393243) (lf 109964048269376) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555816989) (lf 1062957271447273480) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 8707908145663846449220) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 1008916274136809500) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 76972189384712) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 8707908114877520871436) (lf 1908965) (lf 1908965)) (lf 3309863)) (node (node (lf 57727112241161) (lf 131952670539816) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714443) (lf 12819251250) (lf 16040714443) (lf 16040714443)) (node (lf 9224444023324234301610) (lf 127555295051826) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204227498123) (lf 105564659515436) (lf 129204227498123) (lf 129204227498123)) (node (lf 131956429357200) (lf 15839256684) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194319) (lf 134153036005436) (lf 16175194319) (lf 16175194319))) (node (node (lf 3020038157) (lf 1117002671837872200) (lf 3020038157) (lf 3020038157)) (node (lf 101717107957911) (lf 13825065012) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 1099008064269221996) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 8707854095871248138296) (lf 16577880279) (lf 16577880279))) (node (node (lf 1499287) (lf 8265105194513416765456) (lf 1499287) (lf 1499287)) (node (lf 105565801365676) (lf 113263120072776) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827031) (lf 97865930522636) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 1099005860212703320) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346525) (lf 7084333443002902364200) (lf 4362346525) (lf 4362346525)) (node (lf 1646665) (lf 9396019212) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 9002857866071852417044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506487))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059277) (lf 819750793317351470) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043744303020015894674) (lf 1062954528037240892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 13556711498) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 1117015865977405536) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023607) (lf 8265006136212335362102) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426865737) (lf 1098969576328445960) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456441) (lf 8117513251714218213436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946378259) (lf 1008900880973791260) (lf 1946378259) (lf 1946378259)) (node (lf 96718788228421268288241696) (lf 7896161339924160348238) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942181) (lf 7231970430594467725324) (lf 942181) (lf 942181)) (lf 3482023)) (node (node (lf 11544100996) (lf 9150404808059149271080) (lf 11544100996) (lf 11544100996)) (node (lf 6107553867) (lf 1098983321835044876) (lf 6107553867) (lf 6107553867)) (node (lf 128108608430249) (lf 111061815083046) (lf 128108608430249) (lf 128108608430249)) (lf 3195205))) (node (node (node (lf 13355835527) (lf 981891930814890000) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 9150485876150976970798) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 909835982755938374) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880275) (lf 134155183489116) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715085) (lf 94567664025616) (lf 10805715085) (lf 10805715085)) (node (lf 16711622825) (lf 8265006138411358617658) (lf 16711622825) (lf 16711622825)) (node (lf 121510733373595) (lf 891813885987192840) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 8707773037675025088580) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 1116994970222805020) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 9150566962934502342742) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 7748542315054057996300) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 127004935774343) (lf 7896134297435675148328) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315628101) (lf 12819152934) (lf 7315628101) (lf 7315628101)) (node (lf 7315742763) (lf 111062083518506) (lf 7315742763) (lf 7315742763)) (lf 3408207))) (node (node (node (lf 5033517067) (lf 1116999921649516590) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864371) (lf 1080963973643681844) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 1062972121162809418) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117027414004498644) (lf 8560136028093227171896) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1220629) (lf 8265006115321614434320) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 9150539929242110165056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 1062958370958917640) (lf 6510321749) (lf 6510321749)) (node (lf 2056383) (lf 8560235114981610897478) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 981897974504865820) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 105015977410568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 101165002326036) (lf 16443547845) (lf 16443547845)) (lf 3195179)) (node (node (lf 12416524455) (lf 819749693805723692) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717255) (lf 13154115652) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194605) (lf 107764488110136) (lf 7584194605) (lf 7584194605)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438154) (lf 9150485875051465343020) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 102157552558725185994768402) (lf 16375513183) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 13154058308) (lf 16040911055) (lf 16040911055))) (node (node (lf 774698310208405636) (lf 1008919579315667022) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100617327796375) (lf 14227767348) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 801717702841434120) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 8117450201319434911804) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 9150593946049359642640) (lf 12282159239) (lf 12282159239)) (node (lf 12886450348) (lf 8855392028460266979400) (lf 12886450348) (lf 12886450348)) (node (lf 53332555800609) (lf 108861046964236) (lf 53332555800609) (lf 53332555800609)) (lf 1157561459784024256)) (node (node (lf 6510092321) (lf 95668786282536) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745223) (lf 882782499154460684) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129453998121) (lf 9002893894868871446548) (lf 62129453998121) (lf 62129453998121)) (lf 3391803))) (node (node (node (lf 1155205) (lf 3539321) (lf 1155205) (lf 1155205)) (node (lf 15906218125) (lf 11677368366) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 1004413780731969604) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 134153975529546) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222795) (lf 79168327090192) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119913) (lf 9150485880549023481910) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495457864) (lf 12616957960) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 141303956185273) (lf 1098981670956761148) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 1080959575597105180) (lf 12550627475) (lf 12550627475)) (node (lf 141300197728441) (lf 9150548944137946316878) (lf 141300197728441) (lf 141300197728441)) (node (lf 942187) (lf 9002857861673805905932) (lf 942187) (lf 942187)) (lf 3293449)) (node (node (lf 15302230148) (lf 7379562412976084877352) (lf 15302230148) (lf 15302230148)) (node (lf 129206509461643) (lf 9932890132) (lf 129206509461643) (lf 129206509461643)) (node (lf 136904835899593) (lf 127554489745446) (lf 136904835899593) (lf 136904835899593)) (lf 3342661))) (node (node (node (lf 891803995751956615) (lf 117660831105052) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 92487031301390908245950482) (lf 8855401021365870575662) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 990900776048754758) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 6936804531906789441586) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 819734300642934800) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 116560715481146) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407790235) (lf 882808885621522440) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056891) (lf 9002956971651933814852) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 963875879145439260) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5704851525) (lf 123159932829786) (lf 5704851525) (lf 5704851525)) (node (lf 7852597349) (lf 8117513225325939146764) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 819750800968704134) (lf 8265105207707556298792) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1495254454881517580) (lf 990883183862710310) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16846266603) (lf 129753781469226) (lf 16846266603) (lf 16846266603)) (lf 3539279))) (node (node (node (lf 13624254603) (lf 117660831105076) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 12482723892) (lf 33538930286613) (lf 33538930286613)) (node (lf 990909030104334484) (lf 990907373118521426) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 134706416615636) (lf 7453367412465659838520) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10182981059645553156114) (lf 7822320286348798918672) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1548349) (lf 117660629778496) (lf 1548349) (lf 1548349)) (node (lf 123709890978005) (lf 127550328864776) (lf 123709890978005) (lf 123709890978005)) (node (lf 1958111) (lf 9003056051943247773766) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 1008922871206674460) (lf 1826977) (lf 1826977)) (node (lf 127007486189767) (lf 108858027065352) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274567) (lf 111060607123476) (lf 7047274567) (lf 7047274567)) (lf 3522861)) (node (node (lf 127555698237606) (lf 11543150636) (lf 127555698237606) (lf 127555698237606)) (node (lf 13893181585) (lf 14966931530) (lf 13893181585) (lf 13893181585)) (node (lf 131957302051044) (lf 120958627840056) (lf 131957302051044) (lf 131957302051044)) (lf 3440993)))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 9150539918246993887276) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410953392339) (lf 860290895269298232) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 134153572876356) (lf 1974385) (lf 1974385))) (node (node (lf 94567463469188) (lf 981901280086278228) (lf 94567463469188) (lf 94567463469188)) (node (lf 9076653869361651925142) (lf 14630469684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 990868890009567240) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077753) (lf 7453376421863937851452) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416458901) (lf 92362466721820) (lf 12416458901) (lf 12416458901)) (node (lf 516143) (lf 8265105225299742343240) (lf 516143) (lf 516143)) (node (lf 12987084341976450695200) (lf 120955675049996) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3252619)) (node (node (lf 12953329809) (lf 1008898681950601256) (lf 12953329809) (lf 12953329809)) (node (lf 48933166948361) (lf 1004413776973873164) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751456828358694338600) (lf 8560280123490093989908) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375425))) (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (node (lf 11142112669538808283150) (lf 102266258800686) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972369429) (lf 990899676537126980) (lf 48933972369429) (lf 48933972369429)) (node (lf 1990771) (lf 129756465823826) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 1080943082922541072) (lf 13892968591) (lf 13892968591)) (node (lf 12953526455) (lf 9150593966940080570422) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278219) (lf 14093533192) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 9003056046445689634876) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698373275) (lf 116553870114844) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151776) (lf 136353267253326) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925349) (lf 882782498684698636) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 88858040197222780681601030) (lf 9150449844055423057960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053955576127045770) (lf 909808494965243924) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789159081) (lf 8117414160427787976742) (lf 132506789159081) (lf 132506789159081)) (lf 3260743))) (node (node (node (lf 9740205138888510980100) (lf 11274616867) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 133602945163411) (lf 9150593962542034059310) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 945866978798223434) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 882803389405626418) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 963849490866274320) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 7822320312737077985344) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 1044938474622779400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 1098986069003272260) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 927851479636181020) (lf 270359) (lf 270359)) (node (lf 954873085387358340) (lf 136354475212896) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564549) (lf 1044912086343942156) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 1035927981531652230) (lf 8855446054063609479208) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12322920488879339946054) (lf 882810541734133802) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943787) (lf 101167015591986) (lf 16040943787) (lf 16040943787)) (lf 3342675))) (node (node (node (lf 13624369291) (lf 900827140072210486) (lf 13624369291) (lf 13624369291)) (node (lf 11363464596172608782356) (lf 1080969471201902644) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1098999269653250196) (lf 120952655151192) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147479) (lf 8707746009480191049784) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 9150485859658302554128) (lf 14295408787) (lf 14295408787)) (node (lf 33539064504365) (lf 123158187999296) (lf 33539064504365) (lf 33539064504365)) (node (lf 15034196180) (lf 1062977062656868360) (lf 15034196180) (lf 15034196180)) (node (lf 8658034801) (lf 8707854105766852788298) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 1008926169741606940) (lf 1826971) (lf 1826971)) (node (lf 127007083520135) (lf 6376062984) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 127553281785876) (lf 16577798375) (lf 16577798375)) (lf 3162419)) (node (node (lf 90068884478223274941366282) (lf 9150404810258172526636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079625) (lf 778328) (lf 16175079625) (lf 16175079625)) (node (lf 130307833233580) (lf 107764756545596) (lf 130307833233580) (lf 130307833233580)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p28458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17461a685d083f720e43b641699e8e05a4054805b00b202ac06180a30056009c004800103f61e4c1a685730c46087411b822b03fe36046b5800306c21dbc1d2871d1e9635d20ffc573069a009c004800103fe0d841b283a5086e11cc7158e471caa15dc1b785318d3a155c29887b883ff15cc0ff834d004e02641b2807708de11cc72783c91c6d07fe2aa8573069a009c04c836500ee10dc23781ff0e3614b47a881b483ff1db40018dcf0792374a001c0070006173c0ff4f518d3a1a7c6fa81ef1b653d2e3dd8f508f2700b40158027000e000c6b98dab0c46087411b822b1c3a372c2e781ff0eda1dbc38d871d10461eec7a98e110f263d2c70f8099004e007c03b81031c2611c47aac3c91c313d2e11b8e1d0aaa08cc6ff8099003e06d40f781031bde10dc34f82790cd11e4e2c6805517da06b40ed824b07d6274a395c111031514de39587928a631c6c296c80910463d2a0fdcf4702d202a402d80ab005200ac01382030ae63d3c10e8d031a0e07ec686822d0452348c68981b50ae60d3401381ef1a2214c42968d248a6315541a6802704f21a7c1b28009000a10dc23784690cd2347c68d8d1d10462094320871b0e3a1f643f3841b09ce12ea0fdc34d004e0024002800103f614c429b836106ca0e9421b84691a2e347468d836f09061efc20c87dd8e461f720fdc34d004e001c00181ff0ede1c743dd8f5303f6345a7a9c00900023d462bb836e9e9f15cc01381b69e9b167c405c71d10153d2e2cf85330cbd3d1e0b480c31e8d3d2624184189e8f00b401580270cfa188c11b8f451e7e1b1e1a686c701320d946bf8e5100ee11bc71983c91c953cfe0168f45004e386c6d581f103693cf616a864304b119f60168029004e350c33e81b48e4f0ea41d28d4a8cfb34840f88d0683fb1c743dd41698152016c02c80ab018605a40fe85790012000400381c10ece1c9c3e0836f005a009c33e86230456372c6e68817869a15cc0fd467d8af20024000800703821d9c39387c106de1d8438d8809005a00a401580270cfa34541a685731a06343468b822d074a348c1b1855508e6167c68e88038d3a349233ec027040609562b981b6840700b40148d1483fb00b401383d7014208ac6e58f450d8e37520b4c0a900b601640168029000e000c000816903fa15e40e087610ec61c6c38e88090ede080c0ff41fd83fa05a40fc80a900b60164051802d004e001c001867d07ae08dc1198f450eea09543b1871d0ede07fc2e78e1d0f971b1c7284255805a3d140dc802b004e001c00081bf03820a142bd82550d8e1e066f18bed1c2235cc12383a7146626447998f4704f2387a12ace1b04aa38a23bacdff0d8e382a397cd0308e634921ebc029005a350c0138d210d8e34520fec1690152016c02c80a3000e000c00083d703821d8c38e876f03fe07f42e7872e8e631594363472f85aa3cfc3978233046e3832397c0290e5b344c11a8d2287af06e40038003000214c4299857b03fe1dbc3b8871d0e3e1d8c3c181bf050e0f5c33e46c7869a0ea41b045d18ade14b6239836487af07e401680290056009c003800507ae0b5412c82731e8a06d47a3834d0ba207d46b78df11bfa0e9c29645d1869a35fc7148e53074a14b6239836287af0f5c1198ded17d638041238e0b03ea0e9c4c843d79a423cf468a83a9132205ae193824682d302a402d8059005a00a4003800102d61e042bc81c10ec21d8c38d871d10121dbc4018169040714b42e785d10ba616742cf86ff0c52205c39687cb07ad05a6054816902ca0584014802b0012001c0018203060605443a787530e621cbc3ca877505b6089c36385550a751e0610e867d805a009c7a44623804e028212ac34d03f70e941b0416b843a02a402d805902d605a40b28161005200ac00480070002095479f857903821d843b1871b0e3a2024401878105aa0b640fd81510e9e1d4c398872f107e1dd411385550a7616742cf867d0c42188c36f4f499e8a06da3c0c7810ede001c002800304b214dc1014f479c3607d46f74f458ace15cc70d4f4190721d8279ec1f51a210956054805902ca0584014802b000e000c000830b02a21d4c3978775044e173c7a081bf0ec61c743b7820304aa00040548059000e06fc3b1871d10063cf27a1c5790b3d3cf6014830b005605940b081510ea61cbc3ba8227043a030c01680270012001c7a1853b0aaa3cf27a1c02d0052009c2bc8f3c9e8300a4185802b02ca05840a887530e5e1dd411385cf01520164003800300020944101876f0e3a1d8c0e08579043a3cfe061802d0052009c79ec0a1036e350e2b385731a853cee0658f398ff23cde40e873e8c03045408c80248bfb180429f85fc8227045c08980249e6b04340858024867f0c8419f4acd80aa0772198c31906612ace06f82668cf31ba43728207049519ce33c85410ce526be55982b5054e0acc4d74ab3959a2acc15489be959b0aac15b89a685ff0bfc5664f3381be3cc632682669e5f043c0944f2d9e5a3a241e98e769e5b0f341e38e7e9e570f4c7494d339a6634d41e88eba9a670f4c1e78d3299d70e4c1d0839d19d53ca62a3825d03bd3c9e37486e104160bca792c0df004a153c1344f23809a01440c54f218586043c0934f1f80720d9278ec03502053c6e11282211a193c6678c8d6107a23c2278cc3d3079e357278bc197065d) (ReplayFast.packedGroup 6 0x3f6605d80b700490d661a283589e4f0c94346810f053d147628187090a393b466be8e090292347a6ccc13b1e4d364e6c9843d08ae114c6c84d939b32112c2238d929b33366422f8ed088630d4c2184fd7864e02cc38e4fc782223f1a769c44b1da51d5e3d587569fab066409045218a0614827e9c5830b913f46306860b0aa13f3e192810f05353f363fb8831906620c27e5c5830b891dce2b987729e0b365c76f843f1dad3b966d08ee508923c127e4c345006603e43bc83588863195c2184fc78a1e1a4c1bd849a9f8b387c6c184491c813f0e0ce8124886303ac2184fc187560f941c64fbf806e08dc0d942f186460bc27dec19d0a513eee01f83649f7303842194fb78b16161c37d4fb5840a0bba12bc1a904ad3ece1a980e108613ec61a984309f5f15dc0248fad8b3e3eae0318fa9901e1cde3f887369f4f043c1504fa58b0607627d1c0a904850bce19182f2849b0c9c1264fa18ae206da686cd0d1a2608846914edb84923b0e30c86150aa112de24184b69acb069c03582009aab0eac1f5838c9a8b351476d839b1d8535161d083951de10d0638a83409a7734ec6a28d41078a35926a2cd3b1aaa0f0c6a24f9f874215641ac4d55879234ee6aa8d53079e34ea7cec6eb0dc21b027cdc3d31ca13e661e98db89f2f36ac0f38e1a9f2b044424c4f938646192432682f49dc70f2c1e38ee29f2305bc0bc81229f1f0c8c324864d05dd3e360d3806f04013e2e1198acc8f6b1fc43da4f8982de05e40944f878ae600fc0da4f858ae219c27c1c7f10e953dfe01b81ae959b00dc0db48058ad219c23bcc7b70e9b1e743a64773807e06ca3b8c3cf07a2328a3b2c5450a8e1b523acc58d15991cfe0798154867b0c8438a81a306791a0e0ca87050a06181c18f80a905a61fcc3fc8841103a1d643bc883f0e7e206c7bf8243018e0324314862b03f215e4023806b0052173c2aa82010ee61dc43f8882d0e4a20143b2800f0a76070c083868302da1b7c09686c505e53e0638a81a3067d3dfe303831f015209027bec5030e0a147a7bdc19f067d3de668a82331bfd3dde3bf87449eeb0d3c288850f07191ade35786b70df53dce22b80f88eff20e43bf4f718bde28a2095c03b0369049e093817102553dbe075843485130c741444f6d8d861eba6e9c3191ba53dae1a7804f017e0e3212fc0250226097c14f4f69806e06ca7b3c07707793d963cf8f6390821de27b0c5030a3e054c7afc7f50ea320f43a84f5d822204a27adc62b0e5f1cbc3e640a18bba187204ec09d002602827acc077077d3d5e190870f05820d027a9c5e107761b2c2a84f5186420d027a7c165018d3d26303862a9e8f01dc1e04f458d96109426e4f3f8ac217642fd4f3d8a06065c6e9851f1dd31e9c3fdc7fd0ff5374e0cb833292670c740dd86070486059c1454815806a002401246c9821e066c15f8128826b1b2409a82da90230c8c368860b0df51f2e01e83608f8b06d401f803b08fd1f0632b80eb04cd1eee0cf80d08f7309d422f80d501f51e4e2bd804b06e11cd60cc81288d8720ec39a46bf8d861b8c35f47499e961eb2391c7b30e461d2407a4783905a20423c0c723104e199a3bac69702360a7a3b7c6550da609a23b6c44b01ae03ea3b3c697023612623b1c8130e911d8635586b10df51c9e01c83608e3f05cc0b8824d0de20a8238ec61104991c6e2b381b08d8f01d404b405b86a2016a33ec58303e6188e149853180a207721ebc11f048f04740c5405b8bca02041df40598da20bba004c0dd01b6062a003c1ef035d000e055805900b602a40018007005600242b9834d004e0d841b28437048e3d3c11b8d81074a17447238e2b1caa14c47a942478ae6009c7a782370f950026016802700123874101c56d036d07fe3bf8839104505a62cf876d0ec1002611b8e1c800f080c1a680270ae60d84003802900560e9468b8f530f761c743ed8d03004e15cc1a68365086e17442348009000a349468d8d1d0c823d22003c2030ae60d3401480270cfa001c3938360800705a4054805b00b202ac06180a300060f5a0dfc3270495026e288861b07e1000e0158027037e091c1a6857303fe026c10e822b1ad6000c1b0876f074a1c746ba87bb1ea5026e013857303660d342aa8361013601d46b583a50c4635d46bd8d690aee3d4c0f787b91ade1c6c35288090b3d07fe7a7821d045617a401385d103fe15542bc8f3d0ec21d8c38d871d10121dbc2cf80031bb21a746e846238aaa15e479e87610ec61c6c38e88090ede16742f78002848f00b4311821d0456372c001876f0e3a1d8c79e8792838338641e48e12837f06fc0e0802d004e1b1c1158e1b17da3cfc0dc8007048e38441d389328d8f06dc2b385711dd106fe0df81c18ae617a401580270d8d001e0048007000215ec0e0836f0ece1fc43e041bf8c4600b40158027000e000410e823304563d1470d87751b963cfc00181b90ede1dc438e871f0ec61e0c0e081bf1ba615ec142878087af02a405583d68e5f210440a452d90721f121ebc0290056009c1eb8203069a15cc397836487af016c02c802704060d342b9836106ca0f5c21b85730ab600a4013800900023d1c0da8f51074a345c296857706de3d2e38d87b89e8f00a42bc8f3d0ec21c6c404859f0d3a347279ec007000215e40e04dd3800e00141398f3c9b9f1ee43b6c8391011)) (q (ReplayFast.packedGroup 6 0x1722850c7131ef53ffe088849a852f0a5c133475b9e6e1d6a2cbc59700ba3ffa84fcd1f1a2a0f0c68c509d83e2402284dc3c71c39426634786faa12f0ebc84ac60907c1424e36682f10ca3194437d5091807606da847c7a70ff61482846d08d07a20f2c709508d9c320f1c718508b8da20bca7d1c0a90c0e3e8a844c7131fc9421e10286e10dca0bcc0bd904ea10b1fe44098f370fe63d8c05486071e921fc40f380c8a107413c840c6ed05e51cae287872aa0ff1f84246462d8e2a412a051c0a302ca18b283ec1971fd9407e80f8628a0f7107c7ca507980720d7a83bc0ef20eb0a94093507382d6093430a8218a0e302b41f1506f8e26412a836c6d309c1412e0cd904aa0d717d42a85069812a024c012506789c2137c20f84fea0cb05cc0c08120a0c70da43428109091941860cc80d0a0bf043c14f50298c0a40a282ec0ab07c60e6c315505b802a099a82cc54104cd415e0549052a0ab00d404c5053866240dc06350518d9a04dc13082f4a09f08140df504d8f820bd2825c2c91ea1412609f84de8ea7055c3a980c6a08f05cc822c18102453d3e7a78156a087160c0ed50418ada06c281fc60507c140f62c6838aa063064481846d9827e1b4c26f462d85ba07e40df46278c5a1b64313503b831e40e63838330a06f1d043d35035816606fa819c709066140c68058f5f02ad40be05990149fdb1c247f6502d821e0b42815c10f024940a605583e0a04f204c315502580ee027a811c1571ebe0dc2810c7a9104106860d08528844f02442f78226a03f405c290501d8e5e0f8a80dc0b301a14066302862aa02f1fec40f50158c2206fa809c61b037d404630482429f8b364c7e2500f84663dfa7ffc0c90e8618aa3a9cf370ea53fc63ee87b286830c841a04fed86623f0676d87a68ebb1ed43ae4fb580763ebe2b381b49f4f37ec6f783d31a211c96392875c9e773cec805480182da20027d1c0c70c521d0e3a188209f3f157c7f64f7386ea126a7b0cc95198e088c6584f539a4239441118dd49e7b02dc0b54f178c220922782c0eb0cae09a2771c0110036040a76dc7fb06e11a0e1918682908b0c9c7ff4097806a025a421c3511f81097e192825e908315a42fb483f864a3e9a41ec3271db520ee1cd8fae907306447b048339b263c12416c02b1ee5209e18c8f3c903b0c8c7f8481b879a3b8a3fec02d1f3d1fc618f8fa28fab0c9c7da471f82ea1c7a3dcc3511ea5147e01987b886670c641994241863e0902100c1a704010ece1a483b286e3140c28f436b868e0daa145c34706e1096618e828a838706940e14243863e090a11fc31f047d06a60d482588f570c6478b432f86320cba196c31906590cae18c832a88330d2c20c436d868e0db21b7c34706dd0dce1a38372882b0d2c20a441d8696107220bc34b082d131628284c487c314241f047298f561ca23d4c7ab0f511e6e3d5879a8f231eac3c8477d8f561df23bbc7ab0eed1dae3d5876a8e871eac3a1416d8ffa05b23aac7fd0ea91e763fe87d48e831ff43a0400f8f3a003a39cc79d0e711c963f887249027207440d47d3903a1f4a3c3c8330f0d1f8641987e08fdb20f43f64797907a1e5a3afc8410ebd1f3642087cc8f2b21043ca478b90821e2a403c813104d1fa640987e88f8f20b43e347e790761f9a29dc8390a751c6641c87188fb320e43ec46df908a1b7a400c8430dbd1d7e41f86de8a77200429d475d900e14ea0b6c75d02d91d6e3ad816c8e531d7c0b6400f8e52003a392c725001d1c86390800e8e331c64007500d807a11bc1b242db86360b6a16ec31b05b9122e283848a891b141c24643df8a120f7a1f1c50907c5106e1a5841a8a33140c28c451b8a06146a7f0c34d1fc114760cb851c8683068c1a04fbd8a163ef278fc34d1e3d3eee1a68fba9f2b143c7ca4fb986a63ee2805c1951ef9374e3848dd29f1b174c7c64f6786a23d9a7b7c6571edd3d1e1a88f46826b0c6c09a4f5986a23d623c9c3470f251f2e1a687ca8e4f0d343934f458a1a3d1238ec3270e3901661918058800f00ec0034249864e09221f8c51107e10d8e1a6836286c30d341b044d98a1a13621afc34d06bd0d961a6836486bb0d341ae43bd86a20ef21ddc35107750a76192829c85430c9415042a3864a0a8a17ac32305e90bbe19182ee85db0c8c176443586a610d2217c353085d0e2e1a7838a893b143c24e449b8a1e126a24cc50f09310a6e192829a853f0c9414f4679816e19e21c6c34f07190e261a78388870b0d3c1c24387869e0e1a1dfc351077d0f061a883c088670d4c21944958a1e125224bc50f092d0cee190833a86730c8419c45298a1614a2270c50d09c1137628684dc89b7143426d44df8a1a137a7edc34f1fb53c9e1638f269f7f15b47df50098ae204aa3b3c50f0ecd1dd619287748e6300e439845d1807a1742803c5630ce1092e0eb81dd0b0e092a802c75903ba160c1d5500381c2040a800c53d0ace3f740ed4fff81c200247ca8f6a9ffb00cc1ac4ffb8ef20d623a5c7f10e9603e27fcc5630b8a3fde2a386708ed320cc3b44ff58222048a3f1c7fd0fc51e36419878c83ff07fc12b4ff38c2218f27f8c20505d93fbe0eb81d9002214f40da4fed8cca3fae1ac87b510513fa606a8fc89fcf0b447f2c19b067d3f8e7c188289fc315ac1b24fdf833a04a27eec05507553f6e02a858d0719) (ReplayFast.packedGroup 6 0x473616a8f8ca39719348e4c0df04d1471e7a587d90832105c29983af06d51c863ee8720a38b3f3435451c3846646d23c0c7810f6545a629e9168a38315ac806442f88d210ba8dfc50f0a1a14441de83bb003e152c21a51bd8c9a09a28ddc0ef030946e6285850d09f5205e01f8816a36f143428883bd0776004c29f8364a36b15c45664fe381f23f8c33351b380763e828d8d1a306e146be25a91ad8fce1eba8d5c40323551c9606b86410e4946ae0c481770ad61c9c0684185830a05dc09151a98e0e18140c991a7a04e0cca8d2c7052016468e80b862aa3431c1c1965027a04e1e928cfc0110a7a0d828cec56d025510be287850d01c210ba7b7c3531edd466e11a9040a33308d48cbc56d212146562868511232717641dd51918da604fc179509f8a560d62846d08d213d463e6818d77078e35ca8c6c19b059a3d4281ec0552079462e38586c09eef0b0c15041a99eee06a28c4d14308291db613e81490ed9461e2ed82310bfd454e2ed85faa24717641df50dd8bca0f027c1c3cd1df53bfe2bb839b00920dba6b2c27d230605244148f830ed9323e2e782231ac9311614681dc985715e486e4c1f851a099a60cc111092d2fe603f808105e52f9634b8efe97bf14fc29e83e507122f7600c83be975f082c09d82ec975300d40818b95803e027a5c9c4c71f710c4e11c832306420c4a5c4c0d90c8a106a5b7c5690ced0aee14382ba801b00340d44b658ad244723c2c7030665198606a80330f09034e8a48c1506460c94132854101a63e2c5c640d3a3022ebc192832304ca152c1938263003e086c5b28bb50c7e034c5ca826b0cc22f7c5f28c1917b9198613d85cf179e06941928327064228dc5408a7110f606f4157853b104619825b2d181176a0c8c192826304ca15042a58327003e086c31f80d322262ebc5ca826b17da117c5b28f8b16de2fe25b2c345179e06945c98b8903ea173c5b28c4517512dbe22f8345179e069460c8c1f17ba07d42e78b6f185631163fe85790eb9306622f803306460c8413e918314ee2a0441482fd22a52ebe607912117192e565d7855f0ab62e548908c44975f0c8c1928c190aba448c5d79121191d461600a801f013131ce22a844918e545be2b0916ea307112c32086669833093c60c518186460c94869517f80c245f67d4859ca2f71a942cf51798aee16728bbc64b1f6145d66258f6d9eda0d628b9c02d06b23db4030516f8c6e170a5e7cbcf22de07bc88751718256048a8b7c325064e3fba8b6c1df22d700440db51698a8a17fa8b3c011036545962a285f68cdf15a433791638a9617da8b0c5690cdd3fa622f8fe8a2bf1a7c553515d8a9619c28adc32306420c42884c32506424422625c04900c5306619183251896448c60c513b809244ea8acc7b722af1ce403151558b9e14ea8a9cf8301f545460f7812aa29f15141df514d81aa09d4894914b9fc620b28a4c323064a448a894c55704ea44a28a3c28b0a6610628a2c41922871f743df51418aae1a7441d51298c8644a289fc1a701aa44f638c913b8e66018a89cc58d00aa077a89bc5bb0d7144d61dd83bd0a8a00640ef513380320262898c565201944be1f2805aa25b15dc1b5512b898e3d1a894c69d08ae1992893c56f08da3c7a135c323064a03ac32b826aa24b17642fb51238c9a0992890c56d046e2b3288fc2fd14ed44763258676a2370e6c2bb911980920a2a88bc5810715445632280d908311e1612b874b0f09444e191832504ca098c2a080150369442688482d0a223190c332510f830605d4094510d8c963ee2885c18302ea048a884c6e90dea1ae2883c5710369441638390538326414a881c42b0939440638585bd0c79194632a8650a18700947ec90c2839306fc12682090392154284ac0ad212943fe37186f10c7943f60cd8338a1f704fc36984dca1f31c3435e50f7815e02c401250f5a06e0cca879c695054543c60ca8520902b01d440a4f7180ea027a5aecf7116b943be23184e0a033165480c4eff82361272766cd3b10363b341e98efe81cb03a4072818aa1db109c27d50eb9dfa35841e38edca1d317bc516498189e613944c050c9883e125278ccf191db140ce27984ef12f11e860088019013d0a5e79482968f2f042486442dd85ba1e5c3d048e7832e40ca2e6c2a711cd13ae09984eb0e7d172e2e5853d0b993d3e0c687410eaa3d3a873cf39018d439610282f2a1c70424342816d0f1e0a220e8c0bb03a20932870c0ff020200923adc75b018d437e20f8498a1af435c09c8262a1bb011c0e150cb8c36432a86bc7c121ae099286dc7150a5143662b9900ca1af195426e47d38fa61fe214dc29b0d2209a286ac25102692b4e1288ad2a1a7037c13150d18236126a867cfd9049943361a9835109b5432e05f824ca1931a1414450c7827a137a83fc129024e040479a47d1a0fe1f42394c7290fad431615e8f5121831b8c37290c0a187081c0df50bf838a09240b586f1217d43060e2824d217f06041505083861a420a85ec205202702fc80950bb837216440fb50b98da2083417950938646424a85bceb71b16117c74a50b58b120e2a859cf35025142c629f854b0ce942be2b881b0a093085c10985e5209142b60d781b1002642ae29f8216a1530afc19e50a78eaa1e9a843c0ab018d420e8438205067e05bc0b99082a14b1bb482750a38ace))) (q (q (ReplayFast.packedGroup 6 0xc1c17c894ea49f153c133524d860e24e2920c6f90dda1bdc3729240a4970bd418852498bba0efa443c0b5080d21564438855060e21d2923c64d1f09491603980710315490e0088013018134b60278388891b19fc1b48d2d091927860708f1c93b3278425289d89f831b943788fff0a5216147e052419f6e077a1f1c0ab07c548fe32e8a80a47b17747ac523b88ee11fc3258670a4731c7c23d52378026085a7c9cf930ce148d62798838a4671b943789136a4631e743d35045a08a4182917c10f05861cd290ec19d07fe183430786e50de23ffc2948fc19f824872916c18f060e0cba915c5470a961872210c421093148a608687348e7f04c4180873ea44f3c143b346138c2e184a69aceab1a6a3a6a912c2cf244943161a9834f09291c7e1a986570aa10af615e90c5038a1c7a912c6e50de2488e2e086c0a4430abc8f54a23821e0b1c39a4a1f943e289c2528a22943f12c42548a20943b287425484a1143d287650e84af1445487e2108f94a43b1bc41c283891f2a3fd400d8465020547be167918a87c712a41f1482f832222e23d5c197060e1eaa3c5c68123d609448f7882f02be1e2c8af51ff8cba2752620c6810e0247fa28dcc410a35486e1ea8d3ea43301e410b5217965a2c6c32e8a8aa42b02b41f1c10906d21a141f152138f1a0a225b7cb6f042e01e406851f7811a24b27afc11b0545122e084848a98833d7c62047d182de13721f1c7d107c53f0600883888f5713cc3d54f2d8e121eae7e087aa9a8b1c142904d2d82ce0f8a671cd4519c534a602491f722f1349e7968d2d1a4e0f146944ef3827e04dc2194cf982360a82677cf011ace0f1c773415d82b633e4677839119cd056e0ad8ec707323b720adc395073e3bca0acc15902ba056a908c4651e39483e7ed8f6b02d523961c480bb02d5236647282ab11b119863218660a41b13dc62c520b827e0bd2904c05503b5338e67b8ceb19c50b960bd82e502d5481e37286f10d8148167ee81dca40348044ff82a71419480e16482cd0b950f861e683e0a3f3065c8fc507380e6027a172c2e500fa41ca900c2ab056a27e28acc04722b147fe0c891ee9e7b0f9c02d8f3ca3fb065c25891f8a3f70604068451d8a3a3ba43d551f98e12423c3d551f79f5201828fac19f1ea147ce0728434a3e31b9437886b8a3df12c48f6d1c50a413dde0e28f76a3d71a043544d319a620f146974d35878e34d28f4c16f02f6034279ec61d1e7a0efa7f4c2751fd1479e01d81ae83933b0c0e450e38a0e438a12fc54f04bd18063478600a3cb156c32f518384fa460a6b2c55b1ac90a5e0288296a0af064c82b50018ae640028ecc45323b13eb62be8fac9903039c6404c65832a3192619c559186507fe13a81fe8edb00bc3b65097815a425a7f6c1951fd92d962318b64a3c71c4c7a84e93822e3a4a8f0c309207530ae0f38c2a9eef043c7bb51038d1e440a8efc19d1eb91ff61a287fc92670ac434089328f571c243d5510d88d644328eec5731f15476e1cf845506b147662af839f06b1475e26383c0a3ab41cc10951d38076040a300c54f0c0200941be849aa3a3002408150d18d2e43428e7c57d0afe1bea8c6c5650e4d457e3408288a2ab159c0fb5109840a464286dc07500e206fa82ec3710fa60f8a82cc01f002a033c04c4fbb80a60e1a7d6c5d50ac2154279dc58507113a9e027818a9d27072c1504c8ba01204ac2b39108990305fc0be8c798ca209a2638cc71079e0f147534c719d2e0f247494c6985f20bf44a140c98c0a02ac3d387a50e821e74409905d0191184e309855098cb02a4873900a904f1c244134c61815618141f14c598346436a628c07f099e0f02626c70f231905560c88154988306440ab4c3d83de466a619c3931ff906162398184982719343384bd98ae207bc0da4bd180020d620ffc0d50c8607fc8944bc981be040a5e0c56f1e3d2e0e13d915e8e8f07bc7c346c38d861d1a5bdd1ab01392dd62a585410bfd2dbe03a821696c70f0c5f84b5b8e721f0a5aac56b0e4d1bce8dc86f2969f3d2c3c94b37832a3cea592c1a70aaa4552400c0df20b24242394c26705e91bce37981770a1a14445c88c13180a0f247b38bf68de705dc28ad12117210f6e2728b5a82ef0f6c8ca8176831307847c34177810a1b9c37b863d0312142c0bb85110a29145e00f81028a2b034420644c38ae63eea1edc4c318260f6c0c291c117e20f1c5fb4501a3a21eba261c3cd17ed1306326848988e22dba243c1970e120ccc774851c885f0e4c1ac43db97822cdc5e483db0796302c6388487085e1a7463244878dce1bcc35c442f981631942178c61090e2cb41d18b7a890f143c1d28c5109062d521eec72907c10f6e59b8bc9170630dc6058c4d187a1a745b186f30dce1ae4285850f0a0214342888b7500520e8c5a78bd11fb630cc1d58b0d164e2c9459083dd07b6145c28a84c3098212242438800969f30f41d18c4d0d3a155c2bc8b4e97070f4459bcbc918d2474c6208c0b1916155c37386f3085e31e435c8c810d3a2cdc1d18b82966f473c2878511166e120c62c8fdb17b22e0c5a7c04703ce3eb259bc50f0a1a14445a783af166d474e0148b829fc300f47f051cf8a1e14442bc857717b23f6c62c4bc9978217445e48c4107962f268e78c6897832f041e58bc8a3a3202c2cd4c41878e31028e7c3d1186d) (ReplayFast.packedGroup 6 0x1bea835c5f320d5437604090dca5d70ff4059871d259f015496752e98b6216942a84f239e46077a8fbc08f23ed4b3e2c68388987b1c4c9678ff3068230f47c052e7859a0d02972c6930935108e1a984231fb14b8e2a2853f0b914b863288264a5bf0e4465d52cf8c223e041a083ff259e4b4a32ec8a5116a197443e52dd803202dc0ee871ca5b7016c8c383bea5b3393471883cd1a3d193e329864f0df54b5e34786fb0ca6127296ac56b06c1461e05b81be987b184461e856d230e0922967c2290ace4b3a969c1f50e354b462c181dca59f09240df804d03e6160c96482c103b94b3632486470df54b2e1e38d24a59307cc7e952c784660272962ce5525870f4c70f52c18ae219da95fcf470da217941795011815a404295ec5610b85423e0cb908ea5771a243438550a55b4284117902ea3ff0bdc7c050f5858e20fa878c5bb2315094e1298288885b1c1487840678d16126a032c42d09c10006033800100c9425630380a90b2d2b265648cc11c8a0e8470b4ac995920e8c1ce8cb89d0b0e149318a098b121bea502d1ff13d127d672482731bc9235e46b8e8485f712a417d4819a07a093430d9262891b1c3429443318b262682121c193066103f6304909501fa090a17dc6050dfe164c3158819103e1f8417d42ffa1ea031a17dc79d09190be617f82fb13ea0be450242fb860a0bec53a42ff94120bfc53d52918b261aa2947d2ad25224a3a95cca19256f2a2c1828ae69a5b151c69652a1a5423864727845f1af917e629e85450bf10d7e01e835ea56b17841dd52b38dda1b8431e5227a44e1dd2958c6e10dd61ae2957c10f054503f63ce877a81ef03f400280f6a53715842a285d70d6e17128d8c705032246c20a7c14b029e35c2634cc6915fd49ee3828b02a43f386c69083c71c65476e01591daa307156c8c14d65805e359214bc0e3052d4826380927a88431a3c21050718c1241c28ecc02d23b1440e347921e99f31a5c67c4f3b8b1a48226aac11522050f7628483dc8e97035c3a54b21a50e355258acdf91bde0e4c6f849d7962a275c593849f1641271694d8f3b05620ae455443ef87de271279dcab7055a2b9277dc3eb1e753b6676c8d5d078e3bea58cd01f0d421a9472949d7962a12b44eb4b15962a2c642538b10a55b4a3c22984551b054aae7238d811ca237a40ff8e54a55317741dd4d938d3a3faa419c8331b26115421d8d9ca54f15842fd52a582f213725a3c4ed09e62d1a951c07f09aa05027f5c55f0066117c7f58668836715b40d952a1a542360c22c8d72a543117422d8e1ea53f0ab415c8abea53b2bcc2548afc8b0f161c0ec46258c4a4a2a4d2c461098524864d282fd12414a6e4db89c9055e26a2314c6292515371e65a8df903ce369a2bec57d0ace171a649cca103ca324a5b7c19901a202cc5b74cad9b8e33fc0f28cac9b8f07a40f18dc6a53347ec39a502183324112312d0210c49248e0cb819112454a5e6fc8def074232d2314d0210c514a5615c82b113f14a4e0cc8122a523392422f8d7aa51f387c70b84571ae52e5600a8b94a51b389470b83951981409e7128cc10736391278dccc11c8a079c6d949d98322146a4ebc4a3163d27164e489c7094e27121f7c9d9095212c44eb40a187de02826e1c049008e370a6ebc03308be3e7a675c049008e36b246cc65711b124b6671892d159333141cf8e1a925b0e8c6758cb8860724b44a98a0706062b226cdcdc904463832501c21f1e36375a4a6c707204e40ea496c92d06120bf4501492d925a0bec4a64d959b36111c6ca528b8e0e0cca944cd1d1c2e0f1c71746298e0e18a280bd0170c4d423e8478dd2a03f37d4722869f1c913ba6382901e91cf065c38485211dd2239a312c7070c4940e68109038a50f0d3c1a683aaa50b08cc40d52838a8209a2940c0e10cb149fe86f84fa884f04e4213526f93160bf456e50238de249ba212c42509fd3cbe2b48c129d9f05e40c080831e690c6e0ce82c31e5d058e18d86810556094436f87910f36457c0b182da9d9b03bc0934d3b832a408a40dcd3b1d9a206c1ea83d11d9d408e04684f3204549f602581c29ce30c044ae4e679cc639c41e28e66a4f71c0c57f4cdb99ae336a93cc5d50bed49de54082ab156947b60cb85208f571c243d54e818e0219fc25391ec99ab0dd486848f1821e3f7a46cc0eb0865235e66a83951d0117362e688d911e117362e682b5055e235a2e6c5cd154d3a660878e98a4eb1974486527391820c1c4715271a2660e22937c3eb1ffd49b60708474a2670044899526b8416020a1edc3db16bd0cbe381832ea4d316141c6442789c2137c21384fea4cf02c402b4e9980a2490266bce99073a0e8c66b4e999d320e7c66f4cdb9d663a541d08cdaa4cb007c13452638b0a0e128fdc17123f5045e058811700ad187629e861ca4c3006400881cb0226015a92fc707245949664ae84e715f1097e749825e92a30be4183895098d331a456c4dc18af2370291cc64d2471223e38292349117223c92c925f094e222a447c88f115d497e2589258a4bb0ad455b4d559aaa16141d5525ba4b2496c25484a321c22c5292dd259163e12bc8708b42911f22a4252888ea4b3229c254888ca49f037c92752578962129c570525595fa494e2528af48c3b14fc30e524fa49e43da916c18f060e48b4853d0a702a14946183898a929f)) (q (ReplayFast.packedGroup 6 0x211c76583cd1a7d2266626888890df3b644378ecb079634fa341d0850d05211e1e2884690df0f0c1e88d50908f0f4c6a8434390de153c011854306860d3400b834f06a20d4c6608e171c724a347128e2f009200b44238d5703c2226443f81b710ea099c6f280d904a244ec10e81fb0e323e340368dd10456347244cccc1069a0d3c9468d5703c2385c0168e2506a638e444c855f088e45d244cc86f069a0d3c9468543002e06dc01183511c92226436488550206381c2388235250922667908d5690df0d3c1a683ab0a9a4eec9b68e468c37181c30288990c3621ba9ddc34d06a2385c1e28e2ea7731d241ac53b78dd61b8435e527d821e0b1c7ef51c58af649f26abc543002e06d26a9cf370ff20dc228cd1c50a31227e3388474897f0d341a88353254238dc7278e41097e227a6a4c6e109b13506370833e8a3702340c6834d069e0d441a984f31a76354c6ab8d411a92146c38083af090610ec45a88ad1156229434590c8a76b008400b8098a76717049434b37811a2cda30dc61b069e0d4405f83f0a763153c2a18676915f0d3c1a98c18914f0d4c25584af094222bc97d88a6813702fc04d511f8a7a151c2d2935092a3252c4a8911e9ea3066c38982bf1ea14ebe37d84d3137149fe93f84fe846308c418b53a98ad24ea29d6c4b1152549ae1f291229373193c219498f827649aa4bac4e509e613bc4ba47d3931e1f4c4dc447d89a611f23e9c7d320e14eae2ea85d70df54596056860920b91d2e3a5833e9ce314f48b24ad19ce22b429d4cec30aa2176c0df53a78dc219629d2c5d50bb640d29ced0cb24924e728aec53f22b94e8e3e69070a7433d7c9cfc0eb0ecd4e7602d8248a16f192c2194d8f80f201ec2f34d89a16e4e746c484531b1d4e7622a84571d394e6e19380b700fe062a9ccc31104754e5e10b82130bc60bc29cac5890d160e329c9d1b30d7d4e4627f84fb271f131c23d50eda1da13fa213c42709f54e1e2a59386a6430d3c1bd93208e9705cc126442b816a02bc1df4115869e0dec08a849908561542100c43f0e95003616a800d04014e363458498a7170644273837094cf0ac45334ffb821e14c20e1c64304de070a07bcffb01ed280e17b8a031a193d7e34b8f5ea713395469282231bb140ae0cd902a8f17164c3c55387841220f28fbc04723ed104e024834b1e961c64209911aa313462488d400f887e003a8fbc1e300c5232e8fb88caa6ef118c9bb538587ca3eea9c1c5e1099a0f029c0c3e5259d4dfe2d892baa6fb437480983bca6f301ec1f483bca56b2d6c625514f8a8e15042e1428b899a4ad2043c4830aee1a7421e8641010e002c14587bf100e197a5efc46f06bd1f7e5ef83e506c20044009914f0711021e320855b09061a7420c87d91046197a007c0d7069600bc024839909061f7c29c853305161f0c3a68739001e03d4043805e8fbf035c0178049090610649bc87dea6f70f941c4531d80920e64241931d082d4de63a6873901ea023402f4eff9e963bfa9bbc64b26eb131c219529189e2390a87ac68d21e940de81b80c48cff19fc2549290a6e70b2487e4fa3831a02347d1532d8e1e4cb299dc53f2675335e66b8ce2a6e311b4261494b928a2544738894aa6df0c8c1908235061d4db62b086370bed4dae263910ca133151c2a085c88a1f143c84c53698a8217da9b3c5690bf54d9623681618ade0d92065c49307190316062816101951e2e25887050f154d8e228844f1b0540ee05591049eab0f147aa42dd85fa40ec09882dc86771c4c19d53618e2647d28b9c559074245ca9afc53d0a8e19da80bd01720153b6e3828edaa6bb1a3436051a38e0a468c21641ed8b2a07b22dcc5d9078116b62d685b90aa11276375849ca18b431424c818b01c243da78ac55d0ab2157c78a535b8ac217142fb5359a1d22d822e2c5450a7e17129abd0d11e7633e29aac3270e22184437d53538d1a20fa9a8cfd10c794d3e2bc859c9903043c19286fb05460bac64052158c12485212bc2ad0376369a0a7c14f1a06053468941c38af20a1c0f2859f10123d043bf81c30016095a97fc03f25fd069e0d3806b0e314d3631b85fc8897120c88d441b81ae112c320841aa69715ac8925349881230f42055347807202629a2c19d02454d0e389863ca6831a2c24a533f8cda19ac2a8533d864e186437d53238b020e1209ec13d26454cee2a58676a67301ec1df53379e960daa19cc19f06714cd634d8670a6671c34339532f827e41b4218932ea66304fc997c6d305e14cb6166833aa65731f42248c469ee71a2c7b953298ade0d72993cc8308ae2f2a992c03d06c94c8e09c8024a643440c2a8506d827e41b298fc6cb0d9e15421b1c03d06c54c768a1836ca61b157c986531b80fe0f0298cc57f0d1e154298bc03900ee026298ac03703694c4e982930a8ba71424282806f0ba60eca988c4651f712e4e2328b92a61b111c986530f9fe20d62986c3591fe24c2e28285070c821052984c4b500921f947a5836ca60f141c281843f096a4bf4982c7d90fc94c0e8a192fc897344b425c93018fd21efa97fc57306c144b6284850722594bf6282850701ae105a97dc68b1f294be6024836ca5ef1a941d185a2a5eb00fc12a52f38e36159c84892f183ea049a977c70d1f7917c62ad85f081fb02b407e4f2d832e3cb28b1c56922c62012976c3250d1a) (ReplayFast.packedGroup 6 0x46f41328015038a06d22d1c02d256a446a2d0c5a30a5616826a6c22925e935060158062941316145044017802e4ea269ec017223d33a600b90ce99b3005c9bf4c71802e4e1a2d6c0170b592d1e00b933e9633005c98f4ad1802e4c624a8c01726a104f600b813c91df005c95d48b5802e4ba2459c01720d522c600b90b2915f005c76748ad802e4982309c0170c2522ae00b8fac9153005c86148a7802e43da0e4c0170391229600b90e0902b005c40a48a3802e3b0a450c01720d1227e00b907e913b005c7e8483d802e20f2089c0170225226e00b8f34804b005c0124551802e154244cc05b26fa4aa48c348978ca6132421a4895802e1d842f1933e82ff05f40bf48778a8221da446c19306650d0e0c883429097181c425488b8652254233fc6ff0cfd094e20192ea820f041c1294869833a21a2444c4a52429221638491ec819716240654883857e40aa440c193251504e6285935480cb04e4032487f8e1249ea3efc3a50fbd21f600b8fd890ef151c91c4875854a2c62434d0231f81097e348825e90c70c74871485d89ea2d1a42dc5bd23dd215e381922090ab404c9074853a1ce0dc2428c79d20e121362ca862a9093044403340c983261c1c06444198572165420c483389e641f23f6c2ed02de350417747cf859a19ca3ccc70123d51d7603b90548e4718c431c92cc8a9f00cc2a7465d9af64d8c6be461b8066035c2a7c72306b115261af81228a8741547fa451b802e1b3436892e8829f053c76844e795a22a0226dc191031e063447744bf89fe136a250ca97060e25e2242cd191c260f4c71a44198e0e469a1b4c5610bed0326064928a86a7157c1ac43518e163fca1a7c70b226d0d36384908e868713c439f42a98b8207da0aac70d244504267268f551c6102d66388eab1d360f0c75d402383020fc2010c559186615dc3ae401d8c1e18f200bc343115e008400e801725de22c200bc01d0a9e008c2a18017016a19d4081865d1f22433425f4021915600742a78543069a0d4c24f84a70042227c451402190ba008417b932d090a2222010c8ab094a2254084801d06a60d34154847701de139c09981550ea21fd40c88021002e3df4459840310a60fd404c851b11350aa676488aa821304244558513003a0d341a984751d95042645584a5003a153c2a1834d06a20d4c33b8477115a41b486684d9239604b43628f27112a21f4442888327660944084868510c60b6c15492130f3102d61a9801d069a11d42a785430ce1007620c8021002e0264250801d0a92223445788ab069e02d41fe889706d20d34708839f19751526457801d106622aa05ac8af0942007444588ab016a129444c84e30652215483e40b5894200742a18549111a02d42e3834d069e24b205ac4a1115e0074445888d114e228416780b50de21b9409384710d79007625088b10f9e22cc45788ab094e106430d87ed0e0a138c9da9287019a1644626801d111218ac0cb8edb103d1fb645788ab094e216a30dc8af1156129c20c84e30042005c04c9287019a16448d8801d87ee00742a486030c0a181c30d88692766288c0ee824c8f9f100c9da8418894322bc45584190042005c25084f7013210041fd889b115a0d3c1a883af0f9e22541b487ec8943128445247ed873e33a2250c7ed115e22ac25088948fdb10640108017080202622a6cdef1be60f146fd44198a9a22bc66c84190fda150c00b81b5115e4ecc42b854d1067129444a47ed90b610662a18017036a1534271854f0046106413387ed154e48bc42886c911120c1c7f647ed8a9e008c1338543002e06d441982c521ea07c409384710d7d10662a18017036a22bc3f6854d083222d49968f2711124ecc42484a5110221da424c875054e21fa20cc543002e06d44578833086e1fb42a685131092222c553928703ea10649b9884c9093150c00b81b5115e153445584a52766225220cc34d069e0d4c7318e571cca39a442484b7090603643229305083120ce2a68d3d113a22bc419489d893e129c4514833913a12b445447ed8a9a008c2a18017036a1fb48e98833115e2274253884f11451fb62a18017036e08a40da854f00461fb41678c4d1a9a1afc0f88f8926a6099c9db924a816b0d3c1a88407081e02d41f84d4d8a86005c0da82cf1a8f11c409347ed8a86005c0db8235115e351c3f688a89a8f22bc2a68cd9894e22aa424c391073e33622a6cd471162153445788aa8a9b13dc42e85430a9a1fb42fb83f907fe21246a7889a9a8f20cc4524d3d8046150c00b81b50206213e1678126909b0c1c444484b8e0e18aa3f6c34d069e0d4c3f6884d0f9e0f344278d3c8fdb0d3c1a9884b0fda0f1c6ad84831a99213e2418d388f9f0d341a7835106a61f3a426c3d3078a351a425c34d069e0d4c76a84831d8d21262a6834d069e0d441fc84051092212c2508369109a13dc42783af1a8e3b041e9839d0fda4db47754d4f811a351c1d788ac9a8f0d3c1a883531a8e120c6a74eed875e40fa440c2a711013ab61e38eac9db341b427d4ecb91623b2624f88a48fdb0d3c1a883531df2120c77647cf9d92120c7604609811a3192242c30710f90f7e24183de87bb0ebc18f90970c1202b43e783dd0fda12142624d57833a13ea419c023069a005c1a98d57020620ca6abc437276105fe0bf86fa9a7f1afc553441d8a0e141420e4847a1d6)))) (q (q (q (ReplayFast.packedGroup 6 0x4c7e00f80c0a63304447fa8c6f114a3c72982c05103ad4c069758c6f02814bb692783d6a157004400c90ab036d302e5d28c0a9f833f0440d524f8076493a975c0cf019a062a974c6910df54b8602681dca5af02ec966c8a502454aee008920ea53f1d641d551b7835e06c400891b6a5371844193870b11de1bea945cba503b94a1e22d8d90a50b364422f8ee4a4f7175c930c6cd0aa1143e28786930aa127c64f88afca48b152c10c523987560fd47ed451d930214728fac18102e604a281ad0350dca47d2911c6d10aa148860cd8bf0a3db15148f646c7806e1b1a90ac03b0245484e0728fb0a41f28241c446958ada454a348c6950d221542900c13d09bd47ce30c8615168e47c28f7c5e10df547b62a58698a3d71ab435986faa3a31f0460c51cf8d321bea8dfc5db0aa13afe2b693a50bfd2aa655482ab15c9124e02984929cdf39bc8df8ebf0d423aca8dfc69f0d4a3ada8ddc6e90df218f2694c02d0ab234a245dc091011e22ea8dcc08b12a539ce90391009cdf39cc737869d1cd5070e34f85570385416e82d81b69d3f0d1c1a48e9e8d771aec88051b78a7a07728d5d1b3024d469e8cb8126853306e45e7865105323e342a851959fb60eaa8c3c1f10e3545d68f48f42972311548ed854f0f6e002c5c851478a2612ca8a1c0df2165408e8ec869d20461eba130c2610aa144ee1f8840ca26f0a142408698a23f0054859511d974a077a88dd18b0d7e15a447751158ad217fa87bc0df004943ae2b784672239439e302894c93e30aac55749efa40227bc4f890e3855e2a9a870c13d09b9433e0418024a19b2c6426c50c58a8a086a6b2ce071a3a39247238d651c71430e98084b2a16b1fa42594a85950a2a9a711c3470696388a5cfcb47173d42ce3288266a12743d47f485c90afe3202847c2e904752e8658c8ba08a370c8c28d86faa0ff3c1436c8f6ea0d7120c06b8641228a1432542ca85096212a454c506986421c4c5d84a1fa53e4a72509ca1f142e284c2538a14a05704ec09b8024a047202c2d04493892642d27fec46726513fa6192810f03153d0e0cc80b303150846108813b210206fa265c48f0992132c6d0c6fb1d4e3bea6cec3e51fb50146028804d031510be2ab845f085d03ae0758657183d365e2ab8f428ef3157c7fe451f88be147c3bc83529b2b11c478e4d919b2a365c6ce84591b21365e22084431b2d36566ca8da09fb301f40c54597815618142cb4fd1943217bc5954fc1877e0ef42f084dc9df304fc17982f100b61c7c836499b8c6618ec37d4999935e266455382af133505de0bb8ef89d4f05dc7534d5b82ee356a504c17714111c8e0bb8722912b05dc44a4fb782ee4b827d6c17727353e360bb93aa9eeb05dc9d749b982ee26e27a7c17721893c8e0bb933c990305dc6404e8582ee4b5a63cc17718f131be0bb92448c9f05dc3274c4982ee4b3261bc1771d09302e0bb8f22980b05dc94d4bf782ee4bb25f8c17723a12ec60bb91ce8ca305dc328481582ee2052072c17701c92eb60bb9092908b05dc4224ba582ee3eda35bc1770d6d1d860bb8760902305dc40843d782ee0f5a123c177048d00260bb80088df705dc37d418b82ee062a5d0c1770c9e47ca5cfc8ef0d792e6e0bb8ea7071103f60dd80fc810f0e5c2ab8086950b2a1c2538a84968b12945a24a93895a128c54c4a919526129c5484b998abe3fa25c8c7391a812dee1158f7e96c719045924b5b8c7e09a20bbc17723723012591cb5b0a191b9e1cb86e68def00440ed46f38ace07c409546e7890614348a191148d87160c2e345118746018c07ac6c301e903de01980f68a1b120c3c9450b8962129c59141858a9615042fd417782ee1b9c0c28b9b186e31bc1e89121173d061628683a9030a142c28884068dcf06142858511080e0f0c5f883a90a1b46ec37941778a1a14448ca8177077514562b585fa830b0614288850d16c60eec5fb41858a2214345b183bb07920f0c28a86e70c6e06148c68c488dcf14541e186f70dce18f45f8850b0a2246ac20445158a2a0f0c1e486f70dce31241d4863c8a2b0f2c28a4b63973217645b18bf68eff01243bf4b6387962e442a58545173222cc5bd8b6297331b9c0bb818517322e6c63783c318912e6e1e783c9186d2e6629f854b0e6225420c2c185175a0f2c637418587aa0f245cf41778a7e15142868511237e3d9c1de8b99002600641b091b71eea0e3c0c2817707aa2e6c5d88ba10ab60ea46058087174905de5cc84e3175a0ea40bb80ef08f106160c28b999e9e31241ea8b989e9f0f3c1e88bac9e6b16f48c586bf024e3cd48d9478f8f3a1e3a79ac6890d0e1bc4459910088fb133423e44e589ca3df2245c68509153be619087130c9d398e79d90d08eff120c06b84b50fca3d2c3ec91468ccf159c731400d8c86156c2e78667104607ec3bf800c817b02e405e88a49dd715cc8484edb8ac61ad46094ed58f8241b2768c3d51c391e2e155878a9d9f0654063460989e61822765c41f092d3b2604690569d8f226c0914ec38ac619da753c0531d4d16ae2db85ab0aa13b060468f4e9d57022c8294ea99d520f2475c40818102179410b4e69817a0092732c2af065d398e0fa812a8ceb158c235864b0d6a19d272bc05700491aee37886e50d7538c627b852902e2437a6adc5830ac61ac43b092cd0bc615426a7c64d0ae2) (ReplayFast.packedGroup 6 0x22147e68a2d0f322802509ca110332027c013877303ee0ff4201840525fe28349678ce313d7009c0cc809f080a28442018a0d26c227aa508c09f1e6a1dca4ffd1691d7e45b24fdcd9b19f1143e28786fa8def1c2c69e409f813e009c37b906f13191bde15280270dee100c2028a29141e286451689f704ae47f23b9c09f004e263237bc09f004e0b3c4c64257a022283a0d9cffb033201447a181da813f027c0cc81e11ed202ce8f39044813f06cc0dc8bcf03c2027c08786f71efe45d204fc1e104ae1844059906121b600dc04f425783b242ac0eb41b384ae06640f08027080610143b99361141a06cc87f883f13fe37d23b9c1e10332479c686877293d728541a68a068ee707845098631004e1be437686e508061dcc7eb83fd21e628444f589fb037603f46dc83c51b55284e50981e123ce45fe0cc8d0d821e048a509c1e104ae284c9a182d0942707848f381991f7e411212bc1e104ae284c2d28ffb0e6a078412b8a130b4a3fec0dc8bcf03320b1c09192d10162014483990609427095c38581e1142606cc7f986f683673efc0d94a1384ae07841638a1314cf18442c34a13858e1c2c31e8a1303c2095c059906122d21e840ee4a1383c2095c16384030eb20a94626840507fa009c533892d1425095e38581e104ae1be49a88f6922fd095e12b81e10e35095e87a8fd7189a101438583fd03c2009c201929504ae343437690f29a1b07848bf863d036747ec68681b2a52b313438581e1054a06c42b692b321e6284e5098a06a46f1bac287425793f627ac12b8a06a38b01fc1de519f80a2076a8bfc1e11f7e18f28bec5b30aa145ae1718c78a1e71dcc0d792bb1259374e15982b9154d284e50a89eb13f628446e981bb1425404618389309ecb1c0c1964a139eca4042506cf5d142527fe94a8a0d055a27fa7ddc1b903b22e965e78ba49cc73eec79d90f3070904867318f5e804f009c10e81212081459e0bc8083022544de185894491132b9c5768ab515ee222452450ad874632ea50fca1f0962129455e82ad15e93a1674292e50aa11a4e349858e9ec30c8c0c54999935e2662795c03517e136f6029811107192dae2a2838c80fb01f439546f7836206bc29e86f68aeb4efc45842158bc608520cfc049008e36f2013c19f1446009a217c5710d71009e090821d1efe009a030cdff073e32da013c19f0d36100c1fe8121043a187c061877316d644dc0d881af0a7a154c2b88011004e00ec0ee83891fae42b49c48f611ea633ac2ba859b101e1cdc3da806103ce36ac6d6842f1ad134c67958d30a26f2dac090821d0ee62b22795c3cd1e5542ae29e91669ee306c40d7853f00260efa6d0cf5f1b374b3c8684a6783b2467c0eb499993322a9c15c8a66938f26dc4e3892516df13cc413419f824208747bf819e85a7382c65b81e71b51067e5b7902f16d646ec95990ff024208743b9840307fa187c06191e91ec23d4c16987132686067c6d0860b0c1a034449680b10856076c2ba93cf22fa079c6d58daf078a36e2169c21d0ee63d4c9e78f6123f6030c6cd81b1035e14f42a08011002a009c1c481db125a33ac151857504d20b4c02f917d0e66079c0fd8d071b46323c6dc4d9ba3f608740d782d11a1b00ec7ea4b6f843a2dbc01b8f7096df048410e81b10a7e2dba5b5c1212795280e5018d9b1a191e4e44b847a8bd715fc34c453ba5ba0852129cbed16d60e846034121824218dc20192ff1592100c9d690a1256e14ea090c40325fe14ec9d690a102422b2495b412182424f5c20183fd04a614ec10e8a0321560e2429e8545246e06da090c40325fe14ec9d690a127ba4f5c20192ff0a764eb485093dd043a07d48fd8199128e048229dd3ad0a7616f470580c30c3e078420183fd25fe37fc2ac87930bd6382a694c5730e4d14ee9d680c30c3e078420183fd25fe37fc29d8e0b0ab217ac3c9ce01259e36a42bc8cb7005a0e84023917e8bd7030c0f083931a5232da29dd3ad08064bfc1fe80c303c208742da85a903e218dc319863b0a7645ac1c4453b9bfe38342ae8cb7005a36a402381a5068a2fac70093d90af60e543dc80610df61ccc2f58f4b1e8214ec3c991c50c7e44da9eec92d256d4f6e1e28e02a7b3383470183c51bfd0c2e182830b12b94f5e01b821d0b6a06da9eac98116514f4e49e84f3150d4f466e58d15044638728bed17d00014f3e2ac85551c3915d62ba85790aee0e246d653ada0de087418b4a83954e4eb4541409798de025a8f1c19b23c54f36348905e8cfb060433e824ca797087438d53c9816e227a8aad1551f154f1e00a8c78a78b1f2c09353c3891e1bea6aac5e70aa1180630081151aa9109621284fa8b571b4436685aaa7833f4c87953bf806a049a7b4c5671ed11aa637f86a8a4470bd43669222a77b158c6248670928f159c848493b92b624ec1558946a7773124327847aa0e700d483953b58ace3e2a5d0cba10df54ece37886e50d794ec636686d10b594e7e9cf8774a75f1604972526186461bec408c81124c14ea637593a8a75723bc35c53a98bce1a429d2c0e32165482e369920aa73723bc1a753878ad21c8c33b537f98de027a9aacc49100948ce3058b4724654d4e753838c9f63193c7d8535182ea061c068421384260854009853f036d489e9138fdaa2db07dc2b6916ca67f31247c2533d852e0bd2994cea70715)) (q (ReplayFast.packedGroup 6 0x66474291708cb30c9497441b3a0c202bc05891e902820c948fd819908060ff43f180b51d0a43fc15181b3259e14f42a386711426048c7ff87cb114a19ec32c4a13a0c202bc058819923f6048c3e588a514251476573851d16513afe27084df08c213fa3f1c0b51d0a05048fd8403085f159c9e085c8816b050405a8ebf1e4a3a14385868d0fc6097421789508fc71a3479a80150fc53cd634691bd0d713c960a080b50d1a1c2c74283250c66146c9e38fae816b3afc7428141064a009c0878f5107fa100c79a92ff1e4a3d3c9758233027e3d9c7c482a509f602d47e98fb91ef53f4e5648b289f7326044138ae709622c127bdc4fb1c86260474c4f4f8282043c0138e851e4a096c0cc9061242a229a792c10f064a3c9404a8f4f25d53da68e4854103693c960cc810f20c202c4057812300763c927a7c0e7250606d279ac40303323afc7428141064a009c319863b2132159c2e48fd31762424c0668faf002a09a48b5908e9daf11149438ed69dcb00640ed4ed3864a18e43188c8125d53afe01381411d0a17d40cc810f22e13a664c38aff060e2a8a743ce431a3a0f2c7174e85a45e0502554caa9054e497273ac3991ce9366e32784989aab08a49254d3d84160bd2686c4ab130d31a61e28e8684c309841794c3781ce062a506c0930ae9282e60783d3171927fe4c08f2c91131c2c35e41419112009c0498141019e15d24fec64d2581252e88f81b48e53007c09d8728925717cc88d4889a3f6050439a486f82223ffc37a8e848a3343fc36044ab89ea2d221c1c3c51d49050625581f5095610140a080270a3242840cc83fd10de024c04a8ec71136222420190ff256646ec0668bf1114a2ca40f7822b035a4bfc9338cdb070631a41c282ef0a8e2aca444c027046e21be255819907fa146416784050282009c201906123f602bc0588123114a13fc2a4886f0476016c40d486fa3f6066409188a50a92101427f91e926a20ff485080270be617d431891230c722ca466d8c69175a1b647dc8a0b070e196467140ad926a02b44b84519804e08cc28c474f950a2ca43a7929d245a48245af474f930a12a44bd45198a3246ec95984ab03320b2401391e923f6048c188822925da0bd232cd25b16bd12ae0138199095627f404980951f6a3b1a268ccc9073e387a255c4ab13fe1342255c4ab09a3428449582d0895706642028519256612ac30591fb20c2048c05780b108563e1c01d8025084e206a255d3430c7a1c2c168442196321962130c20d04c20bc20abc4d109f505063a790a102820a940138157095602140498095141a100c0cc889b02460ff407780cd03ea07bc11581ad25fe43fc95991bb1fae062c5f8812d114a499c1c18c37070a21bc37e854711122acc177923512950e0e06680090842437c1c1855115660164980486f870a151c55982ef10dd310662084b124a2256a620c963094e25a2437cb45096221ba5a2c50b16592cfe2a585e30bd61bea506c027046e12aa437ccdb094a222c57a44ab82ae05040138403095607d40d581ad26a247a48fd90ff07fa0d840cc906102463d3c05780b1114a19ea255c14102ae009c2f985f526a247ec3188639033241840918513015e02c445284ff08061f2c21580270356229c0708a0b095621ba505d2371f291d3e3a789ff8466009a4fcc89d1aa91d3e0a081f50e9d22268fc88888e9f100c1fe91fb23d24d440ab8141004e146487f819920c2048c05780b1114a0d7c33d81ab1e9d19ee33983870956284a28cc235004d055e167814193fe283450589ff080616440cc82a5004e0bdc1fe89f9010a024c04a918d045e226c8178fa50c6618ec06682d122b64ef418692eb025a048c0779221001222940a0926706ce4c8c86f841f0cf611d427181570e0214643808839096225aa0abc98b0322055c3a78b3f274629924fcc19913f2282a510ca17193a0f146514a1787a60f1c6794773949e06ec55b46bb8ee61aea505c19907fa27fc0138a0b142e024c04a889b1442229407f82d101620c843898f7b061a4ab4201818b0472050495990ff2686437c61b858700ad28860138a171433024c04a889b2525285e5058a15833241848fd80af01624b32508cee5250a3b4c6c84a0b88064bfc0cc8027141646ec4f78a0b237643fc201819907fa27fc83091e923f602c40918a110256402429e83891427338c90b8e48942312ac01d8f4e941727fc0138a0b0472283685082d09417009c2fa819923f645c2503c32105a112ae28989d7095612c45a247938f2611fa4ffc027125616c44fe8095036927f60cc89f9a3f63ed4091492b8e160664495863d23e240248838123006e47ea495c70b004e17cc31885f51f7e24ac9d549ef819a024c04a8bf11d8d27ae44589c0925706649a8906123f6312405780b10246229433b485789fe132423d483589e625723f1c42f03691dce24283c5079a3de235dc48521361cb2277c4ef15e1009e3b9922f004d027e5038a17056a27ca013c027013e4d843f189ef013e1dcc38585bd03ee27fc88086bb1fe63a648d98fd48fc710143b9802712561f8c91789fc8fc706643b983fd080a009c4958a1b013e4d845058a11144e27ac50985bf141a164442b88350fc6418c7ae8a2092571dcc91789eb004e284c3b985bf0332027c5088405141a16449b08a2d142a27e4620892a942b) (ReplayFast.packedGroup 6 0x333430f81191e76275c6f78cb51bf237c421b802d0aee402443a8500935310bc6f64991837a4a7468583ab07ea3cec3ac861123ea413c91341bda53a43fc8c591e3107e266466991f50e3a4a7487f883f252e371c30f8991135237bc65a8da71bf206f4684802d008e349e7d5859c99a74a7487f883f23c6462c4cc929d07ea049c0138cd3025614f429f90b5003244cc6934cd3a53a371c87f883f024e3e246858f9501c21f048e990ff02220fd48f192b321be04ac6aa853f05e20eec4f58e66892311ec24891fc999b334c73e83a31999334e1ce839f19a539de73d83c91ced4ab663780989b3701ec0604a85a75e15445688d9a822f2a1408b8e98a53b3ed4093420f841e026294ac20d0aa139d665c81e31b55333e6678e751999083e03b820f0bcd4a4e01b8faea3df482c27d49c98c2233a24dbd1ef136e267415a89c8a4ab26649ab8a8507de0adc159925523dd2a4e02b92931cad2a465538a931521395e04188af1cad4a4e1078024a5170c8c93086eb13f21944177526fa4de2c12943c56b0f953e8e3838fa2a50b17440935283883e123c80f4a1d943a338a932c5d1075538d61e18e34a4bb178c36a519f8a72467a92dc0e304cd495e1ff85fca46f2c8491b5253a726049a925c2fd106548de74883aaa46b36f41d5449389260fc2919c19b116148860138408a42b020424251ef9ba62b9415b8a789a17479c0934895912a47ba548ca91154d326684585509927326464981e903c6342a8fec47b08fe123c93f50b587560fd41c64e918df6282434c4d2b9c3a37fc1128d1480bf00b402f4d098ab215747484c999a5632640f38d088cd31ecc34e90b48cc719a429786628a631d642988066a3df1ac46248ec2a36315bc236835c8b171d9c3ac8495092e162c2984ccf873e0e446674119a6ae075c79d81d902324b92774c6071dd146362c085c6a2eb038c13451718bde279a8b6d0fb0f824cc28add0b30f82037c23c4add86022b72250c4a115e142ae8558ae6a1e71acc62490f292ef25dc57850ab860e25aa56bd0ab071525de4bc82fd15ad217642e8976a23f04f48e250f38daa47aa86dc705169142ae3b28a08898b04cc26250a18bb2314284dc13d09c1424e58c84dca0c71bc49d44ff78a7a3fda61bcd711c1e09d46f040e381c630da76bc0270bf93646306858e942328446c8845d1dad4116386935ca05f1a3435c4d27877e349a811cf8d1081407e7dc83ba9ec3475c2a59374951335fc72982751bcd166607380e31ec20992198caa7066226742ca8a8886631664198501996aa1a7490f50119f720f027fdcd6f1bfa09d46ef4fd798823012768cfd71a2a3b4470c4fd79fae0f3c1e88d229faf3934731c3d31a3d121673184848b8b17742f086b70b893f5632686769fa74e3c23f4fb98bba47ba755d2491d553dee6ba8e2d04fa38026d0cda1006600c46814f69a67621027a7cbf72515189630386249e870c245404f35884a11ea792c3250d1a3e325a2c6b316893b7e7c685f69cc7398c84d8d229da74cc427d4eab8f721bea731c3c51cc53a3692483bf077a1b3c8f54e8b8dfe3e8a742c4fd1ede11ea735d3830df5398e1e68d149cbf13c44b541ff83fe37826f9ce07044a34726eed3630cba115c727487590ea407c6fc869d1bf9376e451824c9b4334540178d7299af07444544c7183fe383a620c54b26d1301623f847b09ee10d25d2c6f105452e8679d858d10a92e467038e4904fa35ea3a2d1c70e892d5670f92cb1c6d14062ac850106b12d163568f8d168d287e6f98d11078e37ba509c39f172127fe1ce90228a371c2c28d49c586123aaa006c2730019186e224861a861717bc4fb42578616095a44ec60d246521de0c193a48a3f00cc28f47e38a7e31c2365c54b10ed1b1e01d8f68864f08ac3634211816e0842065c3271e85014e02980ca80cb1b2c032474f898e118429f83c1003e1504219473585be1504114853f24ca086229cc1b91749104e29c84128bab1bfc80c451d89e646c2273c1e925ed12ae2ea8c04880b17d4459889d0b1d098681984ab12ed074e3ba81d30e3d04de09b826088073a2c7468e6b1cb200346ed43fd9d2a377476f8edd001a397a173ce071c8e3794724800d1ba108e68c88f6e83ab36e4715850d1c7d06ce44584e68283391c70b83d31a3902d650f89c4804f10140a080b51e4e3a140138fbf0365009e01381411ea2066408781b3010a02d419282e707fa100c87f81230e6a4bac6d082a301de0a940968a85259e1d3c0ea811725fe335c5a2411798820c1c08b41d585ee0c4409f89ff022f495c9298ae6804f06cc0a08325021e4bac066840307fa06640138095016a048c6d080dd11422fc408b85f30bea18e43188b550d224d540bf8ed302ae07545d08474822f009c08b81b302820c9408792eb025a100c1fe8f51010a02d417390ff25660a8c967822b25fe0bbc6718239085f222c57342e78282043c05a84031d0a10ba11cccd71652335c3f14117804e06cc11c82f702820c9408792eb08060ff47a880b5022e43fc82f82a3054a0c44967813f204e147208bc027036608bc8178141064a043c975840307fa3d440cc80b51d0a048c7c4812101ba398c18888a105ce045c14a86330c7605fa3f1c7e313b313cc4b547e393b225aa089c113053d19ee9058310836706cc01391fb0bea))) (q (q (ReplayFast.packedGroup 6 0x381a73fcf2f0f8211ea649c3ab1926103273ec47b256241326f8cdf10ada08d48ce82c3059e19cc62085f71566016422cc4ff0366116473ac2611c1139a6124883d02d61bc4376887d01be4a026f8c0ff020234dc6f882cf233939668f98df990fa06fa6f8c0ff02024674161856d081e05f638b83ab188249e42fb840d0bae0dd4497817d1d2124ae7ca86f5125534de4539060928301ec89148df82d605cc0c080b725ad0bae4a0808d11bd0a3e147829105d605fc0c54d33968a2012693ca8b12d60c0456a4d0986420c8c0d9485190a2207a66cd2511609161e1f99194809b3cec0eb8587009a0fc23e9c371104e1f4a65ac88b150132b60eb8fa51fb902e605c83f0992743b449740b9817239a20abc4fb02ae215c08f818a98d308e47824b17915e048a574d2af05a11a4e1c086929327181c3028992894725a4251896295bf31446f844998bce1262032c06504c52aae7568d3694d715848c648ad915a1d9a521d31109924f0c53540fd94862aac07e8ae8949b258456f8b17149a3e8c47b4af5a32225da577c40d125f0de41f683e5219d116622c892e85d7062c17591749577006c6224a6b8c9e3eca4d4c4f5125121764ba885c88b31164226844f1d39116675b84591d29266697d876705a124ae0888499119b1b8c46648d9a3222364495492f9d623af42298e9692570bbc17686531de5235e2ca8f4889d313a427a897e919b1bac378850e91972acc133810b024522b646c91911e0912ae0ca908481d303a495140c5811a03121b4c4ab06d11dc635690228bcf1bac37886f50a1d16f62ec931a8b33166413345a98a7a15142a391c9279913463b88ce707aa326a05ac4d10b7a02d449585a88b7b02d492984d1816a1c2c2d28af509a218bc2f988b319b21af48878c488b6b2c6427045a9935213462de80b4841f083c53582b5054e2aea204d2771609083e5358aab05562bba00ec01d0811045e02385791a4d02d605a820f23c6045c0fb85b50b5102d605a81170c3e049c0fb8df51bf232d46f789ff201237f205ac5a9022e07dc8f180b51926371c73a84d10b6b17cc2fa8aa9133116a608b88ca89a30f4c65644a5919a02344974403833a1c44294420f822e26a205ac11703ee3efc05a41bd802606ac97183c0822f045c0878fdf0c662bd408b8325024e3f3c06f863b18f2009c69985b5107e1a4410686370dd6179c0d5810318d247d420483b707ca22b44524117824e2bd469981ab0b5216d408b81bd23be18dc63483f9264618cc0ce821d23c618ec013910f1f1247d4294812917e221dc21b847124460c4411d875d041e29a49468311157e49bc35084d0841f34247338ccf11ae39641398402837b045c1fc8af500b608ac31b8484822f478c0de863718d2045c0938af51a6606ac8878f89094a083c8aa8140841f29a42d485b50c6e18cc31d823b175a083c73e928c841f18dc11d86330c76009c0888a85041e3ee4744926f111649da252ce8314d218cc31d8e7f094a12c45538abd0b5216d4319863b02223a3a741c9f1154e29f41578a6c9cff16a42da8e7e837b37d48fa8f89221e06f408b812715ea34cc2d485b523c618dc63486330c763a6c75290b31d053a9600d80ff0716333c4eb4e9b8c6e31a43198027047639f4204875d07e106f608b81271a6606f408885a90b6a478c319863b221e3e24747ca850a962acc741d223062106f60938af51a6606ac2d485b5037932668c28f1c837b18dc11d81110c6618ec013910f150a152c1078f951f721bec58c93110379045e8f18e830c6e31a45348c991a662bd411485a90b6a18cc31d910f1f1247d459f8bad0e3a086c00c838b251a045c0304e839bea326457a822923c618dc63481171bd932668f1863718d232645348e83022234cc57a822b0b6a18cc31d910f150a17944234e899d4a3a541e28eb49d0734cc57a82290b5216d48f186330c763e2473fcbad00c249bc2588e989933044469985b50c6e18cc31d910f150a17942a64a6b954e29ec1578a6a841f1bac1074bad975a4a5464c4e7d804e44cc88b4af5928e049a55fccb71bfe0e547004abd957a0a9c57a40799d4e062c03c802493e327c415382b5157d39ee44d805695531a4441f4a69955229a273cc0791fb129a65538a69055e29e264ccbad193139de06f8c7897bb0e141c3854517b934be68883d11bed232e0fb8d0a917722ec4654cd199a234bc73c4df187d2062a6d3d1b911d935ae174925c9a6718dc05a45bd8b7a02d2672c3d319c9088e6c08d6b0446340a697c3951d053426733928b085d338e93988f299a737b4666d0ab151531a62df80b4935307dc05a49918302459a2c7c07b031514066998d2f1d360f5474b41bd837a39dc1e78c6887df1bac2c741bd9cfe3a3c1e18e88823305ec02b40b5a53a06f40dc8bcf21fe4acc7c489a923c647d40938f89016a4a7487f918b256626440de8d0b023240541038df50a0240f467189b682333cec67189b71be902d694e92b321fe06f40dc8bcf1f1226a48f191f5024e3e2408c929d21fe462c9598991037a342c92a8611202a413c103850107de1b1c82f80b482334a7495990ff037a06e45e78f89023226a6388819d0272467a08cd1e323ea049c94e8ccd21fe462c4c881bd1a160464308904f062226a2280c58b1ffe01543ac9381114a417c83388d88233) (ReplayFast.packedGroup 6 0x253e0a792a1127d25262b6905a9147442c2de4083810617f22decf9107563fd49a9458f8b7a163c2dc482f8d3e365a3e2c8a3037d179e77f87ac8b0f1b8c2f34459893e2af2041c45901063e1c07690fc860326d4180892888b34dcc04142eb93022d5a041c0590106467409341cb89e62cda05cc195105d020e05c80591f120bac79091f5035a08dc11681ab08b20c94738871724f244945d68e7701063f3c0e588a488b308b4261810301be0bb422c42eb8f8a02e402c812723ea03fc08081ad046e08b451882eb148e377c3e280b900b2049c1168a4701fe04040d6823723ea28c417589f5017201643e28f89024e040407f822d148e3a0c2e6840d046e24bc1768a43075611a460c8587145e0a9c4a788331291290e1168237035a1f142d781f11485291e6208ab29487173405c8059024e040407f8f8923ea290c08891030aa244945778a9294873a0c2c38a2f054e2b1a517ce831276291c3048b008b0f0aac15a84a715590bae553887503e22a9c43a85e90b0e3e248fa8a2f1bea344425382ea945f17a42c38aa7145e1a842538d2505d710344978e5705d617645684a31835a31040e4427784ee35ba517c587154e17340ca8a2f055e24ec7798a30945f28bc7748a6e8f8b02e402c81271f123f847388c41156606b4116922308b11a661d583f307190cf62328a4281733104738819d0f8a0c8419e8c59215203b405c856b1fea1a6473e47c59fae4d6c7388059024e3f642b5900d0f8a3f827ecc19d07e648d40944fd7833a3f5c38a833e9faf067402c8129035a08dc11681ab224a22ba7d5c12b024d3e8e80681269bfb00ec5f84ddf9bda37f41398dde915b22b43ba42779f46360c13b8e0e9f4709e413d8d709adf37b46fe827d1add02e6076856b264a01648e08c59007a4d2c93c80ff01712d5e5ab89869ed70264039807107ad336666c8aa69b0f361c7c64f2f864a0a447c64ef38c1229fa76fcec10f4d3b6676c83109bbb0b3c7c3465d83ce35a222ecddd0cba392422e8e429d4b3a942074eb79f0e03b2026c7590136013202cc0ed269603b411b80590ad649e42fb85db007e4bfc45783a5268a411c89d48b7916e13cc4704d859b0a3ada76ac19d1fe902e61d280b90819016602c919c9007200c6904ead838e22a202cc23501da00f42b58365238217a49a585f71882176c07f82c304ce08dc02c81b30e5a38241e58e029d4b0e9489d4e9d9152077a74dce0b0d3a383a6f8cdf105a13a2e00a8c45983e151c6224e7b85220b8c37d4e5b8646098a708c20715b91f8e67493a10fc529ae70d8d7f1ca62e646f340ed81da239470880ed071e160453592bc9c232b240764d8d866e1c5a535c0ed071e0b3c5354d8b817e44e2472d28d11ca0e7c96f48e599720e64708481988ea2c5c21a40bfa026239205dc819017602fc1c34d2d907a414456e48e59a5a4b3c29e88e49b0f05d42944ad195a23ffa5abc4ed16ad19564888919094e24721b4ced504c903b60768d870cce442c1b440c184c61954179404f809e03026c3c1f501d92c5e936847e92eb410c0088fae85fb39ec012413785fa25d2076c0ed026e08d47c04137846a04da56ec87d02d51eee56e898a826f08dc076813726e62c5c3dd4137826e103a3b8cd2d1e7504de07682bf1ce2310409b83ab081a0f9411b80ed06424cb415f937318820994539919d2512361c3b88c369b0f40645534d859b0a09f413a8e5a9b0b36141398d8a95572aac7278d8d04e6361a09bc22d0ada49ec3f6813704cd2aae727827d04ea3972550c013036927d64fa8e068b0f2a9c51a894315423a2c4704489a4ce2282076c0ed0b0e29cc62086e9221612247de4587846a08dc2c380ed033a03445558b17a33a411a555c0ed0b0e47ec0ce80d1016202bc52683fb224610041678ccd242e2aaa526c19d2599161e11b858701da2c5c74d919d14993a6e076819d07560fcc74d81231ce236f274dd19d162f06ac116856d058603b458b8c410bee449455980591d1306cc7444e959dc62fc498f8102949b06742f481231fea4a3c0858fd714992c5e0ce9125162d290e3278a429d1f00d495645878b0e15b474747e39ed609322c3c7e301da161c11690130815161e0ce8587233a3fd23f1c1ef0fc615b42fb4e8f845a324c823816a9d13344c6ff83c71c052aae5558e9c9cff1c349d54e7d8a463b7a699d01321ba026a491c981154503b6116823701d91f4e49187d294e731047388d331ed125d653c8a8727a63cb217eca7314f20bf449e485da07a1d9c89c44e992ea13a442e4df18d222ba2638cba118e134b680992cf107a34b40b54c93807645447344c71907a151c42a48d9894206cc46c8a108ee3463c13e8b5487db077c16281da849734245f5417d87da0eaa076c5e91be208d4076817d03c20b3c0f78673049606cc25088d91f89092e6c48d710e5a382c7038cb71bfe36a40238559142602348b9417d8ada411c7c8910b036a00440be824b1ed24a3a125c4a105a627520bec24b058e0a3433982ed0366362461b8a9681db37c42b6904720c21dc416181ab059e103c91d9125115e39fc7c8904720c205f464980ec8ee337c411a8f910ada442c0da801518e20b4473e86b30ee139f623d8e7d0f8206cc6f08d711bfe2e647074c719f220a1416385f71882458c8458269036637846b88e0b18e2)) (q (ReplayFast.packedGroup 6 0x4821c1ce4d1cc63862041c47f07fe13ec0418fd3066e027424242a3a1fe48e41514247a1a210d2041c47f07fe0cdc04185bf27224a4c24240838fc2021419b91bb25660ff41f5847b08fe138c1fa83ff086e0a9404184fb21da44cc20f88570706201416183ab0f8248dc1b3822b0dfa482c0d98655048e0654437424794c2415c123486f9e5a18bc69d8131147a45945654857a266184401b88a887070ffc9c884fb066e201416187c1043a06b41158f8b241606cc75a8d850705201689983f507560e3429e93148fc30cdc23f83ff272212123c7c1e71ca50fae19b83eb07fb16ec3c743eb88fe11ec1ff84fb09921c4c190833703360afc1fe83eb26851e3e87f834e87fb18cc2d985a707fe11fc23d93bb272213ec2a883fd083e28ba394c4d507791b9e02d86d887fb169c2d983fc8d6732c465b8cc9001a32ca1fec08309f6215c4fc438387060ff2356cce719c20f3464d4691a1a24742323cf43226d07ce0f9919489b3340c69282751a1d0cde19b8424891713bc57f433789160b3c19b44919cb642ca247cdbb1ad209d46d24337891616fc19b86390c620fd424883ab00b245a4245856d03de17fc0db8011071a136402c856d036e00542ff8b75232e201492b8267062e123c7e28a428923016424585bf07ea495c1d58b75100a45a42b69197036e0044248838c8c6b405497082488c5f256c4ac84a712ad13667978f5e891f175c1d5910b1f1a123c748448b80b241021f5c3ab024628241f58dbc866f01642fe86370c620fd415f80590916495c19b8335064218bc08e83ab012e18d45ba831509b2423231acb75067a0c5427d84d920d918be31b805922d20fd42458335114513662ec805b0776448c369872889174224212c0590bf910860f38db087df32540f38d0686f747bc18842a98a06141c2848b3484c309845544059846a016214cc6b51ff1046629c81de80b3016408c829906f60aa48b1922523ea08b40df42a9824e458c2e082a91f3a3e2411682f323963c9c89c926486f7016414c85691f550a6608c805901da3da4875934b0ad211b473885f722c629cc86686ad0d660c841918d87053104661bd805902324a121bdc11900b202d40dc8bcf06b61c8c459435b8b4e055e2c683aa82330464167805902ae201432486470ce611c47fb85690c7218c41ff872324c205fc1908f45053306cc1758c2882af046402c86390c620b3c0ab4247959e29f45578251148a2bcc5758aaf20e21e3c3cb4157a2164d5208cd19d00b217cc08c85690d6a401c31a862f0c92055c9de411982320164885938682330ffc08c41578cb2281a08cc15700b2441c00a80131f0e08b47df824b0be618e431883f50e464d541df88b3075611dc1bd8435232204620e7c4211251055e02c910700263e1c1168fbf049613ec8c883ab0c7218c4935935502330b3474440839e6a13fa02cc0832112016208ac98b09e62d7a02cc08307fe046408a85f30bea01640e7812722160b4434881570b4e18d431788b30ca2193c14c847882af046402c81cf024e0b44087808307fe04542f985f5036a3e1c00883ab09222c840ab86390cb1055e823910b024e055c91d41cfa33a046608c8f911e42020c1ff8425022a091c23087c1039e08b417681b3186e248c70441cf810617d408c90470c72442c31882470c9e072479087c1084a10442f983a510de049c15283ff0b7e016499881b3186e06cc5538a81039e22dc0c9832f0f461e9c3f087fb1d362a6c442848b14d9091e04186310c72109408c8127054a442c79083ff022a016423c84e309f608b43a38f17232206cc7db8c37039f06cc553920915023cb44a18a611d92238208cc237010604542df842507ea0e94318863908de11a42fa8247064643ec8c981cf058604748ad8baf114a08b43a3811905d9073e7c491f503ee2eb44c781cf1149091e08a8059010616fc212835b07fe0fd41d286310c7211bc23484370be617d40d988ad0586047c3a390d3048e1b9c17590cd07de1362373c6e71d61091e1df8019048d1b9e72e8eaf1d423ae43738dbe848f447c4a083bb048e1bbc26e48ad8366443c0fb8e6f1cee22b45538ded1d06134c279898a89a7393c1378e5c884b020c2df81150be617d402c86390c620ffc1fa83ab26422604161822d046e092c212923b08f64eec27d84c91d21109612586310c7217cc07f842508ea193c21a8e9109a64232212c24b09f646447448c5112820f5a210c4f313c50a6627d8425084104562618083211204541ff85f5045a04ac27f88d91b1239d2130c299279904562618083022a08dc83785bf03c20ffc30f84ff045a23646c482611d7a3ae466e8e9713fe253a08ac0830c620fd408a85f5023e06ac1168c9304963a5208ac5f30bea06ac4fa822d0229290e27f8a9704c22aaa456d3cd039a0a6208ac5bf016a0eac4c08fdd0b1a161c45681151d39020e041805980b217d42f9939a80b3016475b8a4280b3290c2e082cb00b217d42f9870b2755290e093882f1f6a1afa4facfe1024d20be2e086be8eff10fc3bf469383ca20ba110c6e113e90036110800c8c2f185c3494a3188e219ca341c7050d0518062a086008ea706343a9494ba226252a517c5df167d168e3698ef8868f0e5c2d14021868e00820e9c1d319f127d6376916a930346540fb494f9722253a02bc3a700ad) (ReplayFast.packedGroup 6 0x4862b78362821701fc1df40d389ae0f0205ec0e30a3d02b605d8d32808328540859293142a0c5418180bd07ee034c0878199064a31bc0918129021604ac04a83ab114a3f7411588df004e18742a08553220e08cc1be804125d604b420080ef01da0a941b386c9071e288c042843701860dfc19c82910d8e320409f86fd1032138c1ee8f1b084602b44138a351532250c54e81211519108e317883908690f761ee87d30edd0c0e06986c90606285418a810b01a6043c0cc832518de02f421b80c30c8e3334119812b114a154c020837f9bfe017c65b431581a6043c1928a1503320c0c080937e860745fc069410ba45e034e50a81990216024c04a85751d8e199c0858a150456034c50a810b01260c540cc80950caa3b1c45280bd0082009c2ba80ed071e10dc061812b220e154c2a08ab306060ce603e805f0d66331a181c0bd062a28540858655033202540498ec7114a3f74020843701861e02069ca150216024c18a8199012a3b1c45280bd008215d421b80c303c20b3c16481ad04560ce406983030365034e0618437017a0c5432a80270216066450a80930aea025476388a500820784115833907560df41bf885505920b3c07f8401114e0fdc042842301a61c5c28f44238366464417786cd0845195650a810b012a19547d7810b142a08ac32a8a150216024c18a8199012a3b1c07f88a7017a15d4095854115662b2441d8fef102a33343f68d26907706fc72c86e51fcd20560618437017a0c5450a810b0332024c04a8ec7114a01043c0c2d30671195650a810b012606642ba8655059233343c047a1a79e3c5470d4781942a042c04983150332025476388a50aea199c0f08041017a10dc06183388cab066450a810b012615d404a8ec7017a199c56445e7996e36a402383399bfe32dc8b98e0a86073e3c338410b817a06640858f5d024e342c18183f7128e2602181c31502160ce42f392b90332042c9148f5d0605179e0cc810b024e28549148f5d062a0ce42ba8077017a04dc4a39121236a1afc5348e668b47095c2d1410b942a042c7bf4303817a04de47291171591042e50a8315017a0664164803725e606dc29e85411196042c1fb83ab172a1e841c6824b2631042e50a912125e600dc05e8199004e042c08881371fe9042e50a8037036e150429e91b522424bcc15280bd0332009c085811d026f04dc6668fd1185e4dfa09bd0730ca9042e50a80bd0332048c7c8910b1d8e11fc23d810b265201d444b8c0511ca0bcc1818c37026d01860308e06862b285411987810bce28540cc8317064248a48fa81291f12342c40a904b206a4554370933d0629201615382b515851f868718a6e8f03179c093476f937a277c92f89268e5303b42fe465584a64baa02fc05f005a3db2323c0bd1591179e50a8233142a403c16483168b47191c4fb451fa4b648ac2484489899e471221acafd15f62bac52288510ba902b61838827086a25c405689830c0a40742ea4435860e209c4c2442389f62062209c01916d50ff62f387fc85eb34c469a42a38abe1e0212ac027054502f617a803904aa0bd40cc80bd14190fae352883a817b02f407f8101023a4bfc1d28d371dd61d1c24441f38aae07ca1eec99f1342223c48f437b928a13cc5514335998a0e6471442f5817a03fc0808d3685c30f541e58efc8547221c06840c18182232a05ec1990246043408590470ae600fc05e41f38d3a197a0bbc413164904860c783dc81d305e418b831105ea082c44d40bd836e228406840839c3a39546f4851f1b0101f670f8dcb1bc6003470e40798106040403c918101d2048418882e107ae02f408f811d07fe0cdc9568667075643fc75390f700f601f416187c11db211d203ec12b0a7a0e347ca841f24fe0a8a03cc3ff010603a409083f502ee2c5c08e811f02020c4419b83fd08ea0c8c956807d0b7e0eac1518323027e01e4905407d8202047c08e82d10cce01f20bbc46506f6016c76c412187ea03a419a83ff0e260c8419b83fd0106047408082bf255a04842d385b30c660e9c0f9847502ee0fac40c881b26f2471439543eb883e2c648e741f388ca13ec60c8b190df617ac2a58485099e0efc03d83d68243020c08e80e9066a0c8408092ad07ea0ffc389833707564acc9a18a09024211d40f9841f05470bac1c141f387560e3400c924910350486190808307561c4c19b8ff3023a03a419a8101255a0ffc27d8485099e0f5c75380bd1b3503a6041833707fe0fd408e811f020203fc074908902420b0c3e0826304ce11d42a3854b0a82168c27d4121a3020ffc1fe82d10522048427d84751e0a3dbc868837d074e0094959813b00f20bca090c76f13360eac363813f00f24642074c083024216fc1d581e12112195423a80ff0202047c08e83f507fe187c19b91bb25664ab4074841f06fa0bac01281f303662fe440d41f39d623a5c75e8cdd13fe3ae2074c3370b7e4acc8dd83ab03e6272407482f102761ca440d40e9903603a43f04121a112195423a808301fe040408f811d066e0ff4168807d074e434421a407d864a0eac15183eb02420df437284231bf201f40124655810603fc080811f023a0fd41ff846509f64cc484486550b7e0eac27d8337237643fc956927f03e6272474484cf0fc30f5c7538d9a8cab04748448999086b0cdc1fe82d10cce0a8a1f5c2a31fe6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c0d6803521a63c1413485470a96097c03880731fd20c945548e07033a07c474d86bf07b613ec70444e189c219c60d9816f84c606b4115823302ea00d4366816f02f24ab2270c22b046606cc269cf8905d909e613c8d3e864b2c643ae84e0801b379c7288dd5001a394a131c175064a40240ef822b046600d404290fd04c6037c3638fb51f0e4c542a082670ce21a7c17986ed276e335c8008ac909a51a7e131803501be4c542a08267021e05d40b792ac89a73334269467184c6037c119822b0d8e4c542a08267107e1bac7c482f284c700d47d790090d7e098a2d4cddf04da09e46f544d3996e37b47058e0f03d21a7c4f289bf118a1c1c82b903b132a404c4e84263845608cc8048f87159221d487e8aa71bbe26bc4db87751f9e2e841d541df83be1ba413182370b5243fc82f92b304563e1c05a9133200a1be20efc6e904c608dc2d490ff20be08cc11592b305de0cec0d681f70eba44cc37c918b1f1247d41ff901503be151c1ad8671201a06cc75f8e6f05d62a9c2698e6c8df3362c0ba875d226647d480a911d24821c441f884068b7f3c5c74a45a988b200d47d7426382ea00d406f8263023a047c63791330049098e13180b51f0e0ee622c81f684c73e248fa82330676037c1158237006a1bcc9598bc90eba0bcc8e5826904c63c142d486c70a82440c7f484e104be06cc0ce84fb05d60ee42df8eb11d763af475c8eaf074a021c75046cd85e622143668ab28dd305d4192c0351ed50c4e020809c82eb01040ba824b06260c920c3c0e1242105d602086e902ea061c294804108de32620c3c8970df2061c98b8ea4912f1be43748897224218f244bc637004e1cc4192cbed0eba2fcc1e28c0e850f2f3c191832506422f9c5f582871242269a090c4730241223e1d185330a5e07a48bd416983ce05a46154887954e29c41578a80910b0bb485c825d10df154442bc1cd1551215601d8471179110c6348843090a30104205483b9f0e15c41148c7107551f56683865187a636aa29cc53908b6115472145399af611346be428f9bc635cc13a8e1e81c7038c134828f20564202147c651051d14562ec851483b31bac371853903b10a46371829109211cbe1d790290e5e17523e5d0a50fa916fe23a87cb08f111662df92ff08b112564668494902b01642ff42a19322418c150477988be1de2361c1f10d851fb635f8b828fa70e7c8fb47d1808201623c0c1f112e91dbe020875c8e3f07d47d740f788aa0e7c07b46f58a1e02c21fece51198e0ff471546b3a06e2202356c3e507551a56020840c8cbb11647da40db81b64baa249c18109251666292847e851f0a3c2cc46558a8214f455d8c1e8c8f1f0487d90d68c5f0d2c5b14629804e01e230ec637254d185e29487110815101e91084068bcf0c5c2d18dec8b6b0ebc81443e18c521e9c3a0879d07c2031a2c2c82f1a1515ee2ec93668aeb098c132801f24890ee623a907f1ede0ee438f4549a072212a28fcf190a3e486c76e451f87a20f3c6b044f98b020e9c9bd44e98082026226bc0e526ed12fe27b841f1c6214a437587d0893b0c4427e906d00b6482a22cc1f503e202d221ac22d0d2903360668dc11de110ae04d83f102f605cc0c0849d1815109e30b8b1883b30a540ec4153831a02340a94423a2e2263209fc13f1c1507fe0ff8e0e87bb387c66483a11ca50dfe20f82ea866b1b8c9d342f5807a0bd2181c5e3042d0be69618d2485eb15941b042558d3a2cea050c585014106862f78b02833311841b24183866a0e5c85640d18ca235ac37d40cd8aee15ec6e240cb805200bc65340958ab6155472940939aaa0c5a03ace83041e2a442568458808301d4885809300822ea49a84093812601d40c181990252199c8854093833201d40c181292216322c0cc8075030604a48858bfd030e1bd402082cf20c23c747718093012a130c070823304a63e5406580cd13ae0fec1c340cd8dde10041fb838d0a8a0efc84d8d09084e13a461440cb84a60c841d58ccd17d502be7e88e0c80eb01d40cc91f5024e0104795929880eb02bc03a8f86816328241c540af816202bc03a8f7e816714f42a386770d7102c60578075033202ca057c041033227bc0cc802701da01d40209021025637f429f842b090901d602084c30332010405780cd1e5648bc0618a191e563e447fa82c903c24bcc8da8acd03de00dc2a08ec71196484c03a8fc5062e0bb417c85e6815f01040cc80b1080202bc8fd8548815f02c420083fb034202bc16782c90082066497991e901a247ec0659047232e00ec84888a70a7a14fc0708b9b243210ac60c8a03143a4ae417a40af834202c41fd922f008206640139061203603b411d91e9015e411c02d803b035a493c45380e104aa13f440d4255a66243142da41a185920c5c9179061208e493c8f480b1059209540d086e11aa909568f4804109fa0c443698d54816302c402084c281630dfc979837f0082066412a83f723d203441d580af0162411c8489197007614f429f88a7071a0efc18183dc86ff0104261837e87bb13e440d437f86fe009c076819904aa418482380af23d20fdc0d58d3701c23f021bfc04109fd0d8e023805e86732884356417f9f9a1aa2026d0dd0099034e1f3807f01a605fa18acd7f0cba329a181c429097d04fe6ea8e531bce386c7288d7f08be0032096c0550049) (ReplayFast.packedGroup 6 0x197c13b85330c8205a234fc56d1b0215cc2adc55b1ae50b2e2b98d731af6114c2a9856d1b021a7432d8d6d222209cc1378ffb1ae20b2c2adc3d31a050b2e34e8d730466403c18b81e1194e0b2c87489fe82d335e43e080eb050a35a40b48ca68a6b15dc1cb859e87630104207436f82061f7c71443658e9e11841b28013002a3d8206dc0db1b29040e71983cd078a0f240818ee11ac647740818e3307920f1477092ff074a3bd47838cfb098610dc75483b11b3e00ac1b78f0308ce3c4c2ad827d08363984348907e883703543218fe286df0124261843725fe0e3c06b8483238e1ccc1b743b187920f343418d628207040c71983c51c35080606b827d2296460a081ce33079a0f1434f91270206130c21b846f08c24bfc1c783a5195233d467b8d0119da035c24191c71046460c8ee8cde820738cc1e283cd0d3e00e4100846f02ea036c08142019c6635fc2b98200869301048994201878a0f3434f8727074a00e40cc802b224e0d247788eef1dee106c100882923060ec220dc27d07634774751436f831235021a4d12700720664393838f06ca10dc71e804900560d2406b86bb0d863c3c3638f4b0fb2106c1d883af0e3214d41b746c79046460c8ee8eb28d87035c01584830e8a03e235dc0d7009247747c381e10d76120c6a091c70e651aee787827d1d651a7e6a192ff09862694806838f074a10dc6508d591a0a357c6a5802b01ae120c8e387330312312a213c391084d186e30d8041230a42dc8bb84c90a8605cc292840f080e183c9e183f08a87044463785428c37148c27f40dd873e186a06dc0dd01b64612341c04102dd18062a586008ce318dc88d4665a302450a328c02d0fa5124e1cc877e86070c0c82442918de20a42110c6f1092504ee09d8d3c83af1bbc110419783ba151c29e87c503ad02e60cb8041017117ae0ca86828b7b177479e45438082150a246d257080201621f1c4f7091906f627b8fbc8377183c2034079a0de3e1c03c41838306409a03cc66503764d0c306819b00f20c8430785bd024636f47a8906f14ce422430f892d037a272c80783e3192a16fe1e98cb887c708bc0f3865107dd06f67288cc71b8636e46c093cf03ce4d3c04bcfa91a8101e604b8f5120de19940dd934314ce183c3898ff3189a42248f1819b0642009c807812b23ce3e1c01d90090a820c3474a826500f2498c0de892d1e3616cc1f18e51198e079c6dc45b3a58a34921f1c3e3198a32ac34e877287c70f8c117c22f1a410f8e0f3869d1b4a2adc5698aa6845f0f4c70d41bd812e19940dd93430c1e009c837819b23c640247c387131fe60c8401d8e9500f2498c49689ca812f19940dd9343243a183c87f91e30336009c04b8f951fea00f42358079080d025e33281bb268604443898ff3033648747a8906f14ce183c87f90890642009c2038fff1fea0e9404b8e950026492424241bba3c6313411785b3037606f4190819b022231bc0138542837b3d44844871320de478c626822f0b7e0c342d981bb0b220a941908027037a0ffc84c92e30bd60f8c30186fb0e62461436a920d1e3a3ec47e28a96837b06f455343e39ea208bc6268aa7004e0ffc1fc8a8b14e2238c54d83e3151d06f601381bc8b672a9c2c882a520de009c80387cf2132440c1ff81bd928a2a8c4718a9b031a3a020ddd06f03763e1c0de41bb845e41bc7a88027187a3e944a289a314e2238c51b81bb011a341a23ec1310ea506f633284850b6618cc2df8c4d045e199483787130642159c0da812b0b9206f483484cd08fa159c0da812b0b9200542bf8f7514222a0c28f45b3989a08bc33291e320de066c01383ff0b660ea403c84ff0a3e2a440958ff48b7f4b4c8f1422fa11241bc62687131ea2066c19080270c664ef42b381b5036204ac4a58f87002a0c34117869f0ce224342df8fc48d3f28144948deb1b0603cc4d68251136519c61178f510c6641bc8448567036a00540098f870e26252c095900f189a0c849de8665033619c434f805d0d764b1426c46bb8c664ef490b83ff07ea3fd47c893911f623f0234fccb90d3e3324653827507a6332a34fcc91192e09d46524671a1120bdc8378f870cca159c80786bb036116fe7fa8fb0845f18cc83791e30ace06d400a8f870e2604ac6268321277a066c01380791fea17243c99068812f009c04b822f006a16fa01ec03d08d2400a219c43313e51996844906f233516de4e089a3060e24a20e6cf290aa207341334537a64a049a270c66d0b6e1afa269c4d30e021c0c57144d3964e1c24572443391b6022c49e40e5a256131c2a593790866416407244478ace1b0a1f5c1e907d5110e35b8d0a884f120c588436980820cda032c7c106d241b403243db93b22ca2192c09d1a250b5e213850e853f31cc5da418183020a7c97042bb9fb60a7212fc3cf1c6905be0b7809c83bf3784707826f1bd905be131823326e61ba40b74137871e04da0b7c16f0466415400f80771b2a17440ef81b30ce22eba0efce031c120f0c6ff416f806a08cc115826309c205bc2698e0f1bda37841378dc9035a077c04280ef04be040c0708e050576111c2218f79201a382215dca7511ba29ec54a893f05ae1c1c1218193214d097e1198e0f046e38342ad826303c210dc70786431bda09bc70386a1154e199435f882b0de614dc15d8da882df13840b780df0466)) (q (ReplayFast.packedGroup 6 0x5d406848dd82ea39ea2c7c1750b1d23660ba92ac919b05d473e433d82ea0cf2465c1751d2923160ba8ade916f05d473b48ad82ea2a12453c17515ad22860ba9282913705d4879489582ea225244bc175202117160ba85c4910b05d4909484d82ea3aaa416c1751f7120ae0ba9022905305d480f481582ea3a32408c1751e9d1f4e0ba8b448f9f05d49c3450f82ea143a3e5c17527751ed60ba93bc8f6305d49aa479382ea4cfa3c7c175241d132e0ba84ca80a305d4028478382ea2e6a3bfc1751d4d1dce0ba8d5a8edb05d4504472382ea1c8a3b1c1751ee91d860ba89b88e8b05d463c464f82ea193a396c17518911cae0ba8bf08e3305d4395471382ea2ec235bc1750d6d1bee0ba876087af05d41eb400982ea0022377c1750df5062e0ba818a8dab437c20f92a48d9b05d41228d5a8d27010482a45178026145a32ac655058e1afc8c390f48cab0b1c8d543e18326181405583e1110117fe7068d1307a637fa2f8c27104e6360a221c175088516fe37588108b73176c0208814885f004c00f826285a7004c169442183de06b40d5828687df3b2c69943158ada17fa169c01f1c21098e7568ce8815b02b4203425b861a4dca0f2c7110379078e00a825b022506be1f28bdc82f70e3c9c0892c82d306cc0bd85a281bb03746bf414983be2a9a06ec1691b0500be6268aa6804301e4168400d82ea07840108f871f2e078c01780dd1a4244848078b7b006e4c5472882d3220e14fc2a0800d02063d647a383e9232245d482c826881bb00bc01081e1035e371c7c3808501ba0b4c0a48e510ada4104076822d036a009c0098059243e49ac2dc892d232201e42174149804207847c383d31f2d0376017802103c23e1c7cb919b1f3500be01081e11f0e3e5c0f3802f062a46746dc869303c200bc1318314805f00840f08f871f2e078c3fe87b10f060e840f380dd0caa00bc6839121201e2dec7bf8db905a6368c10e827d0b9e3fac2ca85f0805f037432a802103c23e1c7cb81e30ffa1edc3a681e707a60f1c1e88db91b5e36d42b6919b0bb206d416980130eda475c01740dd804207847c38f970ab2079c2b890af262a0fbc0f28db108420b4c0a480dd1e35108611a8f9883cb00840f08571262a0fbc7c38f9703ce192c1e88db508c64b020f1c1e3062a115478d41e383c2402432a84531e3506be0f481e31b6d00be2108e3c804305d466281e1195607946e380211992441c01b83ef215e004c7c38cb9005e331c07683c707a232f466186390c624e0c8f59354805f33140f080211992441c01b85bf07dd00860f08cc51f0e32e43668315004200dc1f7802f07a6331a017c175198a1b3418a8021006e0fbc00a801303c232ac0f28dc71f0e32e422f9041233603b411682d3196209f40178cb305220f1c1e88cbd198618e43188e6a804307846558cc51f0e32e422f81a5036a06bc29f856d198e1b5464a822b1962173c1e283cf197a330c8958663197e32ec32080208dab07840da856d198e16fe7c385be8d9b07846628f871972467466382630d270f4c1f7426384c6479a32accc90f1e36ea105c025041606da2d4c1ef0caa06d2191c1750ac618dc42092790bae1d848b1429f8d3a360a0f8c1f11f950a1e1028d2c82f70814176817b0f95077e2d481de84d702a476741bb8376103a129c01100323b1a125c5731e3d070e24186cc82eb05d426181750ae6092c9b78f8b181e2e340e183d51801070e0ba846f221505d63778713179e05d45f481e50b2206e412981f70386305436a9149050d070e5f6803102ea2fa43898559179e070c3498be7101e09ac8c087b5053e0d62190c08f011a24c20bac0410e261644191832102ea1c6419b8253085e4dbc5f5471994162fb2389cc0702ea2fb45058b8d078e2fcc37cc5d926d91bbe0ba8b8c8dab2fb48e1936f1415173602085cc82eb05d488546cda28a4462348c69118d1144667e8f1107463c2207ac4c326e21d1c041846708e610dc7238f8703c24bd46c08cc71ca236e472680f51c7e011c17b91dd01ae14440a5872c8a2300ac28840f581ea3942361c4730ce5057602382470d3a05720a6c3a31c8d03d66638d811c1a36e47268e471c7e00ac023814d048e035c07a46bba62a08ea131c04104c5091e1d18d4082bb3ea434f4083810607d47c38e1c8107331c0ae81f51f0e199c12382991c8e0e7c04142478d861c7c00a81f50d76057400892931f0e157c72380dd1c7e121476884c70f82195c27c82468d77199c6c0415d8cce360438f801103ea4a4c7c38e470d761b3436a8ca319ce2e640ae84f9142d1b5613a80d5105a1d8c3d991d91c391b3672a82998d6a199c0fa910b05321b1e31d863327791aee35d8de90d873b6c72a46bb83ea4a4c35d81491a451aee6f48e47198e1c7c008801503ea311438d92931f0e1cb404684571c3a36e41cf855f06c51a7e0f38d968cc70f947ac465f83ea428a151c03308be0a8a2a9c4070c52103222ec69d1bc9106e22b802b08350b560f78758835316544e5414f829e11744bc40fb8d3a36da017c149005e035432182d5035203ea03ec07d1bfd0a8e151835285270a4c98242cb8dfe21320c4c1890b3d05a66bd85731ae605a441487b523b2329a0b4c56d1b0215cc6b9869f006e05a41199025078a35da0b4c2cb0ae635cc6bd84530aa61a7432d839d0cc6) (ReplayFast.packedGroup 6 0xd621c9c39306a71d2461942558516148c37742018bae1bea0c4c189171e0d4c1008437098508061a984c317fe0d4c100846109721a0c12a8c17087a174c2b58bc7179a2ef41e487df177d15ae1a980390bf6305c2b587e7104a44a434e83a30fd2203434f843d04aa31745e98c1b23ca16a44478c208ba7305c1a9820108c212e421e8b7706a6080423082550fbe2e045bc83c9170d12e61a9873104aa32346418c87079231ac3ef8c5b070a2e12100c68306a61cc412a8c170ba612e46468bcb190631ec10091dd185912e61a98c170a0a141c25c8c750c8246242fd8c5489730d4c3988c17074612e42fdc3a51a51174e5be8c1726161f644118c170d060d4c12a8b8716d2460c8ee8b708ad7141c281856a8787142428392f886a701041a982550f8e17ec2e9874f079e1d741e18c6c8e9f0d4c3e385fb0082174c12a8c89078a1d7463345d386a61f1c3a78c17122e174c12a877918fd245e12a8bc7079e2f323e3c189172e09546238353187e0f2461a8077008200dc04c474f96e60d4c3a78b808ef30f3c642474f84aa0f3c5c345fb831209545d583cf174d0d4e1a98bee8b732f341e28bbe86a716e460b835316fe00b43a78bc50bf61f1c986877918ea1eb42638f4b1ece255c1f28c548f8f0e3c1ca83a118aa19a4641474f96fe00b412a8c850f8e0e3c1ca83a118aa320c2c083c518c61d741f280cf0e9d1f1e60b930d030e31d23dec02d00662da23c1c38f073e0e445c28b7707ca16043a7c4890f0519a61f284f90912101c292877e86a7305c5b6845306a5187628485070a060e4425a87e50fd23d2c3d9861c8bf7095464283c518c516e60c485b9172d174e22f83538a0e140c1a945b983122e8c0c48c170a0e140c2298b6706a747641cf91ae81c303848e9418986a60f4c0c4459b873e2de21afc46906bd15ae34e83a3096506260c48bee8a2b432437184be89930f341e98c34887b141c28183970d3a430c89643858a12141c281839926110d4e12a8353188e06260c492fe86a7062412a8c17006232142298515078e3234636835318ba0e145c38c7d073e4c321a9cc1708a6141c2818391235e0d4a1c2c5090a0a16041f28b87070a0e7c585841f160d062612a843d0312311c018856b18ba32141c78255182e114c1a987ad1e96166a0c4c38f04aa305c1d283a918ba3234642912d0aee155c34e8f4b1012062225cc5090a0e12e43df84c90f7a316a264c5070a061a7489684b32626314a25cc5070a061f743f4930b09661a7463d444f8a0e140c25a443d89920e3c60b85090a0e12e42dc8bef0752316c6418b8500920db43df87dd0fd20f3463585d30bf610dc21e844f264a31ec3a78c868bf70ea49858c7b06ca0f5464345d39906141c2819327096916e61d283a7188512e626484b9074a2fba25ccc1709922ffc34e838f0a0e140c25c8c310b7212cc3f287d9079a4c2c6278c5306ca0f5462b45b9982e10f42278c5318ae0d941e68c4e89732ffc34e838f0a0e140c25c44c9982e0954264856b00620e3c12a8c1706a61eb47a583d318ba166e4ab8b868ad709541d3859b0ad60f4c646459b84aa305c264c453099115ae60b803104aa19a4264c3d3190909568908b8f12f2132412a85d90a5a15b42fd452d8a12140c013897507ea0ffc047890684ab095448b83c717e91456229866884ab15ac264838f12f2305c2848503074a0ea429689830bb2145431c83f507fe30245ff93ab04a914b61d483a50ad60e3c28385030b36315462d869d0f8e12cc3f2852d0ba616e45f147c7886e115c7f08bbc8b371424283859b225a1ef61b680491709166e3df87bd1e961fa43e388090ba62ffc60485770aae15ac28385030d3a12cc2cd843708ae187c7f091531765260e283850318d6313c631869d225a1efc3f484b3086e115c7f08bbe922f13241c789790a12141c2b68917074e2dcc618804906da1ef43e3863722a63cfc5f085d31869245e61d9121172e13244bc8c1718861a7492b84c912f2140c4c183370d7e289c0478916930725e476b44c9930613224c8cc3b130b0e645b9461d97a20db2264d2ff099225e48908c17173a30d40188c6308a61874334c5070a0619a24c1d12125fe2e3c1e38bee8c3b4d3463544c98bb225e430e8c170ada17ec6048bff0c721a749d584c907462db24c0c55f06a63e7c3d785331e99161e1e88c7f0722315a287c587219113262848503161a0fe4593442b873a31fa16bc50f05ae133458c84c90b1a10aa4bcd121182e010402c8b8f12f22ffa3a4c749225925e6283850325fe2fbc0188453078e2fd437c8c090cd30e7433483528e434bf406b872092eb1424281802707fe0fd402c8a1a92b71f7497e49578a12141c024839506d910ae5f2842a929f3e547ff819d0e1a132c977430b86162a924a5c8812462318217fc19305fd250e816934482af055c34c49418e2218f21c3c77f070d228e1f983a7114524fe3e793aa924f3eec00649239e3e0eaa214c02508524382490c3cd1c5d23266b383a31ac10b6e09882da8a8724c40c7818d119105d60ba85428c3705d430d40db82ea036a072c17501c90a4e0ba82928d8f05d4363491f82ea3a3a071c17501c50b5e0ba82d691c305d473c46f582ea1bd224ac175092902c60ba80b089af05d426b442b82ea10aa05ec1750179237e0ba8dfc81a3))) (q (q (ReplayFast.packedGroup 6 0x624284814b0c9a17641ab82d718fe321c1ce839318ae0f945ee9193097e2c1a16bc02307a22e3a0a5c0910df21932092c023024a052c154c45b18fd052e092811b1789049608d8023018711542268bc681230e845ff8023171e0f1c0118b8f07d2022404880c309ee008c284848d024a166c5834125811212340c4856902361494011835507f21ca446682210249030e0448023171e0624282850702960f1c1e98c6d0ad2030c5a087cf0cde1a2c46640c3971e008c15483c707a631b40448189091a0c8c061851485532e3c01183c718c5052e5c78023078e024608d802305522efa044c0890bae2e3a044c0890296008c5c781890a0e140c1e383d3011a02441a28027092a243c25283f505ae0fec47e4345971e0224046802307a6052c08d83550312141c2818041092a243c207838f084a0dd41ae8bcd18ba131c1da932b06a6242c64685630a1d030e1ce8c6a8113140c044808f808222f2044cb8f0046140c1e9850912e22164283897b0296046c0188355068a030c0478089094a10ac207835d084a0dd42638bcd18fa3174995872100922e1a215cb8f00460f4c1e385030a1225c4283897b029606241fa896707f60b5e30785690c7218dc2f982d68297008c5c785030862009c24a83f50296259c1e8864d085618dc643414b82962e3a24ac5090a0625c40468906886310c410e8189074215ec326443180822e3c281840f094a0164326414b8862052c601443182362eda20ec39117fd0fee63683e518ba0e4464242a988aa318a08dc11b05520fec27f83a087f7046c218818885532e3c284850500820fec1548905011a25ba154c04102360aa41ff835c8553062408d849507f61074154449588e211ac6a481bc87f7046c0c483fb086311c41d0441d8ce61a2c4a743fb87f2046c0118b8f03120f1c1e98f6918d90fa61e98c6c8743008c5c783c707a2319a1aec023171e0f1c1e9842518d905c6612844d184d046e08d81710c9906be25f86e306b905c608d8b8f031215a42ec8357035e11ac1d0852d0c6e0fa424c849502e20f94294840687d3008c5c785070a060fa458f83d10856321a1f4c027171e142428383f907f50e86264818886af15a431c85f6835f06242ec85690f9e17da08dc189074206bc1fc8613099206241d083e7035e148c396936b08e2046c7618356835f0e840c4936b08e2008c5c785050a0e140c1f48b4d168606bc1e983b5163e0fd4420849a87d30e841f2818926d630621d0c11b031211c49b583a118320aa21d0c3a10312008c5c78407074e0f4c1ab85d90a5a21021d0c4890516008c5c785250a461dfc3c7848d09f20f4c1abcb8f004600c463e8c1d190a323420e843b1fe212e2154c023171e142428382a9165e0d5c2658b08835f141c28183571685046e0118b8f0312141c2818f33239606bc1d0811b26d613045e4801307d210c41f283f317ca2d0c1e9849b98fa10ec6424431877e14fc7ea43e983124dac284850707d21d9c58443e983124dac28285070a060fa41f28be5163a2c7c26785251fd1046e0c48f33239606bc28285070862046c87d849b0daa2c7208dc1891e66472c1d0811a886306bc0c48f3323960e845e480130b0e10c4935864d80462e3c1e983d11911161e28285070a0643ec24d83e507e61bea1d0c1890a121414283850308e211ac87d8767169a2ccc1f98b1c835f0624799802306aa2e3c1c7869f074211ac3b381af0b0d0e8630981890046193433b81890ad2158c64683a1170d1bee5f28b4c8937142428285070ece2cca08dc11b00262f2208dc64d1e663ecc34b811b0df60f9424d46fb880e0efc999882c8dab0f945f2469f871e1934799847126d63b0c4968767035d184e5c783d30045175e282850312fe0234020891287ef0484093402397de008c1c792fe86bb1b8436a4023971e175c1ae80230c262eec1fb83f3080214244b98509011a24221fbc5090a0a140c1fb8b3912e2052c61f84ff1876107c9838c3887ef140c4c383f70a06023448c461380462e3c2838503099625ec15483f7011a243a265c5090a0e10041f983fb92da02344814023971e1424283850300462c7c58483fb11f202344b140238bae0d745dd8b8f031214242818023187e052c4af896707f20f2c1ea8c35188e13262b491248047175c1ae8bbb171e132429285231876145402085090a0a132c046895f12ca008c4b044cb8a12141447d88f711ea008e21f8023099630e228ac5090a0a13dc4b28b0b07f6023447d44c9971e140c4b3808d008223f2011c189087e30e432584c70992311c2b491610c26008c033435d8bae0d721c0c495268242c21aec189171e0d741d283a9098610dc233838116d22ddc5be93030ba50e061c083c318aa12ce9838c5287870f0c1c287bf12b631d21c0c1890ade14142838503178a2ef45e58bc3078646243df863f0fd24cd4259436188a20e121aec1890ade141428391b106ba0d847fe8437002a0e0428a8b69178e2f0c5e2869f177219348de826721f61d9c58e469f8a12141406c931d177a1f7c1e58bbe8a2b052c63f930718ed0e060c491b10ade142428285070a06257c4b3896312ca14541c087df219917ee1d281208baf2fbc2e881888ba744b41e18b848ad714ac99b87e4883b191406c841c89730e742ac835888c30e742ac930f25f910f62ac839d235e) (ReplayFast.packedGroup 6 0x6e400641c1838238721a2c47313f90cde94491c11d0d070e2bb81c282bb079c0ae4327886e22147e242018b7a121200ec01d2242116473982cf003b4484949870b0c7a481c890870b252618f4307923d0c1643fc37b8351003a009c89986e907da003435c8b47040241e4496892513862674079811a864713f462c4201875615bc49140998a7235cc2288e16806b009c8c2809d074a00d419b83a7003a0c9c01b8233013243fc959807100e6405417980b1040206d42a0826905af01e45744201804e0c9c04e8233256600dc04c807305e601dc042820120de06ca100ce0d27b63de2058c1ef1e7500d6093802702dd0076013801d006a02c41fa913301324e54038807307ae43c2058c027003a1c2c16b80b108b218cc374820081631c2c013801d01621ba48c542d7874a1cc42fd86b9016344cc058401d85ae4484385801d074e06ee44e863c803b448437b8027003a0fe4938401da2421bdc16b870b004e06ec00e91010b621cc410086b50d6e11fc58c84fa84031c2c05a820100aa1bac40842d785ae009c8c242d78e160c8c16b85a50b620e9c319911701621bbc58c87611f290b5e19191210e160d14890870b0c7a0fd41919395069e4d7c1c683ff0e160b5c3768f95216e3e4483343459df618f2191c02722650b5e416866285530aa41cf839d19fd0aa677383a319cd02c6375868b0161086629d8218840316c422c870b016a1af43b9877083fb1bbc58c889683131c4427b8828830f2304279891882e30f2c1ea8cf282c73ce42164005800a058a0b6c0050eb50586002816c8297001436f4125800a1d7a08dcd731aee0f146c04113a1ee044a072cd651af5036e2bb8dac819f2ca472f8b1a811310ec7024031858a1242011c5630e5a1542002cbff0046062428385030062001401984550112033c06d8b85073e00dc5ec800d096a2f6c3f5804722ad036e0678023031200dc0fa9106819f3b3401840898062001422a80330a0e140c21e4005806200140118189011230c42b780390e4e05841c784670965030e0cd8ff481132fbc01180c3031100c60028023031202240188bbb177a030e2b78091874a1c9a044c089176e008c0c4846b13c102260188bc30f7a2da41cf85070a0610ec25a85050a0e1f943f487d90f661054297835880631a0c01140058312141c0028091011200c463a8b7d18f6033c1a38bc303c24022018c0db0236030c048803106ce0eac09240c381121ef4048803106ce24b42e98f4b0f5a03942ac835901860aa45e240e58122039208dc0890f7a02440188367125a174c7a587ad031210dc23183590ab203966418bcb170a0d8464340db8312192c2358fb306ce212433940cf8112142428385030722115425a856b0c3902460c480cf0c96036c04886371ce222ac2b192bd04021542048c0911821036e0488c110fa24d32067c00517f5024601880cf086e024461d838516e502462ae83cf086e0244002818901b61ef41ac87ad1e96255c5be84631701036e0c4847108d631da067c089000a0f1406783cf0295033e1e2855d0bd2001401189571e961eb41e780cf18ea317c8ed80770d262f0a067c0db0b06255c7a587ad0312158c011864b023615448ed80cf01ca061c2dc40cf8312192c0118c67178e01dc2f080351f66443482a842909aa033c02840db805a02444ab8f4b0f5a0d643e187390046062406d811b23b607f4072817083fb255c7a587ad23b61f0c39c81890b722f5433a86511845036e4ab8f4b0f5a0014011818918ea31dc8ed80db178505c65e38bd70cea19440b8414b80462df45c080e516f10496011818901ca186a08dc02318fe03946314091806210744c8408997de00c60c4856f000a008c78f843708ce0d1463a4005804606242088031000a449c2b78c7f0ba21c9c5e2838f088a0f0c5bf40058062001461d4031800a008c0c48089086e10e421f80310ba2036c61f4089800a141c28180890fb61f9c04889850969024604487db03fa008c0c4856f0e621c9c1c785d2811300140c485090a0a141c97e8417082a002c29983730f7e1fa4227838f07320e5c044812116e502260118bbb0e622f2a018c02303122f045dd40058a121414283803108760e440448417082a001409240898a12141c3ed87dd03fa1ecc1b5836d0a562f42018c023031200c42248441178a036c63f403180621eb47a580908063141428382d7082e1054002852f06b20e545bf40238046046c191814b011200c45e2844925fa0b5e3ed81fd0123255c5bf403181120c8c0a58b8f004600c428485050a0e10ec1c88091082e1054092c00b0a5e4ee41b6409180460c8c0a58391011210ec5c780310a12141c3ed87dd03fa1ecc84f836a81130c8c0a5818901220494044852505ae046c0118bc318ea11541a2c38516f90c8e048812501121494291811b00460d541f2848905161dfc3b688a30f1d052e0c48091024a022429282d702362e3c0118031177a31540a58c5308aa118462d42d7898e4de426b414b8046046c5de845505ae02440448b8f0312158c19183ff0802052c1e98c5c864702240928b8f0a0a0c8c28a8b128647022409280910312141c27b84c707022c4216bc091024a02242928023073a1e0a092cb8f0046046c09283d1178d04960928091011206241ff84010c9a052e02c857a824b049404880890046)) (q (ReplayFast.packedGroup 6 0x5e430783f90c720bbc006809b05a21ec4146809d03060b5c0b48f3a81370b1c04d8fee85df16dc16b89c682f308c47c8863705de17d42f9820300f2101c0ce894302463fd473f88ef013605e41c3872308090c26101919a85df4104101c639059e080c31887b0840718c422c820305d34bfc56442d7996e382c1d18e068407116416782c303c208c403c861f054a0104666809d092221dc00a801f00364b541019185046a383c6898cb71c1637fc90b89ff07a22934220409d999a0b5c18b809d186e10cc68942d7999a2a2c11a8c36846301e4020811f023a247c31c863105ae33348ce82c3059e19943d8861f0c6e4a1c0f082e906120bbc7038231066d0c2690f8e0b0463163c118867a85df0784943861f05de46646ff42ef87a20bbc5aa8e0f1c9e163c214867a85df27fc8cc8cb685d334546908c951a3a27fc69242d7a50e11aa0e9cf3b0eb240f40e98766813314e404c8e1884bf15c498a42398f823c1467c823883830e6495a850c8213042412f81c084d309a41a8904e84d318549d98619168d022e38381930116478418489c50f4e05943aa8ecd02a1086e0c6808d08a1053e1db840c81a3053c1ff80d0829f053c19284590ace03449648f811be1053e22c909925a61c7c06892930cbe0054388871304d218dc84740d188b2199c7c3929301a216ec363862909fe053a068c71f0026116494980d125a60b5c31b823b089a086c31984b485af034432f857f064a1c7c009845925261e042b392d30c6e18ec11d83a104360ba416b40d1a5a61164308809b0c6e18ec17783250e3e159c32f9293002a4b241d0857f04761d2c0688df085df0fd425f83a9004e154c31d86370c224b4c22c80830cce4a4c11d8209040a016c177864f1f8a01e44bb8d30897f184404d863b0f6912d6357851a8967160447240899c0e02246ff44a58b0245ba24dc57f22dd09e632d86a104f112662d480111d1512566a980c4867b21a419e425983d2079c12c41e5a06634320e7c0411252079427681cf13b907964d489d4839f24a425e81cf09c6231c24a818d134631644e085b725de07944f489e7056a0cbc1f087a313a620c41f9867f139512564ee81af13b5124e146800c891b1344246440f881a3354207448d993e339467e448784fa35b2239c5f1186d0a6e14d883e88d718dc5644409910e102415382b5158d0a4e37f88d682f305e414944658d1e1802106c6d10419038623280e083c7007c0f141f18ace07c220bc46b082d0d76161835c88c30b0c43740d3905a034a026d013009a432a1fbc7f121763d221c8c39107ee1afa22dc8031a39115e1f2840709120a2c29285230efe1e3a228c6070152031c3a0881f109618ac37f8b04889f113c5588a7f05562c02227c8050fc111262248ed0889b177c2f186b687031d941c0444988521212222c4ff1da10fa61f48b148887490c46542ef8b4e45f20fec3e703f9083610682ee88832ca42438ae6887f1844306860f1dca492221ecf810761104e1dd8413077910e61b692fe802f116400b42198202229407f82188863021c68b442b8746211a214c05b0bca231220ac41523b105761d1815c884b0e8c6cb441d913244d220bc64b258110563db87390ca1102e05c84db12b110067288e550d3a391a1fdc04102de049a1f6c03507550fa61f48cd084ab0fcc12a43e9871e445c66743cf8ac61b3433587c4878f1ee48e283bd2552363c0c541af89ee06ba192c5450a7e0c921e1c1c51eee430485f8fcf0de208141e140d181a21b4c3a243c3849a22dc83243a18e260c921cbc3a925fd0e4e0c98548872315949e2404b80960e645918d40871b115c835438582063c42171c6ef05c61d121c0c7130eda0eaa1b9c4931c090db60208424864b172422c85c2843323846fc40bb8176060601d8126817711647d740ada3ea405204dc6110e16005c22c85a50b6202ec0568b9f01361a345fb851b1112178c80a8f171a9e0602056c0170b4a116430886b7043230f416086350bc602b210cc01708b21c6c00b86110d6e1abc28d80bb0c6e007422c870b2732178c45a8f871f6a1f2a056c0170b4a16c430886b7163219f42dd870b115a02b205dc0170b6216ec2d284590e16184410c867d0d5e1ad435b851b064a18d42f188b5115a193c05d8079062206cc7c38fb51f8a2afc58d4325858e086600b85b10e16184404d868d17ee222432486768137005c2d885a508b2184431a8895276e4a6c1048218802f1c2c3088ff306da026c308870b1fe60c9435f872d002e0d460b993c8864b026c308870b1fe615b43e9902f059e0c9204dc70b1fe6026c8b4870b1f7a3fcc1a88407045a404a04dc70b1fe6151433882cf00f214f49d586891e46184488a8b6508e20d444cc80bb0136226c823904e813706f4266809b080d0db61b685450bb63c9431a82cf0e163fcc1b6933b0d7d0db6385856d127d0dae27d92b31d7d02fe05f885c86c30b4c9ce435d8a7a151442b43578896373c29a43258e1618f431a85db168e4eaa10cc70b0b62169422186350b7e178c10c40af862e4ae4057802711760c92057c5fd015d008e355882d00450d5632182751bad05ee97f817a85771dd41c6858905750d4e97f892c86a3009c02c85bb06a10d3e9d88f9c82ab0b3c020840b02aa213c2e0882f1fbe174402983aa868f129c21641ed83da) (ReplayFast.packedGroup 6 0x457c201815f037a316427c84e30e7d055e03c84a308d61ddc113851481131354155851a80633e041778d95224e0a641a48ac90062148c1b94031a24e0a641778349006213dc997935f0112210c666403185de36548938059006233347c892bf27b100c6177912705320c4c1a480591642055c34c83ab001a15147fb85230cc64f642db8031006e2ebc27443738a2606cc2658cb70112118c27b837307021a621b9c8a71c020dcc7034089a6be45dc34c838b1c02381c6ff8e050112109a047c193011d150e1d583b08a77187c04f812100410a7e6bf829f1af50dae03c920286a301641fa83ff075614ec039844106d61a52020c04106a114ee0209346829f01040a7404f8082013a207c041081d110e02084428817010420545398082150a29bc0410c2d061e02081868a6b010446c45338082232a297c04119c5136e02084da8a5b01049a4452b8082490a290c04124e9146e02088e28a33010446d45158082233a287c04111d5143602088d48a170104468450980822422283c04111ed141602089008a07010446144f98082243226fc041118d135e02088e889ab010448e44d3808222e2251c0411235126602088d288d70104460445f80822462226c041122110a602088f28807010448a43f180a202ec28c43db87f202d49678cce86bb304c0494353a1de137a199c051128106260289100827300ec5e44121804e2caa067c6571725029615982b513d1027e04f80a4814f42bc72a40a580f22b9a04fc0411202033c19480a7199a0a940c9832b0f4e01041fc82c70e820294381809e819f033c59440a7804e0ca4053869b136e1c0c067804102420622053c139019e0ccc38580a68667043c1994139819e0104346810f031204e4199cfdf164d06260878fdf11f904e6381802706521a344db80cf024304841fc8967011a0bfc0b2812701de48b45434121821e3f7c20340cf80821c2404f40a78d8222240908126813f027c48040a592d205bc586409f804e272c04f82b31515027e0c983330f4e1d0404f8b2907b6209a04fc3f9161e05bc4b54027804e0d4c1ae8b2d12021c0c0288459014a0fe487f8403014e062495992ff02720d4c1ae8329013e10a417f80850909029e58d80a500a211644a0921d25fe43fc959813907f20d4c1ae8329013e009c59689010e0610a417f8085011a128c0a040a586ba0d4c194809f08b20fc4413805121fe4f54067907b199a1352001c003014a029c89e43f192ce0f6c1ae83530652134c04f802711fa064c19987a7150e0c1c760435da0de2b9a1a9c85b08b20cee02890fe8607010496342158db20c0c10a90c6862b00dc38f425d8746045a11fc45f0cc1074e0f78498839b01442fe416f811a421a04fca69054a01444db809f06a611648608ff2813f074c19d84d3013e02a4013816f039a27144b482b5127907362698ae515c22b8c25381950a421fe479b8da7018d027e0e980a90676134c0b7809f15ca2b8457184a7032a14843fc8f37062a031a04fc1d30676134c53489b7054a027c666845900a243fc41f81b920be3a4c95981ab015208f41ae9053048602143cf8f63047e07e411d81ad0622078c12e81cd004a27e41db840686bf11647f943539482293c15a8a3283a7009c0e988ec86770a944788a68862b254c013808d11d905be0b782a514d226dc79090d10ece27ec1f2835f04c30144242416f94d2009c4db816f1e41074e47f82b511b502be0c6819312a50146028860f03a602bc1f8805923e902be02885d9062a17d402c867106a602bc1fa86390c6e183c0e992ff046a24b419d826086a701e402885d9062a016405783f50c6e074c0d592d5162a08d466940af80b2342c2fa8faa80a301440e980af071e410422c8352815f02bc02892f4815f01442268059080e0d04057444d8c6e074c1d5405180a21f4497f846a80a3014431b87d1046a4bfc0e9844d196e38046ff8e0b005a15641f58e06889b1f4402c833b199901463e892ff046e17cc2fa8059016a18c431c84071bde34bc2928a1f21424b6c14580510cb20462130c26114d110a605480ab1495098602c835d04c1074e22691970c7218c42f987d10bea074c2c68055207a22cc37a86531255074e0e986370851074e3e885f30bea01640e980b5250e113602c8126845b08b48a943a988a612ea1c8cddd024e11341d4839088db37742369131024d11b635f846d0ade14da26acae7165a142c8fc44d1846a17e2266c53f0369132e18881b31ae10ef69268a36877716b47da410b87760ef429f8aa081a7034c08544c9871e115c49644c1a072189a25fc4e3021112d61e68cf0892345747fb83bb0216424a1bfc37f03c911460818cee889b174435f444180824c5a219c03b21ed10a602c81f6881b11641f644059ff609ec1378d6c87a318cc1f388508037081490540118022006400d91f505f90e8601288e115b90e1e14c81268243048432e42f18c920bc21b4c7010d4e3f341b843518326063c45f4337815618147ad903e8613010437442ef8082461216bc5ab1f3908c676f832a840713cc0bcc19510a505a60888f7281db1b5c36d862a81372374332405981361f4402c409b81da016602c8203013503b697a8368813717f43e892ff01d9016602c8eb70bfa0166820804100b2026a04ed01314a9026e101823100f20a9402086370612)))) (q (q (q (ReplayFast.packedGroup 6 0x62e22c822105be0f5472582e1031606b47d142e184420b7c1e984591c350b7e22c82210206062c0d58d21057701dc274422188b20144728418ba5ea0fd422c80510626114402d822103160c8428a422188b201447a94213875606120f5c459075611640288441020639420c5c31308b23482050d3810fbe3cec1f28d9d0ece4e7c34b81c5019e0ffc29380a111421d8a027c07b009d033e1f280cf074e044c34a83ed1b3a1d9c1bf8382819f0f946ce8767074e3f7415d80cf024d05c616f857504261cd40d882bd061d056e1a080790761026e34e91d9235a0ea2004c0e700b2002404d830906722f7c17a815b02e20e8c0c582e11f0614420c5c8c91aa20f246ae417182e2327c64e83c9194505c60b884b50a21056e0818d21070a0f2c780409b81ce04743b7800925fe0d0c02c819d0202026c29b851f091a0f941cf839902b63b141ea8d3882034bbc26483d10d6d026e2648325065d002619e92ff0442039c184811d00b206742248ed10a46115c19785450a7e152c41685dd1726026c60c818b26f213f40f580090f8a04041db82fd052a0764167831c83170cbc90584cf09ee0ed4188818b0a5a0a4a1a1c19d0dc217841978fbc867b4bfc0738309067301642424221a5fe088403c843c8443039c1848ccd04410cbe62888c52672062a110c0590bfd019e977870d00ce0cf49c640e781ce088438883f0844306748fa88df033a039c9778129021a214423888a521f21afc3438221076e0eea073d2ff01cd0c7644b91ed0781039e0ce8129021a018447891df063a0d041979385222e1a0c0738450865f10241f4431d80c223c41a08a69053b3e9c3b7854c82a31c4411640f181e20542059c3ff07e6055493e89c1063a0a7421b832f01664bba197c19d1dc6094a18ec3ff07e60554977846d1f6a0e1c947429d90923f1c298829c816711b438683f307561a649ca80b285cb0dd408883ee82ff468c6a286dd02fd0b6e664827d194d0a761d3800c8537043c14d429382e6110a11fc275047d05be0c6816e81a720b4069409b813622da140c059140509e61528278839b1a740e64267874e19a2132c05112a103d602c80f4846b014431e422d80a20d7a113c0510871020e02c8082842b0144959420d80a210d20f3c1e722b107f614c883a83d717641e341dd83fa21320e1c39b038507360f38424837708749ac418784ea106a011c6b100450616496812082c7007429d40e788560ce205cc1631d9d023e26d80b9011e102a030c05902960d040c2805903ba061c0288113088e06ec2b0859101ce43e4343868911de46fc41e92ff039a08d41068061165629e45198519199a0e4a030c1b300c1077608981870ac201448b784d102963e04116818700a207c40dd85610b22039c02c85e9229e129424d883d053a4bfc4728b2b14f229a45198519032618920ddc059030a039c0ef81a3846a469a0c3c18501ce01640e6823502931afc43a8148830b01448b18051029615a41b68f690e1a20ac892819d0e1a014402c852910a211c41108fc281cf052c02c88f100a231040c2823500a215b4133826501ce42e42fb418580a206144a4415f907205940bc414b822601441d84135861a4642089c05106d9022638580510b7606ea040c081042900861c883aa803f00ec454801f0225006e010801b0682135400d802100f2128c37f81a3026a20dc41087d70fde135c04486810592146c26f85950d521a9c2908c59241a138c1818403052614340a5815f1daa11320afc46b0cfe14141f985090c0a0ebc1ef84c482970b2408080ff023a11bc43e814b003223840cb83a0829701649be84848043006c09a883710421ffc26b808909aa117c3808021095a12c425384f90a0a11340888fc702ae057c061846b030e0df40a5418781fe040403c84a3033607741d08f490a19057e0ab84df0b2a01e4251415783360b247ae40218f3201e4251859509be0b246fa401b8852006c010414b9d964e2c201402188be135c04482f7030e3cb200dc2f70852135426b846b031e04d41888317003600841fc84a30b26152485e850c8043142426b813508520c4418b801b071e13540a584a9089a21a417b808908d60084251859321cd00861c780510e2218f41cb845900420f6a0a5c4d7011210a409a8311062e006c1c78df500b20c0c97f81408037146c17b84d508d6063c73287a70eaa1e8c3c3819d011214140a584f90ce6148407984eb1b060a04201824f003600ec1f98532829714141ff84a305ee11ac0c78e650f461e343eb814b22be1e5c0b3844d07e606bc2848eed0805052e2828681063a0fcc1278505033a0ffc251846b031e1c0c3eb85090c0a052c20c86c50276227c0ab8403241613dc373415789be425c210850c826b135c04484d505ee1ea409a8429065e063c23541358f361e443ab84d70112135417b815708be1c040f5830d02be146c235850f22be1e5c16d813503220d0c0b38105089a1b6c20184f900f2107c25184970f160d9c28283750a12061c82e41eb82ae117c26b808909aa07ac6fa82c900f2137c251859525e639120f5c19b0efa1dac3c884d7095a129c27c844d1eba0b2403c84df0946165449981eb0a1a06e41728ff50e32040407f887c82bf0c3428d82510a1d055e26b846b0e2a1e6c3c887570112135417b851b02ae0c34287825121aa) (ReplayFast.packedGroup 6 0xaec181814327b100e69e78e511c3a157c1c38e548047005c70e845506ce008c1fe83ab07b22142011c017009238741ca802d08aa0d643db873900c607843d987e900be020c6fd91f71b72160c0f8869b0976144c34a92931c3a348c242808d07ce03dc011827b1ca900762c88f8725fe391c0fb83a5019638aa00cc58d108a04b200bc0171f0e014400e80190909009e0738126803f1afc7ce84ff05c213ea00cc019003e02ea00cc01907ea00e400f804f00b6007402880790e16009c4968a691f4d01e600c860f0469016e00f801907ea056a027c3e5003100e600c83f525fd007e00c860f003e00e438582348073007c00c83f507ca4bfc496853a803f007c1cb801907ca0fd4472853a803f18ec2d286af0b620774009871e8033007c03c801d00b6005c7b88051047600640e982f50215006600b8f7106c2006403d852b099a0efa00cc01f002e00641df8f870072101c0278629102a4572027c4ff002e3e1c00e8051064900e600b801f00320efc29f812b02161b3c2a5805b202a01e47c382a5075a1c440de894307fe067476a8fbd105a4cec3468101199a013a00cc01700b6007c80a807902163e1c15283ad0026006403f91071f5e06d41eb853d0a823f4c01c840707121c444a1819d1daa3ef44968ccd0d721a34027c32709c6141c4e180fd12c202bc118403980f2007400b8051108626642638ed0803f00e40278017016a10fc05d8333080e0cec05a801706b63f740939005003e076a01cc0171ee100d62798494803b0c0c01a801d01a20fea01ac01d0d060fec03c801705a2250c01a8303007216dc0d984931da500e618180171f0e0fec1f68cdb02c500d601c8683006a11fc027c0171f0d00e634183fb00f2005c4a18035054a0c0c0f284ff1c123a642508cd9095a0d3491f8f0a806b005c12f4027925a027a00bc0170d06049c00b80270072116410a818b03c2014430f80350692110469481ef24020ffc1758d7d198639347218db50056033a01ac027002e1164694803506a1009e22c82a9081a005e013804f07ea005c02d8f1703de02b200bc051002e1212027c2df002f005c01392ff0ae60fd440b845902a20854028861f01a63e8c175889925b1005e40b857308b20cec0f78d91004e3c5c97a82090aa21c740b98611085e00fc1438017045a3ddc02786c3007a434c19a404f807e3b1a013c18b00a202840278089198e009c7158e47019707840f784c301ea36e472a85570d3a05741ab8d8108d238fa013c051198e062c1d2814d004d0226044804f0142062c0658579019a07bc68340cd831615dc40b83cd1c41032e066808901960f3465e40cb819a032c0c5808907462482066c0cb031632541d18d1c819707840c585550c3e1674407873710123d2c0278121074a032c68e8c951a2e112c0248d1b048e00f468140cb83c2062c2aa861f0b3a203c39b804f02420e9404480a100a20f541e692d9197a38bc0f78573201a33ac1238d768113013c0288089134a032c68e8e4707aa390a065c0a103de013c3ef80cd19d602244d284c308ce11a40c580db0c3e11640c181e100a2032c2ab859d101e1cdc1238d811a060f546be40cd809e02244d28051192a331c1ea8cc28113062c02787df014207bc22c861f030604842618089007e15cc1fa81e100a2033408c8cc7197632fc17e936509210466066818b009e1f7c05081ef01b6116430f81830242130c04483f500b607840288ceb023203d46dc81d51caa373c0e641199c4615cc2aa859d101e1cdc12381191a3635e480683d51c7504662aa859d10123d2c08c844b1b99036e2bc80da823315542ce88091e9618bc592844b0c7e3e1471640cd809e1f7c71180a103de187c22c818302420fd402d818b03c2014468e8cc11c4a391c6e880cd1c7200a42aa806b0b3a05dc40441158b9e1c92065c18b03c2014430f8d251caa36ec06580cf8aaa0972027c261022a01fc08c81ad019e016c028823b0142116430f8213009e088419d821520de0b0c16783d70639045613080cf0142088408a84068233028413080cf0442101c08c8115a4920efc0c4915d022904660508261019e08842038013036e15c408ac629065d033e22c83f507ca0612050c0a10442116419d80510c3e462c06782130ae6046443a81151f464b6208cc61f08b2033c9428212819f033c0508051074a1212067c45905d2009a050c3b908b202840bd802681430e3c1dc822108b20cec10a818b03c2187c067870b0232417c0879247025221d405085a1022a3ffc069880909f63dbc7a58e431986389c2258e3a82330fd41dc8459042a187c89c841d01a7049c1098f890ae600f480684dc819f187c22c8221077208541fa82352492006408c80d3019e084a069c3f508b20cec06988290ae6130c1328fa31e890cbe110805109861112192c1e507050c761ae809327221f043238f9508250bf62aa9179010e120c4048b4f195d0bd6114867a85c304f41a9422187fe4bfc22c83ff055107ae18b85a3196d062e0c5845900a207ac6908e5103c20f4c08183d51c36392c1b783651c8a33140f785731c7a36dc806804b1afd07ae110803503d5088616f84590442187c09081030fbe060a16fc4590553187c56481208317187c0c5812108b2014416f8f0d25fe0aa216fc18b25fe1164081818b07724e040c2c61f0309)) (q (ReplayFast.packedGroup 6 0x65421184e306e216548428e8113da0b94512407985923dfa03bc01700c2002c5ae82a5141e209c271847f0612005c030800b16ba283c41384e31da1001e189800725ea01840a0400780e24bd400b8695076201840058b5d054a4b4c2a1837906ea01dc0d0882709c611fc58b83090076424400385412196206409e8081125d01de00b8b5d189a4d6425385ef16a501c600b83b100e2018400591e7128e20bc43a935880e30184005800525ea0fec03840739a4a344c13e82731a06343c40082c323cd0196032812680e33e9c13d855a80cb0194038871f002a07d402c856725a61aec0eb8073002e07d42be86b70b9501ce38f801503ea01642b392d30d76004c18a8485002e075c14885c5077e0fcc1f386b71b1a0b8a038c00500da09f4969831500b201be11485fe80db020c18a855a80cb0014016828f080a4ed404183d309b1013e5648127002e159c1c781f50966171a002c0051c3e019413b80590016013c2d9406580ca01a6030800a80cb001418182f880c708a40b84005872e360c6648f8703c2394c0308e49000a002c04a805f1b761d1c093405f874615e402380970b3d001643a87471992016c7298e490746360c00680471a821ccc7a08c2b050a00ac0d292f5000a00743e08d251c820d2c06b804b227a069c716806d1bb244bc71b400580b6003414f806100160254544802d00be0bdc7248deb0d46018c8ee92f509b233241148029008e0e8c08b8dd91a82188439981fb1e82323c61582d90009018e016830300c216ca02fc27508b9016e6d980fb1b7501469478a55189a0144496805f0372076435c86fd0e1a2d2402d80630a0e0b1c6564063802e0a945a586070fe206547b190850f3e3df4446848a80bf24b4947800d00b70eac4e14051802e4a3c6268059054a29545a583671e76003428189bb01521c1c17f894b010a27341f284848073330465d8ca7195633241c68cbe806f005c1d840318f762a9a00ec237007200dc119801d05764f6200ec237007200c4115803704660aec084801d09f646449b981b2803b00dc274807300e20d2401c8031003a08ac11986831f02149429181b30a6a2ebc10882f3052e1b2c07186ed04720d3c3c9847a807300c40d681e1003a08ac01b82330d064dcc79081271f22213c97884410e8e02440c182ef09d201a401c92470d2203040328d5708f100e617681b30996372465b8e9f033e3784015913e8067005c34a403184be00dc11982370d0600c401c82771f0e4a4c0e9803300b609f4028405b9ae2382c6d48cb702ba381a019c6831b063e1c70f8033046609dc0e98dbb2526394c707801d086e0b6c1ee81e70ff900e67c38237006e1a0c01c80518576046a01cc25f046e002c01c8e1f009f00dc1e282bb1c6d00e601b8031046e097c01c805b046608ac00e84e900ee013c3418051002e372c709806f0016173c25e84f723221a541ec83b30f92201c8c18f051c29016e00b825f006208cc115801d009e016c27b919107620bbc1c78b5b0545016e00e803104be013c341805189f616640ba8e84809f1a0c23f4039846600e49498e0a80733e1c2c882331c0e3a6c70786831ae2007421b8cdb1bfe00cc4c0800d03a61fb46f64031846e097c00e8437045608cc341821d1f0e4c54949807d0a7e04fc016847b08fe0374173912b00660e7425c87ad03f600c47078e9b06aa3782018c0311bb237ac8e68e3680630e746c9402d986e11cc2438dea803b00b400e84fe805b00b43418030805b00dc15d824b003a08dc1158085097e013a00ec237046608ac016801d00724bba00ec673003900b6341802d0063130c04c402d803a08cc0ce8683024e3fd4018401d8d0600b4119801d045600dc11b803909860aec08440399f0200dc12582bb007213f200ec017003a2d2c86d822b010a13e45a48051206605e2028c4f9015202ac52a90131661013e00b8b4b09f22d2434a8c65013900e657a93d8805b092c947401d89861a0c947400b998e008c00e85d10015007600e802d08010076005802d1ca200e46fd8747003900e62b980230d06348c014802d1ca207a401c803d009e0d147238e5504f245047068e2b1a9a0e9405f404f804637a42e8802d054a39541378d3e80730a94016802303ee04aa016c3970015008e011800b198d008e0938d81198e020c07a87471ca239546dc815d1c8d002e70e8e47073e002c34184851da2008c0168e5523b21eb43d987af1e961fa4405803901c238fa01cc0391ca2020c1338dfb1c561a8425b4039802e1a740e6844b1b7238ac6ce83e50902451c34a402d802e008c341802d26d646cc42a84711c7e37a406c86450072394425c81c30f5a38ac3ec83e5225e2e2434a823b097a0c8c24e4039a01207849b58e3f04ce427471581c11b71008e229843b1caa4dac71f400b802e002c42883d90762144c6c08e1d08aa0e7c093819d1daa020c0918e5107fa4e1404d84850212395418180308017005c6c08e1d08aa0e7c0118127010639441d593cf00be0d8c0058db91f9216340f781d305aa02c43118de9050a4d1411f82712556103c05381fd1c19008e6c08e1d08aa0e7c016803906b2008c3db8e2b0e720e9c728804f00c6078400681e90eb237ec142828d255637a412f80d51a4602342a7404f9c3a11541cf8c0d0016010c022854f011a0634691816d006e) (ReplayFast.packedGroup 6 0xb0c36490af23ce06c406e8001044a016c0e98a6b062e07fa02dc00700b2002c10e80c500260b0c85791e7036203740008225058e00340318e9b13d1004e003821d25ea0164067805b236615c48578f91208e06dc16782c9002600547988079061e3e4c823821d0102457410b40819bb609342a3809680f30874501939723aa0bc46ed405b843a001c06792f500b2002c03c928f00c634ac02d87c108f60202031c00700b2002c10e92f5018a033402d806304460f4c000405ba51e36843d0800d1592002c53580d11b76016c247898081a30d643d7880b0bde4d3a067c1ef236d03369e88e1f1972386c6b98063229a378a03cc21d000e4bd48f3811d023e0b2418b805908920a02003c21d024e46cc00380791002052203cc079043a342c0fb81c511e2052c90a8a02800f049c10e91b310ea1afc55391f5019a001c46f40cd843a066c18b40c5818a033410e92f50281033602c81a2818b34746f98e070016087c1068dd0817734546928d1d1a22325420a8d06800308749698000810317bc0534067833a0e4401380670012048c086813680cf04440338ed4804f020406080271651020605780bb15ce1c1c4b588930a0a224415288810f461e9c3c68741019e2cb404080cd0b2a2ae43408a8b020e000e04680c500060bfa040c059001602ec5738505015e0a9444087a5102625ac8d4884b01da2c3c5289013010207e410282dd15a9033e05d8ae70a0a0a940608b2912d6063497784e3199a08c2066c0af058e0b0c0d48b2c817702bc06789cb019a0b34596859506d60304594871512d6141404680bb1fc9033e060862d1651033606083411651032e35e86c10cd619b41e78dda8183144c01b40bf803a3dfa05ec00f1da102ee1818d20816b0b4c10381968117073c4e08929016a278c05084df0116263442f88610e0a023c1b8907d05ee27ac2f58f8905ae43944cb40b5814249f41f989c109be274c4d883e1054e268a00bc017131102be00b8b2a8083005c02040ad802e053a053c0171695028600b89e6813f005c9ac409d802e28aa04cc017089d025e00b8200812b005c0aa4091802e0c2a044c01703e1021e00b8422810b005c05e4083802e0cc2040c0171fa101fe00b887e80fb005c2e5407b802e1c5a03bc01714ad01ce00b84a280e3005c24c406d802e2a92035c01714b9017e00b89368097005c51c4049802e2c0a023c01716b1011600b8b528087005c59e403f802e2b1201ec01715b500e600b8a628057005c5b04029861246cc804841700b2047408f82c305920b3c7998f850d8619cc8ae864908e200a401590fb0782206a015c05920120b24167867308e21b0c0d983110a0100a6470813b2731000668e8d21192a00ac00080390e721edc3fe802880571154014c00f1a2900060148d1b192a348401e800f0c96347464a8b8b1a2a000468880592582118c7684001805612e43d7880b0f661fa43db87390ab20e8c35281e909ce12ec123800114261c140c88043008a05b40a28178807b347469083a30056349422d914d1a1e074c688807904f607a44c08d148053003c68a8d211a3a03bc6d084b90f5a1ecc40380291a4a1edc39c874d1e96049c06b84111a3a348464a844b01f2345c01c81ef03a63cec2c5903d215e343c0fe82711a2500e6690800d1a0e011c12340299a3a19040f9400f80d2012c01e807b001e3494014803f25fe26941d284311a35003e1cb804b00f200f44d2800f0ae64bfc3a3900d071e0e9401c400f807a26940148397009601e403d803f0aaa0124007857325fe1d1c80683a51b5a38b40ae8d74809301e4720869d0ae61d1c806800d1b62017c6bc400f8052012c01e807b007e021c00790d91b0500a61cb804b00f200f403d803f0aaa17a403683cd1c5e39241b287df1c4638e47128577198200a402485730e8e4bd48068db31af603940d282291ba201ac08a406d80f63472025d371007900fe1cb803d02060d9471e8d2106de39142b9900d1afe003c662403d872e01ec01e807900da174401f403d8bd21d1c02585d1007a01ca036cd1f079234643ef8d171a42155464a8d1d098601e4038846703d21a941ab8d1a809700fc1cb807b0096348468e8c951a060574683404b807e130c006806d08ce01ec64a8d031a3a347c6838d1b0792012c68c87df1a2d01b603d806c807f130c97f808507aa330c6be8e43072e0e947258e270aaa01dc0078df71c761d1c233806d07aa00fc0ae8e4280f7007497a407987f6130c113807900e611a409340798ae63e8a03bc02907d501ce005806d25fe01cc68e8d1b1a42021c1d28d1680e7002c1ea92d91c76390c72587df010e389a038cd1107aa37da036cd2507aa393a01fcd0707aa36d2002c00b05ee001413e8d0300e215cc01f827700da35fc00283d525fe35f41d28b9103323dec0438d7880e3001413e855b001501b60fa8f8700d9001e00b806100e6002c00381a1060a0c4c18b92f50bfd001e00b806100e6002c2f784a3002e001c030807300160d0462681bb1f020c0c0384073802e01840058077141e01cc03c9359056a179a03cc073000e1614013407380ee14541898317064201ca03bc01700c2002c0038f810682313418193590a2a01c619092d308b5001e030807125ea001c03b8079002e002c62693590d2a2d74515870507620a9428a82c91da2))) (q (q (ReplayFast.packedGroup 6 0x3c4001405d871e00da012c05d004a030202ec02500ce2982012c071007214340c9805f00ba01ac44088270f4e138c3fd802522da00e42728a5a804b017c000805d006a265c2e0868d058a3a4c36081e313da00d44cb8d9903560092035c05f00ba00d44cb806b054a20bc270866b00ee3e2423090b90ca901de00982a7147501ae0388a550a1a0ef40354071806a265c04b8a6080d73fb4278893880bf0bdc02f88331271017e17b8a610a1a24e401c870704861e9c3a0816f011501760268a49147e492c49c404d989a0134025c04b14c9013601a89970c5a2982025c0431492004c15a87ab1271010e0218939006a265c12d8a3f0262143438082c921fa0bdc69d4043800227b201ac1e1006a021c6268a64806b010c01a850d032a1bfc49c8013011a13cc06682b702be059404a827d1a7500d62868939008600d402e804d14c2022c528404383c200d4043807100ba02bc02f804b00d60fcc00991ff0085012e0f08071010e017c046819b006a1c040ca84f3019a0dc40af81670fee03bc3c6888300961a0415882591d023fd403b403580fa0244038806b0e0200d402f409180fa298428681cb127101f60f080390a1a165403e8939004e0134045c3f314a501f604392e7132e0e3c02e807d1989021e01c8997010e143402e838f0116012449c808d0d660ae40338a64810f294404580390a1a01244cb893907e6294c02683e114ca0a94043408b8092265c04582b30025022e045806b00922dbc02f408b80921c1c2868a61127202345b784f320ee057a043c70d010641147ce89268107004c09385c10226003c626808b00920acc14e406580ca004a040c00f1f4d01fe043800a8093012404f842900fe0654051808309de3df43fc8f3712ba2bc40b7849f15da03040b48af680ff029c57c8049001e10a404f819500fe029c92c83710fe61f342da89c1210a1fd43a88091010213ec4ae8aed149204cc69d815305ee06cc07790cb08ee3e4409380eb1039029e214809f00fe020441a895d011a03340248c6502ca292481882f7221206ca051c09f0122028c92c84fb1c85028e4ae80a3013e01fc04189c1000201242148a0f014e02e40b28d3b05ee442401840a780fe01242148a49095610b2051c429011a257204fc09115fd020e582809115fe020c4ae40958b2a469436e83688107024490480491382025426d84290b2a13cc041808d006a033428e8371202e057c0b386dd0fee17b4077878d1062049c1528e8102fe1a9c57b818719aa0a2455a4035832a00d204ac0370123024403380950122002204ac943024d0246048801d010102461f980910226042c0314091812a2c1404880b315e1025602483f312ba020c4e040918092067427b8fbd07c61bf458283f313821654089808309a6255419b800b001e3d52041c429009a2bb2040c001141d01e617b80d113d501b614988de808f027c2ca80868087010c62c84e3011a1c54055816f0ea61cf4099875102b203cc05381bd008d01360b787430ba9004e040801300f22a049738aa70e2a146c0368a970dfe0d044a2818d0106268c0488027212a165c51b8a8f037a0afc02640918026020c4d18081152e01b403c8a8125ce2a9c28d8c5907e613dc547872f153d020e00980790c5a2a02040c01300f22a0438a80811f7a138c7c081130016024418682f707e6146c4a28a8f14ee0234055847c8103004c03c8a810c5a004c03c8a8125ce2a9c04084af00da164c03e8e448103004c03c8a8106824b9c21b8673242e18b41b580831ca501e6051851b002601e4553806d24fa0fcc5388a8f012a0f8415689a280f31a6c051851b002601b404083e100f1028e00980a300ce2a9a051c0a30d36146c03680cb0652004c4d18027151e032417d8409019e2a6a051c69b0a3601b419480270b26251405185a3036642f410d83bc814701b401385930a3601b40c984c10bde01b4383851b04861e7c3ca8945129a180c36d81930a9228dc4fb90bd011a29dc0519104819f0b0c8ef40cb80da146c0f0819301962a9c03e8dd30f0a1e8c545876900ba07b2065c0670025025e1f980948027146c0368013154618244a24013802628da017c6070ef6207c1fb401386f6052c04b8aa300262a047f682f701a232d2009c01301a600bc387868d1eae0b040b980ca805f033c01789a2819f2a9c0698013154601b480587f910260b2c30181d10336043c10c8882805f004c04b8aa3057a2a0441382a50785004e5388aa3005e2a047f68827054a0abc17b8aa7012e033c54b8269002500be06a8aa300da402c3fc88131346035c54785d5005d035e0368097128a420c53b81311546402c3fa8751219600dc0a9800f01de066c129900481ab025c0cd904b059219e444f80d3819e2a5a04bc091012d03160628058819f251455184f1019e2a9c0698c4d154606440368f7d00022a0483e82f70a5e21ec43c85eb1115034e0678aa7189a28dc54080cf154e2a8c278814b0a363fb417b85a3006203461028058819f10dc27f8aa309e22a8c2568e42819b023410140c5835a06ac10540978296002a040c3291ba6102418d89a280f30fcc5474063801e121202dd37909120f5a02cc01d047500c634d801383664cb40184007813a000610e8313043a00044a3821d00024b4c0934001843a0314003805925ea002c5648013050a) (ReplayFast.packedGroup 6 0x2418b4027801242ba012c0091f41008e00492f2804300248f3401f801246d200ec0092365006e0048514802f00245124015801228a2006c0091459002e041803680130024006800b0023013c013400d80164bfa004c0090017002c00680150035003600b8fb50019002e00a800d0016004c00e80830fa200440ef80bd1a8e19ca008c00d002a020c044812701be004414d90d28023003400a800b010602243e8812701be47d494e80c5021a015a005c00d002a020c005856704523e24022400b803a005c00680150de6003c05d803b0ace08a404880131f6a16bc3e8800b010616441d380110102007c0108aa91f9e0a8405684328043173404c89f10c0e0f548d2401f9f1247d44788fdf033a0c44457872b244600fc3e08474802f049c00ac035001b00546268015003e006c00f8021006600540cd91f50d9204a4086803b001a48cc00b80a8804300cc00a86c90055007e00a82c900660a9400980ef002a0afc00f8021001a028400b8a05005e021c26f830105061e243ce8f8707560d9c63089d2804300ac019401f802a00cc0cd803b01fe007c0068017011e022c03b86e504520cfa00fc033002a0afc0154019857e0b240cd8253208e030c03c401580321f4400a803b0722008c35f801d2012105c01081f725f6025c02a8d9d003e206a011c01500320e44077869b0fa20e3c15282cf0026047c0148049008647c400680a1003a008c2db8025086e016a012c00d0016050401c87a30f4a1e1c409828304fe212c32187d51b2e203440381f280470074006802500de01ca00ac12700320b1c42780131f0e411c1d582d50062008c88380151e6215c400680a10c0e012438383671f22007415283190fa216dc01c85ff0f4e1e7c114831101261e7491186c520e23f1c1bb812513561a144e740239f0e00743e8802300a211ec3e08052806300743e880770452017c01885fe80330064009804b054a00740fb804d0fa20e3c0078041063600f2026c059007600641528013009607dc02691f5035a01fc02e81390a2e083c46f8465033a27c403a8de504de09b472488e714624a4449d405d835a47d403f81f700d600ec07f9103014a003c5904059a0ea0062015c12b1f0e14f49024019803200aa01fc3f3033a00fc14580e880331f44019811f023a007400780190892016202dc8df02fa01b200cc019035a00cc3e88029001e00740d58229013e00f408f83f3012a02f403184f700b500ce00e87d1001e0eac019803d807a018a029c4d907a60a3a019c7d1033a0fcc9a28ed504a6014c93480bd04aa018a016c0870065006600c802b803a1f4404040199f0e0eac00982d1021e01243e88019001a27a401580251eca1e8c3c3802d01de00ec095827f0a7a093c5d280a2805b021c4a1803280333e1c1d582d1021e00743e880a7052a00b401d811f003202340338071131e0c4402c402d80263e1c1d580a703a61f444a190471f2201ec02e8059005a01943c9405d8452024c376805c80f32c84802807d001a00aa01fc23d007d010611e8040804b01e40124017847a005a015c23d0055000e11e800280db08f403640a9816a0092028c23d00a1006600c8024814f08f405840a584c60092051c7e30049027e6498024812b08f429940919cd20092047c87d004902367d68024811733a40124087a1960092042c2bd004901fe0e4802480fb0934012407782d60092039c249004901c605b802480d7071c0124067840e0092032c2450049017e102802480bb06fc012404d838a0092025c0a5009101167c9831080870e44163929e808344e41d58a68807f0fcc2918084807b1ab40194009801200da01cc32b2342010201ac299001e199c032402fa106009200dc1ab03c2066c825801b0cf222c2015c01b004a00ac01784df125227a402480a107e6274c1f086a5043500be01289e309be00e4494402b803616dc26f80a1004a006c02487070152000c3e8800b20a60f4c7c38e16800f00bc21640038036168c00980010a7224c40158007071e283c28a886510ce00d418d8a01054e000a01ac01b0002283c4988833145100be3fd802e8057044c03f401b806a052c00b807f189a005c0038017006a006c00b802502ae00045128a2d0a2a129c05483210171006e0008a28802f00d40128043189a096c0ab80130d92005c22f80a9130e2d445608b5f15b2063402540178d92004c0ab825b189a005c0c8801b00e602a4015803d008a00fc025c13104a20aac431401b989a066c00b86c920961bf49b982c90036064418f80a9005e1fec3a0900b04d6051c094810502c1005e364904b0dfa4dcc0ab82c9002e006c017898b12fa1fec1a34043925200d44f1802509be00e630480a0806b00d438a80251f7a0fcc31684e30142264c494862d09be004c31680a10152063404689d3018e1cec39e8f630f9a1d4412085b503f2277490689d50e7e04d44da4035800218b44c64025806a265c01c862d004a292201cc0251492313401c8043009500e6012804d1489009649c818f00ba0ef4009802510e221cc28680390e0e0ad419687a310621e9c01a8ec1000613b427a867f14b629540d78a58804b0094532405d804a0174025c04b14bd0176012804b0026017415a8329011e00e401a850b10da21ac49a800391021e9c3a08707000604bc44087a70e821d541838707011a)) (q (ReplayFast.packedGroup 3 0x1c0028020800f001c0028003189a3e1c01a80190021001e01780058002000c62680130016001400684a702ae005a002c0090006412c37e82c91bea0014003826f010a049c0198de48017000400a4005800a3922004c001007100160c080248007000c0098031004e008405f80051f0e00a42ff40038046004c00180290056003c6ff803b0a26382c66d80611c0e026c707801f0bfd000e00481e103de00dc001802c8013008c0048001024e007443a800c8013049c005801d0d7d000e0048002807f0024023403d80120c4a01dc00903d500e6004809c80670024400403180124102017c0091a1500ae00482568053) (ReplayFast.packedGroup 1 0x11800f00d2000401e822e800300040028009007e01a2000c0010c5a000a002c00125ce000a000c0010036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28458 : (runProg 6 (evenMask 217) (s28458,get4 s28458 0) p28458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h62 h68 h76 h78 h82 h88 h90 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1048,(R (R Z5351 u62 62) u126 126),Z1048,Z1048⟩,⟨(R u104 Z2074 104),(R (R Z6386 u24 24) u88 88),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R Z7513 u24 24) u88 88),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4448,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1311,(R (R (R Z5541 u62 62) u90 90) u126 126),Z1311,Z1311⟩,⟨Z2189,(R Z6676 u108 108),Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z7651,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4867 u62 62) u126 126),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1506,Z5750,Z1506,Z1506⟩,⟨Z2401,(R Z6882 u68 68),Z2401,Z2401⟩,⟨(R u63 Z3270 63),Z7815,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5186 u62 62) u78 78) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z6015 u68 68),Z1808,Z1808⟩,⟨(R u113 Z2623 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1085,Z5404,Z1085,Z1085⟩,⟨Z2112,Z6459,Z2112,Z2112⟩,⟨Z2860,(R (R Z7531 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4660,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1392,(R Z5581 u90 90),Z1392,Z1392⟩,⟨Z2244,(R Z6728 u68 68),Z2244,Z2244⟩,⟨Z3087,Z7701,Z3087,Z3087⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z5060 u78 78),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5777,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2479 u40 40),(R (R Z6956 u24 24) u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3323⟩,⟨⟨(R u79 Z793 79),(R Z5232 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1834,Z6080,Z1834,Z1834⟩,⟨Z2672,Z7169,Z2672,Z2672⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R Z1153 u24 24),Z5454,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2141,Z6556,Z2141,Z2141⟩,⟨(R u49 Z2920 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,(R (R (R Z4767 u62 62) u78 78) u126 126),Z349,Z349⟩,⟨Z1427,(R (R Z5649 u62 62) u126 126),Z1427,Z1427⟩,⟨Z2303,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z2303,Z2303⟩,⟨(R Z3122 u108 108),Z7733,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z5109 u78 78) u90 90),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1657 u88 88),Z5838,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2527 113),Z6997,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨Z940,(R (R Z5267 u62 62) u126 126),Z940,Z940⟩,⟨(R Z1922 u102 102),Z6140,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2693,(R Z7365 u108 108),Z2693,Z2693⟩,Z3649⟩⟩,⟨⟨⟨Z164,(R (R Z4251 u62 62) u126 126),Z164,Z164⟩,⟨Z1280,(R (R Z5505 u62 62) u126 126),Z1280,Z1280⟩,⟨Z2167,Z6608,Z2167,Z2167⟩,⟨(R Z2987 u62 62),Z7627,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4822 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1479,Z5711,Z1479,Z1479⟩,⟨Z2347,(R Z6840 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z7763,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5150 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1761 u102 102),(R (R Z5872 u62 62) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2568 113),(R Z7029 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3498⟩,⟨⟨Z970,Z5308,Z970,Z970⟩,⟨(R Z2001 u40 40),Z6311,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2743 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1053,Z5366,Z1053,Z1053⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6391 u24 24) u88 88),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u63 Z2826 63),(R (R Z7518 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4552 u62 62) u126 126),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1364,(R Z5548 u90 90),Z1364,Z1364⟩,⟨Z2198,Z6695,Z2198,Z2198⟩,⟨(R u127 Z3049 127),Z7665,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4882 u62 62) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1514,Z5762,Z1514,Z1514⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6920,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7844 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5191 u62 62) u78 78) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1814,Z6042,Z1814,Z1814⟩,⟨(R u113 Z2634 113),Z7118,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1107 82),(R (R Z5414 u62 62) u126 126),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2122,Z6518,Z2122,Z2122⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7536 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z4688,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1396,Z5598,Z1396,Z1396⟩,⟨Z2250,(R Z6745 u68 68),Z2250,Z2250⟩,⟨Z3096,Z7709,Z3096,Z3096⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R (R Z5072 u62 62) u78 78) u126 126),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1606,(R (R Z5785 u62 62) u126 126),Z1606,Z1606⟩,⟨(R Z2503 u108 108),Z6974,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5237,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1856 104),Z6090,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2680,(R (R Z7309 u24 24) u88 88),Z2680,Z2680⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4012,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1177 u88 88),(R (R Z5463 u62 62) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,Z6564,Z2145,Z2145⟩,⟨(R u113 Z2943 113),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4788,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u76 Z1437 76),Z5653,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2327,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z7742,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,(R Z5125 u78 78),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5849 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z7005,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3417⟩,⟨⟨Z950,Z5275,Z950,Z950⟩,⟨(R u38 Z1932 38),Z6156,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2697,(R (R Z7400 u24 24) u88 88),Z2697,Z2697⟩,Z3666⟩⟩,⟨⟨⟨Z194,Z4340,Z194,Z194⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5511 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2171,Z6616,Z2171,Z2171⟩,⟨(R Z2991 u62 62),Z7637,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4837 u62 62) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,Z5725,Z1491,Z1491⟩,⟨(R u38 Z2353 38),(R Z6848 u68 68),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3252 127),Z7767,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z5155 u78 78),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1770,(R Z5959 u68 68),Z1770,Z1770⟩,⟨(R u113 Z2572 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3510⟩,⟨⟨Z990,(R (R Z5312 u62 62) u126 126),Z990,Z990⟩,⟨(R u104 Z2007 104),(R (R Z6354 u24 24) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2753,(R (R Z7499 u24 24) u88 88),Z2753,Z2753⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1063,Z5374,Z1063,Z1063⟩,⟨Z2083,(R (R Z6395 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u127 Z2841 127),(R (R Z7522 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4585 u62 62) u126 126),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1371,(R Z5566 u90 90),Z1371,Z1371⟩,⟨Z2230,(R Z6713 u68 68),Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z7685,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4893 u62 62) u126 126),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),Z5768,(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6947 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),Z7849,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5212,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1820,(R (R Z6048 u24 24) u88 88),Z1820,Z1820⟩,⟨Z2647,Z7131,Z2647,Z2647⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,(R Z5420 u90 90),Z1111,Z1111⟩,⟨Z2133,Z6535,Z2133,Z2133⟩,⟨(R u104 Z2888 104),(R (R Z7542 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4720 u62 62) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1403,Z5605,Z1403,Z1403⟩,⟨Z2259,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2259,Z2259⟩,⟨Z3108,(R Z7723 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5087 u62 62) u78 78) u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R (R Z5822 u62 62) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2514 49),Z6984,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3341⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5246 u62 62) u126 126),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u38 Z1880 38),Z6100,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2684,(R (R Z7314 u24 24) u88 88),Z2684,Z2684⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1236,(R (R Z5472 u62 62) u126 126),Z1236,Z1236⟩,⟨Z2149,Z6572,Z2149,Z2149⟩,⟨(R u113 Z2953 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4809,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1442 u90 90),(R (R Z5662 u62 62) u126 126),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2331,(R (R Z6824 u68 68) u108 108),Z2331,Z2331⟩,⟨(R u127 Z3165 127),(R Z7754 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z692,(R (R (R Z5137 u62 62) u78 78) u126 126),Z692,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5859 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7011 u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3452⟩,⟨⟨Z960,Z5290,Z960,Z960⟩,⟨(R u38 Z1942 38),Z6256,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2713 49),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4365 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1294,(R (R (R Z5520 u62 62) u90 90) u126 126),Z1294,Z1294⟩,⟨Z2181,Z6628,Z2181,Z2181⟩,⟨(R (R Z3013 u90 90) u126 126),Z7641,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z465,Z4857,Z465,Z465⟩,⟨Z1496,(R (R Z5737 u62 62) u126 126),Z1496,Z1496⟩,⟨Z2361,(R Z6859 u68 68),Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R Z7788 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5168 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R Z5987 u68 68),Z1789,Z1789⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7084 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3521⟩,⟨⟨(R u82 Z1000 82),(R Z5329 u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2029,(R (R Z6364 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z2775 u62 62),(R (R Z7503 u24 24) u88 88),(R Z2775 u62 62),(R Z2775 u62 62)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1074 u81 81),(R (R Z5381 u62 62) u126 126),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2107,Z6410,Z2107,Z2107⟩,⟨(R u127 Z2850 127),(R (R Z7527 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4644,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1382,(R Z5573 u90 90),Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R Z6719 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3068,Z7694,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4900 u62 62) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5772,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2475 u40 40),(R (R Z6951 u24 24) u88 88),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3317⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5222 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1827,Z6064,Z1827,Z1827⟩,⟨Z2667,(R Z7158 u108 108),Z2667,Z2667⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,Z5440,Z1122,Z1122⟩,⟨Z2137,Z6547,Z2137,Z2137⟩,⟨(R u104 Z2899 104),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4757 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1412,(R (R Z5616 u62 62) u126 126),Z1412,Z1412⟩,⟨(R Z2267 u12 12),(R (R (R Z6796 u24 24) u68 68) u88 88),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3118 u108 108),Z7727,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5101 u62 62) u78 78) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1653 u88 88),Z5828,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2522 49),Z6992,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3359⟩,⟨⟨Z917,Z5260,Z917,Z917⟩,⟨Z1917,Z6119,Z1917,Z1917⟩,⟨Z2688,(R (R Z7318 u24 24) u88 88),Z2688,Z2688⟩,Z3642⟩⟩,⟨⟨⟨Z153,(R Z4173 u78 78),Z153,Z153⟩,⟨Z1260,(R (R Z5498 u62 62) u126 126),Z1260,Z1260⟩,⟨Z2153,Z6588,Z2153,Z2153⟩,⟨Z2961,(R Z7573 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),(R Z4815 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,(R (R Z5704 u62 62) u126 126),Z1465,Z1465⟩,⟨Z2342,(R Z6830 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3234 63),(R Z7759 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z696,(R Z5144 u78 78),Z696,Z696⟩,⟨Z1736,(R (R Z5867 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2544 49),Z7024,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3460⟩,⟨⟨(R Z965 u81 81),Z5301,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1977,Z6280,Z1977,Z1977⟩,⟨(R u113 Z2732 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4417 u62 62) u90 90) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1301,(R Z5532 u90 90),Z1301,Z1301⟩,⟨(R Z2185 u108 108),Z6660,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z7647 u108 108),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R Z483 u12 12),Z4862,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1501,(R (R Z5746 u62 62) u126 126),Z1501,Z1501⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z6876 u68 68) u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3261 127),Z7806,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5177 u62 62) u78 78) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1798,(R Z5999 u68 68),Z1798,Z1798⟩,⟨(R u49 Z2598 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩,⟨⟨Z1023,Z5341,Z1023,Z1023⟩,⟨(R u104 Z2064 104),(R (R Z6378 u24 24) u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2801 u126 126),(R (R Z7509 u24 24) u88 88),(R Z2801 u126 126),(R Z2801 u126 126)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1049,Z5353,Z1049,Z1049⟩,⟨(R u104 Z2075 104),(R (R Z6387 u24 24) u88 88),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2806,(R (R Z7514 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z244,(R (R Z4468 u62 62) u126 126),Z244,Z244⟩,⟨(R Z1314 u18 18),(R Z5544 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2191,(R Z6679 u108 108),Z2191,Z2191⟩,⟨(R u63 Z3031 63),(R Z7655 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4877,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1508,(R (R Z5751 u62 62) u126 126),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6887 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),Z7837,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5187 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1811,(R Z6016 u68 68),Z1811,Z1811⟩,⟨(R u113 Z2624 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1086,Z5406,Z1086,Z1086⟩,⟨Z2113,Z6463,Z2113,Z2113⟩,⟨Z2870,(R (R Z7533 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨Z300,Z4668,Z300,Z300⟩,⟨Z1393,(R (R (R Z5583 u62 62) u90 90) u126 126),Z1393,Z1393⟩,⟨Z2245,(R Z6729 u68 68),Z2245,Z2245⟩,⟨Z3088,Z7702,Z3088,Z3088⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z5062 u78 78),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5778 u62 62) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u104 Z2494 104),(R (R Z6957 u24 24) u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3324⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5234 u62 62) u90 90) u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1838,(R Z6083 u108 108),Z1838,Z1838⟩,⟨Z2673,(R (R Z7293 u24 24) u88 88),Z2673,Z2673⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1154 u24 24),Z5457,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2142,Z6559,Z2142,Z2142⟩,⟨(R u49 Z2921 49),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z4777,Z353,Z353⟩,⟨(R u76 Z1428 76),Z5650,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2304,(R (R (R Z6802 u24 24) u68 68) u88 88),Z2304,Z2304⟩,⟨(R Z3123 u108 108),(R Z7736 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z677,(R (R Z5111 u78 78) u90 90),Z677,Z677⟩,⟨Z1659,Z5839,Z1659,Z1659⟩,⟨(R u113 Z2528 113),Z6998,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3399⟩,⟨⟨Z941,Z5270,Z941,Z941⟩,⟨(R u38 Z1929 38),Z6147,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2694,Z7368,Z2694,Z2694⟩,Z3651⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4252 u62 62) u126 126),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5507 u62 62) u126 126),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2168,(R Z6611 u108 108),Z2168,Z2168⟩,⟨(R Z2988 u62 62),Z7633,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4825 u62 62) u90 90) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1480,Z5713,Z1480,Z1480⟩,⟨Z2348,(R (R Z6843 u68 68) u108 108),Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z7764,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5151 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1762,Z5914,Z1762,Z1762⟩,⟨(R u113 Z2569 113),Z7031,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3500⟩,⟨⟨Z978,(R (R Z5309 u62 62) u126 126),Z978,Z978⟩,⟨(R Z2002 u40 40),Z6315,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2744 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1057,Z5369,Z1057,Z1057⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6392 u24 24) u88 88),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z2834 127),(R (R Z7519 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z261,Z4568,Z261,Z261⟩,⟨Z1366,(R (R (R Z5550 u62 62) u90 90) u126 126),Z1366,Z1366⟩,⟨Z2212,Z6700,Z2212,Z2212⟩,⟨(R u127 Z3050 127),(R Z7680 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4885,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1517,Z5763,Z1517,Z1517⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6929,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7845 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1815,(R (R Z6045 u24 24) u88 88),Z1815,Z1815⟩,⟨(R u113 Z2635 113),(R Z7123 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1108 82),(R (R Z5416 u62 62) u126 126),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2125,Z6522,Z2125,Z2125⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7537 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4692 u62 62) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1398,Z5601,Z1398,Z1398⟩,⟨Z2253,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2253,Z2253⟩,⟨Z3099,Z7710,Z3099,Z3099⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z5077 u78 78),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R Z1627 u24 24),(R (R Z5787 u62 62) u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2509 49),Z6979,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3328⟩,⟨⟨(R u82 Z902 82),Z5239,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6095,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2681,(R (R Z7310 u24 24) u88 88),Z2681,Z2681⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1179 u88 88),Z5465,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,Z6566,Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4789,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1438,Z5655,Z1438,Z1438⟩,⟨Z2328,(R Z6816 u68 68),Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z7743 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,(R Z5127 u78 78),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5851 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z7006,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3418⟩,⟨⟨Z951,(R (R Z5276 u62 62) u126 126),Z951,Z951⟩,⟨(R u38 Z1933 38),Z6159,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2698,(R (R Z7401 u24 24) u88 88),Z2698,Z2698⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4353,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1287 u81 81),(R Z5514 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2172,Z6619,Z2172,Z2172⟩,⟨Z2994,(R Z7638 u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4848 u62 62) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,Z5728,Z1492,Z1492⟩,⟨Z2355,(R (R Z6851 u68 68) u108 108),Z2355,Z2355⟩,⟨(R u127 Z3253 127),Z7773,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5156 u62 62) u78 78) u126 126),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1786,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1786,Z1786⟩,⟨(R u113 Z2573 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3515⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z5317,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 Z2009 104),(R (R Z6358 u24 24) u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u38 Z2763 38),(R (R Z7500 u24 24) u88 88),(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u81 81),Z5376,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2099,(R (R Z6396 u24 24) u88 88),Z2099,Z2099⟩,⟨(R u127 Z2846 127),(R (R Z7523 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z276,(R (R Z4587 u62 62) u126 126),Z276,Z276⟩,⟨Z1375,(R Z5568 u90 90),Z1375,Z1375⟩,⟨Z2235,(R Z6715 u68 68),Z2235,Z2235⟩,⟨(R u127 Z3061 127),Z7689,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4894,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1550 u78 78) u126 126),Z5769,(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩,⟨Z2454,(R (R Z6948 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u127 Z3299 127),Z7850,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z766 15),Z5214,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1821,Z6054,Z1821,Z1821⟩,⟨Z2664,(R Z7132 u108 108),Z2664,Z2664⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1119 82),(R Z5421 u90 90),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2134,Z6536,Z2134,Z2134⟩,⟨(R u104 Z2891 104),(R (R Z7543 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4728 u62 62) u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1405,Z5606,Z1405,Z1405⟩,⟨Z2263,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2263,Z2263⟩,⟨Z3110,(R Z7724 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z622 15),(R Z5092 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),Z5823,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2515 49),Z6988,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3351⟩,⟨⟨(R u82 (R Z913 u81 81) 82),Z5251,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z1897,Z6111,Z1897,Z1897⟩,⟨Z2685,(R (R (R Z7315 u24 24) u88 88) u108 108),Z2685,Z2685⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4048 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1238,(R (R Z5487 u62 62) u126 126),Z1238,Z1238⟩,⟨Z2150,Z6579,Z2150,Z2150⟩,⟨(R u113 Z2955 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4810,Z406,Z406⟩,⟨Z1447,Z5670,Z1447,Z1447⟩,⟨Z2338,(R Z6826 u68 68),Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z7755,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,(R Z5138 u78 78),Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5861 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z7012,Z2541,Z2541⟩,Z3455⟩,⟨⟨Z961,(R (R Z5291 u62 62) u126 126),Z961,Z961⟩,⟨(R u38 Z1943 38),Z6259,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2719 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4367 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1295,(R Z5522 u90 90),Z1295,Z1295⟩,⟨Z2182,(R Z6654 u108 108),Z2182,Z2182⟩,⟨(R (R Z3014 u90 90) u126 126),Z7642,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨Z478,(R (R Z4858 u62 62) u126 126),Z478,Z478⟩,⟨Z1497,Z5739,Z1497,Z1497⟩,⟨(R u38 Z2363 38),(R Z6861 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3258 127),(R Z7789 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5171 u62 62) u78 78) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,(R Z5991 u68 68),Z1791,Z1791⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7085 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3524⟩,⟨⟨Z1005,(R Z5330 u90 90),Z1005,Z1005⟩,⟨(R u104 Z2061 104),(R (R Z6370 u24 24) u88 88),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2783,(R (R Z7504 u24 24) u88 88),Z2783,Z2783⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1075 u81 81),Z5393,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2108,Z6415,Z2108,Z2108⟩,⟨(R u127 Z2852 127),(R (R Z7528 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4648 u62 62) u126 126),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1388,(R (R (R Z5576 u62 62) u90 90) u126 126),Z1388,Z1388⟩,⟨(R Z2240 u108 108),(R Z6721 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3071,Z7695,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4902 u62 62) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5773 u62 62) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2476 u40 40),(R (R Z6953 u24 24) u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3318⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5224 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1828,Z6068,Z1828,Z1828⟩,⟨Z2668,Z7159,Z2668,Z2668⟩,Z3596⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3868,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1126 u88 88),(R (R Z5442 u62 62) u126 126),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2138,(R Z6551 u108 108),Z2138,Z2138⟩,⟨(R u104 Z2902 104),(R (R Z7553 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4758 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1418 u12 12),Z5636,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2268 u12 12),(R (R (R Z6797 u24 24) u68 68) u88 88),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3119,Z7728,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5104 u78 78) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1654 u88 88),Z5833,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),Z6993,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3392⟩,⟨⟨Z922,Z5261,Z922,Z922⟩,⟨(R Z1918 u102 102),Z6131,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2690,(R (R Z7319 u24 24) u88 88),Z2690,Z2690⟩,Z3644⟩⟩,⟨⟨⟨Z154,(R Z4184 u78 78),Z154,Z154⟩,⟨Z1273,(R (R Z5502 u62 62) u126 126),Z1273,Z1273⟩,⟨Z2154,Z6591,Z2154,Z2154⟩,⟨Z2965,(R Z7583 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R Z4816 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,(R (R Z5706 u62 62) u126 126),Z1470,Z1470⟩,⟨Z2343,(R (R Z6834 u68 68) u108 108),Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z7760 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z697,(R Z5146 u78 78),Z697,Z697⟩,⟨Z1753,(R (R Z5868 u62 62) u126 126),Z1753,Z1753⟩,⟨(R u49 Z2546 49),Z7025,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3464⟩,⟨⟨(R Z966 u81 81),(R (R Z5302 u62 62) u126 126),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1989,Z6283,Z1989,Z1989⟩,⟨(R u113 Z2733 113),(R Z7429 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4419 u62 62) u90 90) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R Z5535 u90 90),Z1304,Z1304⟩,⟨(R Z2186 u108 108),Z6663,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3018,Z7648,Z3018,Z3018⟩⟩,⟨⟨Z484,Z4863,Z484,Z484⟩,⟨Z1502,Z5747,Z1502,Z1502⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z6878 u68 68),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3263 127),(R Z7808 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5179 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1799,(R Z6000 u68 68),Z1799,Z1799⟩,⟨(R u49 Z2610 49),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3542⟩,⟨⟨Z1032,Z5342,Z1032,Z1032⟩,⟨(R u104 Z2065 104),(R (R Z6379 u24 24) u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2802 u102 102),(R (R Z7510 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1051,Z5356,Z1051,Z1051⟩,⟨(R u104 Z2076 104),(R (R Z6388 u24 24) u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2814 63),(R (R Z7516 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,(R (R Z4512 u62 62) u126 126),Z247,Z247⟩,⟨Z1341,(R Z5545 u90 90),Z1341,Z1341⟩,⟨Z2193,(R Z6683 u108 108),Z2193,Z2193⟩,⟨(R u63 Z3037 63),Z7659,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,Z4878,Z512,Z512⟩,⟨Z1511,(R (R Z5752 u62 62) u126 126),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6898,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),Z7839,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5188 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,(R Z6019 u68 68),Z1812,Z1812⟩,⟨(R u113 Z2632 113),(R Z7102 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3560⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3843,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1096,(R (R Z5407 u62 62) u126 126),Z1096,Z1096⟩,⟨Z2115,(R Z6475 u108 108),Z2115,Z2115⟩,⟨(R Z2881 u24 24),(R (R (R Z7534 u24 24) u88 88) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4672 u62 62) u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1394,(R (R (R Z5585 u62 62) u90 90) u126 126),Z1394,Z1394⟩,⟨Z2247,(R Z6730 u68 68),Z2247,Z2247⟩,⟨Z3091,(R Z7707 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5063 u78 78),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5781,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u104 Z2495 104),(R (R Z6958 u24 24) u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5235,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1845 104),(R Z6084 u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2678,(R (R Z7307 u24 24) u88 88),Z2678,Z2678⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1168,Z5460,Z1168,Z1168⟩,⟨Z2143,Z6562,Z2143,Z2143⟩,⟨(R u49 Z2932 49),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4782,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1429,(R (R Z5651 u62 62) u126 126),Z1429,Z1429⟩,⟨Z2317,(R (R (R Z6803 u24 24) u68 68) u88 88),Z2317,Z2317⟩,⟨Z3124,Z7737,Z3124,Z3124⟩⟩,⟨⟨Z678,(R (R (R (R Z5114 u62 62) u78 78) u90 90) u126 126),Z678,Z678⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5841,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6999,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3412⟩,⟨⟨Z948,Z5271,Z948,Z948⟩,⟨(R u38 Z1930 38),(R Z6151 u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2695,(R Z7389 u108 108),Z2695,Z2695⟩,Z3661⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4309 u62 62) u126 126),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5508 u62 62) u126 126),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2169,(R Z6612 u108 108),Z2169,Z2169⟩,⟨Z2989,Z7634,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),Z4827,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1481,Z5715,Z1481,Z1481⟩,⟨(R u38 Z2350 38),(R Z6844 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3250 127),Z7765,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5152 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1763 u102 102),(R Z5954 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2570 113),Z7032,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3501⟩,⟨⟨Z979,Z5310,Z979,Z979⟩,⟨(R u104 Z2004 104),Z6326,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2745 113),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1058,Z5371,Z1058,Z1058⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6393 u24 24) u88 88),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2837 127),(R (R Z7520 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4576,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1369,(R Z5562 u90 90),Z1369,Z1369⟩,⟨Z2214,Z6703,Z2214,Z2214⟩,⟨(R u127 Z3051 127),(R Z7681 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4888 u62 62) u126 126),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1528,Z5766,Z1528,Z1528⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6932 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7846 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5207 u62 62) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R (R Z6046 u24 24) u88 88),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z7124,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1109 82),(R (R Z5417 u62 62) u126 126),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2128,Z6523,Z2128,Z2128⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7538 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4708 u62 62) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1399,Z5602,Z1399,Z1399⟩,⟨Z2254,(R Z6777 u68 68),Z2254,Z2254⟩,⟨Z3101,Z7711,Z3101,Z3101⟩⟩,⟨⟨Z618,(R Z5078 u78 78),Z618,Z618⟩,⟨(R Z1628 u24 24),(R (R Z5788 u62 62) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2510 49),Z6980,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3331⟩,⟨⟨(R u82 Z903 82),Z5240,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1871,Z6096,Z1871,Z1871⟩,⟨Z2682,(R (R Z7311 u24 24) u88 88),Z2682,Z2682⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),Z5466,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2147,Z6568,Z2147,Z2147⟩,⟨(R u113 Z2947 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4795,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u76 Z1439 76),Z5656,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2329,(R Z6819 u68 68),Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z7744,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,(R Z5128 u78 78),Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5853,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),Z7007,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3420⟩,⟨⟨Z952,Z5285,Z952,Z952⟩,⟨(R u38 Z1934 38),Z6163,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2699,(R (R Z7402 u24 24) u88 88),Z2699,Z2699⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4355,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1289,(R Z5517 u90 90),Z1289,Z1289⟩,⟨Z2179,Z6623,Z2179,Z2179⟩,⟨Z3005,Z7639,Z3005,Z3005⟩⟩,⟨⟨Z455,Z4849,Z455,Z455⟩,⟨Z1494,(R (R Z5731 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u38 Z2357 38),(R Z6853 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3254 127),Z7774,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5166 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,(R (R (R Z5975 u24 24) u68 68) u88 88),Z1787,Z1787⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7082 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3517⟩,⟨⟨(R Z995 u24 24),(R (R Z5326 u62 62) u126 126),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2010 104),(R (R Z6362 u24 24) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u38 Z2765 38),(R (R Z7501 u24 24) u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1071 u81 81),Z5378,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2104,(R (R Z6398 u24 24) u88 88),Z2104,Z2104⟩,⟨(R u127 Z2847 127),(R (R Z7525 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z285,(R (R Z4588 u62 62) u126 126),Z285,Z285⟩,⟨Z1376,(R Z5569 u90 90),Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R (R (R Z6717 u24 24) u68 68) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3062 127),(R Z7692 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4897 u62 62) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),Z5770,(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨Z2466,(R (R Z6949 u24 24) u88 88),Z2466,Z2466⟩,⟨(R u127 Z3300 127),Z7852,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z767 15),Z5220,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1822,Z6062,Z1822,Z1822⟩,⟨Z2665,Z7133,Z2665,Z2665⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1120 82),(R Z5427 u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2135,Z6539,Z2135,Z2135⟩,⟨Z2896,(R (R Z7544 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4732 u62 62) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1407,(R (R Z5607 u62 62) u126 126),Z1407,Z1407⟩,⟨(R Z2264 u12 12),(R (R (R Z6794 u24 24) u68 68) u88 88),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3112,(R Z7725 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z634 15),(R Z5098 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1644,Z5824,Z1644,Z1644⟩,⟨(R u49 Z2517 49),Z6990,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3352⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5257 u62 62) u126 126),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1911,(R (R Z6114 u24 24) u88 88),Z1911,Z1911⟩,⟨Z2686,(R (R Z7316 u24 24) u88 88),Z2686,Z2686⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4152 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1242,(R (R Z5493 u62 62) u126 126),Z1242,Z1242⟩,⟨Z2151,(R Z6583 u108 108),Z2151,Z2151⟩,⟨(R u113 Z2956 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4812 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R (R Z5671 u62 62) u126 126),Z1452,Z1452⟩,⟨Z2339,(R Z6828 u68 68),Z2339,Z2339⟩,⟨(R Z3175 u126 126),Z7757,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z694,(R Z5140 u78 78),Z694,Z694⟩,⟨Z1712,(R (R Z5862 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z7014,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3456⟩,⟨⟨Z963,(R (R Z5297 u62 62) u126 126),Z963,Z963⟩,⟨(R u38 Z1944 38),Z6263,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2727 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4384 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1298,(R Z5525 u90 90),Z1298,Z1298⟩,⟨(R Z2183 u108 108),(R Z6655 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3015 u90 90),Z7643,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z481 u12 12),Z4860,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1499,Z5741,Z1499,Z1499⟩,⟨(R u38 Z2366 38),(R Z6871 u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3259 127),Z7791,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5173 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1796,(R Z5992 u68 68),Z1796,Z1796⟩,⟨Z2594,(R (R Z7086 u24 24) u88 88),Z2594,Z2594⟩,Z3531⟩,⟨⟨(R u82 Z1011 82),(R Z5333 u90 90),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u104 Z2062 104),(R (R Z6371 u24 24) u88 88),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2792,(R (R (R Z7507 u24 24) u88 88) u108 108),Z2792,Z2792⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z5397,Z1076,Z1076⟩,⟨Z2109,Z6443,Z2109,Z2109⟩,⟨Z2855,(R (R Z7529 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4652,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1389,(R Z5577 u90 90),Z1389,Z1389⟩,⟨Z2241,(R Z6723 u68 68),Z2241,Z2241⟩,⟨Z3085,Z7696,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4903 u62 62) u126 126),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5774,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2477,Z2477⟩,Z3320⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5225 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1832,Z6071,Z1832,Z1832⟩,⟨Z2670,Z7162,Z2670,Z2670⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z5443,Z1129,Z1129⟩,⟨Z2139,(R Z6552 u108 108),Z2139,Z2139⟩,⟨(R Z2907 u88 88),(R (R Z7554 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4764 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1425,Z5641,Z1425,Z1425⟩,⟨Z2295,(R (R (R Z6798 u24 24) u68 68) u88 88),Z2295,Z2295⟩,⟨(R Z3120 u108 108),Z7729,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5105 u78 78) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1655,(R (R Z5836 u62 62) u126 126),Z1655,Z1655⟩,⟨(R u113 Z2525 113),Z6995,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3393⟩,⟨⟨Z935,Z5264,Z935,Z935⟩,⟨(R Z1919 u102 102),Z6135,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2691,Z7344,Z2691,Z2691⟩,Z3645⟩⟩,⟨⟨⟨Z160,(R (R (R Z4188 u62 62) u78 78) u126 126),Z160,Z160⟩,⟨Z1274,Z5503,Z1274,Z1274⟩,⟨Z2155,Z6595,Z2155,Z2155⟩,⟨Z2981,Z7584,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z437 65),(R Z4819 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,(R (R Z5707 u62 62) u126 126),Z1471,Z1471⟩,⟨Z2344,(R Z6835 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R Z7761 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5147 u62 62) u78 78) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1759 u102 102),(R (R Z5870 u62 62) u126 126),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2547 49),(R Z7027 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3465⟩,⟨⟨(R Z967 u81 81),(R (R Z5306 u62 62) u126 126),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1990,Z6306,Z1990,Z1990⟩,⟨(R u113 Z2738 113),(R Z7448 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z4420 u62 62) u90 90) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,(R Z5538 u90 90),Z1307,Z1307⟩,⟨Z2187,Z6667,Z2187,Z2187⟩,⟨(R u63 Z3019 63),Z7649,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4864,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1503,Z5748,Z1503,Z1503⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z6879 u68 68),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3264,(R Z7810 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5182 u62 62) u78 78) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1800,(R Z6007 u68 68),Z1800,Z1800⟩,⟨(R u113 Z2621 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3543⟩,⟨⟨Z1044,Z5348,Z1044,Z1044⟩,⟨(R u104 Z2066 104),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2803 u102 102) u126 126),(R (R Z7511 u24 24) u88 88),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1052,Z5363,Z1052,Z1052⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6390 u24 24) u88 88),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u63 Z2815 63),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z4516,Z249,Z249⟩,⟨Z1343,(R Z5547 u90 90),Z1343,Z1343⟩,⟨Z2197,Z6691,Z2197,Z2197⟩,⟨(R u127 Z3045 127),Z7663,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4879,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1512,Z5761,Z1512,Z1512⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6918 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7843 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5189 u62 62) u78 78) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,(R Z6023 u68 68),Z1813,Z1813⟩,⟨(R u113 Z2633 113),Z7103,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3566⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R (R Z1102 u18 18) u24 24),Z5413,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2116,Z6479,Z2116,Z2116⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7535 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z4680,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1395,(R (R (R Z5586 u62 62) u90 90) u126 126),Z1395,Z1395⟩,⟨Z2248,(R (R (R Z6734 u24 24) u68 68) u88 88),Z2248,Z2248⟩,⟨Z3093,Z7708,Z3093,Z3093⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z5069 u78 78),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5784,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u104 Z2500 104),Z6972,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5236,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1850 104),Z6087,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2679,(R (R Z7308 u24 24) u88 88),Z2679,Z2679⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3934,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1176 u88 88),Z5462,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z6563,Z2144,Z2144⟩,⟨(R u113 Z2940 113),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4783 u62 62) u126 126),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u76 Z1430 76),(R (R Z5652 u62 62) u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2326,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2326,Z2326⟩,⟨(R u63 Z3137 63),Z7739,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z680,(R Z5116 u78 78),Z680,Z680⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5843,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z7001,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3413⟩,⟨⟨Z949,Z5273,Z949,Z949⟩,⟨(R u38 Z1931 38),Z6155,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2696,Z7395,Z2696,Z2696⟩,Z3665⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4311 u62 62) u126 126),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5510 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2170,Z6615,Z2170,Z2170⟩,⟨(R Z2990 u62 62),Z7635,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u65 Z449 65),Z4836,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1483,(R (R Z5716 u62 62) u126 126),Z1483,Z1483⟩,⟨Z2352,(R Z6846 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3251 127),Z7766,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5153 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5955 u68 68),Z1765,Z1765⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7034,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3505⟩,⟨⟨Z980,(R (R Z5311 u62 62) u126 126),Z980,Z980⟩,⟨(R u104 Z2006 104),(R (R Z6350 u24 24) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2750,(R (R Z7498 u24 24) u88 88),Z2750,Z2750⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1059,(R (R Z5372 u62 62) u126 126),Z1059,Z1059⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z6394 u24 24) u88 88),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z2840 127),(R (R Z7521 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z263 38),Z4584,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1370,(R (R (R Z5565 u62 62) u90 90) u126 126),Z1370,Z1370⟩,⟨Z2229,Z6710,Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z7683,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4890,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R Z5767 u62 62) u126 126),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6946 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7847 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z761 15),Z5211,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1818,(R (R Z6047 u24 24) u88 88),Z1818,Z1818⟩,⟨Z2645,Z7127,Z2645,Z2645⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1110,(R Z5418 u90 90),Z1110,Z1110⟩,⟨Z2131,Z6526,Z2131,Z2131⟩,⟨Z2886,(R (R (R Z7541 u24 24) u88 88) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),Z4716,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1401,Z5604,Z1401,Z1401⟩,⟨Z2256,(R Z6778 u68 68),Z2256,Z2256⟩,⟨Z3106,Z7719,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z619 15),(R Z5084 u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1629,Z5817,Z1629,Z1629⟩,⟨(R u49 Z2511 49),Z6982,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3335⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z5245,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u38 Z1873 38),Z6098,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2683,(R (R Z7312 u24 24) u88 88),Z2683,Z2683⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,Z5471,Z1235,Z1235⟩,⟨Z2148,Z6571,Z2148,Z2148⟩,⟨(R u113 Z2952 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4798 u62 62) u126 126),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u76 Z1440 76),Z5659,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2330,(R Z6820 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z7746,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,(R Z5136 u78 78),Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5855,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z7010,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3451⟩,⟨⟨Z953,Z5286,Z953,Z953⟩,⟨(R u38 Z1941 38),(R (R Z6238 u24 24) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2707 49),(R (R Z7403 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4364,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1292,(R Z5518 u90 90),Z1292,Z1292⟩,⟨Z2180,Z6624,Z2180,Z2180⟩,⟨(R Z3012 u126 126),Z7640,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z459,Z4855,Z459,Z459⟩,⟨Z1495,Z5736,Z1495,Z1495⟩,⟨(R u38 Z2359 38),(R Z6854 u68 68),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3256 127),Z7784,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5167 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R Z5986 u68 68),Z1788,Z1788⟩,⟨(R u113 Z2575 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3519⟩,⟨⟨(R u82 Z998 82),(R Z5327 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2015,(R (R Z6363 u24 24) u88 88),Z2015,Z2015⟩,⟨(R u38 Z2769 38),(R (R Z7502 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u81 81),Z5380,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2105,(R (R Z6399 u24 24) u88 88),Z2105,Z2105⟩,⟨(R u127 Z2849 127),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4636,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1381,(R (R (R Z5571 u62 62) u90 90) u126 126),Z1381,Z1381⟩,⟨(R Z2237 u108 108),(R Z6718 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3063 127),Z7693,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4899,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),Z5771,(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨Z2467,(R (R Z6950 u24 24) u88 88),Z2467,Z2467⟩,(R Z3316 u126 126)⟩,⟨⟨(R u15 Z768 15),(R (R Z5221 u62 62) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1826,Z6063,Z1826,Z1826⟩,⟨Z2666,Z7136,Z2666,Z2666⟩,Z3591⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3864,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1121 82),(R (R (R Z5430 u62 62) u90 90) u126 126),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2136,Z6540,Z2136,Z2136⟩,⟨(R u104 Z2897 104),(R (R Z7545 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4754 u78 78) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1409,Z5615,Z1409,Z1409⟩,⟨(R Z2266 u12 12),(R (R (R Z6795 u24 24) u68 68) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3115,(R Z7726 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z656 79),(R Z5099 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1645,Z5826,Z1645,Z1645⟩,⟨(R u49 Z2518 49),Z6991,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3357⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z5258,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1913,(R (R Z6115 u24 24) u88 88),Z1913,Z1913⟩,⟨Z2687,(R (R Z7317 u24 24) u88 88),Z2687,Z2687⟩,Z3641⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4168 u78 78),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1259,Z5496,Z1259,Z1259⟩,⟨Z2152,Z6587,Z2152,Z2152⟩,⟨(R u113 Z2958 113),Z7567,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4813 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R (R Z5692 u62 62) u126 126),Z1464,Z1464⟩,⟨Z2341,(R Z6829 u68 68),Z2341,Z2341⟩,⟨(R u63 Z3232 63),Z7758,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,(R Z5142 u78 78),Z695,Z695⟩,⟨(R u38 Z1723 38),(R (R Z5865 u62 62) u126 126),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2543 49),Z7023,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3458⟩,⟨⟨(R Z964 u81 81),Z5299,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R u38 Z1947 38) u40 40),Z6279,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u113 Z2731 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4400 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1300,(R (R (R Z5531 u62 62) u90 90) u126 126),Z1300,Z1300⟩,⟨(R Z2184 u108 108),Z6659,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3016 u90 90) u126 126),Z7644,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R Z482 u12 12),Z4861,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1500,(R (R Z5742 u62 62) u126 126),Z1500,Z1500⟩,⟨Z2375,(R (R Z6875 u68 68) u108 108),Z2375,Z2375⟩,⟨(R u127 Z3260 127),Z7795,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5174 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1797,(R Z5995 u68 68),Z1797,Z1797⟩,⟨(R u49 Z2597 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3534⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R (R (R Z5339 u62 62) u90 90) u126 126),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u104 Z2063 104),(R (R Z6372 u24 24) u88 88),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z7508 u24 24) u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1084,Z5401,Z1084,Z1084⟩,⟨Z2110,Z6450,Z2110,Z2110⟩,⟨Z2859,(R (R Z7530 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4656,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1390,(R (R (R Z5580 u62 62) u90 90) u126 126),Z1390,Z1390⟩,⟨Z2243,(R Z6727 u68 68),Z2243,Z2243⟩,⟨Z3086,Z7697,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5059 u78 78) u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5775,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2478 u40 40),(R (R Z6955 u24 24) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3322⟩,⟨⟨(R u79 Z792 79),(R Z5231 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1833,Z6072,Z1833,Z1833⟩,⟨Z2671,Z7167,Z2671,Z2671⟩,Z3614⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3880,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1150 u24 24),(R (R Z5453 u62 62) u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2140,Z6555,Z2140,Z2140⟩,⟨Z2912,(R (R Z7555 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),(R Z4765 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1426 76),Z5648,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2300,(R (R (R Z6800 u24 24) u68 68) u88 88),Z2300,Z2300⟩,⟨(R Z3121 u108 108),Z7731,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5108 u78 78) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1656 u88 88),(R (R Z5837 u62 62) u126 126),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2526 113),(R Z6996 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩,⟨⟨Z938,Z5266,Z938,Z938⟩,⟨(R Z1920 u102 102),Z6139,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2692,Z7349,Z2692,Z2692⟩,Z3647⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4249 u62 62) u126 126),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1277,Z5504,Z1277,Z1277⟩,⟨Z2156,Z6607,Z2156,Z2156⟩,⟨(R Z2986 u62 62),(R Z7592 u108 108),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4820 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1478,Z5710,Z1478,Z1478⟩,⟨Z2345,(R Z6836 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R Z7762 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5149 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1760 u102 102),(R (R Z5871 u62 62) u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2549 49),(R Z7028 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3467⟩,⟨⟨(R Z969 u81 81),Z5307,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1998 u40 40),Z6310,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2739 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4432,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1309 u18 18),(R Z5539 u90 90),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2188 u108 108),(R Z6675 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3024 63),Z7650,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z489 76),Z4866,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1505,(R (R Z5749 u62 62) u126 126),Z1505,Z1505⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z6881 u68 68),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3269 63),Z7813,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5183 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1801,(R (R Z6011 u68 68) u108 108),Z1801,Z1801⟩,⟨(R u113 Z2622 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3553⟩,⟨⟨Z1046,Z5350,Z1046,Z1046⟩,⟨(R u104 Z2073 104),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z7512 u24 24) u88 88),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28458 ok28458)
