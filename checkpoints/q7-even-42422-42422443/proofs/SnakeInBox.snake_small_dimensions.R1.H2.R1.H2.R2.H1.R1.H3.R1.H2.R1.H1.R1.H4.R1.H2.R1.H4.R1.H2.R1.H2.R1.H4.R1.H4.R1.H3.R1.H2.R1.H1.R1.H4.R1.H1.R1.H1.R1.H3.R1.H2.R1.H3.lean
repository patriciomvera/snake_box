import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s25188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061027352) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 756690504942682140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 122607894986788) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846332147) (lf 7231871355800711905300) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731907719) (lf 107213927137324) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723173) (lf 92364614402088) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248672278) (lf 16376127604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68726792364093) (lf 134148203708452) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 720655664502898824) (lf 113262784577614) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524299797) (lf 9297996781644673400884) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990887) (lf 990907379560972370) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 120958627840056) (lf 3473689) (lf 3473689))) (node (node (lf 14698373275) (lf 819734303461523472) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 14966390792) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315742795) (lf 8117513223126915891208) (lf 7315742795) (lf 7315742795)) (node (lf 3408225) (lf 9002956971651933814852) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 756694358065217564) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 8855247889082935050268) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 761869) (lf 134153237332004) (lf 761869) (lf 761869)) (node (lf 16443662517) (lf 7231952420594004721684) (lf 16443662517) (lf 16443662517))) (node (node (lf 13624270987) (lf 981880387217866798) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 783720898799976492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555817045) (lf 1098983324385181746) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609204256988) (lf 93469628776486) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14161240211) (lf 131954482479190) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 1135006070466150452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315693637) (lf 76974940848136) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 129755526299716) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 774704900767711256) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 1098983321566609416) (lf 1564735) (lf 1564735)) (node (lf 8389533805) (lf 91268860657676) (lf 8389533805) (lf 8389533805)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 1135014318951071772) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 1134992876326518812) (lf 101716168335497) (lf 101716168335497)) (node (lf 925775) (lf 14966669354) (lf 925775) (lf 925775)) (node (lf 16577896633) (lf 9003001981259928535060) (lf 16577896633) (lf 16577896633))) (node (node (lf 95117487743109) (lf 1080962877555081268) (lf 95117487743109) (lf 95117487743109)) (node (lf 100617462112403) (lf 837764094328520748) (lf 100617462112403) (lf 100617462112403)) (node (lf 8389369941) (lf 122608700391484) (lf 8389369941) (lf 8389369941)) (node (lf 2023615) (lf 8560118003799113007142) (lf 2023615) (lf 2023615))) (node (node (lf 98966516703378) (lf 6198808649475800924176) (lf 98966516703378) (lf 98966516703378)) (node (lf 35737953558553) (lf 1135009369001033786) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040927463) (lf 828737101985251336) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 134156257230956) (lf 3277113) (lf 3277113))) (node (node (lf 1826977) (lf 94563637493784) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 909832137485139980) (lf 680003) (lf 680003)) (node (lf 1135039063399366828) (lf 134149814779916) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 981891932425502760) (lf 13355786375) (lf 13355786375)) (node (lf 102815948431499) (lf 6862999535715749363752) (lf 102815948431499) (lf 102815948431499)) (node (lf 133055068520594) (lf 1564732) (lf 133055068520594) (lf 133055068520594)) (node (lf 8255135803) (lf 13153894436) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956875) (lf 102265520652346) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579237) (lf 1135001672419541036) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827035) (lf 909835989198389318) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 115460130095146) (lf 3219847) (lf 3219847))) (node (node (lf 10330428900450345598984) (lf 8855193839290336739344) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 32439015923739) (lf 131948912312404) (lf 32439015923739) (lf 32439015923739)) (node (lf 16175145191) (lf 101164197019656) (lf 16175145191) (lf 16175145191)) (node (lf 3162439) (lf 8707773031077955321912) (lf 3162439) (lf 3162439))) (node (node (lf 6509830169) (lf 6442975256) (lf 6509830169) (lf 6509830169)) (node (lf 1630405) (lf 1004410478975811604) (lf 1630405) (lf 1630405)) (node (lf 7584194665) (lf 8117477196528920117260) (lf 7584194665) (lf 7584194665)) (lf 107212047908880)))) (node (node (node (node (lf 155655) (lf 102265520603160) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 6641602571436743295004) (lf 30239724216359) (lf 30239724216359)) (node (lf 614469) (lf 122608700391460) (lf 614469) (lf 614469)) (node (lf 16577880243) (lf 97866467393556) (lf 16577880243) (lf 16577880243))) (node (node (lf 11342520453) (lf 107213927219244) (lf 11342520453) (lf 11342520453)) (node (lf 130303739125901) (lf 927833887852838952) (lf 130303739125901) (lf 130303739125901)) (node (lf 104576584825608357357961290) (lf 122607492366386) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792886373586534460) (lf 1062957271447273508) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87970662154376) (lf 113262784675918) (lf 87970662154376) (lf 87970662154376)) (node (lf 134702322573461) (lf 1135006070465888308) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925315) (lf 1062972121699680338) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 13153894460) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569877) (lf 1080943082922835984) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 882810539452432392) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846266603) (lf 666609713080860684) (lf 16846266603) (lf 16846266603)) (node (lf 3539297) (lf 9003002015344788996178) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597587) (lf 783715955829489692) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 837755299040804892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315431437) (lf 14966636582) (lf 7315431437) (lf 7315431437)) (node (lf 16443547829) (lf 8707691946493453205524) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155085) (lf 1080959579020197934) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 810742495222071340) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241869909) (lf 1004410481391730744) (lf 6241869909) (lf 6241869909)) (node (lf 115457138689183988937637950) (lf 101166210285606) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 29139004497941) (lf 1135026965952036954) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 1080963973643763766) (lf 135802102669479) (lf 135802102669479)) (node (lf 6778560549) (lf 8117197971152999383048) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 120959835799626) (lf 3391789) (lf 3391789))) (node (node (lf 990879889489084556) (lf 774711497837576216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516143) (lf 122604942032908) (lf 516143) (lf 516143)) (node (lf 139104396091627) (lf 7748398199865981878284) (lf 139104396091627) (lf 139104396091627)) (lf 3277173))) (node (node (node (lf 10000375941) (lf 810740302842593320) (lf 10000375941) (lf 10000375941)) (node (lf 101166412513416) (lf 1134992876326617116) (lf 101166412513416) (lf 101166412513416)) (node (lf 7583948817) (lf 891817740988891178) (lf 7583948817) (lf 7583948817)) (node (lf 2105589) (lf 91263491948580) (lf 2105589) (lf 2105589))) (node (node (lf 702640716170477700) (lf 837769597188259894) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133602810945683) (lf 927836086473326636) (lf 133602810945683) (lf 133602810945683)) (node (lf 139103053766813) (lf 122610311200828) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 9002893904764476096550) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237015) (lf 702640711002193936) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 1135020364117164096) (lf 31339638497305) (lf 31339638497305)) (node (lf 16040911015) (lf 990866690986508296) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 882806686598266936) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 837768490630152216) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 1062972117002059788) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 7305739392490930634764) (lf 7449731119) (lf 7449731119)) (lf 878287698908119056))) (node (node (node (lf 13355901063) (lf 1080971124227833896) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695816810658) (lf 8855247895680004816936) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045651) (lf 13289119814) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980598971) (lf 15570108452) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222795) (lf 107214866743354) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299827) (lf 9298239971626505338924) (lf 64325524299827) (lf 64325524299827)) (node (lf 942181) (lf 1004423676470984774) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 7231952432688632627242) (lf 3211529) (lf 3211529))) (node (node (lf 1946378251) (lf 774698306382430224) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 1135039055815114848) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257833) (lf 120955406614536) (lf 15638257833) (lf 15638257833)) (node (lf 3162451) (lf 8707854095871248138296) (lf 3162451) (lf 3162451))) (node (node (lf 10805813393) (lf 113256140750872) (lf 10805813393) (lf 10805813393)) (node (lf 1630345) (lf 1004413777510744084) (lf 1630345) (lf 1630345)) (node (lf 141303419347177) (lf 8560280119092047478796) (lf 141303419347177) (lf 141303419347177)) (lf 107212048089104)))) (node (node (node (node (lf 1138821) (lf 13086916632) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 774704904257503260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738821) (lf 122609103093796) (lf 6241738821) (lf 6241738821)) (node (lf 9224480056519836713138) (lf 115458653700116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885787659) (lf 878300895061114926) (lf 2885787659) (lf 2885787659)) (node (lf 129753983303820) (lf 1080956277062533160) (lf 129753983303820) (lf 129753983303820)) (node (lf 138003542139083) (lf 909832140035276850) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719085) (lf 1044946171204288548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5570453523) (lf 13086933076) (lf 5570453523) (lf 5570453523)) (node (lf 1098979476296319124) (lf 8855364995867386429492) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1597603) (lf 1098999268176199772) (lf 1597603) (lf 1597603)) (node (lf 3490079) (lf 15570108476) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663780156267462668) (lf 8043708236831480463376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738221912093) (lf 1004413776705437704) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040943787) (lf 828739301008506892) (lf 16040943787) (lf 16040943787)) (lf 3309923))) (node (node (node (lf 1409359877) (lf 89620667170844) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 85767544635420) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 1004410480183771174) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 7748515297854340235284) (lf 7986667575) (lf 7986667575))) (node (node (lf 24740957888517) (lf 878301994975412276) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176664227982) (lf 810742497369554988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869853) (lf 1004413779926663224) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 115459861659686) (lf 2105567) (lf 2105567))) (node (node (lf 83417800140907063963435012) (lf 138551552344160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 102260219052090) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443613413) (lf 81372987424776) (lf 16443613413) (lf 16443613413)) (node (lf 3506479) (lf 127557442535506) (lf 3506479) (lf 3506479))) (node (node (lf 270359) (lf 92364614205464) (lf 270359) (lf 270359)) (node (lf 11806208975238779568160) (lf 14966423564) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 132507057823917) (lf 9395732492) (lf 132507057823917) (lf 132507057823917)) (lf 3449251))) (node (node (node (lf 1105927) (lf 837761900606865448) (lf 1105927) (lf 1105927)) (node (lf 127555698237576) (lf 774711499179786280) (lf 127555698237576) (lf 127555698237576)) (node (lf 7584096273) (lf 990896932791222314) (lf 7584096273) (lf 7584096273)) (node (lf 2007225) (lf 1062940778772611108) (lf 2007225) (lf 2007225))) (node (node (lf 774704907479523460) (lf 107214598225974) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213598867) (lf 1080958476085624876) (lf 133603213598867) (lf 133603213598867)) (node (lf 138553297944732) (lf 134153237332028) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 8560280133385698639910) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159251) (lf 9297861653864642740240) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 131948912230464) (lf 12416639157) (lf 12416639157)) (node (lf 9076870068535266164902) (lf 6789149491433807593480) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 7748515317645549535288) (lf 3506497) (lf 3506497))) (node (node (lf 1826959) (lf 100059853537304) (lf 1826959) (lf 1826959)) (node (lf 125357547602052) (lf 122605478903828) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194287) (lf 8560117989505461846028) (lf 16175194287) (lf 16175194287)) (lf 783715955024183312))) (node (node (node (lf 13745036271623) (lf 810742501865848876) (lf 13745036271623) (lf 13745036271623)) (node (lf 1417261) (lf 819747497601056808) (lf 1417261) (lf 1417261)) (node (lf 64327135158293) (lf 14094426194) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250171) (lf 97860561813540) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892968591) (lf 113262784528448) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286629) (lf 6863008549512073887796) (lf 33538930286629) (lf 33538930286629)) (node (lf 843811) (lf 1098987173548294214) (lf 843811) (lf 843811)) (node (lf 3457297) (lf 11945869362) (lf 3457297) (lf 3457297))) (node (node (lf 10537361555) (lf 6715425569931664982032) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998078618) (lf 860264503768612872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908965) (lf 7453313342881852227592) (lf 1908965) (lf 1908965)) (node (lf 3424599) (lf 990902974870536252) (lf 3424599) (lf 3424599))) (node (node (lf 352291) (lf 131948912214040) (lf 352291) (lf 352291)) (node (lf 15637979273) (lf 1099000914557960212) (lf 15637979273) (lf 15637979273)) (node (lf 140753663541484) (lf 801722100888141844) (lf 140753663541484) (lf 140753663541484)) (lf 1080953530431176720)))) (node (node (node (node (lf 1138823) (lf 13087014936) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 6862999529118679597084) (lf 100616656707719) (lf 100616656707719)) (node (lf 761925) (lf 122610311200804) (lf 761925) (lf 761925)) (node (lf 13724904574675183108148) (lf 134150351650836) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10403029131) (lf 927837191689322542) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 1080956277062631464) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029675162) (lf 1004423675128807474) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975724) (lf 1044956066809085988) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161191059) (lf 119857706909782) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 1135006070466052148) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852597349) (lf 1099008064269221996) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 111063828348996) (lf 3260709) (lf 3260709))) (node (node (lf 121506572230797) (lf 1080943082922999824) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810925) (lf 1004423672310235144) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224444023324234301610) (lf 990868890009763852) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260777))) (node (node (node (lf 2483134469) (lf 89620667432988) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 8855364982673246896156) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998050958) (lf 1004423674323501094) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 8117513229723985657876) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321394720907) (lf 981883680853491747) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225878470707) (lf 819749695819005996) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555767837) (lf 1062954527768805432) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 134151559610406) (lf 2056415) (lf 2056415))) (node (node (lf 99516339626131) (lf 810727101253746704) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 102261024522298) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892455) (lf 8117233999950018412552) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 129757136912476) (lf 3359031) (lf 3359031))) (node (node (lf 1319067) (lf 810742494416699416) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705568800) (lf 882810539720867852) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9298240007368016167084) (lf 115458116829196) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 92369916166184) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 774711501327269928) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 12819251250) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153056760913526968) (lf 1098971775351734308) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 5301739535) (lf 1080963977066709046) (lf 5301739535) (lf 5301739535)) (node (lf 8929061900174174208146) (lf 927836087681400876) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 794719) (lf 909834889686761540) (lf 794719) (lf 794719)) (node (lf 2105585) (lf 11408998442) (lf 2105585) (lf 2105585))) (node (node (lf 84626873552489231146975240) (lf 756683906530738192) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 1080977167783460942) (lf 1531963) (lf 1531963)) (node (lf 13282160193960349040680) (lf 93467615510536) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195205) (lf 7748524324844804292664) (lf 3195205) (lf 3195205))) (node (node (lf 4362346525) (lf 1135007169977434136) (lf 4362346525) (lf 4362346525)) (node (lf 15503843527) (lf 14966489108) (lf 15503843527) (lf 15503843527)) (node (lf 16040911023) (lf 7453367388276404027404) (lf 16040911023) (lf 16040911023)) (lf 878301992559493136))) (node (node (node (lf 9740061028098481635332) (lf 94568939257900) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538124898317) (lf 837761895305265192) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135043605) (lf 15570821224) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732019261) (lf 990893079265738788) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10035172900632860393480) (lf 13087014976) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 837768491032854580) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990885) (lf 1044946177043005514) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 107764488110136) (lf 3293461) (lf 3293461))) (node (node (lf 12550627475) (lf 810727104206766096) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 122604673597448) (lf 35738222026797) (lf 35738222026797)) (node (lf 16175145129) (lf 7748515291257270468616) (lf 16175145129) (lf 16175145129)) (node (lf 3490139) (lf 8117477227315245695044) (lf 3490139) (lf 3490139))) (node (node (lf 1466531) (lf 6641584557038233780252) (lf 1466531) (lf 1466531)) (node (lf 7181295691) (lf 1826852) (lf 7181295691) (lf 7181295691)) (node (lf 7852679251) (lf 945837291111481364) (lf 7852679251) (lf 7852679251)) (lf 89620666875928))))) (node (node (node (node (node (lf 90117) (lf 107214463729688) (lf 90117) (lf 90117)) (node (lf 88255274414891845003001860) (lf 756690505747988508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1053955576127045770) (lf 12818284580) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662547) (lf 7748380189865518874644) (lf 16443662547) (lf 16443662547))) (node (node (lf 11342520455) (lf 981879287706239020) (lf 11342520455) (lf 11342520455)) (node (lf 59926403915789) (lf 92365419708456) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248573974) (lf 860288695843356722) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419772) (lf 945863679390810148) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 79724123619464) (lf 113262784593998) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 98961684168756) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892547) (lf 1004423677276291154) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 127555697705016) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 927820693310537744) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 860285394489851912) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315742763) (lf 9002956938666584981512) (lf 7315742763) (lf 7315742763)) (node (lf 3440993) (lf 9003002007648207601732) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 878294296783290396) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447522) (lf 9297969746852769595420) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 892941) (lf 134155384815652) (lf 892941) (lf 892941)) (node (lf 139104664576181) (lf 7305739396888977145876) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476885643) (lf 981891932828155950) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 783720899605282860) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510321755) (lf 1099000916571226162) (lf 6510321755) (lf 6510321755)) (node (lf 1056887) (lf 765703200144965670) (lf 1056887) (lf 1056887))) (node (node (lf 14161436819) (lf 119857706958938) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 837769592691966006) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693605) (lf 6789032397843495747592) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 134153572876356) (lf 3162411) (lf 3162411))) (node (node (lf 720662262378037388) (lf 85766202163224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 532543) (lf 1099000913752653832) (lf 532543) (lf 532543)) (node (lf 68727060930605) (lf 93467883945996) (lf 68727060930605) (lf 68727060930605)) (lf 3539313))) (node (node (node (lf 9463472261) (lf 774711505823563816) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 981870487116922908) (lf 128105521160359) (lf 128105521160359)) (node (lf 647185) (lf 860285396771553322) (lf 647185) (lf 647185)) (node (lf 2023657) (lf 9003056024455457079316) (lf 2023657) (lf 2023657))) (node (node (lf 95118293082253) (lf 1080971125033140276) (lf 95118293082253) (lf 95118293082253)) (node (lf 133602945179827) (lf 837764095133827116) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241820701) (lf 108864469516348) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 882796790993616934) (lf 1958111) (lf 1958111))) (node (node (lf 98966046916740) (lf 6346382602065745772560) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772715033) (lf 113255335444544) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577798375) (lf 74770817515528) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 828760191998033970) (lf 3359035) (lf 3359035))) (node (node (lf 1269911) (lf 94564442800152) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 945860934504169484) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 8560090967907697573900) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 11208351879) (lf 92369916264488) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 810740296198815784) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970752647314) (lf 778300) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599027) (lf 13556596772) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956871) (lf 927843788759089210) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864371) (lf 94564443144236) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827023) (lf 1004413780866187334) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 127554758180906) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345582600) (lf 9297915697060171284496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 67623924949035) (lf 138546787385428) (lf 67623924949035) (lf 67623924949035)) (node (lf 16175145191) (lf 9127297032) (lf 16175145191) (lf 16175145191)) (node (lf 3211591) (lf 8707809059874974351416) (lf 3211591) (lf 3211591))) (node (node (lf 4362346513) (lf 131948912050200) (lf 4362346513) (lf 4362346513)) (node (lf 15637995717) (lf 891817739512496148) (lf 15637995717) (lf 15637995717)) (node (lf 8657969257) (lf 8707773006888699510796) (lf 8657969257) (lf 8657969257)) (lf 927831143100301328)))) (node (node (node (node (lf 286727) (lf 107214866432024) (lf 286727) (lf 286727)) (node (lf 30239724199943) (lf 6862963500321660567580) (lf 30239724199943) (lf 30239724199943)) (node (lf 761931) (lf 108864469516324) (lf 761931) (lf 761931)) (node (lf 16846315731) (lf 101165002326036) (lf 16846315731) (lf 16846315731))) (node (node (lf 11342585993) (lf 1080958479508570156) (lf 11342585993) (lf 11342585993)) (node (lf 11611226252) (lf 927833888658145320) (lf 11611226252) (lf 11611226252)) (node (lf 104576584825608357357961242) (lf 882810542271004722) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 1098986069003108388) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1204243) (lf 1080977171206242382) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 927840484922605620) (lf 134702591025301) (lf 134702591025301)) (node (lf 1925283) (lf 1098993770618060882) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 13288128572) (lf 3522845) (lf 3522845))) (node (node (lf 51131384569869) (lf 1134986279256588304) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 891817738707189768) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906726091) (lf 81373255860236) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 9003056058540317540434) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7158066364012550996100) (lf 810737553593761820) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 8855274910680699322396) (lf 1384489) (lf 1384489)) (node (lf 7315628045) (lf 1004400584578973734) (lf 7315628045) (lf 7315628045)) (node (lf 139104664461493) (lf 9002839851673342902292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 24740957921293) (lf 1080971124630487086) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780147877691534) (lf 7600869300864496861228) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725718605909) (lf 891817741928415288) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 11140562982) (lf 2105595) (lf 2105595))) (node (node (lf 46731190542357) (lf 131952334995552) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 1135007169977516086) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906709733) (lf 8559919828922833928200) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 127556905664586) (lf 3359023) (lf 3359023))) (node (node (lf 990878240020267148) (lf 810740295393411096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564859) (lf 1004393985764278284) (lf 1564859) (lf 1564859)) (node (lf 132507057873069) (lf 8560054939110678544396) (lf 132507057873069) (lf 132507057873069)) (lf 3309941))) (node (node (node (lf 13221601413) (lf 878300894658461736) (lf 13221601413) (lf 13221601413)) (node (lf 127555698237606) (lf 6641602578033813061672) (lf 127555698237606) (lf 127555698237606)) (node (lf 925793) (lf 1004411579963850794) (lf 925793) (lf 925793)) (node (lf 17248985273) (lf 909818389160312868) (lf 17248985273) (lf 17248985273))) (node (node (lf 774698310208405636) (lf 100066497396790) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619585683) (lf 94563637657644) (lf 102816619585683) (lf 102816619585683)) (node (lf 16913244378) (lf 127556167467068) (lf 16913244378) (lf 16913244378)) (node (lf 8658067553) (lf 7748542329347709157414) (lf 8658067553) (lf 8658067553))) (node (node (lf 3691192343) (lf 702640712344371216) (lf 3691192343) (lf 3691192343)) (node (lf 35737953443865) (lf 6443139136) (lf 35737953443865) (lf 35737953443865)) (node (lf 16577781959) (lf 1044909887320260616) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 945857082320977976) (lf 3375425) (lf 3375425))) (node (node (lf 1237135) (lf 98960341893144) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 1098983321835044876) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 7453313345080875483148) (lf 16175194347) (lf 16175194347)) (lf 756694357259911184))) (node (node (node (lf 13356032135) (lf 1134999476013858856) (lf 13356032135) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 9297969753449839362088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995624981) (lf 14966898758) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315739) (lf 15838576676) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706443) (lf 1080966176089964602) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 6862999539014284247086) (lf 29140480991253) (lf 29140480991253)) (node (lf 876647) (lf 1044943978019749958) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 7748461266753439596586) (lf 3293449) (lf 3293449))) (node (node (lf 3959660571) (lf 774698307187736592) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 122606687084582) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257833) (lf 127552476479496) (lf 15638257833) (lf 15638257833)) (node (lf 3342675) (lf 909834881834975292) (lf 3342675) (lf 3342675))) (node (node (lf 10805805200) (lf 1080977167783411736) (lf 10805805200) (lf 10805805200)) (node (lf 15637995657) (lf 1044940126843371540) (lf 15637995657) (lf 15637995657)) (node (lf 1153054011731837160) (lf 9003001976861882023948) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 981891930814890000)))) (node (node (node (node (lf 1204357) (lf 10939449368) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 8855211860285916020764) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315480645) (lf 115461539381284) (lf 7315480645) (lf 7315480645)) (node (lf 2007157) (lf 120956211920916) (lf 2007157) (lf 2007157))) (node (node (lf 2885902347) (lf 878301994572759086) (lf 2885902347) (lf 2885902347)) (node (lf 129753983303820) (lf 1134999473396285480) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510733373595) (lf 1004413779524010034) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 1098989367538040868) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10134659219) (lf 10939531348) (lf 10134659219) (lf 10134659219)) (node (lf 134152566751380) (lf 981883680853753908) (lf 134152566751380) (lf 134152566751380)) (node (lf 8929278100447367282850) (lf 1099000919389798492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 15838576700) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736230924) (lf 927820694518611984) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311917) (lf 945860934235734024) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846250187) (lf 882782497342259212) (lf 16846250187) (lf 16846250187)) (lf 3342691))) (node (node (node (lf 2483101701) (lf 927848736091652124) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 85768349941788) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717199) (lf 1004411579695415334) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023667) (lf 8117450179329202356244) (lf 2023667) (lf 2023667))) (node (node (lf 3020005381) (lf 837768497676632116) (lf 3020005381) (lf 3020005381)) (node (lf 8781505959233624260750) (lf 8855247897879028072492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718605853) (lf 1004418177973239864) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 120957419880486) (lf 2105535) (lf 2105535))) (node (node (lf 83418980732527781374738436) (lf 702640708586242064) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 102261024358458) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906676933) (lf 666607515668217864) (lf 15906676933) (lf 15906676933)) (node (lf 3162419) (lf 129756465823826) (lf 3162419) (lf 3162419))) (node (node (lf 221207) (lf 92365419511832) (lf 221207) (lf 221207)) (node (lf 11806492703664705601592) (lf 860285394758287372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104396091565) (lf 107761535320076) (lf 139104396091565) (lf 139104396091565)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 878304193193394216) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 7600833269868454576168) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 1062954526829281322) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105577) (lf 11408850980) (lf 2105577) (lf 2105577))) (node (node (lf 1171471) (lf 981884785264377910) (lf 1171471) (lf 1171471)) (node (lf 6863008549520194945170) (lf 1135001672419377196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138553297944732) (lf 134155384815676) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657838145) (lf 8707908129171172032550) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282159239) (lf 6346436645261274316816) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 131948912312384) (lf 12416639145) (lf 12416639145)) (node (lf 1908841) (lf 8117315064743311228936) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 8117450199120411656248) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627507527822) (lf 100061195714584) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 1004393986301149204) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 8707691942095406694412) (lf 16040943823) (lf 16040943823)) (lf 878297594512916496))) (node (node (node (lf 22541129293831) (lf 819749701120606252) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538124898341) (lf 8855256902879259574312) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045637) (lf 14966997074) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846119099) (lf 1098976173398310948) (lf 16846119099) (lf 16846119099))) (node (node (lf 7600842263877932630150) (lf 10939449408) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 819754092523339828) (lf 33538930286613) (lf 33538930286613)) (node (lf 106994141370981130044981282) (lf 1099000917913403462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 107764085456946) (lf 3490065) (lf 3490065))) (node (node (lf 10537361547) (lf 6862999522521609830416) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998013082) (lf 1004379691844468744) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15638241449) (lf 8117396129536604045320) (lf 15638241449) (lf 15638241449)) (node (lf 3539287) (lf 990907372917112892) (lf 3539287) (lf 3539287))) (node (node (lf 417827) (lf 131948912312344) (lf 417827) (lf 417827)) (node (lf 1908873) (lf 122606686879780) (lf 1908873) (lf 1908873)) (node (lf 140753663541480) (lf 81367887282196) (lf 140753663541480) (lf 140753663541480)) (lf 1080971122617221136)))) (node (node (node (node (lf 1204359) (lf 131954482479128) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 810733699129049116) (lf 127005875314855) (lf 127005875314855)) (node (lf 892997) (lf 127556167467044) (lf 892997) (lf 892997)) (node (lf 112434676543674628493180980) (lf 801722101559345172) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11476770955) (lf 927848737299611694) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 1134999473396383784) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029609626) (lf 1044940128856637490) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 1098999263142838308) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013723795) (lf 119859854393430) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796951) (lf 981883680853770292) (lf 31339772796951) (lf 31339772796951)) (node (lf 7047258181) (lf 1099008066416705644) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 115461874925636) (lf 3309861) (lf 3309861))) (node (node (lf 88521223348365) (lf 1080943082923098128) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810909) (lf 1044940126038065160) (lf 68723570810909) (lf 68723570810909)) (node (lf 1941613) (lf 1044912086343516172) (lf 1941613) (lf 1941613)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 107212853477404) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 981870486714220572) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998018190) (lf 1062972118746890278) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781943) (lf 8560235087493820203028) (lf 16577781943) (lf 16577781943))) (node (node (lf 95117487743115) (lf 981883685752750132) (lf 95117487743115) (lf 95117487743115)) (node (lf 92487031301390908245950482) (lf 819749696624312364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389402717) (lf 1062972119954849848) (lf 8389402717) (lf 8389402717)) (node (lf 2056383) (lf 801731997163995174) (lf 2056383) (lf 2056383))) (node (node (lf 99516339626117) (lf 927820693310210064) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813353) (lf 1135009369000935482) (lf 31339772813353) (lf 31339772813353)) (node (lf 7047274567) (lf 9002677715489687502856) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 134155183489116) (lf 3424567) (lf 3424567))) (node (node (lf 1319063) (lf 819749693805658136) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 1004410478438940684) (lf 565315) (lf 565315)) (node (lf 1080994218402152620) (lf 120955675049996) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3506557))) (node (node (node (lf 9597689991) (lf 107213658685480) (lf 9597689991) (lf 9597689991)) (node (lf 102816082665643) (lf 8855211866882985787432) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361344659) (lf 12819300408) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056315) (lf 11945787428) (lf 2056315) (lf 2056315))) (node (node (lf 5301723147) (lf 1080971125167358006) (lf 5301723147) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 8855364991469339918380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 1044942878508122180) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 107763548586026) (lf 3162371) (lf 3162371))) (node (node (lf 10330320810210796666888) (lf 7600815242275805528080) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064487979) (lf 1135020364117213262) (lf 33539064487979) (lf 33539064487979)) (node (lf 1621353597059760168) (lf 6567806576947399835656) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3260741) (lf 8117459206319666413624) (lf 3260741) (lf 3260741))) (node (node (lf 6509830173) (lf 102261024309272) (lf 6509830173) (lf 6509830173)) (node (lf 13893165191) (lf 860285395295158292) (lf 13893165191) (lf 13893165191)) (node (lf 16040714415) (lf 8117450174931155845132) (lf 16040714415) (lf 16040714415)) (lf 837759150552727568))) (node (node (node (lf 9740061028098951421958) (lf 927836092177694764) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 59927477723179) (lf 837761896110571560) (lf 59927477723179) (lf 59927477723179)) (node (lf 12544308438262509879316) (lf 15571083368) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329366109) (lf 1044936275599491108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 79724190736521) (lf 131952334995520) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 837768492375031860) (lf 64325255864341) (lf 64325255864341)) (node (lf 1876163) (lf 1062960575552520266) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 108863999754296) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 8855247882485865283600) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 1004393985495842824) (lf 35738222026781) (lf 35738222026781)) (node (lf 16175145129) (lf 9002893888271801679880) (lf 16175145129) (lf 16175145129)) (node (lf 3539291) (lf 8707773037675025088580) (lf 3539291) (lf 3539291))) (node (node (lf 29140078370853) (lf 6862945485923151052828) (lf 29140078370853) (lf 29140078370853)) (node (lf 7181393995) (lf 105015306240036) (lf 7181393995) (lf 7181393995)) (node (lf 7852679219) (lf 990873288056274964) (lf 7852679219) (lf 7852679219)) (lf 107213658325016))))) (node (node (node (node (node (lf 155653) (lf 100066497314840) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 8855193845887406506012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053962173196812426) (lf 14965768228) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662515) (lf 9002758786880050085908) (lf 16443662515) (lf 16443662515))) (node (node (lf 92918464454789) (lf 981891932693938220) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723149) (lf 1080956277062369320) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794139) (lf 1004403883919212594) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 990899676335603748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87970662170764) (lf 981897981551394894) (lf 87970662170764) (lf 87970662170764)) (node (lf 101716973740181) (lf 98962489475124) (lf 101716973740181) (lf 101716973740181)) (node (lf 1892515) (lf 1044950575089516626) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 129754720993336) (lf 3375389) (lf 3375389))) (node (node (lf 33537050976269) (lf 79170474868752) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 860288693024784392) (lf 33539064438813) (lf 33539064438813)) (node (lf 7181262891) (lf 8560280116893024223240) (lf 7181262891) (lf 7181262891)) (node (lf 3490145) (lf 8707908145663846449220) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 774708756574732316) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 819740900531290140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315628101) (lf 1004396186532397094) (lf 7315628101) (lf 7315628101)) (node (lf 16980549861) (lf 7748461254658811691028) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624369291) (lf 95668451147822) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 6715425585324827770924) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057755) (lf 105015708975160) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 7453250308979743342630) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 119859854442586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 100061195796534) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852564549) (lf 630578718649188360) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 120959567364166) (lf 3244331) (lf 3244331))) (node (node (lf 8117288054694580748428) (lf 85768349646872) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 860268902083624972) (lf 516155) (lf 516155)) (node (lf 7584194605) (lf 6789167508031340363788) (lf 7584194605) (lf 7584194605)) (lf 3178869))) (node (node (node (lf 10000343173) (lf 878296496611885096) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 9298140883638609985564) (lf 128104447402121) (lf 128104447402121)) (node (lf 7584096335) (lf 860288695306485802) (lf 7584096335) (lf 7584096335)) (node (lf 2023609) (lf 11140382756) (lf 2023609) (lf 2023609))) (node (node (lf 95118293049477) (lf 1135006073083625524) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816485367955) (lf 8855274919476792344620) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725718556701) (lf 122608834625596) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 990883183661121574) (lf 1958079) (lf 1958079))) (node (node (lf 810733704834072708) (lf 6641530507245635469328) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542185) (lf 113256140750912) (lf 35737953542185) (lf 35737953542185)) (node (lf 15638257831) (lf 882780298319003656) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 9002839868166017318962) (lf 3506491) (lf 3506491))) (node (node (lf 1269903) (lf 1080958476085461016) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 1044940126306500620) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 828739301277106188) (lf 7584211023) (lf 7584211023)) (lf 89619861536784))) (node (node (node (lf 13355835527) (lf 107213658783784) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 810740297540993064) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970752647314) (lf 13154902084) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 14093533220) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745239183) (lf 102261024309283) (lf 11745239183) (lf 11745239183)) (node (lf 33538661834789) (lf 1080958476085887020) (lf 33538661834789) (lf 33538661834789)) (node (lf 12987084341976450695200) (lf 945864786217418822) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 129753781469226) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 6641602564839673528336) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1135039055815114836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 132506789404841) (lf 107761266884616) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293511) (lf 9002956965054864048184) (lf 3293511) (lf 3293511))) (node (node (lf 6509830161) (lf 138546787123224) (lf 6509830161) (lf 6509830161)) (node (lf 13356277897) (lf 1004411578487455764) (lf 13356277897) (lf 13356277897)) (node (lf 13577380161132323242088) (lf 8117513225325939146764) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 927848735286345744)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939269144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 774704902110019612) (lf 56628540203047) (lf 56628540203047)) (node (lf 893003) (lf 122608834625572) (lf 893003) (lf 893003)) (node (lf 16846315699) (lf 9932603412) (lf 16846315699) (lf 16846315699))) (node (node (lf 756683911430455428) (lf 1135001675037114412) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15839109290) (lf 8855364989270316662824) (lf 15839109290) (lf 15839109290)) (node (lf 104576584825608357357895706) (lf 891817741525762098) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 990900775847247908) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3422724115) (lf 1080977173353726030) (lf 3422724115) (lf 3422724115)) (node (lf 101167217918100) (lf 8043708256622689763380) (lf 101167217918100) (lf 101167217918100)) (node (lf 1990851) (lf 1099000918718709842) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 13556596796) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280084) (lf 927820693713305616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977629) (lf 1004411577682149384) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906726059) (lf 8559955859918876213260) (lf 15906726059) (lf 15906726059)) (lf 3195235))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 9297996768450533867548) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 1004403883113906214) (lf 1695823) (lf 1695823)) (node (lf 1135041812513980596) (lf 990873288056471572) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1946296333) (lf 1135002774548742190) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260774) (lf 810742496564248620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398294557) (lf 1004411580903374904) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 107763280150566) (lf 2105591) (lf 2105591))) (node (node (lf 46732801155093) (lf 131954482479200) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 100062001283126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443580645) (lf 9002641686692668473352) (lf 16443580645) (lf 16443580645)) (node (lf 3440943) (lf 129755928952906) (lf 3440943) (lf 3440943))) (node (node (lf 990879889489035404) (lf 819747494782369816) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564855) (lf 860280996711710732) (lf 1564855) (lf 1564855)) (node (lf 139104127639725) (lf 9002776796880513089548) (lf 139104127639725) (lf 139104127639725)) (lf 3342709))) (node (node (node (lf 13221666949) (lf 819747502097350696) (lf 13221666949) (lf 13221666949)) (node (lf 127554691580040) (lf 6715389554328785485864) (lf 127554691580040) (lf 127554691580040)) (node (lf 794641) (lf 909832139498405930) (lf 794641) (lf 794641)) (node (lf 2007273) (lf 990883183660941348) (lf 2007273) (lf 2007273))) (node (node (lf 774704907479523466) (lf 927848737836482614) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133603213631667) (lf 94563771875372) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832844956) (lf 129755190755388) (lf 14832844956) (lf 14832844956)) (node (lf 8658067521) (lf 8707773021182350671910) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838675991) (lf 702640713149677584) (lf 5838675991) (lf 5838675991)) (node (lf 11511056563710483300376) (lf 131948912214080) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 16577781927) (lf 1062924286098178056) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 1098979471933276216) (lf 3408193) (lf 3408193))) (node (node (lf 1826967) (lf 98962489376792) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 1099000914021089292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194343) (lf 7748461250260765179916) (lf 16175194343) (lf 16175194343)) (lf 878294295977984016))) (node (node (node (lf 7305658333200028598407) (lf 1135014319756378152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 819747495453573160) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135158341) (lf 13557555274) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315707) (lf 16375513124) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222791) (lf 1135009371618508858) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 810743594733699118) (lf 64324987412517) (lf 64324987412517)) (node (lf 942183) (lf 1062958376529264710) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 9002839863767970807850) (lf 3326217) (lf 3326217))) (node (node (lf 6107144219) (lf 8855211853688846254096) (lf 6107144219) (lf 6107144219)) (node (lf 855786745484361882) (lf 122608834625599) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16175145189) (lf 129751499767816) (lf 16175145189) (lf 16175145189)) (node (lf 3424597) (lf 990899676335603772) (lf 3424597) (lf 3424597))) (node (node (lf 303139) (lf 119852807913496) (lf 303139) (lf 303139)) (node (lf 1908933) (lf 1062954525352886292) (lf 1908933) (lf 1908933)) (node (lf 1153054011731837160) (lf 9003056020057410568204) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 89619862126608)))) (node (node (node (node (lf 1335429) (lf 13086933016) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 9297933718055750565916) (lf 96218610196615) (lf 96218610196615)) (node (lf 5033730061) (lf 122609640030244) (lf 5033730061) (lf 5033730061)) (node (lf 68727329169461) (lf 127553281785876) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033517067) (lf 837765199141748782) (lf 5033517067) (lf 5033517067)) (node (lf 15839109260) (lf 1080956277062549544) (lf 15839109260) (lf 15839109260)) (node (lf 9224371956933029675210) (lf 945860937054306354) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 990907372917112868) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10403094675) (lf 13087014996) (lf 10403094675) (lf 10403094675)) (node (lf 134152768102548) (lf 98962489638964) (lf 134152768102548) (lf 134152768102548)) (node (lf 1876069) (lf 1062977068226936936) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 16375513148) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 8855364976076177129488) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 1004418174752014344) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250155) (lf 891789696731217932) (lf 16846250155) (lf 16846250155)) (lf 3178857))) (node (node (node (lf 4630585349) (lf 981874339434151964) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 1080949679992602652) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998051014) (lf 1004413778718703654) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023655) (lf 8560172037099036901396) (lf 2023655) (lf 2023655))) (node (node (lf 3020136461) (lf 98966985769012) (lf 3020136461) (lf 3020136461)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 1004423675531460664) (lf 6510321749) (lf 6510321749)) (node (lf 2056439) (lf 127554489745446) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840614172431630340) (lf 756683904919994384) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 1080966172667019322) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443547845) (lf 7231790284410349322248) (lf 16443547845) (lf 16443547845)) (node (lf 3227955) (lf 134154512400466) (lf 3227955) (lf 3227955))) (node (node (lf 221199) (lf 1080956277062172696) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 860288693293219852) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104127590573) (lf 108861046964236) (lf 139104127590573) (lf 139104127590573)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 92369916002344) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 774711500521963560) (lf 32438747504683) (lf 32438747504683)) (node (lf 63227757764691) (lf 1062972119015325738) (lf 63227757764691) (lf 63227757764691)) (node (lf 2105529) (lf 882798990016725028) (lf 2105529) (lf 2105529))) (node (node (lf 1140973575) (lf 981891933365026870) (lf 1140973575) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 927836086876094508) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16913244316) (lf 891820491177246788) (lf 16913244316) (lf 16913244316)) (node (lf 2105597) (lf 97867943788586) (lf 2105597) (lf 2105597))) (node (node (lf 100065692762246) (lf 6641584550441164013584) (lf 100065692762246) (lf 100065692762246)) (node (lf 12416622761) (lf 138546787385408) (lf 12416622761) (lf 12416622761)) (node (lf 1621357445551800420) (lf 8560036922513145774088) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3547567) (lf 8707746009480191049784) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 100062001020952) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 860280997248581652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943791) (lf 9002839847275296391180) (lf 16040943791) (lf 16040943791)) (lf 810737552788455440))) (node (node (node (lf 22541666230281) (lf 837764099630121004) (lf 22541666230281) (lf 22541666230281)) (node (lf 24741897609229) (lf 9297978760649094119464) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 14765514844) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298289549712696230074) (lf 101159096746020) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187857) (lf 119857706909760) (lf 1187857) (lf 1187857)) (node (lf 64325524332597) (lf 819754094670823476) (lf 64325524332597) (lf 64325524332597)) (node (lf 1892581) (lf 1004418179181199434) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 120958225186866) (lf 3178773) (lf 3178773))) (node (node (lf 12550643867) (lf 810727102059282448) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 860268901815189512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241449) (lf 8560117987306438590472) (lf 15638241449) (lf 15638241449)) (node (lf 3359067) (lf 1044956066809086012) (lf 3359067) (lf 3359067))) (node (node (lf 1368227) (lf 138546787385368) (lf 1368227) (lf 1368227)) (node (lf 127556637982856) (lf 105014769303588) (lf 127556637982856) (lf 127556637982856)) (node (lf 140753663525096) (lf 882786895388770324) (lf 140753663525096) (lf 140753663525096)) (lf 1134996725959720976)))) (node (node (node (node (lf 1335431) (lf 138549404860440) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 810733700471226396) (lf 100617059360903) (lf 100617059360903)) (node (lf 565261) (lf 129755190755364) (lf 565261) (lf 565261)) (node (lf 13724936101521842143284) (lf 9002812830075578630164) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 13624254603) (lf 107214061338670) (lf 13624254603) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 9298239969427482083368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9224371956382669815962) (lf 1062954527366152242) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910172) (lf 1062977062656868388) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14161207443) (lf 10939531350) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 981883681256456244) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047258149) (lf 5460866824533992112136) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 120959433146436) (lf 3326245) (lf 3326245))) (node (node (lf 121506840682645) (lf 1134986279256850448) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570745373) (lf 1062954524547579912) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584194667) (lf 1098955282677268492) (lf 7584194667) (lf 7584194667)) (lf 3342697))) (node (node (node (lf 2483200005) (lf 1080953531236483100) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 85768350105628) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 1099000915765919782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896681) (lf 9002956945263654748180) (lf 16577896681) (lf 16577896681))) (node (node (lf 95118293049483) (lf 98966986031156) (lf 95118293049483) (lf 95118293049483)) (node (lf 92487031319405306755432466) (lf 8855256905078282829868) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510321693) (lf 1098983324787834936) (lf 6510321693) (lf 6510321693)) (node (lf 2023663) (lf 7453286337776762372134) (lf 2023663) (lf 2023663))) (node (node (lf 810733704834072708) (lf 79170474541072) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772813337) (lf 102261024538682) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047274535) (lf 747672307484622856) (lf 7047274535) (lf 7047274535)) (node (lf 3473719) (lf 129757942218856) (lf 3473719) (lf 3473719))) (node (node (lf 1319055) (lf 94562295316504) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 891817738975625228) (lf 581699) (lf 581699)) (node (lf 1135039063399415980) (lf 127552744914956) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3539325))) (node (node (node (lf 10134560903) (lf 107213658701864) (lf 10134560903) (lf 10134560903)) (node (lf 96218878664843) (lf 9297933724652820332584) (lf 96218878664843) (lf 96218878664843)) (node (lf 133055538421954) (lf 12348809272) (lf 133055538421954) (lf 133055538421954)) (node (lf 8389615707) (lf 12348489764) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723143) (lf 1135007172595253302) (lf 5301723143) (lf 5301723143)) (node (lf 1482805) (lf 94564443127852) (lf 1482805) (lf 1482805)) (node (lf 778327) (lf 1098986074036666436) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 108863060230186) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345598996) (lf 756683907872915472) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064487963) (lf 1080977167783559246) (lf 33539064487963) (lf 33539064487963)) (node (lf 1621357445551800360) (lf 7453250292487068925960) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3293509) (lf 8707755016679445807160) (lf 3293509) (lf 3293509))) (node (node (lf 2214797329) (lf 113254932676632) (lf 2214797329) (lf 2214797329)) (node (lf 15503777927) (lf 1004403881905946644) (lf 15503777927) (lf 15503777927)) (node (lf 8855513644349823500462) (lf 8707745985290935238668) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 878304191582781456))) (node (node (node (lf 9740061028098951421956) (lf 927848737165393964) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 59926403964941) (lf 8855274917277769089064) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426781003847) (lf 15839256684) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366077) (lf 1098979471933243428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88520417976457) (lf 131954482479168) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538661720085) (lf 837768493180338228) (lf 33538661720085) (lf 33538661720085)) (node (lf 1876131) (lf 1098989372571549770) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 111063023042616) (lf 3375385) (lf 3375385))) (node (node (lf 12550627467) (lf 9297969740255699828752) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 860280996443275272) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908905) (lf 7748542312855034740744) (lf 1908905) (lf 1908905)) (node (lf 3318163) (lf 8117513256112264724548) (lf 3318163) (lf 3318163))) (node (node (lf 88253503491431971867082756) (lf 756690503600504860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410416439435) (lf 122607492284452) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 1098959680723779604) (lf 7718199347) (lf 7718199347)) (lf 94568939094040))))) (node (node (node (node (node (lf 286725) (lf 107214597963800) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 9297915703657241051164) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 107764957872164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 93468420816916) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731907717) (lf 94568939520044) (lf 9731907717) (lf 9731907717)) (node (lf 11068532865973856010252) (lf 1134999473396121640) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 51133398278219) (lf 105015306321970) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 1044942872669356068) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87970662170760) (lf 113260637192270) (lf 87970662170760) (lf 87970662170760)) (node (lf 134702591025331) (lf 1080962874132135988) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990891) (lf 1062964973599031378) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 134152767569976) (lf 3391773) (lf 3391773))) (node (node (lf 51129237020685) (lf 79171280175120) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 105012487749640) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040960235) (lf 8707908112678497615880) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 9003056050843736145988) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 878296495806578716) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 837755296893321244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241689613) (lf 12819152934) (lf 6241689613) (lf 6241689613)) (node (lf 16980549813) (lf 8560117993903508357140) (lf 16980549813) (lf 16980549813))) (node (node (lf 13624500363) (lf 107214061436974) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 6862999537914772619308) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555816989) (lf 122607895019576) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 97867675353126) (lf 974959) (lf 974959))) (node (node (lf 1220629) (lf 1135026963804553306) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 100062001102902) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852564517) (lf 7305541231908302716936) (lf 7852564517) (lf 7852564517)) (node (lf 3260715) (lf 129755660517446) (lf 3260715) (lf 3260715))) (node (node (lf 990879889489084564) (lf 1080949679992307736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516151) (lf 105012755988492) (lf 516151) (lf 516151)) (node (lf 8389500973) (lf 7231889365801174908940) (lf 8389500973) (lf 8389500973)) (lf 3195253))) (node (node (node (lf 13221568645) (lf 878297596123529256) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160329) (lf 1080949679992864796) (lf 128105521160329) (lf 128105521160329)) (node (lf 6510206993) (lf 105014769451050) (lf 6510206993) (lf 6510206993)) (node (lf 17248985321) (lf 828753594659684388) (lf 17248985321) (lf 17248985321))) (node (node (lf 6346382602072256233604) (lf 1135014320561684532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133603213615283) (lf 9297996777246626889772) (lf 133603213615283) (lf 133603213615283)) (node (lf 8389369885) (lf 122609640030268) (lf 8389369885) (lf 8389369885)) (node (lf 9445859000902036996286) (lf 7748515307749944885286) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 98966516703364) (lf 6715317483540607893520) (lf 98966516703364) (lf 98966516703364)) (node (lf 35737953542169) (lf 1080977167783411776) (lf 35737953542169) (lf 35737953542169)) (node (lf 16040911047) (lf 909801896485879816) (lf 16040911047) (lf 16040911047)) (node (lf 3277117) (lf 1098976173398392882) (lf 3277117) (lf 3277117))) (node (node (lf 1564827) (lf 819754091852234776) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 1062954524816015372) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 7231952416195958210572) (lf 7584210991) (lf 7584210991)) (lf 107212047581200))) (node (node (node (lf 11208417415) (lf 1080956280485314600) (lf 11208417415) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 810740298346299432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995625029) (lf 14966882372) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599003) (lf 14764703780) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892722831) (lf 102265520914490) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834773) (lf 1135001672419639340) (lf 33538661834773) (lf 33538661834773)) (node (lf 843877) (lf 1004418178912763974) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 134151828045866) (lf 3178761) (lf 3178761))) (node (node (lf 1946378259) (lf 7600833256674315042832) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 1135026961187078234) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908967) (lf 111059801817096) (lf 1908967) (lf 1908967)) (node (lf 3342663) (lf 8560280143281303289912) (lf 3342663) (lf 3342663))) (node (node (lf 6510092321) (lf 113255335444504) (lf 6510092321) (lf 6510092321)) (node (lf 1908935) (lf 909832138022010900) (lf 1908935) (lf 1908935)) (node (lf 132507192107241) (lf 8560235083095773691916) (lf 132507192107241) (lf 132507192107241)) (lf 107212048072720)))) (node (node (node (node (lf 1106053) (lf 113262784528408) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 774704903452196892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614413) (lf 111063492804644) (lf 614413) (lf 614413)) (node (lf 16309182643) (lf 107762072190996) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 1135014320024813612) (lf 1138699) (lf 1138699)) (node (lf 129753983303820) (lf 92365419872296) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510733439179) (lf 1004411580500721714) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 945866977925742628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5570207763) (lf 1135020368882270286) (lf 5570207763) (lf 5570207763)) (node (lf 134152768102578) (lf 927840485727911988) (lf 134152768102578) (lf 134152768102578)) (node (lf 1990819) (lf 1062970471157170268) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 14764703804) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280076) (lf 927820693847523344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311925) (lf 909832137216704520) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943819) (lf 9395535884) (lf 16040943819) (lf 16040943819)) (lf 3260771))) (node (node (node (lf 872488965) (lf 837759151358033948) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 927827290380304412) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 122606687060006) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 1098959680723976212) (lf 2023543) (lf 2023543))) (node (node (lf 3020038157) (lf 1135014320159031342) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176664260750) (lf 810742496698466348) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389369947) (lf 909832140437930040) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 111061815083046) (lf 2105583) (lf 2105583))) (node (node (lf 46732801187861) (lf 138549404860512) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 1080963973643943990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638241477) (lf 666607514057605128) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 120960372670546) (lf 3457327) (lf 3457327))) (node (node (lf 270363) (lf 92363272028184) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 12818939916) (lf 1564847) (lf 1564847)) (node (lf 139104396091621) (lf 101164465455116) (lf 139104396091621) (lf 139104396091621)) (lf 3252619))) (node (node (node (lf 882786900221427845) (lf 878301994170105896) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1044936279962468488) (lf 6862963506918730334248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 925713) (lf 945860936517435434) (lf 925713) (lf 925713)) (node (lf 16443580601) (lf 1044926379994693668) (lf 16443580601) (lf 16443580601))) (node (node (lf 774704907278172292) (lf 107214598209590) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133602945163411) (lf 94564442964012) (lf 133602945163411) (lf 133602945163411)) (node (lf 138553297944732) (lf 129757338239036) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969249) (lf 9002956955159259398182) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838921751) (lf 8855139796094808195088) (lf 5838921751) (lf 5838921751)) (node (lf 101717107974313) (lf 138546787287104) (lf 101717107974313) (lf 101717107974313)) (node (lf 15503777959) (lf 91268592222216) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 7453367412465659838520) (lf 3440961) (lf 3440961))) (node (node (lf 1564815) (lf 1080962874132037656) (lf 1564815) (lf 1564815)) (node (lf 15369543813) (lf 105013292859412) (lf 15369543813) (lf 15369543813)) (node (lf 16175194319) (lf 8117396131735627300876) (lf 16175194319) (lf 16175194319)) (lf 774708755769425936))) (node (node (node (lf 1122313) (lf 783720904101576748) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 819747496795750440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 14966931530) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250203) (lf 828760191729549348) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706439) (lf 113260637044800) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 1080959575597252654) (lf 64324987412501) (lf 64324987412501)) (node (lf 843843) (lf 1062972120894373958) (lf 843843) (lf 843843)) (node (lf 3178765) (lf 101167015591986) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 9297933711458680799248) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998078634) (lf 127556167467103) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 132506789388457) (lf 134149546344456) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359063) (lf 990900775847247932) (lf 3359063) (lf 3359063))) (node (node (lf 319523) (lf 6443139096) (lf 319523) (lf 319523)) (node (lf 1613961) (lf 1062972117538930708) (lf 1613961) (lf 1613961)) (node (lf 132507124990184) (lf 9932406804) (lf 132507124990184) (lf 132507124990184)) (lf 107212048171024)))) (node (node (node (node (lf 1597573) (lf 10939531288) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 6715425576528734748700) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315480589) (lf 120959097602084) (lf 7315480589) (lf 7315480589)) (node (lf 13724936101522781798484) (lf 129752305074196) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9597722763) (lf 95668450885678) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 8855419032465845207080) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 990896933328093234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 1098993765584617508) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013707411) (lf 131954482479188) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1080962874132299828) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 1099005865245966440) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 108864805060676) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230805) (lf 79171280338960) (lf 121506572230805) (lf 121506572230805)) (node (lf 33538661785629) (lf 990896930509520904) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772246187) (lf 945832893064970252) (lf 15772246187) (lf 15772246187)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 981891931620196380) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 1134992876326354972) (lf 57727112241161) (lf 57727112241161)) (node (lf 999912930287337614) (lf 1004418176765280294) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023607) (lf 9002893894868871446548) (lf 2023607) (lf 2023607))) (node (node (lf 80999653353768227677749252) (lf 927848737702264884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32439284441139) (lf 819749694476828716) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057749) (lf 1044940129259290680) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 129753513033766) (lf 2056431) (lf 2056431))) (node (node (lf 83418980840616371454885892) (lf 774698303697911824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 1135009369000771642) (lf 1515577) (lf 1515577)) (node (lf 1099008067021611204) (lf 7748299118475156291592) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3277107) (lf 127558113624156) (lf 3277107) (lf 3277107))) (node (node (lf 86441664369572614215221262) (lf 1134999473395925016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705601568) (lf 122604942229516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135039063399416036) (lf 111060070252556) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391869))) (node (node (node (lf 4764803079) (lf 927848736896958504) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 8043555127638289121320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026200147) (lf 1098983323848310826) (lf 63228026200147) (lf 63228026200147)) (node (lf 1908921) (lf 945849385739436068) (lf 1908921) (lf 1908921))) (node (node (lf 3154255887) (lf 107214598307894) (lf 3154255887) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 927836087010312236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826911) (lf 1004411581708681284) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 101166478721066) (lf 17249050865) (lf 17249050865))) (node (node (lf 31337759285257) (lf 6715371526736136437776) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717040857256) (lf 113256140800078) (lf 101717040857256) (lf 101717040857256)) (node (lf 13282160193960349040680) (lf 8707610875103090622472) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178821) (lf 9002893914660080746552) (lf 3178821) (lf 3178821))) (node (node (lf 2214830105) (lf 1080963973643681816) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504384708614) (lf 12819005460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911055) (lf 1044912086343712780) (lf 16040911055) (lf 16040911055)) (lf 878300893047848976))) (node (node (node (lf 9740061023700435124228) (lf 878304193461829676) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 837761893963087912) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 14967079004) (lf 64327672045589) (lf 64327672045589)) (node (lf 2072701) (lf 909828284765110308) (lf 2072701) (lf 2072701))) (node (node (lf 1140957193) (lf 10939531328) (lf 1140957193) (lf 1140957193)) (node (lf 31339638464533) (lf 8855256909476329340980) (lf 31339638464533) (lf 31339638464533)) (node (lf 1925349) (lf 1004423676739420234) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 12348522552) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 810727103401459728) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026805) (lf 105012487553032) (lf 35738222026805) (lf 35738222026805)) (node (lf 1974505) (lf 990866690986704904) (lf 1974505) (lf 1974505)) (node (lf 3391835) (lf 1098999263142838332) (lf 3391835) (lf 3391835))) (node (node (lf 1400995) (lf 6346436651858344083484) (lf 1400995) (lf 1400995)) (node (lf 6107553867) (lf 1564708) (lf 6107553867) (lf 6107553867)) (node (lf 1990771) (lf 909808493555646484) (lf 1990771) (lf 1990771)) (lf 1135014318145765392)))) (node (node (node (node (lf 1597575) (lf 138551552344088) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 810733701276532764) (lf 127005875364007) (lf 127005875364007)) (node (lf 893021) (lf 129757338239012) (lf 893021) (lf 893021)) (node (lf 16980549875) (lf 828743699323617300) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476787339) (lf 107214061355054) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 783720897457799212) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810525) (lf 1062972119552196658) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 1099005860212703268) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12013756563) (lf 13087014998) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258023) (lf 1080962874132398132) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852630117) (lf 630578717038575624) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 127556503011396) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682637) (lf 9298239956233342550032) (lf 121506840682637) (lf 121506840682637)) (node (lf 95509714816837451367415836) (lf 1062972116733624328) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8389501035) (lf 6272640659568023879692) (lf 8389501035) (lf 8389501035)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 1134996726765027356) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 1080949679992766492) (lf 57728185999369) (lf 57728185999369)) (node (lf 794703) (lf 12819185706) (lf 794703) (lf 794703)) (node (lf 2023669) (lf 8560280123490093989908) (lf 2023669) (lf 2023669))) (node (node (lf 86321394720901) (lf 107214464090164) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619602099) (lf 837764092986343468) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725987057693) (lf 107764957872188) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 828753594928267302) (lf 2023647) (lf 2023647))) (node (node (lf 85771907383428) (lf 79171279847440) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558569) (lf 1080966172667281466) (lf 35737953558569) (lf 35737953558569)) (node (lf 6912794663) (lf 9127100424) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 134155988795496) (lf 3506487) (lf 3506487))) (node (node (lf 1564833) (lf 927836086473162776) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 1004411577950584844) (lf 614467) (lf 614467)) (node (lf 1135037413930598572) (lf 129751768203276) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 981877088682983464) (lf 11208302727) (lf 11208302727)) (node (lf 129204361732267) (lf 6715425583125804515368) (lf 129204361732267) (lf 129204361732267)) (node (lf 119860928987282) (lf 14966784056) (lf 119860928987282) (lf 119860928987282)) (node (lf 8389615675) (lf 491556) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301985295) (lf 1135014320695902262) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286643) (lf 1080958476085788716) (lf 33538930286643) (lf 33538930286643)) (node (lf 778319) (lf 1099000917779185732) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 111062083518506) (lf 3195139) (lf 3195139))) (node (node (lf 10330428896601853558792) (lf 756683908678221840) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064422427) (lf 119853210615892) (lf 33539064422427) (lf 33539064422427)) (node (lf 1621357445551783976) (lf 8117333079141820743688) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3342661) (lf 9002902921859335503928) (lf 3342661) (lf 3342661))) (node (node (lf 4362346521) (lf 5637668888) (lf 4362346521) (lf 4362346521)) (node (lf 1035941177349128326) (lf 122605479100436) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 8560181039900245147660) (lf 1974385) (lf 1974385)) (lf 89619861864464))) (node (node (node (lf 92918464454791) (lf 107213927120940) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124849165) (lf 9297996775047603634216) (lf 33538124849165) (lf 33538124849165)) (node (lf 12617996332616565440534) (lf 15839518828) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329235005) (lf 120952453562404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 720655664502898824) (lf 138549404860480) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524299813) (lf 8855274923874838855732) (lf 64325524299813) (lf 64325524299813)) (node (lf 1925351) (lf 1099000918181838922) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 115461069619256) (lf 3424537) (lf 3424537))) (node (node (lf 14698111115) (lf 819734302656217104) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 12818907144) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925227) (lf 8560199052099731406856) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 8560235113882099269700) (lf 3375457) (lf 3375457))) (node (node (lf 88255274414894044227608610) (lf 7600815248872875294748) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1053962173398212802) (lf 105015708942372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 91269397528596) (lf 16577896691) (lf 16577896691)) (lf 107213926793240))))))
set_option maxRecDepth 524288 in
private def p25188 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x89a111c1f5044508a60fa822884db07dc13642d383f20b4a16bc1f905ad117e1e4845e844307d4110432d875a0cb2198c3ad06610b6e0fc82da85ab07e416a42d983f20b62137c1f704dd0f7e1e283de88070f1c2014405878e1012231c3c908c51276270849c8933138424c449789c2125a24dc4e109353e7e1e38f9ea09f0f1482f50438792410a815c1f720551446288904e9fc307e47f045f583ea17d283ec04d1f6d41ee2e885f2a0f3041c0318224a0ef057483ac7830dff1ec437f42af8442089c2a482ae81db0aac07680e5011941ce25b8d38a03b04dc80e83cc8e771ec439d507180c6074a837c25b06d941b630c906b879a41a63ae87aa9c0b04347674e019c023812833c6f90f554196031905b0449418e29983d0a0c316a42d78512a0bf01ac2a783dea0bb07e4334866305b5416e07680e900550f361dd83cca0af140c00f82249fff136436984e49eff1b4c25c812b14f23ffc7bf4ec786f6415a701c66709921a6a230c3c908c138067008e0308f23b1a700c47108da380282cc39120af12e469c5053875e03947e04f7f83b20dec0b5818c9efb11c47be4e8588f211c47bf4dfb82fe03840e9470b8eaa1c2a69cc1e720a519860b7866108a6122a699c66906dd34966fd8e831bea11ac7424d1d8b9a172c2894a7989b2076c25c84e48317076453c8a8f06f6414a0c4cd251a6606240c58d1c9a6734e40c28d289a4b34cc69281871aed3e2602f804501193e0e7208f8308de3e22767c3bb007e04d480e83cc88c3183c2304ec98dae16cc34c4e059c0a3b3c2378ec899bf2fc4686846f19bd41567918e1908de3cd2230c12308c1414e26c86d309ca3fbc1db5051878e165c289504f8a06007c113437187560dc2826c017003e0232825d04120894126022813f208f006c046504580be089a821c4e108b941062a685490d8d0aee0f982ba850b0a146c7503f879204642304e958cd20dc26fdce951bf2119c6fd4e9588ea11bc74a4fe58dae3f9281ec3c908c140ee29d80570ab601e481cc79b0dd71df4375503790ae203c1a588f0a06b1b547fe90130a26161c34c503383ea1514111503181ae0a821b9c3ab06e540be1d5866906e540b60ba81a8a057165c053826ca05307a4061810485630ebc15850278a36156a2ecc5d90baa144a812c1f101220962811c51b07993de6210841d081e3de2810cd6101ee36ba80fc1f1012a09623aec77d0eb91be63be86f8a03b1d7c37dc7490df53ebe2a78faea03714ac2a28ffca033039408250178d9a0ed2350c0c3017a1a84031802aa02b1c8c38a50139ffa1b543634733878a138c1ef4257812a095a084c7b30e65040e08481bd020540460738100a01f39841178eaca01b144c30f85b688cb048c232500b8dd21d627f5c3a31fd540261e2806501e20f7a803c3231f5d40160158fb5059e0cc2801c09d080140060bb817308011cae3e0872a9fff1e04383c7b90e0d3ff633286630a2503460728106819b033400880d0844b07d41124ffb813a100a7d7c1f51f5d3fe633384c90d3910e627180f108713fde04e84049feb132434f4ff38a56162c2dd4ff181ca040a7f7c7510f0b1e1c3c24fed874e0cfc7f5c1e707713fa60248fbd00553f9e330816f06c93f962e586c69fc713841d586730d8d3f86307812305ad06b62ff86350a2506ae0d581b903593f7e1778479021a04da7eec51d04053f6e11782011fb301dc3dac7170dd31ed437445f18ba217c2269c18309a53f5e0c184850cee134a7eac7950ab53f4e11e82009fa307b401c828304093f3e0f682ff04e608127e6c0c7032a066c0e946e38dc61ea430d45e98bd2179c3634fcb8c1a19cc16c4fc988e2043c09b4fc78a4e0c0c1024fc583b606dc272870d0f821dfa7e1c1370def1c64323c79f0ded18f631e86470d8d3f062e882b0828f199c24c4141828e004c0a046538c86194c3634fbf878e3efa2fac54504860c9c03382268bdf17bc35785f49f7f165c05384029f7b045408981d28e3f3ef438f44398bb610e27dcc3af055d3e5627185db08791a860ca819b017a074c0898f948d3f1a7c35586a09f2b07d4064802b032a066c7ca4fa383f20c247d1476589c610e23b0c77d0ec91b7636e8760800f001c00282e91f713ef63d987949f6f0f0c7db47238f661c8a7ddc53b07a91e5e2ad86e18dc21e5a7dcc35b0bf60af239bc6e30e6d1d8e37087629f6f14d41e842ab875e0aaa3d7c7b30e3d1cd639a87258f5e1c92378c53d0ab517063d086f08b7b170427b85bc9f6b054c0a8802a9f67199c0bb84989f6317c429585f29f5f01ac11343b787460eda7d6c305022e0b5a7d5c07f010a00aa7d4cda305063b927d3cd8f1cd609f47294fa586fe2cc27d1c1170c0a0b5a7d0c1bb038606a27cfc17302ee10127cecf9d1ec210a47a74f9d882e10547aa4f99837a07140d4420183da0802737ce6f1cea3e6474082e11e8d39be73782f505be0bc47394f439e860bd41788e6c9f371acc355817506e13e6617182f91ce13d1672f82ed1de139d67378e749cfb045c015850d05b139be73e82e905fe39ba73ece7d05ca3d127a1ce5d05fe3c1a73ace751e860bb47a64f9780c63e5603381d29f27012c1e84f91809205127c7cf8f1f2200bc0198d889f233e3c69780391a393e3e0188037007a347a13dc27b0502394a7c6c1e70769) (q (ReplayFast.packedGroup 6 0x298a8b4c3570cb1459e1d683af22cb017c11043a5874a197c3c750e583ee07d4156460d8db24392304c60d0c11458e32f8686a2c300f40fe425f9f720ac412f82170a25457e2c685b6a2bb1ab435e85eca2b701e43da8202a2b306043398498a2471b2c891515781c2038c015436582d6197c1b251558c62053c1905153897e063a8a8c2391cd1453e25f90b0a29b14a41e650b1871242c28a5ce6b04763cf28a4cd611e0608f472e51479f6a00ac16083309fd3026c0fb8fe8a28b07840b0514382e2068a08ec121023a074a522c4bb097a128c5224173835240b40b9826ca28312ec25e84b5148144fe0078019019d44f60ef838f0d9a0d1c1da513b875605d40e950f981de173c87c513982ea0dca89bc5db01e210ea834d0690c2d44d613a8bf6a267397c6d882751db144c60aa81d2a25f026c896c58d04d51e160f38784a25705d474a5127a24e05ec169511f8bb6447a893cfe1224e0b52894c65d0d0d449e3068498a24b045c169512389ca4204342512187920f1c24b511f81e20ac288ec4392056421288dc01b02791c363868160a23318540978e40a22f05ec0e950afa15e063a858c16b0cbe42c40c7470d8dfe1c3288ac049018d1d163a48744a227071424d511184260ab415586bd03960cca842c0f12109443e053826aa21b012c82f510b808a412c0155109a0960232883d08109c944160e28106a2071bfc3a783b8a2030f6c21b507583b604ac83a8a78a1ff045c0a150fd83020dc287dc5b3215543e61ed843a8eef1ddc3c050f7876e063c87ac7090ea1431e86383cca1e701bc1fa50f1843a0b2c015436784a605ac1b350ef82e205cc01550ed8b360a32875c17903a50d9e1c48366a1d3052c0b050e782ea40ba83ad07502c543962bd85eca1c736ec6d984111b6d438612a8ed88c13182436350df8b920a7a86ec20321b2409a86dc55b21b31b8438b50d782d60dec0c750d5872a1b341db43678cbe0d9a869c58d04d1434636690cf876e433634390cb8f261d32864c2130666072c7e045d585560ac42ea826ca18f1c743af50c5810a030408150c3876a42340b050c19f6a0cca85fc673093942f62e890bb8af617ca85cc5b10a2542de06080bb005542d602480c8a1671bfc0ae50b18d0e42be38587bca02f15ec80b50ad8116040a855c57b0bdd42a60738106a14f05bc24650a580be0892851c0e7087617cc1f5c3eb020d42862a28224a13f05340b0509d82ee126a84dc65d09194266095818ca12f076436883b6a12b03947dc47858da60eda398c7850e61421e0729086a1273c7420e8dbaa1230274067508f883636ca3d1c7530f450a1e05a85a5050d42363818750a1171974245c45309154226072825b210f17447dc50858bb63ee2841c5c905410a3e054859b051d42063c98780a0ff08dc7344fdb829a3f6a837c7510f0a3ffa832c75d0e21412e02d805d03a51aa60db86a8a063173c21d50238032023280dc52520d9405e2e785f2a01b39842928e6ca00b11b47074fed9b7a3cf413e8ee29fcb17441564fdf8246183c16c4fdd8f261a227edc6ff02c11a8602486a09f9b01247e64fcf875a40127e3c53120193f1626c8fc4855f07d41574fbb83ea412a7c6c0331fb539f60fa90649bf707e473e47c3875641ba3e0c4e11bf5198626d86608f7f00d481147b98cca3f92142c28105091ede1d490308f6707d480d47b18746405a12bc58504ad1ea61de8fba8f4300f47e3479f8a4e3f3a3c3c1ed1fb91df63698fec8ef300fc7ef41fd83da07f21dcc3a307710a7e1d4829e84b307c412c43d7877a0f5a190c3a7064108460f78210841f07bc10742a187520a8214ec3a905390a8e1d482a2840707b410141ff83da07fa102c1ed04090af60f982bc8eab0e8c7c643b587460ed21d9c3a307650ec61d183b087ab0ef41ea448d89b61232244c4db09111c3e3aa870e8ea71d543a941b78f0e06da384c7870e111d263c387788de71e1c37947038f0e1c0a38ec7490e391bb63a486ec801b1df4006472f8f421cba3b6c7b10ed91dc63d887708f271ee43db47778f721dda394c7b90e511e3e3e0878e8dcb1f0437247758f821dd23b7c7c10edd1d0e3e087428e731f0439c47918f3e1ea23a3c79f0e8d1d063cf87408f171ecc3c546db8f661b6a3b4c7b30ed11aa63e186a88f1f1efc35444f38f1e13ca3c6c78d09e51e2e3c584f28e271e4c27947118f2213ca0dbc711036d1c3e38981b68e1b1c3c0db46e58e1a06da006c6e500191b7e36f800c8db71b6c0065063809a0f421b2c3a506c90d9e1d283668917136c245448189ba120223fc4dd08fd120e26e848288b30f0422c44e589b2139282fc3c320c53ffe0f38ffe9a670eac699414789c2051a822c1f520893e4e1e18f92a0a307dc8284e9587563a52803c54f200d3fae3698feaa03f161480f5001878e4002801c3c72005119630784649fef0f1c7fb4fd18a463f427e5c1f91f953f9e1d28fe69ff70f1c7fd4fc1875e3f027d9c4c91f650ab61d782ac85670ebc159443d89c610f2133c1f704cd09ae0fb826a84d307dc134449589c212521e8c3c307a1101e1e3840688030f1c20043ff878e0ffa7d6c1f91f5910de2718436886b138c21a443b89c610ea197c3ad065d0cce1d68332866b0eb419a445d879211721bac3ab06e90dbe1d5836e86db0eac1b6422783ea) (ReplayFast.packedGroup 6 0x1c6c38b875d0dc21efc813846d08f214e46728be304520464007814296e32dc45e08c7897d711e47024bc1875a2e74626822b06ad2ef602b8078973b1acc360865896e31acc3608cdb16e22e242cf86588e2300f40ab823922b516660f8842d18ca2e742cc8c7900821c422ccc6130b3210b48cc8bbd189219448cc8cab19860eac1d6835b15f22bc41a089c8977b45fc1448b9b177a10546704b9da33231e46348c65189a08ac11d91670ca22e125b8c53b047a00cc8ce47118a7608f48ce442d85ba2e5c2168c07197e322a216c2dd172e10b45fd871118420ba46014711885a0b745cb8bfb0e2219445ff471185be300a216c2dd085a166417282e10e2233423c6c00f0036050a388c6511949167e12091668b332e5c8cc8b7119361664115823d22ce2e0a2ccc59900821e34100459984e245fc6218273190d07c638881f117ee10b616e8b9705da31620f8cc650e2207c460b8c790b323074020842d173a459c1158bea885b010429d85fb03e60eec02b823d1782324436e878b079a0f54239846d085a0fe46878d0719f6123c8ca459998f22fdc2fd83ab075a0ebc626822b047a088411191670b32006427f858304de2df20f8c71103e2306c64d8041230a3454682822b182507c61dd919903e2302c6468ced03da01048c28d1519ca08ac2fc846d04061c5438d87190eba1e443df861b174e167c3c541f198b2461468a822b03e230746838041182711b45fad0c7040507c668a822b230a14ec1dd83ab075a0ebc6268c130bf211b468b822909fe140416d8021022e09bc5e78bf5007e07c42c190650799345e1dd83ab075a0ebc02880190036017c16d8b770a0e1efc137875717ea07c48d34d1587560eb41d782210446006c8d04c4d80822fae101878d8e2e1b848b8471187560eb4388878d18b22fac00d82db0c0a337420d8d1897d72fac62c8c4d18c9333602b815700f131361d583ad075e08a428082db022e0884115918505ba106c60e8d0717da01043c38c0f88de431a5f5cc59172f0eac1d683af17270b541698501171f006c1144b7187560eb4646917d19e11e361d583ad19b6306c68b8d15193601048c2860505aa0c2468282dd17d6332c237828123151c463888c788ec7026c13747118e222fdc6328c7d082631b45cd87630b0630fa3b1c41318da16642fb85fd075a0ebc3b18b93084a10a45cb91a916e11d8e1d683af00be08a427f8c71084a10a463a9189175d1666209804107762e9c0f983ab0f1a1c4c3b1871d0f5208ac3c3820105c209c413b8599205631141208b7c8f5346641d683af0442088c8b38051003213fc5c58b8f080610b43d44ba7a3320eb41d785390a7608a402f8b8a8b331aec1d586c5075a0ebc1388ba709fe1664114801904cd2e9e1d583af04e209dc1348c3e8e2307cc8cc83ab075a0ebc388822b047a08841118c0718163074028801909fe140429c83bb04de2fd42c18413181e100c21687a90ec62e9c3c647118e22305e8cc8c688e2331346038c1d0826303c29d83bd03e62e6c5fa8583199a1c442fb8ba78bfa304c1d683af084a10a460b8ba72353123c04e8463080a006c7eac4ff045133365cd8bf50b0614ec02b83bd03e61d843d4842d084a465460b848f182617f43c5879522e1313629d80570066313466687150e361c5c36e86eb0dc233e63d4807708921562666c787197f0b9465f4c918a76314e3cb8758989b106c019853b21b61e1c1728ccc978314ec7ea4b9b87560ebc297c597014e09ba28acc2723320eac1d683af178213d428a84f709f214bc29a8533044608a411580510032006c02f826f05b62e6c6268cf11a2e32846108d1918ae0ef429d81f30066160c13b82010e2a1e2c2fe903d1a1531361d583ad05b60ebc1378c4d191a2fec64d8c43193a0ef429d81ed0066160c13b82010e2a1e2c2fc8c90989b1b140e791a9189a345421d8403081a33e2626c3bd0bf607cc1d583af04de14ec8d686dd0f16469c3d48c53085a16042018c4ca35b1c543ca85592356178460e51ab80660bb43c351a78a760ef48d351a98d8a073c676843b0806103467051a78dba1e2c3d485850b0610b42018cfa97372e845ce8b8b17362ddc5be8b830b060ef429d81ed04ee17ec176878b0e2a07fa8d2c51d04760bdc8ce51a380260f428d0c50105b52f065e08c26a33f14748ced0db0f0d466e29382ed0405458626f80df036d324681e8c94978346641d586c5039e0eb41d7843b07a2003c0088013005a0134023804b044208a411584ff0a0215ac137840305b62f042078be719c231345c78c0f19220ef40f882750122015c175810d001a45825e0cbc5174a2ef45d98bc116e22e9c5d683bd03e60bac0868057012a1e1c006c00d0e3546661d683af232f153c0358228a32b0eb41d783ff0802464e27f8019045146462c58ff6a31f0064064518d8a5e418a8c5d0c7040946262478ff6a30f0eac1d7858d20be0044137473f8a6a3e4a381c73f0e0605728c2c3ab075a460e091860f05b51cd62c585b68007000c00282590e6a0af28c0c3ab075e45ca8bfc3ab075e434a09ac13520ce18628bec60505a92c061bd8b00a2f706847c851798c061a5431651778a6645aa8baca1b14320df451151738136099a8b8c53b204d45be08c8142a2db14d48b5c04707a126ae4d5833f0686272a4d5c9ab0682))) (q (q (ReplayFast.packedGroup 6 0x9f62c1827d20492bc6191822695db14ec2ad4aeb86460b5a552c6b50d5a285e315869893930104102497184c205f41b642b982220b9415e82b904091de601e835b021a096439387230e6e1c5415e84e904091d1e01080ce8e27008406543a18a4e17ec10182bb0573042438a420da1aa082e372874a83df076487b408f811e3182049c5310c59023e5fb842d037e071c0498bb917662e940d180410a520b943a382050e2a1c6c38e86f9074204341dd81f1142e0c645da89710ef2023c1ad820d1759023e1dd81f103de0eac1d78aeb04161b6c0478514841b07c40f783ab075e0ae41bd8aed041a082c38986db0afe023c13747798ef219445e5497187562a9c554837b14111d1e138827305022eb48bf8bc681272fdc2168c6501260e86186865106250e7e2c585be81270eac04983a117b60b9457d835b073d0e86294804107560bf457d8b0306f2462a049c09317b611e465083a10ca2320a1d0cbdb08f232842378c950c0611d464b82fd0a5201040f8822d04061c5c37083a10d2a106c64e43a183e218b432685311936327429e8ba0812707c41d583ad05ca024c1cf846f08f211d41d0831915e22bcc50b8379154a030c4b8844d15e90e864e483a108261d1a5b7c37d155127266018c57189e314429891788e8f34643288cb887430e845cd8cfd0ca232ba1d0cc570ca231121cfcbd51736300c5f3841317d9024e1728529008209cc10287150e321c5c3a386e117ae0d6c1d583ad15e207c41d78aeb063a0c6414c820b077607bc08686db01260eac1d68af103e20ebc575820914c2083457c83a11392077c095839f0d9a0ee43a8855b036e15f45b74a1787560eb45788af306f6285a5bac157135910b62168bf68b3b055c767442d8b3a10b429485270c9a337252fc01901951eb60098021019116762ce8bd70f5a31948c28a5f08de31c252fc1f1008208b417b8bf48f5b31942ce8bd70f5a2eba183c3ab075a0c1a3d6ca5f06061eb252fc3ab075a320462d83078c0a0c1c16a47ad8082461452f82050f5a31c252fc271230230fc1398c608f5b17e423887a98e321e4430c459d8b3a31941d683ab224a0c1416e81f100821ea43d6871d040608b462d47a980820eb41d59125060a0b747d1918503e21ea45e18bcb176a11b460747a9875a0eac892830505ba2f8c28385f7022e3e8c8c282b500921ea45c28c0b16ea186c6098c470cfe297c6284c1398260fcc6654c138082431c3cf4b75808207c45ba8c0f845a2fd2605c3ab075e1d8a5c2c049170a342c2338a5f1a212e16024846d08e6297c68047a9875a0eac892830505ba3e8c8c287a9190211b463847a980822fd40f8822d045e2e122ced18503e207bc1d583ad046214f463283bb0082302c7d18be3022e44942fb850709f20b743c387150e361c6438b878b0eba1e443708c0f009207c429e86bb0d660f342ac859d0bbe04fc0d0869b0b6e1ea2607cbc3179611b430c4c0b97ae3194605804103e208c43c39185181e31c2605c3ab075a0b7418182d50c0a3202601c3ab075e16343b14bcf8a76015c67c4bbd80ae304a5d3c53b174317842ac4b9780ee40e42ac4b8786b6000a5c1c53b0ab12dde301903c96eb0eb465e8fa3190514561d583af171107c661383ad075e14540f89033048a2e0c5ba8c65170e010401a8b76970f2fdc5c382dd05e20b845cb8c86970f14a41d683af0a8a08a400d8051001e40cc115824504061c6c3758b7f00ee04fc5c381a117f52e1e07b8bae96eb2dd45c18c65075a0ebc81982450a8a08a40288b8717ae14a417b87110c9a2e825c3c64d18412dd65c183ad075e15141148051206608ac1229199170e31942928b7518162ddc5e7803502ae11e45de900b07992dd65d38b7502ae2f5a5d3c52500820be4101871b0dd601e45bacb7508f22e9a5c3cb83170e31925d3c525174e2dda5c3c3ad075e1514114801b001e40cc1158243170e300a603c041218e0802601cbf70a4a2e9e17c8b8b80822fd25c3c61308da2e1a5c4c295051616341374b8782860c3c8c28c7097070eb41d790330486316a3d4cd1908e6343a2cfc4ff0b7d16661d583ad075e09a48c982668aaf1bac5de41f18a2a07c4216c42d0a3a146c603442d99b614a460d41f198f2309c28a8bf70b3207c421686b30d82167c32c85310c4e1ea460187a9075a0ebc0208203189a1c5c370855700de2e0c29c82510445155e8cc83ad075e2e9c5c5855700be177c1148b7d89fe16da3d4c22b047608f48b38b848b3f309c28a87a9075a0ebc2cf8355044614e45be8b83047a19445d04b83808243725bec3af184e0eb41aa822309ea167c28a8cdd1712189c11e8c028f531acc1d686c1075e184c32c859f06aa088c68a85390f522e24645823d21b646aa3d4c04121ba01041dd81ed07560eb41d7822b047a088411191671a2a2e9c00c84ff170609bc2fd8b7d170e1c5436e878b0b0a1ea25c3c3ab075e09bc5be879f170d300e61391990a2a335429d83ad075e300c38a87170dba1b842ac85df0b6e13fc2c5822919b20144609c42f07a9300e1d683af040607fc0198271171216fc02f8fd497f7106463a4be387560eb45e0c11705b52dc62c58ffa94bf068409f45998b322fda4d5c9ab14bd16660f8842d23321acc1d686c1075e16645b88ceb19aa33c41dd80410cb2167c5c5823d0406) (ReplayFast.packedGroup 6 0xf8429e853b0dde00c42738bf30e7e080c5df871b01ee1bac03e434d821e11bc2ce431b89c630dc8278ce6857b1b6c5ec420b81aa308429d83e919ce1b6c5e982bd041614f408884e707de30c4863820b09ce2fcc11d8202857b14ec29e846f08e230c48b68c90841700fc1f78c3081ab1b6c5e980d5007a2fca06acbf30db62f4c29e853b0222139c29c84e30476080c38d86eb01aa413c1f48b7b02ae1cca06ac53d0a76044411d84e704061c5c37087190e821c6c37586f90e2a042436d8bd3039a1afc19884ed09ae2db4647810d057a0aec18d8b0d0dde055c098816b0abe0d3403e87110da20dec0ec80d504160eda586c53d0a7630cc29c86c303a2017c1148fb9188a30d41f7840918611cce399805100f11bbe2718b8d209e2dea36dc53d0a7604442a9812717e608ec2758b0d016e1b6c020803318620f841f78b8c8db7139c10187170dc217842af44eb8aa61ac435f865884b3138c8278c2e8223138c656904f1859000e3778c3b17b2024463d84e10a7213c4277853d0a762fcc6488bab232230d40018c3318561ccc028801900c231045bd803323561c5412c8c25012a1b6c0888c0f186d096635c81c90b1a0a2412c400398f61ae40e484e3209e000c2c68289013609661b8826c800714ec64782ed09c2464461a84ed09d6312c04a8cc506b609cc12c80030e461c543cf4bab89c62eaa377c09118f6138c377853d0a762eac5ec8049060a43fa377cbd9060a045c61d80910dde2f345d8c04902851bbe3778bd9060a0c8c89280910d7207241b98bb10512321c8974c41846208f45bd46ef98f62fe428e8bd9060a045c61d86b90d62072462a86ef009204f40d0869b191609c414480bd18820dcc6fd912505b2014418b850709f216dc2ef85590f2a1e743d7871d042207fc17f8c2e99172f643778c3b1916045c35c86b10392012409e81a106e61a6c16c8c978a0e13e42df4c8b812244bc5d84c8781360124182811703f20c8c7d6850d005608541ab4bf389c62fca61dcc3b17f1321604d826a98ab1b0c0e882b0989332d41788cc8988308c46144c3b961a2f640488bb100920b743288143022e30e661c82e105e2322261ccca705ca32123b3c6ed0ecd2c365ec8b0d20fa319a586c09118f613845d89191161a08ec6238c7709c24644328841119612c36020851d04061c5c370855b186a311c2088c3887f741f45ec43f989c2138c1fd83f916192e7e27084e3013a101a5b2c1a109c21332377c091176110568018c6e812310545f38bd9195602421e0ccc90cf611a42f08b648123307c20a8c7b194a310465e8bef016e02446248d08816f138c29e853b192d02460488c4518aa14740f684e109c60f042bf83fe812302446228c550072147427084e30dde1c541008c8b193608ac11882dd173e30ec0228f8901ea02dc0c18401004204f21e0c3c10e461e2c81285fd0bf20d6464f8c871a3532f66558bd8995f01547c64cab882a138427183ff09ee10a48318c66988310546228c4098ab0a0c13a8c54994b2f9c20a4417822e04f220ac41718fe2f64628841518cd0f5621783d4882b10546374417882e31ba650c045208e050a64ec53d00aa08dc1074c9b8a3a3f4a64bccef209e30ea64ac58d04d92fce29e853b17e6413c6064be583ce1b4c83783b897a7138c29e853b17a6413c5f2498f885e03dc4c74c3589c614f429d8c35209e338a618c4e30a7a14ec618904f19ad32462718c3d209e33ca646c11705b130e6271853d0a7630e48278ce89917147401c8204990f181408b8c8386120b624e4c529139131a627084e32005300e39f81c10392138483e8c0287ab016429f83d4983b17e460e8fc89323012c82f859e931f1384271898f08a6264262bc14d03c21b2c3add07709c91b8e03087328b3f1ae435884e10d32132a243c6e30eb5069627a859e830f02a40e081c909c2049c0c381a5090e11ac51d4c478d2a311a628c53320c5313e0e081c909c2300a624c4e109c610041ff80210a0e118a623c4e10995311627084e31887029c2cb8406984f181416c493b81ee10bc49d49eb89c2138c20083ff002213dc1e840dd889627aa06dc0db01ba1b6a610c4e117d93076833861a982f037c86f4c13a1961a12607c4e117e9302e30190429807068c2664bf58232117a5f6c3c908c92eae5df904f17552f9e27084e317c7162c1ff46898d961a225eac67303020dca5e3c6cd0cba433a5dacf7921c51eae0fa824a8f53047481e46f584fe2f52323c13708b21da437a41898312011c0268d308313011c01680110f522ed40c48647081e351a323c4710bf2043c2c58405090a11643b586fb1a860c040c28fc8879f199c24a418988e217e408783cf008e00b40f683030a4e2f1c0c48fc90dea191c37c87690e321eac22c87a10c3609c413a86770b7e16342c58d5f090e35720c4cbc70096011c0268188978f07b4023802d178d2f6e2c685ba978f2f1c3d0827f1ac52f1e293830308e217e40878bc697ab0bf40c28fc304092f2e2c584028f53011c5da87a9084635323d4c7a91ad92f1e38a871b0e321da437c879108b23f247eb861a978709ac5dec4ff04492ee62cb84048f53149c18184710bf21ea47e84bb5808e35ba5d3c517174e2ece86c8200975b132c0bb84d4974b05dc24e44d38cee134a5d0c53b00ae0f525c2c53b1779)) (q (ReplayFast.packedGroup 6 0x2b4a5cac0e503d2041a5c8c09b01952e3608d82d696f70dcc89c817d019d2dbe55a8b6f154d2dce02180ca96db07a40d14b6b807e11e42fd901a96372a1c1ce89fc961b03940f480fe95e329744fb839514a11a860fa86a0857317f415c47a998161ea23bcc2e70ef1097e2ec825e93db07e487849e78a1a3f3a0c3c039030d0e8617683a08deb00e437a49918a363132388c2f70e21263e0ed9152931b131488c48b9a2ce3eea2bfc5410afd135e28e84d6826700f409948158752458229cc1530a71204e1c890968f7f00cc64d47a18e7e26421b2c38906c91e2e0ec90d487770eec3df476183da1e823aac6d30ea91d66144912e8eaf039c818474189c23eca399c1b9038a041237dc6fb0e6623b41bd883e8e670df41ca882e8df7238447f838910611bbe025909081ab11c406a46ed891e1012371c4a11ffd1b6e02281428d7315042a186c68b3f026c04b8fb88b3b05dc24c45818d7a1adc3088d1c8aff161c29585128a73086419944f3a29213c611f915089df07a407181d289db11cc23c8e3e89d70d441aa8222899f07c4118822d196d11960f8822f16fd115e27180e703a511560ef815c885f204c40a8512882310442178b030252277a217c12f0256272a208c9a3143604b451843fb86ee0dec50f43f98b2e029c264840487af174c28943c1814a124c202434d813609b218dc4e1222d095e0ed818c826f076486b40d5807a0c0c60e40b78512032a01bc03d1f86080a005c00b18ce0fec09b853522da00dc06a80b703a207047c9810104ae10bc4f58c6e84af000c2718ba116ae263436e80f708a21e545d4851d0ab104de1fd8c0b22da2e5429a83d100962dcc60189eb026d061e1418ba6826f2e640c38b9082232a245478445152100de0058257047608fc604916d16f1002e2a9851b0016044412b8137047630145d48091006e061406a810f05e6407209bc2570222002c2a98137012230ec12cc41b179104de28d80d5007e043c1e6875f0df61c740998c0517520bcc0c2813682670bdc101400b801604466058c72801702dc2a9800b026630ec3288c1f197608ec08882f1199d04ce0058c7f026609646238c1884b313848c88411182104ce099823b04af194462f4133807e146c06a81328223146c2a98c3b189a307a005c6510016317c11d8bf88017146c005811117b200fc1e6875f0e3a2fe410181f385ee317a088c1f3084a04420f9c51b0267000c62983cc801702dc06a846717b20444005813318920b7402481a1082e30e2099c2dd0092300460c81a1180a051416f811717f9044627080411832068426786270281002e233851b077a000c270811102661b7412b878b001607b40f983d717fa114c18488b884af146c270845508ae17f458d8309189a2ff2099c4e10e2a080c15e8c188223146c2bf8581173e313460840db83da1e8480a825681ab035406d811102660bf46608c0b08de331a099c1111816036c28e80b7026611bc3288cb304763132105c44b08822a2a099c11101b600f428e80d50ca232a411d82030e2e1b8428e80030ab5044606a8c6701b614740f680d5024e02dc1de800309c2138c23c8cdf187a0f24232845f2086328c0858021003614042fb850705d6101c67f811105760c5c113822b1899044639b84f306260fe206dc0d501b6302423c8c2281b7036c6058c1481b703542378c0881ab035427c90430a6a0444299859e81ab45ac05b84e101aa3e4c06d91a308bd036e06d8b9508e2300c5d140db824e3e3c4f581d10382036c5d48c11182a04044c740db8a3a08f481d823d0a3a000c096919c81ab036c08880d508d630545ca823d0066015c099807902ae194465941338dce1b745d0842f13d633d206ac111000630645cc851d047a035437386ed0dba1e745d084410ab1035632880d48223044468984711a05044623b846b1a19036e1e184e109c61194605845f208600842838407022211dc6118ba3194633fc28e823d00660bac21780db0405044660c8d13173233dc64c823d085e46ac06dcba10ec21c6a06accb5173200c466640b789c631ac8278c2880a717e428d803f08de41b2001c53d0a7603545f9800300a602dc176859d0221000e29c853d0a76000c37786e309d61b8c1a640b781aa0b845f9400381aa14ec29e800319222fcc17f82591989014e271820a8007194429d853d01aa073435f84e3022202dc648800317b22fcc17083c1209e0ccc7d18c2a800714ec29e811102ae14ec29e80b7192208fc0018c31006a13b427384ef09e213842718c0b063611bc08783cd13de279c4f687570ebe1d6406d86fb0dda1b8409980790abe05b425380530d9e3f12001c53b0a7a0f8400184eb82220f0606a853b17e60bc466240b781aa0be45f9400380060f8429d853d0b3a035429d83011989000e06a853b0a7a1b0c35c86b10aa62f640018bf3181e194405b859f0bd60c6c648869705fe0f0206ac53b01aa30c41f08c6a89af08f410140d58a7614f426b80d508f211bc6488c0b0635035629d853d01aa13ac2cec651192113ae26b803f09d513b62718b6d209e2daa275c4e709da41b226bc53b0a7a035427384ed17b22fcc607865100820c6c648846d20d90d36619824100be2bc215ec1a10999082e647904f1855035629e853b0222139c06a8c2104161bbc11f84eb057a055c18d834d1862) (ReplayFast.packedGroup 6 0x42461bd9090a21f174c7fb8d44a20f0a9c6834fd980663f641014fd783f23f5a882c03f08f2406a87bc03d1a6943c68788a3284f709ec87b50fd8c5614da83cc40d08363c62772cedb04ee398213dc27b1dca09cc73549a3a0f2268a87bced91e2609dc72f50f59e1a102478450f196660e14567509182d607ba688c1a3027233024d1c9a31a2128ae8488a1306f228aa871c0150046033a71cc1df102d38ce71c846d1c65279e4f189e71469437e36883b8a1bb12f46dd50d787860f1404590d58afa0fd2802c10d07410f7e1ef83f49c23401470850cf83be056a84ec57d2139432e08d8312a1870c5418790af822e04fa852c44b11f5427635786bd06aa425a7b8cf7114520de450845e58da2179284cc6af0d7a425e3138658a1230e441bd8ac49ee30e441bd8ac282fb34cc0be8e949ed73dc420c840b1ed53dc67b884091ed941e64d181df03b2269283bd07706fa0e54514507796820dec524507181520a2a837c6b70d7a00ac804862305920c4c08c861099c72bfc80e4c33871e30cc6714d198d8a1b0c2c8826f1a32027c0e94c33898e30ca836c1f70515262e4c5839b12e9419e02c8210a0cb131484c43678e860d9a821c62306251cf61c08383146d1cbe397873ca063026c14641938252064a813c251064e09325aec44316b940961ed83f4a03b161c2db500ba21a0fd2151c253054540262c38fef8b6a144a7eec44b13113f5e7ce802a9a371b143618d1b20e208a27eac7ad1f213f4e35b86bd19ff0afc67f837092a325441c78395128925464a8838d12f93f460aa8d0c9f9f005401180c89f8b003c8c74fc38272068a0ffd0d903fd15be2b785b10bdd323e25f8c8e9f7714c42db4fb38c460b0c1874f9d8d8a1b0c08d8c349f1b0cc412083349a33028c68c4f898a0a142c2ee4ccb878a332a71fca3316660e245aa4e058d6e127424d84610d2a0c4c6fdc119027d357e2a383de9abb181416b4ccb878e332c6a2c0e7086d28865108b07166a0e0451a4d438d6e0dc468c4d1b80ce340a4d1c1e703b607844d14d198b2209ba68bc1e9018603fa036c0e302a601b257fc4f515fd279e0958b4c8a7314e44f34d1583f2144c16790b69a270ddc1c6838f145933460dd8cd09a2327840eb8a3283270e3467190f503252d1e5a3844b08822d1257fc4f70bb928866888a2106f62bfa688c38d06ee28aa665c5031995340e36286b70d861abc6814d0f8b1e100a686c6c50d86342e04c809703a5256e226843f12b532a604c8ca89a0f16441354d058146074a681d041045106e60dc91049a030afc74a8cff83860cc267ec58f1ff533ee47c8cf9887e23c2666c5cb04d209ac0518ccc99ef01240678cf3804204fa678c60f0625063609584c50d960632667c1bb199d33be0a4833499db129c0b68fc499d716448874ce980ba05525d1c2c71745339e25c818c8e0708243814ce584124552671c1d9071a0ed2670c57b04a1337e5ea84cc8eab12dc3aa4cdd8a02141c2ee415d83ae05741da4cdb8256077c1ca84c50f6205763a787510dfe1c240ae4cd98d6e1abc34d4cd7858e43f2553c43f1591282e5058a0906f62a9a505c38d06ee282a66ac331065e054c112417d82fa09aa664c6cb02523322668c1cb020d333e0e58104955710fc555415980de0562666c5cb0d6e0dc41b981f9058e09ac0128d1c999714242ee4cc9897e0632663c54707e933160ba8cc3857e0dc23c0c08b049d1c1e0fa81f9065d06360eb84e50f061e0437f870702bb06340ae4cc18d8a1b0c0cb813b22ae074a65fc08b04a111ee309847a997b161c2dd43d78bae0f5a65dc2c706e132de509839515d132d636286c31f7a04fa659c39b141932c6024813e995b1adc357869899571abc35e83550c421962307c1f90792183c289487d90f621f42894889910e22242894ca98332033a652c1e1025641dc53c49c183ee07d45cf49a1941e26e44e0812f1341327e0078228826f02d409b4c9d81e6074a64dc09f04d5326681e849c9923003c00c81e9019d323e88391628eab0e3c3aa4c57825a315a645d0a520f1321e264909c98ff441c344499b829e12022eac99b0ba931ce63f8c73144131fe094812b162d31ce0968a3e941f31cc5078a0898e704a40958aac98af12dc62b47678ece01da635c6cb096e139262ac4530901314e0f48456989b12fc1ca875498970d3c1254c49857e3a52623ce950dd3070c19a46df80ee1ba436f47038e064552622d08d08a9310682783f4987b14ec8cf4ba780ae2e9c5c14c379f7a055261ac11f03a530ce7ee874c98633e746e98dc70826372a50bc18102f2118a0d9c6b70d5e1a720d7c16d215e44a20c8c191035e064a0d8c03d0401058e35b86af142d057e0b181b102bd06360d9818c8557413c80482aa985f25844ad8c2d888a257a615ca8d087e2a62539c9b5150a0d045394c2983be430a5a9c09d01952d1e5a9843f168d3076035822497e7019c60e499b81d22fca38fc53d193a1c7c2ac4995932a10fc4cd4b2f829a052c59744ed9c6a13b47214c2580be017419a4c1f868e294260ec327044d30660188d4497f3168455a4bf381360aaa5e9c53d0ab12efe08b82d697573ef409e47559ffe3fbc3aa4ba7a07201da063c021018d283e0968a0e974705d41b84b9f81ca0aaa5ccc2a70bb92b1e5cc838f06ee2b1a5cccabf0706)))) (q (q (q (ReplayFast.packedGroup 6 0x333484e80870bce33042e785cd0b960b7435b86af0d7a1a6c0ae873300a613245b683050272117c308818b10fa1c0c3618cb51ca609e46c746c38d8a1b0c35e885b10b240d243ec889087e21f20c5cf111e12397c68689911e15014e35b83730d5e1a6c24f83ef198219dc16e8cf1099a2f2c2478021027e1e8c029818a82bb0d4435786b70d36014404380810d8a1b0c07d80fd1aea05740cc8f9d226135d6043808101fa033c3a38fd09adf10642058f1884ef3e9c13b8fa904ea36fa55ccab904122a8269dc58f07fd3446688840f083a3dea688cddd0812378a06ac0d50d6e1abc313869899d714ac2dd4ccb82c242341d84cc180be3d425afc4b1097a2d7a381c703198235d413c8d9708da3672660c27f04e636a42368dac996b09fc1398d9f046236aa381c7031b2530ae7c5846f1c851c0e139827f1b4d17562ea8e971bf9175623684791bf1057636286c306263ef465a8351032e44c206ac62700a217546678733010e1adc35780d5199605748368d110b6a1a6c2668c2b05163814381852f058e0f5a615c5d502ba41b40288733199e03546658d110d6e1abc34d84cd0b6a0fa404386bd1856039c21b83d7091e1842615c6b70d5e1c0c34d461d8a4a00fc23c906b0c3927fe20e8dc08f47462c70890548e07393c145415d81aa0d4461580510baa1ccc1f483f307de0cdc037909d0cee0b7435b86af0d36127c381830508c22db402987a301ce10dc67583730316462c0ae40539ca234ec02947a393fe35bc66087a31c560e4436789af20ea2a02660cf151c1a3c2423c81108e071adc357869b213a332c66787330d8a3a54189870303d204e422b8f8919811c0e09386b70d5e1a6c24f89a302ba34343818e4682bb361c6ab8e47153226cc0ae8a8281db36f41188da081ab30ac02885d50e66021c84e80e5020a07a42ed80ed0d6e1abc727869a80a734340298f3f1c2a39a46de8f31030a0352727cfbf1c0a1332686cd0d1e2130ae028909d1c9d082e1058c2a9c9b393470c84731c1d393623b84751e45343672f82311d55175602880810c4e0d442ea81550226432a2eac627213a014407d80fd0102393c02186c50d86074c68685d5051239340768ccb1fad175602880fd1a1a1b1407d86c303a6189c84e80811c9e010c2ea8ccb1fae3932029c2311cc239b46f780531cc9394675a8eb91bfe3ab40298eb08bab014407e86c501f61b0c0e98043213a03b42ea83691c99393e35b86c30d5e0d4445c4e4d8626065465a4d8794062f944fe4d5981ca03fa6a9cd531ab208f41178ed096a3152411145e58bca437a597cb2706862782577cb290686278a4f3c14b029a2cb2381cbe508962bbc59489e313ce2d4459787029a2307a468881a882bb1b440ae4d5797ca112c5424b998a922e6213bcfa704ee3ea26a8cf3d1ada08f47354d4d9a9a3b4c74e822f1b0d35366a88d4d0462355a6a8c23d1aa1391e7b890f08f472a14502839114b517963d185e49c572a0c501839114b12bfe57f8cbc9c4328ac5684d939caa09e46c94d9f84fe09cc6cf4d759cb239542368e569adf29445f28a589aa7354c6a482311b090146028810293ff280c502844513fd359e2998cbc9ab33a6411b8e4c939327242948041218d058e2928e9e80a31adc02881631aab189c7644d519ca208dc74e4d4b9c4238ac2368e2482c701440b18cc78aee17ba288c2391a9d058e02881b919a2058c88685e70b9e13ae6af83f482c71b1436184ef227d036e087846f1d9d014631381630d6e1abc34c828900a22e7c06180c12186030406191510d6e1abc34c910d199602ec32b80db0bae331a06dcccb0b0e1774812906e80a31adc3578699221a058c35b86af0d320a2406180bb0182427407a80510052144409f83510629014669d854903ea1adc357869904e20b74804906f0bee014400d813f062a0c4c275865708c20a5c2ed8d0f01b634fc7308def1cda00d48c5901a81b7036c7ec8033047a3cfc78f8e152312406a698c31506460c4a06dcd6f1ab2359c06d8d309a831cfc34c4d3d9c8e35446a58d3d046a35026a8cd51047608b46aa4d519aa235d2723ce47047e08cc11c8e4e9c8f3b0472382371cf53b0611e822f1d81058e31381628a43148428d8e9c9eaf147429185291f093d462a4822482c7058c6564d839e8211e470b416382c632f26a8c2311aa135ee29e8d798462467a66ec0352035331e2c38cdd0bba3e242bf8cc69a77403429385291e45058e83f85b502c534de69b847908de3d9269bcf5708e23d4269acd791a6a34dc2368d3a9af335e423c846f1b0535e66bd84711af13a5e2378e96831728040c58a809cc739ac2068e62a30317ec30d512f9e0a106c77c507fa0fe058a892c0491bf541fe299852b224a44ba6b5d07f1ad6460469f507fa32641fc7225193847a08bc75a518f9ad608ec69f51258bb60fd489281e9227e357a8c5d055231311c423c8f1aa25f14ac2998aff01ce041c0dc83f503d210c4897474780261d1a8c0c23d0462353a897c6b70c5613e4357869b225e45e664c84cca2c317e430d4e839d0637d42388e8aa2b7060474a51539dc63c441398e68995f14746575151804e07e409f831299e31a54266912f093a04fc678512f8d2a133424e811902460c4a892ccd103721b14083845701ca2bfa88cc4091cc5445e31586231a39) (ReplayFast.packedGroup 6 0x129e49884a712513bd677a8f3b05da399a1e7c3c707920f3a8edc44d088624228ecd1d9096612fc49251d99076129441b51d78bb60f141e380f1087947560e181bb034d474e2bb83f4a3a30f141e385cf0879473e2e78434a24305dc89051cd8d6e10f2488c14d1221472e1be8d389f2b03c47ca51c9887e24028e3c2bf20d5471627a85010ac241528e1c1710272069a739c60b08b937f67d7911e9a270e547984b019e62344c5804df19be20bfc6614df19ce637f41748df09ce70b9c1808e72a3831a4c34786c6a37f1b5c0d2516386fa458a51dc4a3097a12d451d51bd897612d45494a6d868e0cf453651a38b0e16243634c9d9a1632725bec4f516f9301e2948c06939f17448d146158c2a273a8ddc5310c0618b2875c2a521d6325263fc5d90a2616347dc49cf896e31fa4d3cc73134e04bc4e751b9a1de07a40e9810501723ed28dbc5870b1a42527abca5914a227dc6268a5c9d13112c227844113252bde88f8d0f15ed2a36546844715312bde7df82ac93c72bdc4f18341067a2c1a3aac3470ea914867ab85211d12145c74351b58c3e1894289497b963e11344bd49e3939e0ce44f151b3a23e3efa594c39b166d2bde57b89d7068e2ca28d8c26b04ce46be2ca8370a35b18dc19a51ab8db23f625a2c443168946a62218a8aa34f039c0708402a3471b5c2f951a18b3e033a8cec1390191465605e8cf2a06340c414a51938d5a1af42f9518b8b660a325c5c529171546262e78d5ea2eb03941584f8b81ce3e2a1a6c58d05120d328a8c6d90aee41ea171c5fb05c60422142c2851cd609fc6df4bbd880a44945de51318b26124420251259772421420050b18922367a22cc76908b1155e2ab871a9e8f1b745d04e1d891e118a70dc2ed05fe0c0c70d4cc399860bac17e8f46998738bc1728e1c8e0b3ddc23c8f6c86cf19cc661418f898e42c40c7859b0e0a0d9c146418f82d60e240c741af896606ba889c4f70a0e18b2881c73f03453cc68ba8d130e7a289a4f9c4f90b6d1bd629885ba826b17e408781348c8f44ac1b8866d0c5913a608786f505fa13a432349e9808a3cc206ec0dd13e611044f440dd887e0372878c1c306e14396366816d096607ba65dc66d197543361778e6ca1972d4481985f2a18f13d4280862c9a0b099c04f8d04a17f08b41178d608a2314447544d4b9a6e352a4ffc9ff1e4542e60af81df2205428e851840f083a3c62851cdb3081236da84ec6bd19820cca84cc46d139142362c58404a10715a42b98512986f30dc0e9507f9e1210746d84f4f8a1613f42df4dcb9e9e371c2048dca9e9f10742078f4e82c7146c0b150778a1613f42db506f8a1213ec2db42b383ee0aca61ac3ad02a230d4835c6370661416e160832ca0ab34742f6503586822712812cfbd0db5406e0ef81e3127d0aee702869884230cfc1048ea8821314f418c82350ab61e543d781090422002415d501588962b6263fc6cb18fd403608784710bf21162804c5330e691dde28e823d0f7e4364576466189421b8c3bb86609fdf07a406181a89fb334742f94da19b4240a27d3c17f1f4d3d960218f649fa30604339837083270d1c0c94fc392be113c54c4fa98aee17ca7d3c17b00553e960f49010876b43341da4afb95f6144a7cec66709393e5e21a84370d6e444a337c181217d19ae335866f0a253e2e2e787649f13039c21d4f85814a1012679c01119e53dee36b86989ee313fc2dd4f65813a00aa04bc097013a1d92099c23b02653cc608c802a8433006c10c82d29da7187c31283d69da30eb431b86c69d9f16ac85c4ec18ba207f275ac58d0b7d2ee60538bb88adb15b42b085128e27004c3894eb1802a008c0654e9f9f2e08a274ece9d12ca02d44a24e9d815a02bc5044e97a02a081273dc5d11f82395e72b82ac9ccb182416a40e9803203a41138fc08c0f182c30386c6806f0c0c01b4e5981d23ee272bc0e904d9395630085ff0d8d394633483748be31b642f84e4f86e20494339866d08b9390e06f90829c7f16cc2f74e118c6a18cc2894ddd86963772702c5ad1fdd37e62be835504a1378e36c90610c66187c32c43d387a6120a6eec0751bb345148468fea9b5b423486f4b318ace15c47fe4afb8046101222dc4b517c901f62e786d703d2428a03dc45b0939000603e800100f5117e22f87038e0608ec11a8e448a97152c36346f7a1ca00ac82d805f056113b66158e8509d90ace0fa82b284070e0c1c78b30826300f410186f702612b066d68afb155a0ddc5604afb87160de457d4dad95963e945814c2b98563e1a6d4ce4d1e3a3cec23c8e1288bf3c0c22f8e5c9b4f3c74797846f1c2536860de81c501862db47e1813b22ad367e2c983fe9b2f1adc35585ec9b273be478084251e09361e3b1828c9aeb15b42b08ffc8017002c63d41fd8af207b636c85f2801b07b41178055001a07f26aac37d13f5344629985b699e30d2c19f89d499af27f4543838914ed333683b8e3e996b11e44e442759b7a09d47714b998b222e62290c5290a41321e0d09124983b19cc66b44d78066135a5d1c66d174521f63338c8690b3153c60e47039d6a08b473446c38d2a0c5222fc2311d51062e688841b084610346ec40d5881a3d3a029cef9083a36ba028c05100a60fcc84c405381aa1adc6aa805301aa01440aec3f30bdd014e313805107d20fbc06a85d10b5e)) (q (ReplayFast.packedGroup 6 0xc36069802511f21f841a084451199034e012815b04a623e4069857d0fc240dc1a5889c81a7056c19b863705461f846fc91ef0696056c12980d319f6214c432886d237a4202129c3c3078a474a0adc02501a60cdc3f0834b068e022c0ad885310ca212c31b83f30546094c42d42a38daa425a0adc3410696213a012c02502b61f841a0834b068e213c6fc88b082b7009406983370fc20d2c1a387e10792056c6fc885310ba216c4328f7f0cc2208c430874104a70a7c436415b8a1a00a416c884b20d615f4813414986821f82012c02501a614240ad826f02920fcc19b850d00520f141e382530c6e476c4208437086a072c357906b0cb20b64313906f0519094e826801f0a060836114824a82b741341f980d3066e475c67c834102b61434014821318960b64197414981a60cdc012850904da094c826814919f244441a0820c82931f84129904d0afa052406980250a1209b428684fb0a060f241a382a3061a21dc440888910fe19847638885104e44843a0849f2396223a186c30d0fba1134474430d84aa1f4c22688a685470f0c1e28edd1db6394c4c88ee2853f0df48394253866e094c2be825084a7052406980250a1209b43e6884510b6219412991d7088e215a129c8530a1a00a41e183c920ae211c12a8ea11dc23b6c8ec846d08de3b547738c831c0d05261a587e081b342fc28840d38fc20d041a580d301b205243ec820d1126235c1e483c70cde235426d81df07460d6446786e309421e0c3bf8d390ee21cac3ba88d1029a114c372848108fe059435286a709121edc14f853f04a61c84817872511be0e4c80f420da3ae056e46687d9088e235a0a4c7e10682036446b87e1068203640a488cd066e0d2c0ad9151088a236a0adc84f003e140c114815b11b615e43c0415b8292233422288d682930f1c7c5920311b503663f08347069603640a4884b21ae1f5a0a4c0d90c6e034c3f0834b03be0e8c1e483c70cde0cdc1e291c7057e34040a481c303960cbc0ad8213041a47bc7e9843d0fca0c34482890919da20ca106c3370fc2077c1a580d301b2056c15f832f0426471c0e186371a020f241e3866f041a24a43f58925061a129c41b83951a71083615f832f0426081c8e381c30c6e340410687f70fa61fbc25285c91ffe1dfc39582a306d9083631b8d01057e0cbc10991c7038605241e483c70cde246c0ef843f12620c34106883a861b0f241e3866f004a14241b6826b09963fba0adc337057e471c0e186371a020f241e3866f06b24794430886d0cba219425287c3108a0c3c1c98613224503663f0834706960cdc06c815b061a0afc1978213088e2192186c6371096432422488c282b7036406987e1068e0cdc0ad830d088e247a186c4470c6e34041e483c70cde2494453893108f624520adc447117d036606987e1068e0d2c19b80d902b622dc42088c3053b114445f415b878a0f1c8e381cb239a0afc1978207238e070c0a483c503be0f0c44d836d04a60a74396830d061e1bfc093864d21e6056a106c3a302da083223dc45309560afc1978207238e070c1b68253053a1cb4186830f0eda049c23d40d9a3ae22ba069c7e1068e0d2c1a0833701a6475c44880d9119a22be42b88b704263e72448c7e106820d2c1a38891109e22c43ec88a3811637e2448c7e106820d2c1a380d323ae0cdc44882bf065e084c81b9151057e0cbc109889d90d2111443248918fc20d041a5834701a60cdc4258213036b15f412540d3866e482431b80d3036a3404833889081a7034c1e283c701ae036444891cd113506d690483c9036a034c1e3866f066e22bc46391d1121a33fc44e80df10ae227e2bc91e2913b228c44f84a51ffe1dfc3ba908b113933fe45380d323a233fa486c7d301be1f92463d20901a60cdc1e283c7121a231c3e987d719fe47367e9843c918f482446388a719ff037c48448c78c6e47b435b8cff117d22be45788c70fee037c905890e921b482419b91cd0896230c45580df121a482e7e991eca39b18dc06983c5078e1f4c3eb80df0fca473467f5209878a0f1c44980d701be1f646a288cca40f18dc19944e58d9613928f2d05710a60afc8f244b7896e2f92902c43f1219480e22588d69ee73db42368f72a4031ad434d51f7896a12a44925081a2c642047ff51dba3b61fbc21f87e49337114c4cd51e387860f148f14deb889647da6f2cddb1bca11b46f54495878e0f2424e8bad092947b61e283c723d947fe40c844d087e47ce8f987c6a3fb07a40618d58a3d30f1c1e4878f074a19748f451fb8ea60eca8fcc4bf1a710c3615f830ca3ef113c3f7491b89ba136c48d51f5901e053448151e781b2035c8f351f391f2203a8f8c44d0f8d47be36986cd126147b6073843ca3d70e8c1d48cf9114d47a6492866f11d117162e285c723cf24248eb88a6a3cb0cdc19751d9866e0ad41038319109e0cbe31b832ea1e305d41b64d13926212bc4924b019a262c0267dccfb10d1419e06b80df0fae23e445b4f9d857e0cbc19686b521e10806294820099f71684436453f8a7e419a47ec6b50d3123e61e283c71a8923c61e383c91f391f8647c83c5078e23c43f08d4519f523c6228844711fa23c4420c3c5078e473a253d1d9094e21028f1c08b07e933e647c91d719f1478670d8cc2a3bf053448f47c9897212843e491210fd54776487843f1261) (ReplayFast.packedGroup 6 0x7dc27284df04f513960fb913289bf129c27e850b09be16ea23dc4a710de225c1bc8393112a11ec45644df894e137c4148f4f1d6201f4452843f1131137e253818321c5129e44b81f709be20a40ec84a7115a1b341ca828b035e02a4450815b031e2252253c495094d06be0fb828d0516166c05481ae88fb1c2c23e44df89421f4422688a488ff049c177847e895707e40fb90f0894f22a422588a48943030c836449583ee462a244d077051912061778e7088ff07e46618e8088fb076c25f878909c9056e0c0815a88f707e40fb8d3286eb0b2c1ba4453802e3682217c5db1a1d09162a2824520890f3e1b8836d079b165464243c98c7e192436343c78342027485a43c58a7a1474118855a878714a428d8e68874f2c5422889768747219c2d0886a864318d42a8430d837a07140d3429f8d9a304c1d9429d9ade3ca42048f1c84a73d1478a4161802e19b4338856c82bf0e24584415b83f207dc3398374829f12fc343414982920e3c1c68a4082932c641ca8a1c81a706142744025951e28045408c4d1525007e29585b6802f005c225801e802f1f84069801f004a143427d85090a06222440c91df122a077c00b87ef11f2242486f874f0ea21bfc22a8161024e04ac037883b018607a46ac88a7102a05945b640178fc220640ef91df003e005c45f802521be1d3c37f816100de01d46fc886481a71f840a4814f00de47fc069801f004a0f0c1e283c91fd6094c222874f11f20fd437f890123ea193469b8454829305240a7c7e123fe034c0f0801f004a3fac22884450e9e3f6c0a740d3a3fe005c00f8025117e034c0ad83510fc2235c0ef8dad074d056e069891f09ba245400f85c5002e22fc8f591ff04e2177c01284fb0a120f0c1e283c902b6189c2dc89310d92168c7b18f5d1eaa11f423791e90dfa057a0adc0d3122a47fc00f802507860f2469b87e10da242e2069c91523fe477c00f802507860f240a480d30c9a34dc3f0814583be36b422a40d38292034c432806f0289052603783c3078a195c1fa4145804a4522069c57d21ae05141158149002e034c00f4145802e007c1aa80d3853a1f5a014c5250799005e069849f002e051448f4017861a005c069829f00520b740a183c9078e19bc01283c3078a05340ad88e9122a04b41908d4b0cae0fd403787e1003e0094368847a8643007c012850d09f61944326862d0d2a389c2f08e28861b034c24f814510310a7e16e801f004a00a41e18017078a0f240ad891f124a24540a18819025a114c712865707ea38ec03785e321721f820adc0d3093e051600f83c5078e111422891f3029e05143f38d451201053e48188f90fd1051600f86cf004a07840a6812d0eb5034e06983c7079e44841e28f9705ba007c286802909f6005c0a2862d029e11144808833131a243a0a7c50d05ba13ec31680170052051448a8931131a20ea069c0d31bd6007a069c3c5078e3514069801700520b740a183c3079247dc6d340d3a392245200fc01f0afa08ac069835502930b7401283c3078a3c0c77c8efb13223972069c0d302b6236c490881b1186053c0a487e082b7007c0ad87e1113e094e0128be5093e113414f415b802e00a40a1802507860f2440c8915117e1e8c09686511c15007e186825301a60c843f0801f0a06089c1e2815b0eae414c21788d7114e08241d1442f804a079c7f5874f0dfe1cec21788d1213e201a217c0250a1a13ec2848503074e10bc6728800874f009487443a3804a2424721872d0e76455448f432181a6236c1868253004a248440d892d0c62053c8a286fd0dfe1ce43a78321041222ac3be8cf8861b007c0698503044e094c434884f0746413418643a3874e00941e2875720a6215c42384df01be21743fd8865029a18c48a281e110b61bf437f876f0dca1e0c4cd816518d62184478886c84a701bc0128253122e24b425a8be50fc10c361e183c523a621a2069c0d300de094c18640d381a61944069801706a21f84012802902860e8c40889111bb2245223dc37718510e8e1e183c90f450c3606987e106a2206c49088c3029a05260128917125a04b46228fea81a70524490881b029a034c43487e1125a37743f988f92409056e82682528293034c3f091510aee415c90381c320ae1b6401283c7079217cc22f86b710b6219424e8be509422182069c7e101a6052444f815b0fde00945f2849f053f1f243f3415b8c6e432467081e3004a01bc420844d1032479c453890923be058437e87010dfe1cac2e0874f182e03e413c83b081a7034c0a4c81b124205343f081df004a056c03781610dfe24b43a78fea81a718dc3f080250786034c77c81490af208ac28684fb108217bc0fe85b30d6e18b424a82dd0996477414f84bb1a250a7e01283c51eb639e44c88f6681a715e444082510ffe05340ef802500de058437f874f004a143427d85090a063fac4444025804a435c069415b878a0f0c86a4025804a47c440c40d381a60f0c1e2815b0aee41341fa415b804a20643e384511035034e01280d30ff6201c19f87e081a71f8431b8025066e23e43fd881901a60d148a885771006415c1518f9d1022207c14f880a81a7009440c880f088a206a012c7e101a6056c0128347117e0c3412988c2861b0f141e384451a8a22da0a4c6d90af21962069c15b04a6034c1d1830d0292236a1d1c14911ad))) (q (q (ReplayFast.packedGroup 6 0x6dc439814f10f106de0788299053613641d4831d0da621e20d7c1f903ee001c69984df10f1053e26c80f1075207e40fa86d30f0a1d443a581b7029e1e3a0b2c13d03f207dc0038d3301e209544178165072223820b2d0e309c9056685288f6827b05940fb813d11ee20e41bd8ed8827b059400381f7027a0a342d990a502b20dec0c7c44b107905660fb8ed8827b05640fc81f7000e34cc09e887882cb05640fc81f7000e34cc43a88e703f207dc0038d33051a16cc0adc44b11d505660fc81f7000e34cc0ad815911c1056e0fb815b070a3b620adc27103f207dc0038d33027a20c20acc27103f207dc0038d33027b137c76c4007800e09c40fb8f4f04f503e626e84db12310036019800c800f001c0b280f9111a04f419b81f506a60d5443988710ffa052c1c781af227a077c12b8e5f1e2a1d3c175864f0dfe0564126413d82ca03e444686cd000e03c41d481f903ea1eac2a987fd03be0cbc2bc887311160d042e390df1dee17947548c5d1dde1d2c33c831f0f1d03e60b280070422009c00a835501f2231413e883f071a04f41ac881c81f30d540ad84ab01f20e3c25340f9a0da056c06186cd06aa0cdc0fb828d0b36063c0d780f90cbe1a0c8fd87bc81f341b4255818301f106be0fc8f44831f1f5422688bc82b71b341aa833720da02a41b2828f03b206bc15b88bb02b6063c45942b783ee0a340fc8f450d9a166c619428f86aa0d9412b86cd066e07dc146859b20da20ac1a9882d051e0adc3d8882f0e9a056c3c98835095e44a21b2c38f072a20aa147c1e303be1f1406187f882cb001c43c8165051e2384255821106aa20c40138015116a203409e835982523832108c1f704220a32147c1f903ea0a3c4658353065d0a3e12b81f7051a0adc45a83550421095e0fc8ef0842313f428587ab0af216da0b2c879000e07dc146906d11fe05943ef80c320ee1bec418815b098e464447a8f8b11de0fdc2688f2882cb23fc12b88e10706084445a835502c9095e07a906d09563f3a0f7c57b049905962bc87aa81f3095c4734007800e03e443c888d108621d444386cd06fa13640f387850ea21d2c07883a903f207d40fb8eab1db23bc4104829b05320d8443983a5036e053e3178cee81f3001c07c814f02ca24bc1be88e682cb053c37d81f709420a2c0f7837d02c9053e14786fa81f3053c07c8831051f23dc0fb828b018611343ef40f9829e03e441f827d925e41b406181ef889a1fd207cc14f01e207d4366827d0ea21d34379879303de0a3c83680a906b2030c25d87ed01ae078c07c8eab045e397a1acc4bb10710a7e1a5833f10090a3e25d886284fb0edc3c28e3883df1b340a7800703ee07bc876868684af059441741ef83ee197c473882f05160596061844d0fb5053e00381830df605940a7816b11c247e4473414f800e060c37d816504fa07bc3a887bb0f1623dc23e81f711c223dc32f86cb131e0a3c0a741ef8e12001c0c186fb02ca09f40fb81ef11ee41c44c741ef8e1209f40fc81f70f161d343c981ef11ce12fc4c782570152049c149859b0d12184c18988b31c3611fc73841ef898e07ba13ec1f910f221d444386cd0f16197c0b584bf0ea21d2c3a687090e861e4c12b83650d0a049c1778613062621c2108c1f7091107be3c5874d0f261b340b581f722c60a3c0f74165800e060c37d888d11da05940b588ff03ee24bc369907103dd059625e892e800f07e40fb815b06de0db423d865b02ca05d413e88ff10d62374493883f067e001c10884b1091908463bd87531fd624ba003c27d10d611ec46e81f903ee0db40ba883f06b203c410488ff03f207d40fb82111d5639147508ea7071a407c2c280950ef2001c462427d83f207dc1b6817508f60d6407881f504fa0a7c1d98209094a20c41c7882b096613a41088e451d423a9c80f8585012a1de4003c7270e4637fc39b87150616001c75c44e9802e0e3c078815b0412143c27e850b03ea14142748afb02b60d6428781f9004e07d40fb8ecd1c963a9475e85230b060ae42318eca89d3464475744b383f207dc1b68175094a0a2c4124007800e1e7a252c0f103f207dc1b6817504fa0a7c23d83b30412056c1ca88f50966056c0fa84d11d650ae62fe8b8705710ece465839510590a7e42a8395104109f6078829f04fa08242528842853f07e40fb836d02ea0dbc32d847b02b6232c43988d3105a076425983b284fb07d472481f91d7607dc751836d02ea0dbc32d847b02b60d6413e84a5053e0b7419d83571d7d12960fc81f706da05d40ad885510be208436681d9035d0ece872828f21a10a7e0ad81f903ee0dbc32d836d02ea07d40b284fd09d220c441588350d9a0cfc1d987510e9a1d243c984a5053e1a1c84d861308260c4c8318ec2894b129441c44e983ea07dc0fc836d02ea056c26384d11d8909f643c88431106209419f84b303b2439414f8bc700720bb42938e9704f911ee0fc81f503ee0dbc1b686b50dd103c623d8509138213a407884470a061fc2078c0f103ea07dc7f2890a8a1311ec281892b138213a218ec363063a0c7c354450383ea07dc7f244e988f603c428184e90fd9140e23d80f108a2112448344fb90720dec47344e9888a1f8a26fc4df104a0dec43a44df86f20e4441744a7916a23141be88b28567197c25783f7214d03c607885db056511ee23d84a710de) (ReplayFast.packedGroup 6 0x73416f865705cd01e60198055045e01e2173cc0506062f7c16e840b18ee02445db81a102810b7e2058c7705fe0c045e882df01222ea40d082f285bf195c0e6c1cd18bd0af616f82e705ca07341748c2318be193c2058c7709c22f6404882bd17510d6e2058c0318ed0b7e15a82de85eb003c88d42f385ba050216fc2df06b6301216fc1cd0ca2329a0f9c9ad067226ba0e6c2f3039a193400541cd839a0cdc0f941cd866e1afc0e6820706660b7c179c2f318460bd460242f385f20bc466942df866e3e8c61c8bfd05be3012177c2ef17d507ce17981f317ba0bc45ef42f398022f441798c04867b0cf4593435b8d0a334c1728ca285730d6c15c468585da0bfc64446798a4e0bb48c045fb8bf217ec33c8c148d0713846498bed19e919e66108bfc8cd700f46bc441589c2138c20a46338a0e13e42dd440b8c66102c637463397ce18ca330c5330b7519760078a5e8c6713842719003083e10845e444cf8c6a18cc35e847f0c190fae07383eb087508ce26782328cb70044811463180864422317cc8b19220892301c6290c420a622f1c1fd0af232ac1af413585f6055c09a45d997aa0b6a2e4c1810ce62f541b8856d1fc219ba2e3c42b1e41171686d87be8b83052c12a45858db23ea22c0ce191c120bb46f745718ae2159c14c436783020d9a2bfc1810ce6456423083708adb029c2cb826a89031204740455f81de00aa2aec449185902de04d80b680fb027402580cb0dde14cc2c585bf00fa16ea2a5c6670d3114fe7fd866e8a731af435786588a2704b41a3814d188a0ec2273c55f09ce1572288c5470a95005e00b91aa8a1b005c63f450b802e46e2284c0172369141600b8e048a07005c8e244fb802e27a2279c017210513a600b8f648577005c15d44e5802e19aa26fc01720a9137600b8fa689b7005c7ec44d9802e1bda259c01721dd12ae00b8b30894f005c6f144a5802e3842250c0172181125600b8ed2891b005c6ba4489802e15b223fc0171d9d11f600b8fd688f7005c88b4465802e34521ebc01707ad0fde00b858087a7005c2bf43b9802e455a12fc01704bd0ede00b91468767005c7f443a9802e17621d2c01713d90dd600b910a86cb005c85b4363802e39f21b0c01720c10d7e00b8d1c86bb005c350431f802e1eca18ec01720250ade00b8fc6835b005c0d642ab802e3ff214fc0171f690a6e00b8faa8057005c0154299802e144a147cfbf224a34ec72c427da19a396a12bc1f903ea0d44197425583be332a119c1f1183608d45ff42118d6e17ca100c6cd2101076e0fc81f52359064e0ed819283cf01bc27941e58136350a0b2c50f02c9078e0bc837483bb010410041d986a2471a0dbc46517ed058e294816282671474099417b83ce406a0a8c15120b501ee0bd807a83271b2c647418fa21e3e220b7c1d720c905ae0ef819282cb18e429c4159873633220a7c6030f5104f62618b5e81f30ddc39e40d98a92346a06bd0850555008e06c8e451cba08cc69f400781e207dc06b80f921c2053c09e8007004601f40ac8887089a1f3a0acc007092a053a011c14f000e07dc8c58007027a142c011840310fa035c43d888307ee3c320a7c159029e04f4250888b0896221a0acc1f7029e04f425084fd0a1605ba0a7c14f0fe2112c3f6414f829e07940f188f6829f07d406b8eab03ee3b6412b8c63029e056436786d111ed056647d86d31255053e078829901f20d8c14d836101ae0ea418e844f11f623640a7892a81f307e40fb80071a6603e40ac887501ae3ac4272415983ee0a340fc81f7000e34cc07c87db0b6605aa07cc1f903ee001c69980f903f207dc0038d33031e04f206bc13d03f207dc0038d3301ae05940ac837901f2063e03e818e82b3035c09e800702b223dc03e843f11dd063e473843f11c5059609e800702ca221c06b844b087e222c03e887a82df16ec13d416581ae128409e415b81ce1d9207cc8eb0896239a06bc15b036e035c07c837906ee0594421818f10e103e60ec844d11ed035e07c88f309ba05bc11580f103b2035c0db83a9003a0054406808d03ba01d40a6870d03f207dc1af835d1ab505be406833703f207d41a1832f119503e60fc81f501f20cdc197829e81f303e422681d881f3056c0db837903b2001c36b813d110e16cc7fc80f902de248a07cc01701f2143c27e850b0a0a2bec0f180f101ae0ea448e82110dca1c3c221874b0ee6241c1dc85cf086a1a8c1e94211923a053440b41d9836e001c0ad81f70fbe0de48c587ce836f07e40fb80071a661f6c0ad80f1003a07d400a88e102ca21d41c588b30c4e063c187885106a2202404688c900ea08246a741af9b4609cc6c7415b83f207dc0038d3302b61f6c0b5c8eb08a2239a0adc15b02d60ddc45e87d508a223020b5c18f02d606bc3e5844f10cd06be00e81f5002a02346b5418f800e07e43138355061d05ae0fc80070c4e195c187415b91ee1f7c22888fa827b04f40fb800702b6462c0b5415b82b623da0b5d0a502b705ac0fc81f7000e34cc27d81af031e07e40fb80071a6605ac27d81af06f6056a0d7c165027905ae09e81f702d623dc41c816512561b4483881f903ee001c69988e72122130c489416b827a05948528d39097a063a0b2c495000d04f609e81f903ee001c69980f103ea059443a8825110e05ac0ed81af04ae3aac1b1829b0532)) (q (ReplayFast.packedGroup 6 0xe761f3875707da1ba47df827a870f0e744028a27070e28da405c007005520261b5878485072ebc63e828317ed201e7728f208ff3397c7888d63047a1fe2402c379072628b21cec391073a0e1459b480384e2022c856857904a209341a9820703e206e466881fd1d821bbc68148019d82465a3ffcedf08123b6a3fece0d06063c523fdcf0916e2102478647f99cbe3c446b18f0b0a3a00cc5d347f781163382387ce5f1d563c4478a8e0d0a7a0c0c3354245848a1c3a372c39d0dc91fd661f827317ed1fce271837506251fc672e82731dad09fe1c58397073228da0d7d133035e09fc13c8e528fd309c48bf87e88fdf3bdc6d7827f1cb90a161428e5f1b620a0c78947ed8dde1c8a3f5c6d70b5e136a3f4cc3f226a2eba3f3c51b0a2e3c823f2c03f1bdd12261ba84888fc714ac2df45f5839617d415840e984da39ec2a280e88fc309242a284e08fbf18f42dd47dd89f6023c08e47db8cda19c427947d9881237822f6c6d70bd91f5e27880ce8f1f00643c747d589de40f23e9d10d09d503fe0df81cf01fd1f4636b80510be5084635582108f9f31cc4d389f08f9b1b2411047cb971e0b5a3e4c63b03811f1e1a886030cb11f1631b83510545153636a841481e30a5c07883af03820ac431d854d044d1f0e2e8829701e20ebc36c84a503811efe1a08a748f7b0b7c113447588ea1aa23ddc6a908f23e0a19ecb05067a27823dcc985127a0d044bf47b78b1219b414c461583c218523d9d11d209d1ec608e903c8f5313bc092463b8c7618e414c47a188961e823d3c15509e1164e2c981c08f4311344ca479f810a033a3cbc6690f09192e320864b03811e4e2c682988f1f00840aa478b889625e23c4c0a319291e16322865503811d4e00382ab0ea51df60df81cf020d03ce04f80f28ef728d41c28b348ef31acc36285ec8ee716fc33182988edf129432c42e38a320b8a1e7c7530d6a0a8a133c09b079e099a3b6c0070dae123434c460d8a7218323adc7370b711d4e31387498daa1a6239ec1bd034d1a1635a86ab0cb1167e02585d10b3e1a12396c19f03320402342c0cb172a033a29fc72d236e19821d2c0e5075e02fc0ba912b06ba0e9436486fc89b3026c39e9114874f0e9c58b42458ba2167c02184d9075e001c1a6868502f20a7c08d824506e21aac2f944078136165c815853f080d1d0e58d83910726281a39ec09b05d2066c033835a821f05540804037821e00da39cc2d105311cde25281d28e5b012c06547278646465a392c0550a7a2e5a387c04300be321404d84ff0e1e099a391c2df04511c8627880ca8e1f001c015822902f20b2c1e746fb822e00aa340c67b0d023c5213ec6fb04f904be3878721127204bc4994721825604b44a2470f927a25dc094894a8e1b0bdc17d8e6c8e17129402881d28e0306fc0e781048dfb046c0aa46fb8606330a37bc37505ad05861d5816103811bce17e82ff1c311bc629587348ddf102c89f46e9a0f23cb42048f208dcb0e44584417f804205fc7e5849c8dc72f545f64481a3c212046f946cf825a0d1c369838d19cd1436299850c8d93019c03181008d8f07148008f9f0ba610ea35fc5190de11a0e341879a8d73110480a46b18042050a343c0450d0d1aa635486b11c7a11cc71846b188ce11a471b46a99c663902353c0a302011a8e1818cb48d43040425986868007000c8844631800618c2288c0030a210f2600183c88d13000c732468780062eaa342c00321d5194e0018c9c8c7b000c8d1461980064702285c0030a1518260018c368c0f000c32945fb800634122f4c003204914a60018c3489e3000c68544ef8006181a271c0031ca913860018e9e882b000c768440b800613ba1d9c0030d710dd6001860886bb000c89d435b80060eca08ec00302390c76001837485df000c82542e980063f32173c0030f710b7e0019040857b000c45c425980060d720e9c00306390746001863c839b000c2f441c980063ef20e0c0030d8d040600181d281b713c48c7407d813a01f45e540918a320ba430c4003800610246378003083a106c5f38c691791000e63383ef0005002e2288a8a80072e0400180db0472002c19b86b10d7e138c32c857d0aee082a005c00b06b6049c08082bd0c9a024412c8bba8203193461d400b881631dc601840b18ee302c00180db047207340e081c909c2002c29484cb099a1a540c181a318d20b7c0ab82e70261002e06d800317c219340ab800a81b72de4001840b18ee07440e084e305de055c06d83e10f4227ac6068ba9020224ec60840db839a302406d8c7b0c9a308c2fd910485df2de40e68bd105de105463d864d07da308c60485fb08da337220ac553024e024415e8ba88007000c3438c0907da10545d4868501211a1e20a800317522de462f81cd0cae19440488c230bf611e466e4003970200cc62f81cd0cae000a342c1270816313c63b468380821d748a642bd88162d9463b40db839a302428d80db182a302c6108c23057a2ff220ac415081631dc3d0840918cd0bce38b86e117050bbe60a8c0f17a101e6019919e8017073463d800b00f2135a001cc7b000608f48cf42e98f2e1e9a173c10d021e1a0c2098d0885bf2f845f4841317dd0af629282ee80f31ed403c41cd857a19440e642bd85be308c66982fd057a328c5f88117039a0b742058c7722f62f3432b809085bf) (ReplayFast.packedGroup 6 0x3cc45808df102bf057c57c407f81be030405d807f01fa03ec0fe86c507ed180e1b5831281f303e4594438f871e35da15ac00703d206a415a84ca8be314bc65d90508ab3040c045818d81be0634281c559000e12343278ec88147028c13744b79f061eec7be86a888a72c0466b438f9eea39fc3bb8f6e831b0e3c36c833701be15dc8a885ef0422432c2298103037235ac061828906e626bc5438a8113fa335c0c64453800e1b642bb85f300de0e3c19b840b08a509161228f790fb1114e2e7843f16922d0c4ee8a2f0d9641d2205c0df08a60d5a1c7c3370aee1b642f985cf087e2f9425d84b516b50ad63e0807a82470e3c52e40df8aee048c15a80de870715e415a42df8f561b5c3bc915d0a0618341738508856b1b5c2f785f30b9a001c25342b386be070206fc57701be07d409185ef04fb325c41341e3840e07c40fa86d9219617bc1089193104e0b7c32c860519a9037e09180df023a15dc0f1812301be04743c08a51135229745258a550eaa29620f1c6d90be60f7c3d588428247078c09182430422090466881b90206081c0f886d922a20d4c3f641e382461b642bb91510be61734660862f0205075655a84b715510566093827c8247195c20581d502460eb436b8103037233442f788210be5048e205824d03aa048c0f1833701be04744d48a5d13ee292c0ac8a5883c70cdc06f811d069e3d5a091c1d5081617c412680df023a297452580df023a07a48548a531086414c0818cd10bde08448c98107017e1d645b8833507720ad40f18123149e2e941c18a5705661d147f345f18816075406f811d069e210c0f4810319a2464c08380bf066a0b041dc41d58816075412685598fa20d5a1c4c6ef19662b4a0eac40b20a6037c08e8103037217bc10880a90eb2166c2ac81d503d20dcc12685f083270e240c945f194ba294452c89f7149e1b348a745598816041c07190a90bde040c36c87d30be5102e045840a8a271824558445b8ab2077686c81dc8817037c08e86d9081617cc2e78a528817047406f843f14b11006266829c814b029420043618d920892150c2311bfd0826003839083c302e405f802a83bf135414e416195562ac2074cf431dee1c3470640df8db208ac2bb91510be6173406f81030c5e35aa06fc5770bde03a436c85f30b9a04743e880df0c6e0eb431e8161000e0d8411585cf042245440378cc108be1c0c0ef869b093e078456786350e960b1c89541e197ca2a9a0efc1df0c061cac21f81e115922b5c2898ad482c3001c28440e98db215dc2f985cf0bde03a4081910d188235aa074c11d01be45442bb86d90be608ac660845f0e060d44686845b137a2b3c5698aa91596315c56640df8aee1b642f9822b01d2117c82985cf023a170c205822b137a2a7c55b8acf06ae2b240f0820901be014456582a115a61cc463540e98db207d486590870ba217c48db907b1f620584074440b8db204743fa857722a217cc2e7840a8feb0d2c19f89ba8e972ac41bb8ac2896f0e54504445b896e2b9c22d8ae0896f0e3c55884b715591cbe3348f7a8e5710fc4df463595620e3450843f187e20f3a205c63515462b8c55d8ad90412102c8aa46359fd62f943a5872b096a18d2377c38f071a285231acaa115aa2ae4721460995522ad46268a088c072aa455788151371043e08781010c12046c18845cb94a226a41a08a4c88171cbc72143f1894e18d415143eba2ca0fa42a843df8b9617343018538873b081c111838783e20b7a0efcacf13862b8c5588add03be144a122cf791bb504762bb8271048a334440e839d023a1df40dc86ef0dae207c2f942458aee0fbc08e839d048a0f7c36b881d0be6173c5b8838687bf091440e80fd073a20ec2f383f107d61fea1c3c7ff04e64464730411d8aee20741ce811d22a21d6208ec11d0efa33440dc8211103a0e7440182710bbe03d4843915306e61fd41c381e9017e102c0d290a907be417c1fa43df87c20f7a3face5f1ac61fe428e803310b21c94755411d823a091640e80fd073a09c43ac824520a50476040881d210e206441d87f5010220748c9821101f603f40218007073a20f405c8391096600ac30483e9023a069c3ab8b71174a132a41ec27116f60e1a41dd153210e020440e88191cbe147440e839d0bbe3aac686853d0ab21e5436e83e90eae3c2c5b883d51e192076081883b0aee1ccc0d78007073a200c13889cf0fd608448698371059a181440e42c7858e0b341ab483b873a06bc2c682710b7e14cc1f4875710733efc85148379cfe35dc11e8f74906b09fc50d8393144520ce2598608870b0e1450d4391817202fc417437986f20e4450c48318ce63262417c3ad053e00ac080811f066901ee0158bcb00f520b62b68bd517c520ae5438343165520a66b98f67047a39e22e0c5c113aa205459648278db2464c00b85310cb120964d98a83068229c2411ca81068229ba177c1c9027d043e177810e90431bbc40fc5cf0fa5207636c87d1232645a240dc4bd096a280206dc0db229120661ce880304e23d4431791bf0be5205e00c912c902b053412a447d8ba233021fbc47d005604741fb40ed81da363a0b0c4a502c10bb67308f2305da3bca408d00f1ac9203e77e84091df10e761ce85ee8bd71b5c2f586b71a8120368b68658900b147401988048e4b08dc3924805847a2e9a09ac0310269))))) (q (q (q (ReplayFast.packedGroup 6 0x17f432d800700b6126c851858b211a1c0428a8b89183a15c40c085b5094a0a8a0c0c65b211a001c2c581810d963eec18a9049063a06742bf47799e3e10746de47018cb6428c5e583e9226d17f632d805b0936034e2de90a300a62f2c8468ff301a644b42ecc1af0f8a172a069c7bb223a0afc8ad406195ee098a02dc06d00b60d4424d80d3060a0fa438090a30e66176431985bd207e01822ecc28b21463efc0538bb90f763f445c440d3893617f402d831307d21c04851873308c22db403085bd04e211f2030c64500a21eac3c28f89028e367a02dc6cb0cb60d4424d806d21462f2c84687bb01a601141858305011a3f44030805b171210ec2de86af1c064122069c351090a0b7432885d904e20c4c38384610ef2034c70745d9a14601b4319856d0bb20c4a3ddcdfd226d1eae02886188ef3272420e8d8e856b0ad428143b78c6e0eda2e5c7790b951e067c480dd168e0d2c10547798fea2adc1a189bc8c071654301826c8ddf05d405146499e7a385c73585c11d6d098e5dc8fd10a5d09861318261164a0d0c4ef45fd8c4e1bba28dc63f0c9218f47dd41098a3617f408447579df2382c2378efe8eab3c2478a8e0d16d63bc23a5c28b0b1a007a386c98517ca265a2aec70d1e3d002e6178a8d185e1574005474587ae10ea39cc3a905611cc68db909500a216da395c5310d221f7a38fd08510b11c3675682311cc11c1e18984610f451c0e27a8f70855f459c02f916501ca0aba377c5bd1f76163414546cd8a0e27ca365c013208d1b2642c80d78a9e035a2cccbdb035d034e6d98e611e12034c78d44d98b321362286c0070a1901e611e8078826b11c409a466b8b4a2fe21c4c379141509fe13f838886f30e2c1bc425f800e097a116c22d18b5197e020914c8c9f123c27b8405004213e423146478112020c40546358b5e16a40038298870f081c1c3463182ea191a317c1791c9d034e01e80d28c5b08dc38f43b78e0e0eda306ce0b1df239743518f068c1310e442c449b82ba005c32d8b730935057600b865b02ba16ac24d80430192023487c84030db215dc2f986c5221a15e414e44ed85ba0c147008d2509da1aa42e0c53d0cd515e60cf81990c6115462d8800708fe0d7c2a8449b802e0fbc36c85770be6196c2e78d0f21450a8618182a11c290b1e16384c1149111f626a847d1b5212268a082c7147911f64ff8e131e3a1a8c733446b8086297c04643eb883610247b0411d8056037e0bc811c80ff3c8c73083031c1d005e03f8637002e0fac2bb8cc722a2037c0818cd1066a216480540df8db215dc2f9807f0c6e005c1f580df184a021c235847d017603f407d8475800e20ba232c46513c22c141a48a8288d701fc31b86d9002e0fac2f98ccf08fa0cd2232c465068e0d144d94465939a0d2c533433186621c1c14f4017802e331a0f1c46b08ea3e02036c06d211e36fa036c423083a3c8200bc07f075a037c2d580170b9e1b6403685f2802f005c03f83ad01be16ac036849b0512421c05d81f901820a7c2d8863b07d6078c199401780fe0eb406f85ab002e01b636c81f90bce122200bc0df0936030c03f832316e20fac2d881f90b5616cc00b8501059a11940408d6b00da102c26a83e11ed5126e2bc849b0ead15e606f85b102060a2c8b5883889432d3c1cd8a3089370fa408143eb80fe0d4c3fb433da07e1272122c707094101fe122857b048a01fc65f42df8af216cc16f4339867a0fac4e6833913a90fae1a0834715e909162bb80df1c7e091208ec007023a0dca08fc11f0201098e41189b0848b15dc122422d83e208b45fb426186960cfc4e942458bde091413083eb01be0a24108826287d7037c2f782890422001c1b78373023e02041b2426184c2040a1b8c849109a0ce442a42d18db21962130c0df052a091406f828b04c2001c108873306e2464c06f85b121120204043802b05a211fc1af83ea88a70384137440b8936102a1fbcfbf051509162f7807f01be091406180bb0512421c2e086d9219617cc22f85cf1a1e114c1fb45c180fe156636c800707be17ca281c82b13c90ad63df89b6848b1b6403f91512196464c10885f302061ccc1f786590b9e020404385032376117c15a84d509322f8c122854b904a0e3a15ac0df0b6218b43998701199e0ad2122d1bd0489140e00383de80ff037c03f85b32156140a1fdc54b07f62c141c08b3287f70fec1c68afc8a9728cc1fd8a288a0701fc28180de8937335c1ca837b14fd102e5038d5513f901fe32b807f0bdd0b1e26184c716c501fe03f857b058d098e0dc837280ff084416380df04c60a2484380c300fe177c07a808b049a06e48cb8373199a1fe2163c6570422037c1318289000e16c405d80c300fe1b6400b85f30b9e343c1638ccd07ef13541dad10d1ed50b1e163836e84c742b413142f593ea27844ed865f05e90e3e54d89b3151e2a0c66d8a0285eb1b341da42638cae1b642f985cd020601bc06f85ef07de4544399865100fe0cdc1ab8007081611fc26a8cbb199a0bd413189e116aa28cc5a584c7025638b217accf31711098e2e08da913dd086634f818d8a96133203fc18d01be43ec0c6807f21550476131873906e101fe06f8559051216c40618007031a15e41aa865100fe0934400875716e215e41268801210e04740fe81b90422340c1b984d505ea086424d8a45071e) (q (ReplayFast.packedGroup 6 0x113421f8982827b2d144c341218baa3a0a087c13d147903f62208b568133112c2208b0e811b14ac2b3875a810325742268a8e80bb0b0c821405b8d221a2c18e40438bb6357a001c3f307de000c040812100b602a402e808d008602642168c5918b60eb422f8bf705c226aa04cc0fb01fa0782021c08d00ba000c02d80fb01fa048402180a9013209c405d83e9002e023c0ae863f029e0914087811b1ab9043e22f810f13c6112c412410f8cd63be204cc08d00ba000c02d80fd0242010c04c80a9011e033c087809d065e11840bf840081330484046805d08be000c040801707d2026443381098896218a04cc05b0172117c054808f01f603f400b80430a1600ac3ee811b013218fc084861f0c4a1d043a290030e561ba2084c45f0b7a164c0c081da813303a43d18a64811b017402d800301f603f4040812106ae0eb431b808d04121a1a046c05d06ae18dc001805b01f603f404081210086023405d8474811b01741ab8637075a0cdc001805b01f603f404080170242010c1f48651000e142c4178099013602742788437064a05640468e5102c21c3c1bc8b46811b16f413d851280bb016c00180fb01fa010c16e805d01860234084800300b6017405d8043010202341db80c304e203ec07e812101520fa4047845f02ba189c0a784d50a96206c7808da704c1057600b85390f021832046c00300b6017405d827105ba03ec07e8081011a0c2c003836509f607246388c65190242645fb408d8006016c02e80810ca203ec07e80a9011e001c046836480bb0b7402d800301f603f4021805d02ba05e4084c13f215e37ec0e48c7103e2319463c8c590212316a0bcc05d0006016c07e80430152023c067810f013a05e20aec05d00b633dc1a8805d0006016c07e80430152023c087c0cf0f1e1f5a02ec05b0086000c04080b902ba0b7407d80fd002e0484054808f00ba117c1db83e9021e18a431086270b7a19241d187450415043e188810f03f212ca0aec1391015017602d800301fa03ec05c80810152023c328805d011b046c189405d8086202a001c3ef00b6010c365805d027e000c0d08bfb18c90176235805d024216e202ec46b07de04840ef805b008602347e2864500b6010c046805d06ae0cd423083ad0ca205742bc81e30e1e0e9c15087f483bf11ac1f7805b008602340908fc502ba09c402d82dd0ca202a404783130af21184276855c8243016c021805f011a03ec07e81f502420d941f783e903be14a48b282af226e0a247df86e883bf016c021805f011a03f407d916703ea0d9408d81c90176030c32881df06260d5a0efc32706362ef4200412180b6010c02f808d01f603f400b916707de0fa40909165055e411489b84f50a021ec42038bdb0dd10486090805b0086017c04680fb01fa005c8b381f50a1614a4274863703be1b5432c83710dd105e63e281de8243016c021805f011a03ec07e91670ca21954090835722ca0abc15e835b0136180a090c1f506a20c8c193847709e204040ac802b02f204843d18ac10ea919ae3ab81db0d410a862fe82a106030c046f741e183921a1c00381e086b703ec07e83af06b619aa08fc43f15b5046e08d811e8ef3005c2de476f94561dec71046a98e5616f2001c043032a066c00146a188be2e2c72e45b982ba117c3ec455d8fb215744e484191ccd11ae235805a896f07240a1447783ea0c9c35041e3896e1aa423b81e283030d244f1818103e5064e530819314cd0d261a48a6c8b1f14c431e868b0b710ffe2c783fe8ddb1bb42838e1c8cd70abc5cf45c7955226e41a58a4a8b2719243358a688937126c6d985c71e39126e24d8425084e36fa24dcf39085236ea1a2c349068a26f219dc349068a0cec4e843718a6216f465e868b0edd06360c684d4810f1b5432c405b87de0fcc3fc8ccf010e1f2402d849b00a601b43bc858b0b2608ec10583e9226e3e242eb909d0a720dc415b47f9810e126c02987790b2608ec3ec45939b1e107473041db9cba382c1758eee810f0fbc04340ed889a2d82043c7c900b60d5c1d686450caa163c328865709360fa43fc913701da333c0408087234e3e240ed850b1982050419a84610f46164c32dca8f08962a42076c05b0f920d5c1d686450caa163c32886570936196c3ec8ca1080a1f7c07683a68ff3016c3e48357075a191432a858f0ca2195c24d840307fe008436d820b0fbe1114076c07f02b2107419180ec8b2703b420e855c8b1f163c2c947f7947e252c2288a3c8fbf1f7c6d447f5951e2a44228895c8fdb2c545f28b028fbf123c3d1419394d6064c4fc47d99f861134225896086030c0473647d3983e26a21e2c3c50a3a2eca3e8cb1f087e2c423e4c3ef214517f62fe8e688f831e8c2308158888b2c2c58a8445162d1efe8898fba8f7b15341ab47bba2be0a2a3b7c4150f79074e00381d28e671ff472f4701886e10d489b81bd03963462150c23105423ae22fece1506063cfa2c0c3ad0c6e18f20acc1590b0117662fe85d91b7d17f6211840d1b6d17662078f2c80b70fbc02d457f8b6a1dba24cc6d50edd11f636a869a863b0eb43e44181a296168428180d386960cfc4ec405b80da034c0c0849b00b6428c2c591a7010e1ccc81483f304e20c7431390c2863b162c7dd84d508fa1a146798dfb09324232069c49b00b6428c7f985bd01a6014c05385d88303) (ReplayFast.packedGroup 6 0x14bc380411d800e14bc053811c8a8f10ec363873c8a17423414e40258cae0092282c437029d13b63b2814e89c318ec1668c4689a3138412644a98b72171a240c13b106511a61d68356814706a481680a287bb0f741fdcf1b1e4611a478e43dd883210746f242c1806a00fc69740d78512040a012c0250512040c06b41218b1a07dc2da873681af0fd409082c1004a16342a385dd0862035a160c02502420a9c6b5824d0bb6002a090c025058204842978b9b177219cc3c243438c3a0932160c025051209740a483af0f0a44c438241498872053a0a3ce611e3e08f46b24121804a035e14490a280bb35ac3ec402582420a2c02e81470186035c1268d6b05820cdc26a80250c0619440f181490b250b0619b80c31ad60934060830b060a13546fd81b906da102c01286030ba905262d3840a81af04841fa80d70291051e1fd812107ea1dec0a4405d8ca20a2c0908343049a35ac240814707ea03d4138831300ba13b4316865a80bb001c02e82c10a0a0f741b2414782421204028828b018603041a18d6b049a37ec3be81b90eb6051c8c8815b041512061a183fb9ad609343ec43438b6a04841a1873102920fd21a1c28b000e048424083fb017a03141a1831307ea153c0358505059200aa240c68b0d22188c3244343840e07c41a143fb82420cdc1fa8149210a19aa0a4c70f10b104861458007024203140a4824d07f635ac05e83570ca2191414f848106690fee1ab864502bd08760ac818082930fd4386861d10b1048619b8121043a09346b5865109aa050401281490c06164a10ec28b02421efc10e80f917aa13440a480491f22105c08a836c843b04843668b7d043a0c8c575801b0e1a08a210ec27102421efc0a0815909aa12a430441218242087412686511ad605041fd84818a161e8c32d43fb9a6637c41bd421d82421c3410e83230ca22e4c5ea8669099a11f210ecd3307f5048610e828b0f02030405d800704e20cdc240824d1ad60d5c3288645053e0cd40a0850b02421572240c677028212041fa861d86a6465a240c3570ca21202254c5b90b2508761458781018202ec8428b9f212a16d400383a9043a0854328861c843b16d400383a906ae194410e861c821f28ec254810e8f0316b414582711faa0fd40038e5f1e1238340a786a307b2142478a477ba10a053a3adc6450f550dde1bb89fa89030c8c2404757886e10d40778f508e1b035c1fa46e3a32e0fd2331c6e30d0e1c342278b608c3b198c66c807b0999053e3d0814e8293052407c85a703c512062408f151c1a187478447558a0a0aac308470f869e465a109c213049919ae5a3866b029d0fee33a83fa8e0b424c371c421083236ca365c22906a60892358c1c5037a068a353c24d06a61382350ce671e6e08f46b4415f88be050c14f8117066903e60af8f31160203e221ec85904422d44031843c82bf2c040af8f30829f053c4c9844113291a664ce844f16d11a1e226844b17ca26222afc0eb0abd19ee031843a8ceb112c510466b97ca112c21f84bd1471194e35692008c930e1c282462f8052149483445c5833a065c080445f80221ac2090ce0108be34d4090853d0a4e1712316ce0108be34d465781208c53001c2da82ab0d35186e3338e728a4f058c293851d1f0d182624486088c1713bc81f4609906e39fc6038f6c8c07130c2608a068bab3dcc7bb44a389462c4a101c203169e0ddc59d45c7962a12f450e410f9476043a2a5cb4b0a960ddc8738b388b4f2f545f685a68b7312d42618a1e8b4f0dbc1b6860b142d164e3828e2c895312a42618a428af329c44d98a991506052c0a2449782ee125a2aeca8f10360dc22a5cb4b071a28f2294c6690d11144e25a84a91639142e5f68bd51fbd140e5ea912689f7162c7c244ed8dc6460a0c0c18112f50dae053836b04dd128668f823f1b3511de0cd872088eb067c0cc865288d708e411f8e9886f729844fc837b14c5117e6158e851c7611b471a445b89ca1272223c5a70c3510ae1558698880336c407b8d62865f027c35340c78026031a09ac51902690c6e2bb86d9000e0c6c19786370cb218141bcc827198d0c6e1bc8577049e177c66380db04ca3c0c77c8d611d52100472e851d006a18b43928297015e36bc3ac831a86f315dc2ac412386f2292c0918a5087270e4c839432586d60c92213cfd10995101e78a8f130cf63c3a200cef91d523c0c72e83c30a7a116a030c0a700c10fae0d090b4876f25444c58948874f0284080437986f22a1c1c58a6a86930d241d3842708523da21d3cdd3084a373a1d1ca8f12ba111c544437987320e4c531437195022f945474361818a02f4122435b83d613c406443499eaa3d4c2158dc6868b0c3c5e08314868704e412c426584ca07cc4d542b592b646a44af40d587d603547aa40d38a06034c15a433b816a02bc4a543258b2a19d218ec38706c10c6e3f88ef68623068406642098622348a0edcf4303b6082478a43119ba208f46c842d9887603bc85042c3816a02bc4a042bd9cce08e46b4411b82360b6a157c7b310b10a86304904e83e70d240f94265867609944e5833f138d09961a5834315e509860728c9a84130be472f41e182360b620efc5c7068a1f4a0edcf431ded0606227878a82ff0f5c21a4149829212845814179a0ba1a6a0aec00704ca00ac14f862e829f113c5ae413d827a))) (q (q (ReplayFast.packedGroup 6 0x16c4003857d0db2405c1aa83530b360484054828916e2023c0fe84db1d8208442e686090106022403d822d0402056430781e304063daa116c0070c220d6c1b74201843a080203dc4cb09aa02f403d421d843a2c542608b20843b12d425d8b1884030804587844312f1080622682008243002c1b486d9202e20e4145402380160da42d8800718a2133c36c83550afa0d4c26d8ec1042203ac304400b800e0b4400585ad0a1e15c42be856709560fcc1f384330daa18a4011919507d5008e36a80070b6a16b425281211f661f640a7822d004644dc5a881c082431b5400385b50b5a1294287814108be0a2c701851502422fd43aa81170286003c10e80230fb1002e2858315000e0b442ae800705a20cf4285839700060c3c06d83dd0a6640241f0804d0592002a1eec50b061e118400382d1067a0e5c18781170006036c2a58cb107ba1fd22a5c6850b3a1c148c8829c872f001c2be8df90d0a14e41258397093a0c3c044811708c242bc12c854b0b3a0a2c6218bb48a17142c00382d10879142e00382d10aba0cf400382d10d0a117c0a086cd18a240fc2ce850a867b001c19e82d18b6216ac2bb84a505a10cf619e8433862a10f219ec4d5175a132c5be86cd000e10cc324852b06791926342903f174910ce26a81a10de2131c14580a71f7e10cc1cb81170c7344dc131459199e22cba2bfc46b1b0a08ec6a4450f8d0a0b9423e43d987b21d120ffc51d03fe156a100c97512fa08044b942e58b5a1a4c2bf425784ae0b9215cc273057110be25e842e89cb001c39c439987322b1a077c0ef2201058e031816285071fa414142a98b220aa20fcc1f90df50e960fb8792867b139419e407b8a1e01ea1c8c1e9072102e605c83a485cb18dc3e342b985ca0ae2316c7eb0bdd0fc600383f0859305fc21b82c90abd105e07484171cdd18760748bbf1cdd18463db91388c131b8c126460387b6152a25fcdd51e9a09e4776439787d2175a1bfc39707120dfc51343b7956a282425f8ab087330e2c1bf8399166d04be810812f076e387a2ebc3e704a1171e056896882fb16340be90d28b27153c0d785048a9f1c4c06690e705b5149e2268fdc874f0e9c3c7908c8a27000c02e42bb85763ae21c2c38915f20e1455444fba36615b2154c2a919350e9e27d83a72119128e28984a316291416282844b089a25b2282c96b089e2b92281c5010c72335212cc20703e20962219c647086506d610381b489d3180c24444e18006036a263c0030963036c3ec449d87da0fbc12842f185ee0bc417c8e2e887b03a40c0435b9f8a1bf41ad44338e960942217c4c70961101689c8cde877f0d4c2be83ef049a0f441c38c9e86d30094299800d0b6e16340eed10d05150036012910d001a009436a869b0cce33641458bb900c30f842a7400d804a443401285330f760094886828b004a14cc00385ad094a00340309177230e077430c421d854e42820eec28b07a2003c0ee80130022001c1f0835706d208743588504843b001c1b4821d09990da67df842f07ae09bc7a884e0843b001c2e3826f1ea213847e88369106107762be809586a609341538d02801b18741a882dd00c2001c012853304e2195432283d1001e004c025821d201240742db8b7d0d9a07742c6863d05b607c461f8b7f18da2f5c5fb8c59077e0254006421d8caa195c30e835106aa001c189828b20ba087402e436b9f5e3e5421e42ed887221643ab42bb9bfe0c0c72242ad80624012129c3ef0499087610381f10e460e1c15d82a70fe5044e0898f3682c70a9411041139ad2399c3bb8f2480c33144012c02500c2091c00140df8a4e058c74585191d0d018606f802500c2044c2c38fbb0d6e022c0038003010618741a9829d0e0a0a242c9919109d2140c2ce81190439044e06f80610b0e3eec36686c50d6e009404583370c3a000c26a84cb175a020c1a985d719c6094c21981130fbe060433181590dfa1cb2129c49d19320464230821c83bb0eac3db878481d7011436d916f022e1842030c061004a000c1a980890106090411586450ca2195430e80df0d9a022c1768271066e094c15681dd0302053c3c2863d02b210d421d80eb05aa0dac5ea840484a707ac30480a90f5a032404787a680c3009400180890482194430e80df028243fc044916f0116018414481a121e206041298ef5040610641fd42ad855a0ac414486b08c3b0d54001460989aa36a433145db8d32112c226899e8a97157c21d4061a1460a2c03080a7022e191a030c061051513761d582d288b7137422d411382821b6c08985c4823b465408e432189960a7208ec089233a191a06fc6d505da16b42da802504e20cdc0458007094a1944001822b048202241a9835501060c8435b80df05121a6c2a58647023a02f4335454b893e00843d683eb1c06464487a81811be21a1c7f087a30a95037e13885b505da00942d68007094a1944001822b04820c8404180890bb60a2c06f88388bb709c42da82ed004a16b400384a50ca2000c11582410642175e04585c78bb6053a2dcc5e903450c8619081dd03a5037e35b80de823b157c274843681bf175c145811d086e1c0406f855e8b27001c3d684e883bb07c46328c7917ee32040ee86be8117022c00142ed87d20092086c07f1f5a0bb2006c10d00191576295901d0e6a0f9c2a7c435029d12c62588b668a5f) (ReplayFast.packedGroup 6 0x2bb206cc3550282010a067c59504d5010e32b80428127106c730406b8daa32b429487488087040c0218093018607a41aa8017049a06e46688b9508ae0d4c36a86a700d6036438190e704f61a240ac81608127010c05f81e9172a024c17484f50429024e02181e9020e2e5466881b9049a005c06185bd017e0d54191826702b20844167836d16dd01ae1e687590e91010e035835301260d540218747227e06e41268007002e012c06783b9013640bc169815903ca465c6818f89013107960258217234232b4319850c8127093403580170daa024c012828d0e920b1c33282170cd21d8a049c21905120772035c355012601ac89f874706a6195416b82d300ca19b40dc809506e5024e1aa824d00d60c8c86286550126079410ac3d10c11079627a84f90f95024e126801701ca085c049828d004a1b342864093849a0854191809504b61a22035c355002e01ac0ac85bd002e009419a9009203a024a035c35502b201ac0f2812504230c5c1158ef11ac6383478a82ad1cbd0796146821303720794131809382b60dba035c35500d6024c32a8125031a0d6a049c06b02b20d5402580cf013609ec108406b86aa02ec14680930a6e195466881b9049a43141fa860900d6039412f82a70f51024e146815906de039c1f0863901250dbe00b809886b73c2420c8f0e8687103478643358a660092162c021058a32520bdccb715a104361c4810d02f60e120f0c1e106690cf633f86811e810c9679c867d1e750c861ba832503810bd61de80570dbd0ba60dc84d085cb44ac21342d595962f9456e42d196b210fc5b042cf993646bc2fd42c9850a1e240d742c7800e14dc21542bb87961ba215cce231ebe11c47ac427f8d2a0b9213ac7e104a1099e003827b0772099c165917283eb3d2c7a6846d1e9101ae0fa806b0055091e2ee81d2848715fc4144211824a2ac41db8d39155107565838d39163d049613f812503a9029624980a482f72afc1c08a0c827b1494243411f8d6a1aac2c7410d86fe0e1204cc0990fa1042e2c182b881d71ae408f8ae481bf106479040818786398428e8f1e80d309d4734404f81be013c1aa835300d2022400583e90ca203ac0c0814f0a0a44dc319808102b20b5c2c980212259020687f8081055d03ae00585bd01bf013c1aa835300d20904123822b066e001c2ef821123261b6480b865101be042c33b862d0bee03ac08682bb02b201fc1218fe10f361e643d1875d0f22185c32f8e6c821b127c23e410b809e194400586d9202e3b041aa8353058e166c19b813d192e05ec0868419021617244168320858f013c36c901706aa0cdc10e82bb804608b2157c17d035d090e15d8bd30bf90836066819f0e4101a6027800b00d2010e2be83f506a609341a19199041a01ac0218796841b090c1fa87b30c1104963728834824744740a7406980d204ba085cbe505aa0e640ac83b105ea049c3a789e7216502063898bb080d3013c36c90170af601a4827824c80d3013c2bd83f480cb137437b405d819a012423b404f8cae1944001806500ba002c1fa8357009e050403487d90daa273c42c820c80d335ac15790072255013e19b804f01021f045338a631c9a2f92032c00300ba002c1ab831700ca01a42cd812302160492150c47308ce3cd2085c4011e12397c78a8bb10082042c08b83a11de101a602e806508be195432283f5001601a2145caa917ca2ac2116c97517ca25e2034cd6b0d920a8415791071fc62ee2032c00b00ba0fd403281231c1a3c2478a8479010101961ab804f809e35aa02ec35100060fd47d7805d00160d4400183f50caa08b47d780030be635ac36285cf231200640348065074636a41748704845b0d447d7865500060cdc24f820d1ad61fd438381270af22f94542845112b108362f98d6b0b9e0ad2100c1fb1cbd05763d187ec809f0c8c42c806b05421b24157815d1fa2464402741ad9bd234a411e8d98825f002c2de412592be258c49a89550c2a2572011c443089a2c3a005c00b00461a4434585ad0b66001c11685090ace0e1c1258567098d020e128824b010604761c3822881270f8421b40238126002c01187be8127008c00585310d9a2df41d281dd01260a2c092811d1bf104960058023045a146c32682330fb1024e011800b0a621b345be83a5051602a4047851a804715dc011407b87e60c6a011c22d0b56002c2988007025e0b1c04990c7035a18043e1802320fa117c1648647010602241f4807b0419008e00585310b560b1c04986010f8604bc36c90170c0a08b400390c723760944125849d0402020c044845b0452132c0b2812512e2008a164c6d9202e310412742c7825e002c29880070bc504be11685ab001614c416380930db2180430280030f86140c1ce826506360f44628910d002204bc3188b88858f08b400580070c420de2092c083024a06aa116c651001504968ea84b3017a04943234203885e291452484af148508067fd83f6824312248a082c680f70a7c7c682cf08fe086c2a8402381f23daa006cf2f08da3cea005c023001616cc0064023804601ec2d885ab0aee1b64001820107a2003c10885f30f86173c7a881208403008c03d85ab0b621b642bb8003042217cc1fa87c30b9e21640fec003024335ac15a407b86d2002a011c00b0afa0da42d886d900463b0410883be8047008c00583690b56)) (q (ReplayFast.packedGroup 6 0xf846ef80570e2219446e8402b803a363401e841f1bd2148c0d1859b0606057c238848517723fb43b0871b0e321be43c88fc909a6458200ec41f1bd2068c026907d20c6193c6f3801d1b86375c0158dab04c63efc1f091368057148c085401d89fa37b420f8de90346166c08b8dd7050219f40f080a1014e00ac00e90f90d5e32b42ed818d01163e92050c59b0346107c6f484f709fa43fc18281e1022e028485784fd09f22f142e281e509962a9415141e597aa0ff414f41e19f7e0a4c075c0eb002e0e82050c0a10abe100a0d1c40d1e5505ce0649031019905b62648bec82bf0c0c28f85f908e240343b587690e3a1e94223876082a70f146454143809a050a07cc4ad02d9017603c805c803b007407c40b7816e006600b8018820b001c10381f10dae0aca07ec6a704a1025604a8250811b15dc0464015802a057a07cc00f0c05016e298805a81af17bc2b78565053102e6197826a814709a413685f5065d0216161836f015a254a021c2d1089603f2010c021058a3a5464a402580860d5a00cc0a3075e006406b858d010a0d6c04d82d3004a010c6758250804b028c0428bdb06b600940518019010a0d3404d853f05a606e427c913f0e8e03e427d80b9053903e627a8669054e153411340858512022c7f840258146006406b858d0b7a0a2412d8d11066a3fc40428025218603e483f40b98d1e45e2051c75906b500662c681f703d2028c1de917f01721d64377826b21a6326c5b68011003244ac22f82bf05dd02e605183bd22fe05cc05c868f0c66153407281e903ee1af402882a703c2054c1c8810482e7028c06b81a303c902e607280a3077a07a406b858d02e633641a680b9056107960f281e9069a02e466c917483cb07a480c41a3877a45fc06b858d19d60d2405183bd0c6603948bf80d703460d3405f872d19523a545c682c5026201440f241a380062c32051c0a30b7a03941d781e903ee0a2468b825d00060a6c0e49142814707a42c687590dde022c05181a30d9a16f468b91a70996114c172866f022e40f206bc08b0a62035c5ed423786b6002a119c5670e1507ce299839e80cf022c0054063840e07c47e2806300ce1cb20e7c3eb232a0c420dbc407067a0c920dac1a10d3d025e35a86bd079101e603c8c81036a025c632846d036e321c63841b597ee01e464080a9012e10b462c81b70342025c6328041036a466c38c87910cf219dc26a41b78152025c2168c6500f206d45fb80411902316463a847323361c643c886790cfe31820dac22b000606da04bc1f3036a01e40f886bb0d660fb488681cf012e000c63e8c8116fe31e40d082370bc231d434b8c610cfe2a720e7c1f3039e06fc1944097836a1b1485a8097029d07ce1f681f1040e094a0dac6c50d6617cc0f8820707e60fb432b831a80f319340da830b046607c41d68c5b00062fdc63c8b7f03e614f403c430b861611a20dac651036a07c21e7d10d009d0f16072832887430e844b5843f12cd0e86221844d15b10e1e21a82a9086d0d863b7844b1c8d0d26045833980860942195c32b06631df4021432b81160922179ca67089629a2177c48105dd08c62c58660807300e411883c481b31ad4356838701b104c618a830f0092068485740718b121dca004c00900e204c2000c23d0266055c3da8000852f0a5c2b641b18a3a0bcc0d843018c6e021a16fc0170015097e12f8024859f123c5dc42918e661bcc18040d5802e0fb402740bd877a018405e80d505220d2206ac3bd00c202f416f8d9301aa13243468ff72006174c1e482cf18c90b7e12383bd0746021a148c29107f230c205ec3a1017a099416f89e308960ce2137cff70dd1087e03083bf052102f61d083bd048e001c36a86370cb2189430f80bd0cd2199434682ab06c2087c195845f191a0cc4062826e86c318dc1b08fa1240d0cae6c381aa817b091c36a86370cb2187c31283bd075a0e8403080070d3a07041af83a907ae0f3c5cc90e7017a41ac613801b0522030c23a40bd86560a4c06280bd06610f3e31b83ad06c2481c0e181bb0396054c2dc84ea8743091c1de83ce80c3018462880610016030c35891771a2d018603082950a6a0e8214fc29f0689018614a8ff5195a091c06183a109ee3fdc2f58060879b32b42f643cb87c210d21e1c0070daa15a42b9842a877f0fe437443bd80160c5e061835a848f091c061800b062d0ede2a38ffa862f193418b43a38d5a23f218bc007062d091e123852b0529091e14a800b011603fc00382950b5a12942bb81e9011647f41d185012022091a1d1c5ad000e15c21d0c0c507a109be0d5829308be09ba150c48d1b2d00361fd82a100190e76125800287331af43628cd90e5606ca1cbc039006634821c4c22b09c10e161c6838b06dd0d767f09159224d07861ae81e082db05b4245437f882a055212bc7db04ad0dbe508844b089a284c00b894286db162c37a435ba15a0cd600181028653000c0834027804a16f200ac015004e050a18bc4ab0e910ba681a8abc85af0a745b8870485a71e7c00142cf883632e2163c08b21510ab6120800284cf0a9426c425f802e013a10ad1970cf608a20bcc179062508466c081891a51079640482da81b30ca411140d19b1e348411e8dbc8087195c06c81e901a2010c1a986088087010c06c804d03d20d4c5ca82e909ea0f420b0c0772072) (ReplayFast.packedGroup 6 0x3161de87490cca1a7c7fa806104de087a05bc29102b9023605b80bd011a02dc1f880b7011a0154263408d816e000c04686d707da0c3c18d85450eda179c0e88634811b023406283ed00d9031629582c2816f195c05b80c5077a0c1404681070dae273c2f982af0b9e03aa083c0b7018a015404683bd060a44ac2828123055d031605b813b0272023402a869f052a32b413b80b7011a463403640b7816e031406ec76d0799031605b808d0b6616a406a86d700aa001c2f9862d139e173c5d18269035e0e8205bc313011a06ac02a80b706d2195c0a787d90a0a054c0d7832307f20daa05bc08d00aa0a54051c2850a09023602a808d009603140248313062a013c34f816d0f46127c19b82d5077e09ea046c08d00aa041c06e831302f2067c05b83cf0dae015465683a30e5e0f340e881cd048e028c2a740b781ba0c4c0bc819f020e023402a80b705460184123828d21fa0b1c3a486690236058c28942c78a021d4a151cb9103f709ec282417981ba0c4c083808d00aa1a7c0bc80b786d202dc319854e82f316cc36b871302f10376083805501b9041e0468315034204e4187905d08f902360038351017a04c434f8cd90ca61b542c0808d054503761e781b4817f1a1423e409983d2022c083405583d20b1c0f4835b017e030c00b82d3011603ac5ca810700aa2bfc00383b901ba026409c91c30d2a417c021831302da1e8a06ec0c3002e03ac06e808b07160d1c77b8e5f03f6082c198811f04a90b4e1638b4683db001c0f682d30c3e0b66345814485a70b7c0f685310db218fc11a85be85a319440f6d10d05a2005c0f6804f0a710b462f380e3000e158429582df00e1079629681e505310b160248119216a096406541f199d61f8c2b186d70c6a179c0f842c38c861c0c65e81d2844742541498222854f000c0f482a68567005c577801706960cfc4eb42b187a6038a13bc0070bda053c282855f0eca0fe413b40ff98a206aa03dc3e707da03fc03d42a78206005c2de821780aa041a0e2cba100ae1d9a0d1c2170345029626b80330aad00e60e280a50782141c3a2402580720092050c0390141028e01c80a2828b00e40a24233807208ca08dc0390235025e01c8096853f00e4629429b807212da149c039067101ae01c806a851300e41904275807209d2106c03904190a1e01c851a850700e41d3426b8072182a07ec03901f9098e01c831c84c300e43ea411f8072047a0e9c03903a5097601c83fe811b00e4046425b80721aa212ac0390c95094e01c8510849f00e41e44235807218f2113c0390c31080601c85e883ef00e427841f1807213ba0f2c03909c5078601c845683af00e41d941d180720dd20e6c03905cd072601c81d0838f00e40e641c1807207220dfc0390381040601c81008347395c272419180721caa0b7c58d0032002c2df416980721e120b3c6230c560a620b0c00b051901f6005807c82a7054c6b5415f8bde053a0a9c22b0005052e89b856d070d03fe2e7913705b103ee04583e5009d039600386d50f8a0f0c2c084f2817300e405c40e187a614e2067c33b0b8e0dba02ac27101ca038413d82a9019e0154071c0390c0d0156138827b01ca15b4731808f01f601546b682811ac5023e291851d1e79015601c827104f6098427f80fb01ca06f40e2814b02be023c02a8eb701fa054a047c27b029600cc07080e501f6038c13880ff01ea01dc04786e682bf03ec140803304e2098427f80e501c206f40e280f50bc21c9440291b11e163aac0a9872704a1052e79e82811e2103fe1158bc31ad5023e36e827104f603942b686e9011e3cb45c2809187c23c9a047c27101ca15b4140834280f300e434a851a8073023c1f681f118f22fdc01c8bd70122316c03c8c81060e316417585c080f32fdc01c8bd7007a07c418180ff1af631e201ccbf700f20a0c0f880ff18f201e401c8bae8123024463c80ff87da023a048c337011e07c410383ab037e071c1d68553046a03fc62c814b012245f41258c612206189c20540918aa603fc62c814b17ae461463881f1046a14f464082fb0bf211c4048414b866e0eb47d18b9c81ff07c411a8553066e023c10386b3075a1b0418c814b00f22ebc406824f16fe03fc07b8956829707c418c814b02be0b8c640414b97ae07c411a8553066e052a0afd16d011d052e10383ad049e2dd45bf408f8296023c5d7414b883a3192047c079011d0516298835f079104f62af8436825703dc6df4129802e26d2085c4791b6500a609e80288163402416f81f2814f015c0b040a1864e1f32026c9db014e02840268b33068e3bda053ca29009a2bf4599810b0456005c59f88130ea21c243a787710dfe276c0eb88e501ea029c5a08b39167a168c09584c502de053486790d1032205a40b386a501620bd4241410b802e2cfc59988130e9e1bfc4ed8a7b0216053459e410b8696042c22a40a7802e2cfc4ed8b39167a04ac0a6814506960d0453d8b230afa1f12050c9db1452075c0268017167e0cdc59990df0e9e1d3439d872901422bf41a88355164629ec0a58129014e08bc143412984aa276a085c12b1671029e8aa8b3c8143276c5148b33066e005c59f80a114f60d4c591814b02520512050c201009b09c4723401d9b36068c20f8de9003a379c015c64f07a2004400986ec803b00746c6802b1bda3edc0238d2b0a46)))) (q (q (q (ReplayFast.packedGroup 6 0x54198805d19a206e400d84d50186018a00dc0150096443400d8fb70662199c04d8cad0f79026e00a801b0cce0256028816880bb012c7db805d012a012c7db801506620cdc1f6809b02421a8204dc4e9002e355c1c740958036012c7db80150662030c0bb8cd100c70a9c14f80ea803700541f083ed00963edc198801b031e0174031820301860a9c0754063802e1a84105405da21a1a7a00dc4cd0046132a00ac04b00ba032c00580c907da00540318fb707c23e4c27a84f709f237e404d828d000e035c01186450caa0d4c0c0813d02b2006c1ae80950511026e126819503360a6c14682a501f901761f6801500c6012c7db83e10136031c0dd8161019a008c02e910d04f60d5405b4063802a0fb41f08f93221a13d412680630d9644dc0af40c783ee409c3c740159f2613d4886811d02ea012c1f683e10c8a195406381a1032a066c02e8101051a058c00d813906ae0054152822482c7001c1b1855f02d9031e88685ef1f2613e427b811d0096058c063819902e204f2063c023034e132c2f7815f0fb244dc063815282c744342f78f9309f213dc08e804b037a067c09e801b02be1f6421d91371ea2054a09ec007207a058c7fb813d029d05d61f68f93221a13d42f78bf30a2505b615a8d53083e35320b1c59d092e1adc1db415d856a473c3ec4155a37a2a6c2608a8e828b008c2de4143804604ba09dc74315e1047602580cd0192002c818411ba26e14ba051c0a30b79045e34881be8227146481d41078046331c083850709f216fc00b800b198d041e2bb8007066e0de207fc591104903560a68c5480f7035403d40f1894e16a42d7850105b21262072c41117ca287a06fc0192129031e17684910926098a062ceb71ada08bc73540bd8d5e1af411a8cea812b025414640b782260a4410e40a38046033204fc03321ed025e024811704b242ba046c0c7196101d61bd807513fa0e0453b4075871a0dda030cff702b5015688680fe804701d400180230ca2193406d861f00c21b5402a80070c4a137c3ec406180461a2c0308007012e187c0a28190810f32f41274075810e008c03a86951f32023404f86bd1f72008c03a86950356027c31386bd0d161a4432081c90f1a092c20a811c813f008c30f802300ea1a2c34881bf046a14c4003829907a61524328824a811b008c03a86951f4206ac2988055000e163404686051f460c2408b83a500b618ec0a18549009e0cca046c0750b1a008c298868b0d220184003912b02fa09b404681bf0752188c22f408d8b1a14c435e85ff03460e92043c06100aa021c046865d0e26055402e408d8046021c03a805500c201245a98531000e0174065808d0d161a4412d81bf08f6117a046c1cb000e1af431d85a909d9021e01180750a621a540308055061a021c65e836d09d9021e0f680758046194403a849d00c901d603a80230d1a093a03ac075000e12540114075836601d435786bd099209742ec40758d5e1af401181b309921cfc12e86e880d701ac3f28e6080d7010401e8e0e80c3008c1de80bd00c20a341fc8bb90366199c12a406580ca037c79c40658836107c78e4061877a01843744023818a008c032838300ea019404381a100d60234036819d099218cc072828321450236011849d00c901ae0118065093a01ac01181da80d701d404381a100d60154046809f0a0e028c08d8269035d028e2838087022e01d40cb819d00d6008c03290e7059a02e46748274813f068464690e707f2062c873845f2259023602a811b055e0a12043c08d00aa021c011843c811b008c18a40878046021a03ac02300e9021e1c1806480d7008c035807580ca194c2be808680d7019403586d7217901ae035843900aa053a035c4c907f2421414740238daa01ac3228235077a015401185bb0a66013a011c02300d601d40f681aa80471914032806b00aa0d5403a8337093e089c148822d0302173c011406b8cae01941a9835500d601941aa807500aa05641e6818080eb03c40da829501e206d403680f1231a01541e681b50145019605b807518a202dc0328055009d0196032808d0396031403a805500b9023603a808d02c6041c032c065011a03140ef80b700ea314402940658276041c05b808d018a01d402a816d02ba072c02e81cb035e3e642c6809f19361a4c64a82a52256045c903806482db06540ba82c882bb01d4046815d02c701240cd829a82bb041c03a813b016e02343f7815d037606743298265240e021c18f854c82bb06a40e081010d1e1a4c3c6837e827702dc04680c500ea01542c38cd9062231440ce81af0552080422f878d1a0e441c7e0911f19d613aa083c0b700ea03c602a80dd98a2013a05bc0c500ea06d41428055000e1d24150850480eb02dc062808d01ba015400181df01e20a444b28a4b137201d46b082d10a0903c606280b7011a077c0d5849f020d02de06e80c5011a02dc19b82650daa18dc180858101e206ac34781c719d503c6046833704ca0c0436a8581018a07b467540b781e2023406e829100aa02dc8868e4d12ee113458a40b781e2031402a8713011a0374148910d016e04ec6d487ec8277132423181ed0c6502de88680b681e3031406e81ab0d6206bc34786930b1a0fe4851905f0a66003c0088bdb225a174407840dd811a015406e81238522060208dc965089a2ac2083c2910515) (ReplayFast.packedGroup 6 0x3e24668804f0c9a06e4357829f031900a632683ed07ce0134012804f0dd215dc029803900da0f1c89b83f3051a0a4408d8bb903021f641b390330051014e0a581fa80730f9c1f6804d004a001c02786e90aea00e42b5806d078e15dc89b828d0be2048a027c073002a014a012c065002a0092026c3ed009a0b5c032404d87da013c00a804c809f013c2bb8053801614ac00387030c6601c4158404f87da013637490b100da33f407140299022106c062402580ca0a7400580731fe5007e04690b48033013c00ac05d002a007c045801707ea006400382870d221a2c2d682530a11006600a80170a62047c0434015803e005400c808b04a2005c1c4820a8033005c01486cd20ee005400f808b0032035c128804d00c2009403a873500a634f400b868505e60dcc1a24075802a03840ad4061803e022c00b8d4520120fd2012c015004a00a4045801f04a2005c83b83db002a007c026808b01ce166c814823719a2054c06080bb06ca0cb40fc82cb02a203a40c9404d803e022c00c801705da402438f83f48053009400380150b6a16b400f8498804b007c00a80170b7a00a405f4015802a009400f80190ca201d404180610f8a0cdc4d1847d0282127c202810d1c1a26842088be5076201343a88709026e28f4072812d1349018603a80170c661c0c0038083002a022c3288331066e007c34786690cce0aac2998061021a117408785d5106e0dc2030c015004a007c3e24025802e01d43818007002a022c3288331003e009402880950d1e199433382ab0c3614cc045801707ea3ebc6b5800d00c2044204ac0950029020e0118014803f195c00f40758032077412f401f802e040400f807500520d6c7f9808319b2056c0578023221a006400b8141021a03a42d381e3088902be00b801f06b63fcc03a80290769020e00b801f00ea00a43458399039101d63bc801f800e007c28380fc803f01d400b801e80eb00a42d68083021601d2041c0290b5a001c00b8cd90a820ada03ac08b00320d6c0dc902f0176030401485ad048e001c138810101be020c8868417028212a403a856b09e60cac0b28215015d01d6787860d057a01d2085c0070d5a150c0f2865282030404028852b0ace038c35a81d2820314ac00b80070b6e1b3407ec5890561014e27c805280c3018408140f9894208ec11c8d2a81bb03e40c18ae5097a037207ccad106de008c57480f909762b9207cc36f01f2008c5748007066e27141a58a5b068e2acc1a08abd01fa2b141be8d3915c903f67ce82bf198a086c7cd867104ad03e65728be5096a2b7a06ecad11a722f94568838515661dbc0bd80dd18920ba206ec1c3138a0d040ec8abc81ab0354011815481ab206c06a84c3151d035e04581b881ab206c50140cb889a112c4a9801714b5032607c86a501a902ce6c5810b1b8102360d0808d00360192050c01b07e9023604683ce813f070c050406789ea019a046c0c3016501ee00580cc8083010404f40738af601ea004c0730011011e023821080cf14041ec405385ba1872010c06700a6032c022808d004604fc08a8020811b03241f980cb0ab204ba029c0d700a6032c0649177008a058404690c3025e1a5438240d781960324001857b0ab1014e0649177008a002c0a18107101e2d4c02940cb82820fcc00580c90046001c13e812e819345dc02740c7842e040a05ec6d5043102de11281fc8167005c0a240af802e36a402140ad85f230f2041c68b022d009e06e8015802e022c1ad8015004d00ee05680af06dd00d60ab81128053001c014827f00321a3c01484050b6a16b400b80050046001c34a849f0afa08cc232814101d2112c33a81d48053005c3478029017a038a014c08b0206005c00280230e8e1c0c31980190d1e101404586950a720c0416d830f0446092c1324005806a0014003827e800b008c014803b1b8a00d46e880b70d2a00142998c5122ee0f845ed8e0b1a46364407486c3041237246d28273141e0292002c695005200ec6ea80351ba2146433b8dc7010637342fc846d0c2e18bc26687a5000a121422c4083899a123c6e5803b816e18cc3a3903d0d2a1d1c658910d1a961d1c65880e9093e04c43f6402980461a5424f8029028203a40a08e0b1dee061407240298d2a00d429c86930cee0b743618c5104d6020c7a68f4b03ea3d242fc803b0051020e3498695006a14e4361826b05ba02dc0418505016a02bc4a7844b1299020e62886950cee006405980b5010502ce054836f016612fc13c8ee91dd617e406340b7802e1a543478ec90046033401a80b722ee408424e87ef01b6254a05bc0170d2a1a3c7648023019a014a01ac6930d1e1a5433b81d7016e0fb476485e70b5218d41f981f10bee07446b08ef91e0e3bfc73a8035018f11b401440b78aa61a3c07180b7018e002c05e40c78b86166c02889a30282382c20885e50f9d02de29582471979020e34a8007002e18cc07086d50d1e02dc20a85cb0afa020a05bc02300323bdc2668bd506c1020e06f84150106172a04dc041058100f601f803d183101f600581f2803b108c00e4063801608c46b3843480bb006c1f7810280370fbc00a83ed04a20fb403185ef003601f402e4063802a0fb4128801b002a0fb4258405d87c2006c00a83ed01b6057200dc01507da036c0258fb70526005c1f0820b0a723e2200ac04b1f6e)) (q (ReplayFast.packedGroup 6 0x18400b8053009601441a0804680a700bc82c8066802f005c02a834100a501a6027802f00d101062478bf48053026c0208028802b00540b94077802a2dca03ac0150145009e00a8026800f001c1584073802a0b12038c015019d01ae00a81ce80d300542824067802a149a031c0150fed018600a87b880bf00541e3405d802a1f6202dc0150e25016600a87ac80af00540664055802a2602029c015127d014600a8948809b00544a7404b802a24ca023c015128d00f600a894c802f261c00ac08b020600540f480c30079005600a808b002e19441984017802a005c1ad800b011600946a8841b0036051a01ec0150016022c01e401781aa011c026801700720054005844b0b4a38ac7894047802e00e422580170416039c1ad80390212019c02380a9002a002c54189b314062a6c368816b14ce01440ad828d0b2e059c05e4047802e00e400a800b089616845418a03072a3c4a021c5e100390056045835b002a00940504015802a022c2eb403d99a206e406381e101d50056012808b0206022c1c480a1002a005c105801b00861ba48978065007a10c404e91310a9a1352021c0990712005c073820a807b005c07f844b056629ca016c02d146500860178015004100de012802f0bdd00d62de802f8b0a179c0278007001603c413e4021829e0f84031401f803e0cdc01a8f1f1e2e14ec0408e610712156c3ca879b0dba1bac0108d6504a2015c5d080330072112403b4021803e3c7c78b853b005e383c19b83891cc200d41ce805f0116008479085e1030e36cc01b81ff01ba0b8404b8ef2806f09c440384d904ce052c079401f9e3e3c5c77c800b1e421784730801f01ea20140458d64803f3c7c00587e71e2e14ec79085e10aaa1e7438e87950f5e1b74730801f1c1e00dc6b284d70ca201fa01bce6100163c842f0853b00060ab41158ead036201641ea820f04e2201c14b8f18803f3c7c00587e71e2e14ec79085e10aaa1e5436e83f500060ab41158ead030e0f546d98f19013a007a01ac6d90be617bc003800b07be3be408381411c1e0fd401a8207066e0e7201ac3f5006a3c7c78b8ef90a7600ba01ac2ad1d5900be093806b234a3982016ca2506822692015c6ad04c1004629c826a801f002c00d83e118a20fbc017803520be0fb4008802d007a003c02180110056103c01b403d801600f4015840f1ae2351c11d8d7e806f06246be4035805e0fbc62883e10036002c1f68f8f006a00dc21080439a5a347c6918d2b015a349a01bc00b00360fbc1f680350a660f44017800f008d00d61218421007900be1f6803707de31441f0801b0016012c01a804308423a6474d846b005d010e005801b07c231441f7803707da012c02180359f1e00f46cd8d951b1200d46ce4043803600dc025853307a200441f68c51081e00ac748823f001e010a015c04f002a002c015807d211a1b0c3a080e91d39012e0058d910842103c73c8e77000a02c201bc3ed0016079c1f783ed009e012c01b804d8196296201bc03707da14cc1e88011003601a4027853302de2f6c4e7912c8097002c12840378aa608f40078c5107c2006c0058015009e00dc2ef8063002a3a2201bc51d047a00cc009804b1c163d7c7ac82b91b9200dc0c180ce809708f401982f10f0e1c5c37084e680272e0c5d3879508863d1a007c3ef07c2002c00a804f001e07cc128815c801f012c00a853307a2004c00783ef00161b5c13085cd0ba2173c12880b68097013c29983d1002618cc81e40439d263a3c09a8df6805f006c6cc802f07c23a3428c80f7014d00f607c8208805300f46fa40278032113c4cb4019803203b44cc40198032009c06e4019803207a406180530085009e00c81e9002a022c063401980322d344f8834706962c5c451803880332d3451f8b61097a2f92005c04f0016008c00c80551d69006601380190a66002c011804f000e06bc2df80eb07c200a2013c01b0031002e02780190016012c01383ef03dd009e03080270016005c03d804b0af6090402d834f0426409c09281eb080201340d7836f12ca24dc02e896e80b701840d280190a663ad400581f3002e01ec1e8800f045210e402d40618032002c00b807b0a66012c36b83d1202e004404481ef2176441c02dc1af01d5002e00c8015001608c4025814f0e06018c077843907c603ec365824c80ab14cc00c404d8b1a02e2025c6570096016c0268019002a0ad42e7802300fa0f2a025c01900c2013402a804b002a008c0a9807100fa0bb2025c019002a002c025819f041a027c0a94055809a015400c405b809a00540a1404d802a006403d80610a66002c02d807300060132039c5cf0b9a03ac05b8817035d013600a800b003214cc03d805b009a17cc0a986d7010a04ec6d8405b8b321412026c015003201ec030800b0a66001c06c8c5107a2003c112822109fe140438181a500b634c411381050522199c2518e9d035a0132030c00300c200540058019139e167c03e843900e3005400c800b0a6603ac75a81ae80c3005400580190462052202ec39b06b1014e0459010809f0054005404d92aa113453340398fb22a145488a990da601345028a790f061dfc3b8877500722a52026c023153a0e4c18b8a5a807304a40a686d30d9e3dfc0648ca514d229f454b836714e500a627b85070b1605fa012c04d07da00941f9802907ce) (ReplayFast.packedGroup 4 0x6c0038e6b006600940378d511e7a0f840958f27038a1104402400780da00940378d5100020054035825101aa3ce2000c0091e42000470b80171ada00ac0118e6b0d46001a004c0171cd60fb46a8808f1e7a385c6b6803100121e1c38a871b0e2e1b7437586e1179e0242004ce6b0002385c18180078ca23d02000ce17002e35b478281571cd60bdc0128f3d011e04cc00080070e220024793818307c2005c6b68f2100da0164016401787e6385c1f78f21007e39ac013865f00da0aec032846f013a005c1678f32804f39ac79e80030456385c3af871d004e1e1a01ac3ef1e4100be1f98f3c804709c40368f2100b6008c016c71b0eba385c1dd8d8308de2ddc799402b9c2e39ac01184d7004f0bf47894023804a3cf200ac08d0092005200bc28d00ed004635e802a801f00bc03a4007847a0292002c04f006a01a4011804f00ae0014003800f002212e405a8dba8023013c02b807121b9003e00380050046013c02b802f00c600bc25a8dbb0076112c0264007804600bc003803d089e291a003c023009e015c0028069016a36ec01784c3004d0016011804f00ae00bc3198069001601e4002868f0d26003c0038301002e011c013802d015636cc6e080b308da00446dc4047889a005e011802f0016013c319868f000e01e4180800500d2))) (q (q (ReplayFast.packedGroup 3 0x22006c4230001002601b80011b82009432880d11b7a09442f080388007000c1f68001008600dc14a80dc800f0a04784400380ca00040018009084636ca001c003000e002602f86e8800f000c003846d000210a40c580411b71001e01b8001003216944e44003893600043098049000611cc0068119002206dc34f84131e52027400a80731e02091412480d28007000421289c905023c3a000c0031e82001c6b6800122da3c842048f2d00da017c0324003800e35b401780071ada000c11583e91e4e39ac0048f3307de3c848b8846d0d0500260038d6d0002000c11583e91e4e39ac022916f05ba264401a4007800e) (ReplayFast.packedGroup 2 0x1c5c370841b028e139a009c00b0012000420d80031c1e0bf478440118012002c000841b1e3d003601b805c8013002401080008013108c1f6801b0012145c1f083ef1b1e03446da8d21072e010c009400987da0072001c00b00060fbc036800b0029000e0058015050a002400182ff001a36c2004c0010846)) (q (ReplayFast.packedGroup 1 0x620d800700010016002800900d9001e027800e8007002c00080090126002c000841b001600040048003005200440098007001600042f08521040a) (ReplayFast.packedGroup 0 0x40128003000a036c006400580060942000c00500020fa41f783f3003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25188 : (runProg 6 (evenMask 217) (s25188,get4 s25188 0) p25188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h76 h82 h88 h94 h96 h100 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4064 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z887,(R Z5066 u106 106),Z887,Z887⟩,⟨(R Z1919 u102 102),(R Z6188 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2943 113),Z7058,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4292 u107 107),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1094,(R (R Z5261 u96 96) u106 106),Z1094,Z1094⟩,⟨(R Z2212 u44 44),(R (R Z6398 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3197,(R (R Z7247 u82 82) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R Z401 u104 104),(R Z4624 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1307,Z5531,Z1307,Z1307⟩,⟨(R u113 Z2531 113),Z6658,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3436,(R (R Z7508 u24 24) u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z660 79),(R Z4834 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,(R (R Z5976 u24 24) u88 88),Z1506,Z1506⟩,⟨(R u49 Z2706 49),Z6870,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3759,Z7758,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z964,Z5112,Z964,Z964⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z6230 u82 82),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u124 Z2995 124),Z7108,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z5320 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2349,Z6446,Z2349,Z2349⟩,⟨(R Z3229 u94 94),(R (R Z7293 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4684 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1366,(R Z5583 u112 112),Z1366,Z1366⟩,⟨(R u49 Z2547 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3501,(R (R Z7529 u24 24) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z715,(R Z4905 u76 76),Z715,Z715⟩,⟨Z1553,Z6026,Z1553,Z1553⟩,⟨(R u38 Z2767 38),(R (R Z6918 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4188,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,(R Z5177 u106 106),Z1004,Z1004⟩,⟨(R u40 (R u38 Z2033 38) 40),(R (R Z6296 u24 24) u88 88),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u124 Z3101 124),Z7169,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z285,Z4410,Z285,Z285⟩,⟨Z1264,(R Z5356 u106 106),Z1264,Z1264⟩,⟨(R u38 Z2365 38),(R Z6496 u94 94),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3259 127),Z7340,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4751,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1400,(R Z5704 u112 112),Z1400,Z1400⟩,⟨(R u113 Z2621 113),(R Z6752 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3585,(R (R Z7566 u24 24) u88 88),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4945 u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6070,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2805 u102 102),(R (R Z6958 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4236,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1057,Z5223,Z1057,Z1057⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R (R Z6358 u24 24) u88 88) u94 94),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u63 Z3140 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4470 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1290,(R Z5402 u106 106),Z1290,Z1290⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6570,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R (R Z7405 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z590 u44 44),Z4781,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1464,(R (R Z5847 u106 106) u112 112),Z1464,Z1464⟩,⟨(R u124 Z2678 124),(R (R Z6794 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3642,Z7665,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6132,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u40 Z2871 40),Z7012,(R u40 Z2871 40),(R u40 Z2871 40)⟩,(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4074 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,Z5074,Z922,Z922⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z6196 u82 82),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u113 Z2953 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4300 u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1112,(R Z5285 u106 106),Z1112,Z1112⟩,⟨Z2316,(R Z6408 u94 94),Z2316,Z2316⟩,⟨Z3203,(R Z7255 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4636 u112 112),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1324,(R Z5541 u96 96),Z1324,Z1324⟩,⟨(R u113 Z2535 113),Z6668,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z690,(R Z4856 u96 96),Z690,Z690⟩,⟨Z1510,Z5990,Z1510,Z1510⟩,⟨(R u113 Z2731 113),(R Z6884 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3764,Z7839,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z5134 u112 112),Z969,Z969⟩,⟨(R u38 Z1943 38),(R (R Z6240 u24 24) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u124 Z3006 124),Z7116,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z247,Z4358,Z247,Z247⟩,⟨Z1171,(R Z5329 u96 96),Z1171,Z1171⟩,⟨(R u38 Z2353 38),Z6456,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3247 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z471,Z4708,Z471,Z471⟩,⟨Z1376,(R Z5605 u96 96),Z1376,Z1376⟩,⟨(R u49 Z2551 49),Z6727,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3528,(R (R Z7542 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R Z721 u94 94),(R Z4921 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6036 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2781,Z6940,Z2781,Z2781⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4198,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5189 u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u40 Z2040 40),Z6314,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u124 (R u108 Z3109 108) 124),(R (R Z7177 u82 82) u94 94),(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R Z295 u102 102),Z4422,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1271,(R Z5365 u96 96),Z1271,Z1271⟩,⟨Z2384,(R Z6520 u94 94),Z2384,Z2384⟩,⟨(R u63 Z3266 63),Z7361,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z512,(R Z4757 u96 96),Z512,Z512⟩,⟨Z1408,(R Z5731 u96 96),Z1408,Z1408⟩,⟨(R u113 Z2633 113),(R Z6760 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R Z7633 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z750 79),(R Z4967 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6096,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),Z6973,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4244,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1071,Z5232,Z1071,Z1071⟩,⟨Z2142,(R (R Z6366 u24 24) u88 88),Z2142,Z2142⟩,⟨(R u127 Z3154 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4500 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1295,Z5416,Z1295,Z1295⟩,⟨(R u49 Z2511 49),Z6588,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,Z7424,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z620 15),(R Z4792 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,(R Z5870 u112 112),Z1490,Z1490⟩,⟨(R u124 Z2682 124),(R (R Z6802 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3697,Z7683,Z3697,Z3697⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5032 u76 76) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6140,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2896,Z7031,Z2896,Z2896⟩,(R Z4028 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4096 u76 76) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R Z5084 u112 112),Z941,Z941⟩,⟨(R u38 Z1929 38),(R Z6204 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2961,(R (R Z7089 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z200 1),Z4316,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5295 u106 106),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2329,Z6418,Z2329,Z2329⟩,⟨Z3214,(R Z7269 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4652 u106 106) u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1338 u82 82),Z5563,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2539 113),Z6698,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3465,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z696,Z4878,Z696,Z696⟩,⟨Z1514,Z6000,Z1514,Z1514⟩,⟨(R u113 Z2739 113),(R Z6905 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4146 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,(R (R Z5141 u96 96) u106 106),Z974,Z974⟩,⟨Z2015,Z6256,Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z7131,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z264,Z4372,Z264,Z264⟩,⟨(R Z1180 u88 88),(R Z5336 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2357 38),Z6464,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3251 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z480,(R Z4720 u112 112),Z480,Z480⟩,⟨Z1390,(R (R Z5656 u96 96) u106 106),Z1390,Z1390⟩,⟨(R u113 Z2572 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3542,(R (R Z7554 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4930 u76 76) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1627 u24 24),(R (R Z6048 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2792,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2792,Z2792⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4206,Z88,Z88⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5197 u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u40 Z2050 40),Z6334,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u124 (R u108 Z3113 108) 124),(R Z7186 u82 82),(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4448 u107 107),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1280,(R Z5370 u96 96),Z1280,Z1280⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6530 u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3273 63),Z7392,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4767,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u124 Z1424 124),(R (R Z5740 u96 96) u107 107),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2645,Z6767,Z2645,Z2645⟩,⟨Z3618,Z7646,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4980 u76 76) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6104 u82 82),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2841 127),Z6979,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3990⟩⟩,⟨⟨⟨Z146,Z4258,Z146,Z146⟩,⟨Z1076,(R Z5243 u112 112),Z1076,Z1076⟩,⟨Z2146,(R (R Z6378 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u127 Z3165 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4524 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1299,Z5509,Z1299,Z1299⟩,⟨(R u49 Z2517 49),Z6598,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3395,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z645 79),Z4813,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1496 u94 94),Z5954,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u124 (R u100 Z2687 100) 124),Z6821,(R u124 (R u100 Z2687 100) 124),(R u124 (R u100 Z2687 100) 124)⟩,⟨Z3719,(R Z7708 u94 94),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5039 u76 76) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1860 100),Z6168,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7040 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4108 u76 76) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,Z5103,Z951,Z951⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z6220 u82 82),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R Z2989 u60 60),(R (R Z7094 u24 24) u88 88),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u65 Z225 65),Z4338,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,(R Z5307 u112 112),Z1141,Z1141⟩,⟨Z2344,Z6436,Z2344,Z2344⟩,⟨(R Z3225 u94 94),(R Z7287 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4674 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R Z5571 u106 106),Z1343,Z1343⟩,⟨(R u49 Z2543 49),Z6710,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,(R (R Z7523 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z706,(R Z4886 u106 106),Z706,Z706⟩,⟨Z1518,Z6016,Z1518,Z1518⟩,⟨Z2750,(R Z6913 u82 82),Z2750,Z2750⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4174 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,Z5169,Z984,Z984⟩,⟨(R Z2027 u104 104),Z6280,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),Z7159,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z275,Z4401,Z275,Z275⟩,⟨Z1248,(R Z5345 u106 106),Z1248,Z1248⟩,⟨Z2361,Z6486,Z2361,Z2361⟩,⟨(R u127 Z3255 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z491,(R Z4737 u76 76),Z491,Z491⟩,⟨Z1395,(R (R Z5689 u106 106) u112 112),Z1395,Z1395⟩,⟨Z2594,Z6744,Z2594,Z2594⟩,⟨Z3572,(R (R Z7562 u24 24) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z742 79),(R Z4938 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1631 u24 24),Z6062,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2801,(R (R Z6953 u24 24) u88 88),Z2801,Z2801⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4226 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,(R Z5204 u112 112),Z1048,Z1048⟩,⟨Z2108,(R (R Z6350 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u124 Z3119 124),(R Z7201 u82 82),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4458,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1286,(R Z5393 u112 112),Z1286,Z1286⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6538,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z586,(R Z4773 u96 96),Z586,Z586⟩,⟨Z1447,(R Z5820 u106 106),Z1447,Z1447⟩,⟨(R Z2670 u36 36),(R (R Z6779 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3633,Z7654,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z761 15),(R Z4990 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1797 100),(R (R Z6116 u24 24) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2850 127),Z6993,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4000⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4270 u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1084,(R Z5251 u106 106),Z1084,Z1084⟩,⟨Z2156,(R (R Z6390 u24 24) u88 88),Z2156,Z2156⟩,⟨Z3186,(R Z7234 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4540 u96 96) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1303,(R Z5521 u96 96),Z1303,Z1303⟩,⟨(R u113 Z2527 113),Z6618,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R (R Z7502 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z656 79),(R Z4822 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1502,(R Z5964 u82 82),Z1502,Z1502⟩,⟨(R u124 Z2691 124),Z6842,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3739,Z7744,Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5059,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1874 38),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2920 49),(R Z7047 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4050 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4068 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z888,(R Z5069 u112 112),Z888,Z888⟩,⟨(R Z1920 u102 102),(R (R Z6190 u82 82) u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2946 113),Z7062,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u100 Z177 100),Z4294,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1095,(R (R Z5264 u96 96) u112 112),Z1095,Z1095⟩,⟨(R Z2214 u44 44),Z6402,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3199,(R Z7251 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4628 u107 107),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1308,(R (R Z5535 u96 96) u106 106),Z1308,Z1308⟩,⟨(R u113 Z2532 113),Z6660,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,(R (R Z7509 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z671,(R Z4851 u96 96),Z671,Z671⟩,⟨Z1507,Z5978,Z1507,Z1507⟩,⟨(R u49 Z2707 49),Z6873,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3760,Z7765,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4124,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z965,Z5114,Z965,Z965⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z6232 u82 82),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z2998,Z7109,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z237 65),Z4352,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1155,(R Z5323 u112 112),Z1155,Z1155⟩,⟨(R u38 Z2350 38),Z6448,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3233 63),(R Z7296 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4694 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R Z5594 u112 112),Z1369,Z1369⟩,⟨(R u49 Z2548 49),Z6719,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R (R Z7530 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4910 u76 76) u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6028,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2768,(R (R Z6932 u24 24) u88 88),Z2768,Z2768⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4190,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,(R Z5183 u112 112),Z1005,Z1005⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6298,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u124 (R u108 Z3105 108) 124),Z7171,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨Z287,Z4412,Z287,Z287⟩,⟨Z1265,(R Z5359 u112 112),Z1265,Z1265⟩,⟨(R u38 Z2366 38),(R Z6498 u94 94),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3260 127),(R Z7343 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4752,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1402,(R (R Z5725 u96 96) u106 106),Z1402,Z1402⟩,⟨(R u113 Z2622 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,(R Z7567 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4948 u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6078,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2806,Z6968,Z2806,Z2806⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4238 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1058,(R Z5224 u96 96),Z1058,Z1058⟩,⟨(R Z2134 u106 106),(R (R (R Z6359 u24 24) u88 88) u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3151 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4482,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1292,(R (R Z5404 u107 107) u112 112),Z1292,Z1292⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6572,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R (R Z7408 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z591 u44 44),Z4783,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1465,(R (R Z5849 u106 106) u112 112),Z1465,Z1465⟩,⟨(R u100 Z2679 100),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3644,Z7676,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5009 u76 76) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1847 100),Z6134,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u40 Z2876 40),Z7014,(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4076 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z934,Z5076,Z934,Z934⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z6198 u82 82),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u113 Z2955 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u100 Z186 100),Z4302,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5288 u112 112),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2318,Z6410,Z2318,Z2318⟩,⟨Z3208,(R Z7256 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z406,Z4638,Z406,Z406⟩,⟨Z1330,(R Z5559 u106 106),Z1330,Z1330⟩,⟨(R u113 Z2536 113),Z6670,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3458,Z3458⟩⟩,⟨⟨Z691,(R Z4858 u96 96),Z691,Z691⟩,⟨Z1511,Z5994,Z1511,Z1511⟩,⟨(R u113 Z2732 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3765,Z7841,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,Z5135,Z970,Z970⟩,⟨(R u38 Z1944 38),Z6244,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3009,Z7117,Z3009,Z3009⟩⟩,⟨⟨Z261,Z4360,Z261,Z261⟩,⟨(R Z1176 u88 88),Z5332,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2354,Z6458,Z2354,Z2354⟩,⟨(R u127 Z3248 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z472,(R Z4710 u112 112),Z472,Z472⟩,⟨Z1381,(R Z5607 u96 96),Z1381,Z1381⟩,⟨(R u113 Z2568 113),Z6728,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3536,(R (R Z7543 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R Z722 u94 94),(R Z4923 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6040,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2783,Z6943,Z2783,Z2783⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4200,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5194,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6316,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u124 Z3110 124),(R Z7180 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4426 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1273,(R (R Z5366 u96 96) u106 106),Z1273,Z1273⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6522 u94 94),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3267 63),Z7371,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4761 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1411,(R (R (R Z5734 u96 96) u106 106) u112 112),Z1411,Z1411⟩,⟨(R u113 Z2634 113),(R Z6761 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R Z7637 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4968 u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,Z6098,Z1712,Z1712⟩,⟨(R u127 Z2834 127),Z6974,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4250,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1072,Z5234,Z1072,Z1072⟩,⟨Z2143,(R (R Z6368 u24 24) u88 88),Z2143,Z2143⟩,⟨(R u127 Z3162 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4502,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1296,Z5419,Z1296,Z1296⟩,⟨(R u49 Z2514 49),Z6590,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,Z7428,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z621 15),(R Z4795 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,Z5890,Z1491,Z1491⟩,⟨(R u100 Z2683 100),(R (R Z6803 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3706,(R Z7689 u94 94),Z3706,Z3706⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5033 u76 76),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u100 Z1854 100),Z6158,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2906 u104 104),Z7033,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4098 u76 76) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z5085,Z948,Z948⟩,⟨(R u38 Z1930 38),(R Z6210 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2965,(R (R Z7091 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z211 1),Z4320,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5297 u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2330,Z6420,Z2330,Z2330⟩,⟨Z3217,(R Z7271 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4658 u106 106) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5567 u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2540 113),Z6700,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3467,Z3467⟩⟩,⟨⟨Z697,(R Z4879 u112 112),Z697,Z697⟩,⟨Z1515,Z6006,Z1515,Z1515⟩,⟨(R u113 Z2743 113),(R Z6907 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z978,(R (R Z5144 u96 96) u112 112),Z978,Z978⟩,⟨Z2019,Z6260,Z2019,Z2019⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7133,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u38 Z266 38),Z4374,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1181,Z5337,Z1181,Z1181⟩,⟨Z2358,Z6472,Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z481,(R Z4733 u76 76),Z481,Z481⟩,⟨Z1392,(R (R Z5659 u96 96) u112 112),Z1392,Z1392⟩,⟨(R u113 Z2573 113),(R Z6737 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3553,(R (R Z7555 u24 24) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4933 u76 76) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),Z6050,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2794,(R (R Z6949 u24 24) u88 88),Z2794,Z2794⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4208,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,Z5200,Z1023,Z1023⟩,⟨Z2084,Z6342,Z2084,Z2084⟩,⟨(R u124 (R u108 Z3114 108) 124),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨Z300,Z4450,Z300,Z300⟩,⟨Z1282,(R Z5372 u96 96),Z1282,Z1282⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6532 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3274 63),Z7395,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4768,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 Z1429 124),(R (R Z5747 u96 96) u112 112),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2647,Z6775,Z2647,Z2647⟩,⟨Z3619,Z7648,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4984 u76 76) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,Z6108,Z1765,Z1765⟩,⟨(R u127 Z2846 127),Z6980,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3992⟩⟩,⟨⟨⟨Z147,Z4262,Z147,Z147⟩,⟨Z1081,Z5244,Z1081,Z1081⟩,⟨Z2153,(R (R Z6380 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u127 Z3166 127),(R Z7226 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z349,(R (R Z4530 u96 96) u107 107),Z349,Z349⟩,⟨Z1300,(R Z5510 u96 96),Z1300,Z1300⟩,⟨(R u49 Z2524 49),Z6600,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,(R (R Z7491 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z646 79),Z4814,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1497 u94 94),Z5956,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u124 Z2688 124),Z6825,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3724,(R Z7719 u94 94),Z3724,Z3724⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5051 u76 76) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6172 u82 82),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7042 u82 82) u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4112 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z5104 u96 96),Z952,Z952⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z6222 u82 82),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2990,(R Z7096 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z226 65),Z4340,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,(R Z5309 u112 112),Z1142,Z1142⟩,⟨Z2345,Z6438,Z2345,Z2345⟩,⟨(R Z3226 u94 94),(R Z7289 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4676 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R Z5572 u107 107),Z1344,Z1344⟩,⟨(R u49 Z2544 49),Z6712,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,(R (R Z7525 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z708,(R Z4898 u112 112),Z708,Z708⟩,⟨Z1519,Z6018,Z1519,Z1519⟩,⟨Z2753,(R Z6914 u82 82),Z2753,Z2753⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4176 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,(R Z5173 u106 106),Z985,Z985⟩,⟨(R Z2028 u104 104),Z6288,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3062 127),Z7160,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z276,Z4402,Z276,Z276⟩,⟨Z1259,(R Z5348 u112 112),Z1259,Z1259⟩,⟨(R u38 Z2362 38),Z6488,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3256 127),(R Z7321 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z502,(R Z4743 u76 76),Z502,Z502⟩,⟨Z1396,(R Z5692 u106 106),Z1396,Z1396⟩,⟨(R u49 Z2597 49),Z6747,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R (R Z7563 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z743 79),(R Z4939 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6064,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2802 u102 102),(R (R Z6955 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4228 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1051,Z5205,Z1051,Z1051⟩,⟨Z2128,(R (R Z6354 u24 24) u88 88),Z2128,Z2128⟩,⟨Z3124,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z315 15),Z4460,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1287,Z5394,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6558,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R (R Z7401 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z587 u44 44),Z4776,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1452,(R Z5822 u106 106),Z1452,Z1452⟩,⟨(R (R Z2671 u36 36) u60 60),Z6780,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3637,Z7656,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4998 u76 76) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1798 100),Z6118,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2852 127),Z6997,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4002⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4282,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1085,(R Z5254 u112 112),Z1085,Z1085⟩,⟨(R Z2159 u44 44),(R (R Z6392 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3194,(R Z7235 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z380,(R Z4542 u96 96),Z380,Z380⟩,⟨Z1304,(R Z5525 u106 106),Z1304,Z1304⟩,⟨(R u113 Z2528 113),Z6622,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R (R Z7503 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),Z4823,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,Z5968,Z1503,Z1503⟩,⟨(R u100 Z2692 100),Z6847,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3741,Z7746,Z3741,Z3741⟩⟩,⟨⟨Z875,Z5061,Z875,Z875⟩,⟨(R u38 Z1879 38),(R Z6182 u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2921 49),(R Z7049 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4056 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4070 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z889,Z5070,Z889,Z889⟩,⟨(R Z1922 u102 102),(R (R Z6192 u82 82) u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2947 113),Z7067,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z179,Z4296,Z179,Z179⟩,⟨Z1096,(R Z5265 u96 96),Z1096,Z1096⟩,⟨Z2295,Z6404,Z2295,Z2295⟩,⟨Z3200,(R Z7253 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4632,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1317,(R (R Z5538 u96 96) u112 112),Z1317,Z1317⟩,⟨(R u113 Z2533 113),Z6662,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R (R Z7510 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z688,(R (R Z4852 u96 96) u106 106),Z688,Z688⟩,⟨Z1508,Z5982,Z1508,Z1508⟩,⟨(R u49 Z2719 49),Z6878,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3762,Z7766,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4126,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z966,(R Z5123 u112 112),Z966,Z966⟩,⟨(R u38 Z1941 38),Z6236,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u124 Z3002 124),Z7112,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4354 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,Z5327,Z1167,Z1167⟩,⟨Z2351,(R Z6450 u94 94),Z2351,Z2351⟩,⟨(R u63 Z3237 63),Z7299,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z455,(R Z4696 u112 112),Z455,Z455⟩,⟨Z1370,(R (R Z5601 u96 96) u106 106),Z1370,Z1370⟩,⟨(R u49 Z2549 49),(R Z6720 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3521,(R (R Z7535 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z719,(R (R Z4917 u76 76) u112 112),Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6030,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2769 38),Z6934,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4192,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,Z5186,Z1006,Z1006⟩,⟨(R u40 Z2038 40),Z6302,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u124 (R u108 Z3107 108) 124),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨Z290,Z4418,Z290,Z290⟩,⟨Z1267,Z5360,Z1267,Z1267⟩,⟨Z2367,(R Z6500 u94 94),Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R Z7349 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4754,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1405,(R (R Z5728 u96 96) u112 112),Z1405,Z1405⟩,⟨(R u113 Z2624 113),(R Z6754 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,Z7577,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z748 79),(R Z4949 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6090,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6971 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4240 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,(R Z5228 u106 106),Z1063,Z1063⟩,⟨(R Z2135 u107 107),(R (R Z6362 u24 24) u88 88),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3152 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4497 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1293,(R Z5412 u112 112),Z1293,Z1293⟩,⟨(R Z2477 u44 44),Z6578,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3325,(R (R Z7409 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z618,Z4785,Z618,Z618⟩,⟨Z1470,(R Z5851 u106 106),Z1470,Z1470⟩,⟨Z2680,(R (R Z6796 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3649,Z7677,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5011 u76 76) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1848 100),Z6136,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2881 u24 24),Z7023,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4078 u76 76) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R Z5077 u96 96),Z935,Z935⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z6200 u82 82),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u113 Z2956 113),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4310,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5289,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2319,Z6414,Z2319,Z2319⟩,⟨Z3209,(R Z7261 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z414 1),Z4640,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5561,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 Z2537 113),Z6672,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z694,(R Z4876 u106 106),Z694,Z694⟩,⟨Z1512,Z5996,Z1512,Z1512⟩,⟨(R u113 Z2733 113),Z6898,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3767⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,⟨Z972,Z5137,Z972,Z972⟩,⟨Z1977,Z6248,Z1977,Z1977⟩,⟨(R Z3016 u106 106),(R Z7124 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u38 Z262 38),Z4366,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1177 u88 88),(R Z5333 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2355,Z6460,Z2355,Z2355⟩,⟨(R u127 Z3249 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z475,(R Z4712 u112 112),Z475,Z475⟩,⟨Z1388,(R (R Z5639 u107 107) u112 112),Z1388,Z1388⟩,⟨(R u113 Z2569 113),Z6730,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3539,(R (R Z7544 u24 24) u88 88),Z3539,Z3539⟩⟩,⟨⟨(R Z723 u94 94),(R Z4924 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6042,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2788,Z6945,Z2788,Z2788⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4202,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5195,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6318,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u124 (R u108 Z3111 108) 124),(R Z7184 u82 82),(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R Z297 u102 102),Z4440,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1274,(R (R Z5367 u96 96) u107 107),Z1274,Z1274⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6526 u94 94),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3268 63),Z7375,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4764 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1420 u60 60),(R (R Z5735 u96 96) u106 106),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u113 Z2635 113),(R Z6762 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R Z7642 u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4975 u76 76) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1736 u36 36),Z6100,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2837 127),Z6976,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3984⟩⟩,⟨⟨⟨Z139,Z4252,Z139,Z139⟩,⟨Z1074,(R Z5236 u96 96),Z1074,Z1074⟩,⟨Z2144,(R (R Z6370 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u127 Z3163 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4510,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1297,(R Z5420 u96 96),Z1297,Z1297⟩,⟨(R u49 Z2515 49),Z6594,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,Z7433,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z622 15),Z4796,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1494 u94 94),Z5918,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u124 Z2684 124),(R (R Z6804 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3710,(R Z7693 u94 94),Z3710,Z3710⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5037 u76 76) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6162,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2907 u88 88),Z7035,(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R Z4034 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4100 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z949,Z5087,Z949,Z949⟩,⟨(R u38 Z1931 38),(R Z6212 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2984,(R (R Z7092 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z213 1),Z4322,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5300 u107 107),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2342,Z6426,Z2342,Z2342⟩,⟨Z3220,(R Z7279 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4660 u106 106) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5568 u106 106) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2541,Z6702,Z2541,Z2541⟩,⟨Z3488,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z702,Z4880,Z702,Z702⟩,⟨Z1516,Z6008,Z1516,Z1516⟩,⟨(R u113 Z2744 113),(R Z6908 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4170,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R Z5145 u96 96),Z979,Z979⟩,⟨(R Z2024 u104 104),Z6264,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7134,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4378 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1235,Z5339,Z1235,Z1235⟩,⟨(R u38 Z2359 38),Z6480,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3253 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z483,(R Z4734 u76 76),Z483,Z483⟩,⟨Z1393,(R Z5660 u96 96),Z1393,Z1393⟩,⟨(R u113 Z2575 113),Z6738,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3557,(R (R Z7556 u24 24) u88 88),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z732 15),(R Z4934 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,Z6054,Z1629,Z1629⟩,⟨Z2797,(R (R Z6950 u24 24) u88 88),Z2797,Z2797⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4210 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z5201 u106 106),Z1025,Z1025⟩,⟨Z2086,Z6344,Z2086,Z2086⟩,⟨(R u124 (R u108 Z3116 108) 124),(R Z7192 u82 82),(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u15 Z305 15),Z4452,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1283,(R Z5390 u106 106),Z1283,Z1283⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6534,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7398 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4770,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u124 Z1435 124),(R (R Z5749 u96 96) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6776,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3620,Z7650,Z3620,Z3620⟩⟩,⟨⟨Z758,(R (R Z4987 u76 76) u112 112),Z758,Z758⟩,⟨(R Z1788 u36 36),Z6110,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2847 127),Z6981,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3994⟩⟩,⟨⟨⟨Z158,Z4266,Z158,Z158⟩,⟨Z1082,Z5246,Z1082,Z1082⟩,⟨Z2154,(R (R Z6386 u24 24) u88 88),Z2154,Z2154⟩,⟨Z3175,(R (R Z7227 u82 82) u94 94),Z3175,Z3175⟩⟩,⟨⟨Z353,(R Z4534 u96 96),Z353,Z353⟩,⟨Z1301,(R Z5517 u112 112),Z1301,Z1301⟩,⟨(R u113 Z2525 113),Z6608,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R (R Z7497 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z647 79),(R Z4815 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,Z5958,Z1499,Z1499⟩,⟨(R u100 Z2689 100),Z6826,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3733,(R Z7727 u94 94),Z3733,Z3733⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5053 u76 76) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6174 u82 82),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7043 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4118 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,(R Z5108 u106 106),Z960,Z960⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z6226 u82 82),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R Z2991 u60 60),Z7106,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4344 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),Z5311,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2347,Z6442,Z2347,Z2347⟩,⟨(R Z3227 u94 94),(R Z7290 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4678 u107 107) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z5577 u112 112),Z1355,Z1355⟩,⟨(R u49 Z2545 49),Z6713,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,(R (R Z7527 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z710,(R Z4900 u112 112),Z710,Z710⟩,⟨Z1520,Z6022,Z1520,Z1520⟩,⟨(R u38 Z2756 38),(R Z6916 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4178,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R (R Z5174 u106 106) u112 112),Z986,Z986⟩,⟨Z2029,Z6292,Z2029,Z2029⟩,⟨(R u124 Z3099 124),Z7162,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z281,(R Z4406 u112 112),Z281,Z281⟩,⟨Z1260,Z5349,Z1260,Z1260⟩,⟨(R u38 Z2363 38),Z6490,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3257 127),Z7324,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4744 u76 76) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1397,(R (R Z5694 u107 107) u112 112),Z1397,Z1397⟩,⟨(R u49 Z2598 49),(R Z6748 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3577,(R (R Z7564 u24 24) u88 88),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4941 u76 76) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6066,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2803 u102 102),(R (R Z6956 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4232 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1052,Z5207,Z1052,Z1052⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R Z6355 u24 24) u88 88),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u63 Z3127 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4466,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1288,(R (R Z5399 u106 106) u112 112),Z1288,Z1288⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6566,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R (R Z7402 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z588 u44 44),(R Z4777 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1453,(R Z5832 u112 112),Z1453,Z1453⟩,⟨(R (R Z2672 u36 36) u60 60),Z6785,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3639,Z7658,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5004 u76 76) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1801 100),Z6124,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2855,Z6999,Z2855,Z2855⟩,Z4004⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4284,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1086,Z5255,Z1086,Z1086⟩,⟨Z2203,(R (R Z6394 u24 24) u88 88),Z2203,Z2203⟩,⟨Z3195,(R Z7237 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z390,(R Z4544 u96 96),Z390,Z390⟩,⟨Z1305,(R Z5528 u112 112),Z1305,Z1305⟩,⟨(R u113 Z2529 113),Z6626,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,(R (R Z7504 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z658 79),Z4825,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,Z5970,Z1504,Z1504⟩,⟨(R u124 (R u100 Z2693 100) 124),Z6857,(R u124 (R u100 Z2693 100) 124),(R u124 (R u100 Z2693 100) 124)⟩,⟨Z3756,Z7755,Z3756,Z3756⟩⟩,⟨⟨Z885,(R Z5062 u96 96),Z885,Z885⟩,⟨Z1912,(R Z6184 u82 82),Z1912,Z1912⟩,⟨(R u49 Z2932 49),(R Z7052 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4058 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4072 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5072,Z917,Z917⟩,⟨Z1923,(R Z6194 u82 82),Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4298 u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1102 u24 24),(R Z5267 u96 96),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2300,(R Z6406 u94 94),Z2300,Z2300⟩,⟨Z3201,(R Z7254 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4634 u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1318,(R Z5539 u96 96),Z1318,Z1318⟩,⟨(R u113 Z2534 113),Z6666,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R (R Z7511 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z689,(R (R Z4855 u96 96) u112 112),Z689,Z689⟩,⟨Z1509,(R Z5986 u94 94),Z1509,Z1509⟩,⟨(R u113 Z2727 113),Z6881,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3763,Z7767,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,(R Z5127 u96 96),Z967,Z967⟩,⟨(R u38 Z1942 38),(R (R Z6238 u24 24) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u124 Z3004 124),Z7115,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4356 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,Z5328,Z1168,Z1168⟩,⟨Z2352,(R Z6452 u94 94),Z2352,Z2352⟩,⟨(R u63 Z3241 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z459,Z4706,Z459,Z459⟩,⟨Z1375,(R (R Z5604 u96 96) u112 112),Z1375,Z1375⟩,⟨(R u49 Z2550 49),Z6722,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3522,(R (R Z7537 u24 24) u88 88),Z3522,Z3522⟩⟩,⟨⟨(R Z720 u94 94),(R Z4918 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2773 38),Z6936,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4196,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1016,(R Z5187 u112 112),Z1016,Z1016⟩,⟨(R u40 Z2039 40),(R Z6306 u94 94),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u124 Z3108 124),(R Z7176 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z294,Z4420,Z294,Z294⟩,⟨Z1268,Z5362,Z1268,Z1268⟩,⟨(R u38 Z2368 38),(R Z6512 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3263 127),Z7356,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4755,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1406,(R Z5729 u96 96),Z1406,Z1406⟩,⟨(R u113 Z2632 113),(R Z6756 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3602,(R Z7587 u94 94),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z749 79),(R Z4966 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6094,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),Z6972,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4242,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1070,(R Z5231 u112 112),Z1070,Z1070⟩,⟨Z2141,(R (R Z6364 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u127 Z3153 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4498 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1294,(R Z5414 u112 112),Z1294,Z1294⟩,⟨(R u49 Z2509 49),Z6580,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R (R Z7410 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z619 15),Z4791,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,(R Z5865 u112 112),Z1471,Z1471⟩,⟨(R u124 (R u100 Z2681 100) 124),(R (R Z6798 u24 24) u88 88),(R u124 (R u100 Z2681 100) 124),(R u124 (R u100 Z2681 100) 124)⟩,⟨Z3651,Z7682,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5029 u76 76) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6138,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2886,Z7024,Z2886,Z2886⟩,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4092 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R Z5081 u106 106),Z940,Z940⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z6202 u82 82),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u113 Z2958 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z194,Z4312,Z194,Z194⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5294 u106 106) u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2326,Z6416,Z2326,Z2326⟩,⟨Z3211,(R Z7266 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z415 1),Z4648,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5562 u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2538 113),Z6694,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3463,Z3463⟩⟩,⟨⟨Z695,(R Z4877 u107 107),Z695,Z695⟩,⟨Z1513,Z5998,Z1513,Z1513⟩,⟨(R u113 Z2738 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4142,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5140 u96 96),Z973,Z973⟩,⟨(R u40 Z1978 40),(R Z6252 u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3018,(R Z7127 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u38 Z263 38),Z4368,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1179 u88 88),(R Z5334 u107 107),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2356 38),Z6462,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3250 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z478,(R Z4718 u112 112),Z478,Z478⟩,⟨Z1389,(R Z5640 u107 107),Z1389,Z1389⟩,⟨(R u113 Z2570 113),(R Z6731 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3540,(R (R Z7553 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4926 u76 76) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6046 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2790,(R (R Z6947 u24 24) u88 88),Z2790,Z2790⟩,Z3854⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4204,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1021 u88 88),Z5196,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6326,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u124 Z3112 124),(R Z7185 u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4444 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1277,(R (R Z5369 u96 96) u112 112),Z1277,Z1277⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6528 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3272 63),Z7387,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4765,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1422,(R (R Z5737 u96 96) u106 106),Z1422,Z1422⟩,⟨(R u113 Z2636 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,Z7644,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z754 79),(R Z4976 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1754 100),(R Z6102 u82 82),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u127 Z2840 127),Z6978,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3986⟩⟩,⟨⟨⟨Z141,Z4254,Z141,Z141⟩,⟨Z1075,(R Z5240 u106 106),Z1075,Z1075⟩,⟨Z2145,(R (R Z6372 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u127 Z3164 127),(R Z7215 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4522 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1298,(R Z5461 u96 96),Z1298,Z1298⟩,⟨(R u49 Z2516 49),Z6596,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3372,(R (R Z7489 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z634 15),Z4798,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1495 u94 94),Z5943,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2686,(R (R Z6805 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3716,(R Z7701 u94 94),Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6164,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7039 u24 24) u82 82) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,(R Z4036 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4106 u76 76) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,Z5102,Z950,Z950⟩,⟨(R u38 Z1934 38),(R Z6218 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2986 u60 60),(R (R Z7093 u24 24) u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4326 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨Z2343,Z6434,Z2343,Z2343⟩,⟨Z3224,(R Z7282 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z440 65),(R Z4664 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z5569 u106 106),Z1341,Z1341⟩,⟨(R u49 Z2542 49),Z6706,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,(R (R Z7522 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z704,(R (R Z4885 u106 106) u112 112),Z704,Z704⟩,⟨Z1517,Z6014,Z1517,Z1517⟩,⟨(R u113 Z2745 113),(R Z6911 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4172,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z5147 u96 96),Z980,Z980⟩,⟨(R Z2025 u104 104),Z6272,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7136,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z268,Z4392,Z268,Z268⟩,⟨Z1236,(R Z5341 u96 96),Z1236,Z1236⟩,⟨Z2360,Z6482,Z2360,Z2360⟩,⟨(R u127 Z3254 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z484,(R Z4735 u76 76),Z484,Z484⟩,⟨Z1394,(R Z5662 u96 96),Z1394,Z1394⟩,⟨(R Z2593 u82 82),Z6742,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3559,(R (R Z7561 u24 24) u88 88),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z741 15),(R Z4936 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1630 u24 24),(R Z6060 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2800 u102 102),(R (R Z6951 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4224,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,Z5203,Z1046,Z1046⟩,⟨Z2089,Z6346,Z2089,Z2089⟩,⟨(R u124 (R u108 Z3117 108) 124),(R Z7196 u82 82),(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4456 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1285,(R Z5391 u107 107),Z1285,Z1285⟩,⟨Z2401,Z6536,Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z579,Z4771,Z579,Z579⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z5819 u106 106) u112 112),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R Z2669 u60 60),Z6777,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3632,Z7651,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z759 15),(R Z4988 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1789 u36 36),(R (R Z6114 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2849 127),(R Z6989 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3996⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4268,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1083,(R Z5247 u96 96),Z1083,Z1083⟩,⟨Z2155,(R (R Z6388 u24 24) u88 88),Z2155,Z2155⟩,⟨Z3177,(R Z7230 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4538 u96 96) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1302,Z5518,Z1302,Z1302⟩,⟨(R u113 Z2526 113),Z6616,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z648 79),(R Z4819 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1501,(R Z5962 u82 82),Z1501,Z1501⟩,⟨(R u124 (R u100 Z2690 100) 124),(R Z6835 u94 94),(R u124 (R u100 Z2690 100) 124),(R u124 (R u100 Z2690 100) 124)⟩,⟨Z3735,(R Z7729 u94 94),Z3735,Z3735⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5057,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1873 38),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2912,(R Z7045 u82 82),Z2912,Z2912⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4120 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R Z5111 u112 112),Z961,Z961⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z6228 u82 82),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u124 Z2992 124),(R Z7107 u94 94),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4348 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R Z5316 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2348,Z6444,Z2348,Z2348⟩,⟨(R Z3228 u94 94),(R Z7291 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4680 u107 107) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,(R Z5581 u112 112),Z1356,Z1356⟩,⟨(R u49 Z2546 49),(R Z6714 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R (R Z7528 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z712,Z4902,Z712,Z712⟩,⟨Z1525,Z6024,Z1525,Z1525⟩,⟨(R u38 Z2761 38),Z6917,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4186,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R Z5175 u106 106),Z990,Z990⟩,⟨(R u40 (R u38 Z2032 38) 40),(R (R Z6294 u24 24) u88 88),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u124 (R u108 Z3100 108) 124),Z7167,(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨Z284,(R Z4408 u112 112),Z284,Z284⟩,⟨Z1262,(R Z5352 u96 96),Z1262,Z1262⟩,⟨Z2364,(R Z6494 u94 94),Z2364,Z2364⟩,⟨(R u127 Z3258 127),(R Z7332 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4747 u76 76) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1399,(R Z5702 u112 112),Z1399,Z1399⟩,⟨(R u49 Z2610 49),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3578,(R (R Z7565 u24 24) u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z745 79),(R Z4944 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6068,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2804 u102 102),(R (R Z6957 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4234,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1053,Z5222,Z1053,Z1053⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6356 u24 24) u88 88),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 Z3128 63),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4468,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1289,(R Z5400 u106 106),Z1289,Z1289⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6568,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,(R (R Z7403 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z589 u44 44),(R Z4780 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1455,(R (R Z5843 u106 106) u112 112),Z1455,Z1455⟩,⟨(R (R Z2673 u36 36) u60 60),Z6789,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3641,Z7659,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1817 u107 107),(R Z6128 u94 94),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2859,Z7006,Z2859,Z2859⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨Z173,(R Z4288 u106 106),Z173,Z173⟩,⟨Z1093,Z5257,Z1093,Z1093⟩,⟨(R Z2211 u44 44),(R (R Z6396 u24 24) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3196,(R (R Z7244 u82 82) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R Z400 u88 88),(R Z4550 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1306,Z5529,Z1306,Z1306⟩,⟨(R u113 Z2530 113),Z6628,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,(R (R Z7506 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z659 79),(R Z4831 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1505,(R (R Z5974 u24 24) u88 88),Z1505,Z1505⟩,⟨Z2700,Z6860,Z2700,Z2700⟩,⟨Z3758,Z7756,Z3758,Z3758⟩⟩,⟨⟨Z886,Z5065,Z886,Z886⟩,⟨(R Z1918 u102 102),(R Z6186 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2940 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4060 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25188 ok25188)
