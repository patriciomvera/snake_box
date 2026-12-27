import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s17526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855301938875533361192) (lf 57349) (lf 57349)) (node (lf 96218878664843) (lf 1098955282677071880) (lf 96218878664843) (lf 96218878664843)) (lf 66528037642341) (lf 3342663)) (node (node (lf 3154255887) (lf 117660227125306) (lf 3154255887) (lf 3154255887)) (node (lf 16375906452) (lf 120955675049996) (lf 16375906452) (lf 16375906452)) (lf 7852679219) (lf 3391869)) (node (node (lf 87971199107220) (lf 134155384815624) (lf 87971199107220) (lf 87971199107220)) (node (lf 17181450430) (lf 11945869362) (lf 17181450430) (lf 17181450430)) (lf 68727329235005) (lf 85771570872336)) (node (node (lf 4362346521) (lf 1564776) (lf 4362346521) (lf 4362346521)) (node (lf 47834326425623) (lf 120952453726278) (lf 47834326425623) (lf 47834326425623)) (lf 3244301) (lf 8855301930079440338968))) (node (node (node (lf 1409392645) (lf 7084369473998944649260) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723179) (lf 1098968476816801800) (lf 59927477723179) (lf 59927477723179)) (lf 16040943787) (lf 3424599)) (node (node (lf 10035389081661512728584) (lf 9298239982621621616704) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772715033) (lf 9932685332) (lf 31339772715033) (lf 31339772715033)) (lf 139104933028083) (lf 819744752848519196)) (node (node (lf 8043618171440365453450) (lf 1004423672578670604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15772278987) (lf 13556596796) (lf 15772278987) (lf 15772278987)) (lf 1007735) (lf 105562780467216)) (node (node (lf 1351717) (lf 14965932088) (lf 1351717) (lf 1351717)) (lf 9224371956933029675210) (lf 3490077) (lf 9150341751067296202780))) (node (node (node (lf 9740061028098951421956) (lf 8855419034664868462636) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1433647) (lf 5369167880) (lf 1433647) (lf 1433647)) (lf 15906726061) (lf 3309923)) (node (node (lf 7748434236364146507923) (lf 119861129461846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260044443) (lf 11006509092) (lf 138001260044443) (lf 138001260044443)) (lf 16577781943) (lf 864785697394393132)) (node (node (lf 720662262378037388) (lf 122606552924196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129757137682572) (lf 129755928952906) (lf 129757137682572) (lf 129757137682572)) (lf 2023615) (lf 6862891440528599253016)) (node (node (lf 100617059360903) (lf 120952655151174) (lf 100617059360903) (lf 100617059360903)) (lf 138553297944732) (lf 3326251) (lf 9150449837458353291292))) (node (node (node (lf 9887580933094851559428) (lf 9298023804341949300790) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 990907372917112840) (lf 12282388627) (lf 12282388627)) (lf 16040943791) (lf 3457393)) (node (node (lf 5838921751) (lf 1826824) (lf 5838921751) (lf 5838921751)) (node (lf 11658900736126696767532) (lf 129753513033766) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 8389615675) (lf 1116998271643877440)) (node (node (lf 1564833) (lf 1826872) (lf 1564833) (lf 1564833)) (node (lf 63227757764691) (lf 134156257230956) (lf 63227757764691) (lf 63227757764691)) (lf 1157563659344281792) (lf 94568200896536)) (node (node (lf 31338833158153) (lf 1004423677276291154) (lf 31338833158153) (lf 31338833158153)) (lf 1990891) (lf 3391803) (lf 9150359772062875484200)))) (node (node (node (node (lf 90119) (lf 9150512894450206359592) (lf 90119) (lf 90119)) (node (lf 102816082649227) (lf 909808493555515400) (lf 102816082649227) (lf 102816082649227)) (lf 13282196222757368004648) (lf 3293515)) (node (node (lf 9731956875) (lf 9298239979323086733370) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508531) (lf 76969840934924) (lf 65424767508531) (lf 65424767508531)) (lf 16846332147) (lf 3383707)) (node (node (lf 6107144219) (lf 1004396184787566604) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 129754318340146) (lf 614467) (lf 614467)) (lf 114852675792889672121417788) (lf 7084306408210998558736)) (node (node (lf 12953329821) (lf 15838576735) (lf 12953329821) (lf 12953329821)) (node (lf 14430134423) (lf 120953259130960) (lf 14430134423) (lf 14430134423)) (lf 3440913) (lf 10201235480))) (node (node (node (lf 2617319431) (lf 102266124582956) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 458760) (lf 59926403915789) (lf 59926403915789)) (lf 1941613) (lf 3391835)) (node (node (lf 10738606222) (lf 117661569302606) (lf 10738606222) (lf 10738606222)) (node (lf 66524816023593) (lf 120956211920916) (lf 66524816023593) (lf 66524816023593)) (lf 138555110105330) (lf 1134996726765027356)) (node (node (lf 51129505521685) (lf 14966489108) (lf 51129505521685) (lf 51129505521685)) (node (lf 15772246155) (lf 852028) (lf 15772246155) (lf 15772246155)) (lf 115457138689183988937637950) (lf 8043708236831480463376)) (node (node (lf 11611218085) (lf 6375915580) (lf 11611218085) (lf 11611218085)) (lf 9224371956382669815962) (lf 3490079) (lf 7084369465202851627036))) (node (node (node (lf 5033517067) (lf 105564793733166) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 5369200648) (lf 131403384971431) (lf 131403384971431)) (lf 16980484269) (lf 3228009)) (node (node (lf 10182728842672787832836) (lf 131956025983066) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126004372998013082) (lf 90165322645540) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 70926621122617) (lf 11543273516)) (node (node (lf 990878240020267148) (lf 12819152934) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 100949364644900102929432590) (lf 852048) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8658067577) (lf 9297861658262689251352)) (node (node (lf 6715398561535624495238) (lf 134155384815686) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 778319) (lf 3359023) (lf 10469670940))) (node (node (node (lf 9887652997286160605188) (lf 117659958689846) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16308920467) (lf 120953259130888) (lf 16308920467) (lf 16308920467)) (lf 1974385) (lf 3195253)) (node (node (lf 12282159251) (lf 12818366472) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 909818391173873702) (lf 516151) (lf 516151)) (lf 16980599019) (lf 1335380)) (node (node (lf 1564827) (lf 1564742) (lf 1564827) (lf 1564827)) (node (lf 133605361377491) (lf 129749620326456) (lf 133605361377491) (lf 133605361377491)) (lf 3219847) (lf 6863008534118911098904)) (node (node (lf 11342758052) (lf 1099000919389798492) (lf 11342758052) (lf 11342758052)) (lf 7852597349) (lf 3350935) (lf 7084369471799921393704)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 11006148616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 7315742795) (lf 3244369)) (node (node (lf 13892706443) (lf 1116998268757901376) (lf 13892706443) (lf 13892706443)) (node (lf 855784546461073558) (lf 990868890010124300) (lf 855784546461073558) (lf 855784546461073558)) (lf 16846315699) (lf 3506559)) (node (node (lf 10537361547) (lf 1004400582834143244) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504384708614) (lf 13556596792) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9445872513900345131228) (lf 9150341744470226436112)) (node (node (lf 303139) (lf 16376389748) (lf 303139) (lf 303139)) (lf 2039961) (lf 3277077) (lf 131951596797976))) (node (node (node (lf 4765048839) (lf 8855301941074556616748) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125925) (lf 655368) (lf 130303739125925) (lf 130303739125925)) (lf 110016824881924623630630956) (lf 3293533)) (node (node (lf 3422724115) (lf 138552290541646) (lf 3422724115) (lf 3422724115)) (node (lf 11511308765289750265880) (lf 81367887446036) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 7986798679) (lf 981877088682983464)) (node (node (lf 51131384569869) (lf 122605479264276) (lf 51131384569869) (lf 51131384569869)) (node (lf 1941707) (lf 14093533254) (lf 1941707) (lf 1941707)) (lf 2105567) (lf 117657408552976)) (node (node (lf 56628003282983) (lf 122609640030268) (lf 56628003282983) (lf 56628003282983)) (lf 68725718605853) (lf 3227941) (lf 837755298235498524))) (node (node (node (lf 13624254603) (lf 136351119769646) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 6979895304) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7584211023) (lf 3178861)) (node (node (lf 10182981046451145187332) (lf 138554572243056) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723839311931) (lf 1098968476817162276) (lf 68723839311931) (lf 68723839311931)) (lf 13872496543863466164280) (lf 981884785264377910)) (node (node (lf 778273) (lf 122606955659306) (lf 778273) (lf 778273)) (node (lf 130856783569038) (lf 14093713490) (lf 130856783569038) (lf 130856783569038)) (lf 8658034753) (lf 756688305919426584)) (node (node (lf 8486322024707295297670) (lf 1062960575552520266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 843877) (lf 3522863) (lf 131951865233436))) (node (node (node (lf 11610988683) (lf 9298276005921082507318) (lf 11610988683) (lf 11610988683)) (node (lf 12013838485) (lf 666609714423037964) (lf 12013838485) (lf 12013838485)) (lf 13577380161132323209296) (lf 3375481)) (node (node (lf 14429905047) (lf 111057050353672) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 11409162282) (lf 1564855) (lf 1564855)) (lf 16846315707) (lf 16107462768)) (node (node (lf 1826967) (lf 655423) (lf 1826967) (lf 1826967)) (node (lf 133055538421906) (lf 6979977272) (lf 133055538421906) (lf 133055538421906)) (lf 3350935) (lf 9150404799263056248856)) (node (node (lf 1384612) (lf 738667307118723080) (lf 1384612) (lf 1384612)) (lf 7852564517) (lf 3473729) (lf 9150404808059149271080)))) (node (node (node (node (lf 89070240874630) (lf 138549740404776) (lf 89070240874630) (lf 89070240874630)) (node (lf 33538124898341) (lf 90165322481672) (lf 33538124898341) (lf 33538124898341)) (lf 7181262891) (lf 3277139)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 93468420816916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 68727597867093) (lf 10939924496)) (node (node (lf 14698111123) (lf 122604942311436) (lf 14698111123) (lf 14698111123)) (node (lf 12175328513094792527882) (lf 852024) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1139548161054703836) (lf 100065222246416)) (node (node (lf 1351843) (lf 1099000916571226162) (lf 1351843) (lf 1351843)) (lf 67626072694859) (lf 3424537) (lf 6715371533333206204444))) (node (node (node (lf 22541666230281) (lf 11543412780) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062944631225090188) (lf 15838576648) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 13429788193594314358828) (lf 3162467)) (node (node (lf 10403094675) (lf 16107044948) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 747687702123823140) (lf 32439015923739) (lf 32439015923739)) (lf 16712130743) (lf 1116985077504344104)) (node (node (lf 121506572230805) (lf 1004396186398179364) (lf 121506572230805) (lf 121506572230805)) (node (lf 1941725) (lf 16375513158) (lf 1941725) (lf 1941725)) (lf 2056415) (lf 131951059927056)) (node (node (lf 96218610196615) (lf 111057050353734) (lf 96218610196615) (lf 96218610196615)) (lf 16980353243) (lf 3162411) (lf 9297996768450533867548))) (node (node (node (lf 7453250302387237781643) (lf 864791189650931766) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289668611578869858322) (lf 115454224498696) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 16175194343) (lf 3309933)) (node (node (lf 85772108734610) (lf 122604941836296) (lf 85772108734610) (lf 85772108734610)) (node (lf 35738221912093) (lf 11140562982) (lf 35738221912093) (lf 35738221912093)) (lf 17249018101) (lf 12483584058)) (node (node (lf 86441664369572614215221262) (lf 1062972119015325738) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 184723389923344) (lf 129757136912476) (lf 184723389923344) (lf 184723389923344)) (lf 17249050817) (lf 9297915701458217795608)) (node (node (lf 57727112241189) (lf 122610311200848) (lf 57727112241189) (lf 57727112241189)) (lf 942187) (lf 3359031) (lf 9298275991627431346204))) (node (node (node (lf 11611119757) (lf 9150449853951027707962) (lf 11611119757) (lf 11611119757)) (node (lf 11946721428) (lf 9395732492) (lf 11946721428) (lf 11946721428)) (lf 17181843694) (lf 3539321)) (node (node (lf 10330320810210796666888) (lf 122609640030216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 96718788228421268288241696) (lf 134151828045866) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2072701) (lf 6862891436130552741904)) (node (node (lf 2214830105) (lf 14094426194) (lf 2214830105) (lf 2214830105)) (node (lf 64327135158293) (lf 5369282620) (lf 64327135158293) (lf 64327135158293)) (lf 3260681) (lf 8043618169236979400728)) (node (node (lf 58827831894059) (lf 909804095508938760) (lf 58827831894059) (lf 58827831894059)) (lf 6912794663) (lf 3162439) (lf 9150422822457658785832))))) (node (node (node (node (node (lf 90117) (lf 9150449844055423057960) (lf 90117) (lf 90117)) (node (lf 129204361732267) (lf 738671705165299720) (lf 129204361732267) (lf 129204361732267)) (lf 66528037642281) (lf 3162443)) (node (node (lf 5301739535) (lf 131953878499386) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 9396092940) (lf 1499191) (lf 1499191)) (lf 8255332435) (lf 3416479)) (node (node (lf 1269787) (lf 1004384090159480844) (lf 1269787) (lf 1269787)) (node (lf 140750441922720) (lf 11946033202) (lf 140750441922720) (lf 140750441922720)) (lf 68726792364093) (lf 9297861653864642740240)) (node (node (lf 4362346513) (lf 852063) (lf 4362346513) (lf 4362346513)) (node (lf 12618104422856248672278) (lf 134148203872326) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293453) (lf 9150449835259330035736))) (node (node (node (lf 2483134469) (lf 100067101294636) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 11140382728) (lf 59926403964941) (lf 59926403964941)) (lf 16846250155) (lf 3490135)) (node (node (lf 87970662170764) (lf 9298276011418640646208) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524279136297) (lf 111060607123476) (lf 66524279136297) (lf 66524279136297)) (lf 16712114419) (lf 837759151358033948)) (node (node (lf 1286173) (lf 1062972117002059788) (lf 1286173) (lf 1286173)) (node (lf 13893197963) (lf 655420) (lf 13893197963) (lf 13893197963)) (lf 1007711) (lf 9298023783451228373008)) (node (node (lf 88255274378863047984037892) (lf 122609640030264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8191345281055680184474) (lf 3522845) (lf 9297915703657241051164))) (node (node (node (lf 2885787659) (lf 131952938975276) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 115454224302088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16980517101) (lf 3342691)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 120957285662756) (lf 855786745484361882) (lf 855786745484361882)) (lf 16577650871) (lf 981879287706239020)) (node (node (lf 8117288054694580748428) (lf 122606553006116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1695823) (lf 134153975529546) (lf 1695823) (lf 1695823)) (lf 1958111) (lf 7084252369413516525592)) (node (node (lf 127005875364007) (lf 122610311200838) (lf 127005875364007) (lf 127005875364007)) (lf 1826911) (lf 3375405) (lf 9298023790048298139676))) (node (node (node (lf 9887652990688889487364) (lf 113261912113206) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308953267) (lf 115455700910088) (lf 16308953267) (lf 16308953267)) (lf 16040911055) (lf 3482023)) (node (node (lf 10268893331) (lf 105015306240008) (lf 10268893331) (lf 10268893331)) (node (lf 11658900734477227884572) (lf 134151559610406) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 8255332443) (lf 1135012670153392192)) (node (node (lf 1826977) (lf 1564732) (lf 1826977) (lf 1826977)) (node (lf 63228026216531) (lf 4698112056) (lf 63228026216531) (lf 63228026216531)) (lf 3162371) (lf 9150359763266782461976)) (node (node (lf 57728185999397) (lf 1062972121699680338) (lf 57728185999397) (lf 57728185999397)) (lf 1990819) (lf 3506491) (lf 95668786282536)))) (node (node (node (node (lf 155659) (lf 11274977320) (lf 155659) (lf 155659)) (node (lf 129205167022219) (lf 81369229328392) (lf 129205167022219) (lf 129205167022219)) (lf 13282196226605860044840) (lf 3490127)) (node (node (lf 9731956871) (lf 9298276008120105762874) (lf 9731956871) (lf 9731956871)) (node (lf 30239992635415) (lf 76971183112204) (lf 30239992635415) (lf 30239992635415)) (lf 16443662547) (lf 3408255)) (node (node (lf 3959644171) (lf 12818939916) (lf 3959644171) (lf 3959644171)) (node (lf 680003) (lf 134152364916786) (lf 680003) (lf 680003)) (lf 139105067245805) (lf 7600815242275805528080)) (node (node (lf 10805780625) (lf 15839518828) (lf 10805780625) (lf 10805780625)) (node (lf 1108007568553951382) (lf 1098999263142838352) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3490065) (lf 1134990677303263256))) (node (node (node (lf 4764803079) (lf 9150422824656682041388) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723149) (lf 491528) (lf 59927477723149) (lf 59927477723149)) (lf 68727060930667) (lf 3490139)) (node (node (lf 10738606220) (lf 119860592590926) (lf 10738606220) (lf 10738606220)) (node (lf 66524816023577) (lf 9932963860) (lf 66524816023577) (lf 66524816023577)) (lf 2023543) (lf 774711505823563816)) (node (node (lf 33537050976269) (lf 1004400583371014164) (lf 33537050976269) (lf 33537050976269)) (node (lf 129206509461643) (lf 15838576700) (lf 129206509461643) (lf 129206509461643)) (lf 2105595) (lf 113259361976336)) (node (node (lf 94569275629730) (lf 14965850172) (lf 94569275629730) (lf 94569275629730)) (lf 1810525) (lf 3522847) (lf 819740899725983772))) (node (node (node (lf 9597722763) (lf 11677630510) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 115454224334856) (lf 131403384971407) (lf 131403384971407)) (lf 1135039063399415980) (lf 3260777)) (node (node (lf 10182981046451145187346) (lf 136354072559706) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227823600260169882) (lf 90165322678308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 66528306077753) (lf 1080958479508570156)) (node (node (lf 990879889489035404) (lf 122606687141926) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 130856783569098) (lf 15838576720) (lf 130856783569098) (lf 130856783569098)) (lf 8658067569) (lf 6346436649659320827928)) (node (node (lf 8486322024707362447522) (lf 122609103142986) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1827035) (lf 3408175) (lf 1134992876326518812))) (node (node (node (lf 9731940491) (lf 119858981978166) (lf 9731940491) (lf 9731940491)) (node (lf 133602945163411) (lf 1098999263142838280) (lf 133602945163411) (lf 133602945163411)) (lf 62129722695761) (lf 3277173)) (node (node (lf 14429642899) (lf 6375915528) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 8707854085975643488294) (lf 516143) (lf 516143)) (lf 16980599003) (lf 688195)) (node (node (lf 1826971) (lf 1826886) (lf 1826971) (lf 1826971)) (node (lf 133055538446547) (lf 120952453644344) (lf 133055538446547) (lf 133055538446547)) (lf 3227907) (lf 7084369463003828371480)) (node (node (lf 11342758052) (lf 129755190755432) (lf 11342758052) (lf 11342758052)) (lf 7047258149) (lf 3375425) (lf 819747496795750440)))) (node (node (node (node (lf 1204363) (lf 119858042454056) (lf 1204363) (lf 1204363)) (node (lf 8633913990596238000266) (lf 90163711868936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 7315742763) (lf 3260753)) (node (node (lf 11745222791) (lf 1135012667535818816) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161190) (lf 76972793921548) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16309182643) (lf 3539327)) (node (node (lf 12550643867) (lf 122604942196748) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 655416) (lf 1663051) (lf 1663051)) (lf 1153060609606975724) (lf 9297915697060171284496)) (node (node (lf 319523) (lf 122607492448306) (lf 319523) (lf 319523)) (lf 16644751512) (lf 3293461) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 9150449846254446313516) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 14093533192) (lf 130303739076749) (lf 130303739076749)) (lf 13429734148749317144620) (lf 3342685)) (node (node (lf 5570207763) (lf 14362001492) (lf 5570207763) (lf 5570207763)) (node (lf 11511308769138242289688) (lf 990873288056438804) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 7986667575) (lf 11274616867)) (node (node (lf 85837127663781805736280084) (lf 1004418175557320724) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663117) (lf 14764703814) (lf 1663117) (lf 1663117)) (lf 2105535) (lf 8855401004873196158992)) (node (node (lf 30239724199943) (lf 122610311200828) (lf 30239724199943) (lf 30239724199943)) (lf 68725718556701) (lf 3260709) (lf 102265050841116))) (node (node (node (lf 11476787339) (lf 7084387493895012302902) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 945866977925742600) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7584210991) (lf 3195245)) (node (node (lf 10268876947) (lf 138555109113976) (lf 10268876947) (lf 10268876947)) (node (lf 33539064438813) (lf 990882084955062308) (lf 33539064438813) (lf 33539064438813)) (lf 13872528070710259417144) (lf 12215148598)) (node (node (lf 221207) (lf 1004418177033715754) (lf 221207) (lf 221207)) (node (lf 1071978770998050958) (lf 129756465823826) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8657969217) (lf 92369177608216)) (node (node (lf 1384489) (lf 1062972121162809418) (lf 1384489) (lf 1384489)) (lf 876645) (lf 3162419) (lf 136349911810076))) (node (node (node (lf 95118293082253) (lf 864793388674187322) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443138213) (lf 90169349013516) (lf 16443138213) (lf 16443138213)) (lf 140753663541484) (lf 3424633)) (node (node (lf 1253401) (lf 122609103093768) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 120957688315946) (lf 1564847) (lf 1564847)) (lf 16846250203) (lf 16912769148)) (node (node (lf 1564815) (lf 1564752) (lf 1564815) (lf 1564815)) (node (lf 1089990970954113170) (lf 120953259130936) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3178761) (lf 9297978751853001097240)) (node (node (lf 1400875) (lf 9395339272) (lf 1400875) (lf 1400875)) (lf 1892455) (lf 3506497) (lf 9297978760649094119464)))) (node (node (node (node (lf 872488965) (lf 9150666016837537234984) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 945846087204503560) (lf 24741897609229) (lf 24741897609229)) (lf 16040960235) (lf 3391829)) (node (node (lf 9346855575561) (lf 136352327729216) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558569) (lf 97866467393556) (lf 35737953558569) (lf 35737953558569)) (lf 13724936103172250681444) (lf 864780748853870616)) (node (node (lf 12550627467) (lf 1004413776973873164) (lf 12550627467) (lf 12550627467)) (node (lf 12175328519691862294538) (lf 15838576696) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1153060609204256988) (lf 9150404794865009737744)) (node (node (lf 1368227) (lf 14965768248) (lf 1368227) (lf 1368227)) (lf 104576584825608357357961242) (lf 3490073) (lf 6862945485923151052828))) (node (node (node (lf 9740061023700435124228) (lf 117659287601196) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129753983303820) (lf 16375513096) (lf 129753983303820) (lf 129753983303820)) (lf 16175177963) (lf 3195235)) (node (node (lf 12013707411) (lf 16643981396) (lf 12013707411) (lf 12013707411)) (node (lf 67623924949035) (lf 93469494558756) (lf 67623924949035) (lf 67623924949035)) (lf 16577880279) (lf 1134999476013858856)) (node (node (lf 88521223348365) (lf 12819136548) (lf 88521223348365) (lf 88521223348365)) (node (lf 1810573) (lf 13556645962) (lf 1810573) (lf 1810573)) (lf 2056383) (lf 136349106503696)) (node (node (lf 127005338443943) (lf 122609103093830) (lf 127005338443943) (lf 127005338443943)) (lf 14832853149) (lf 3244331) (lf 864776895999770652))) (node (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (node (lf 11289920813158002606098) (lf 120952453726216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16175194319) (lf 3342701)) (node (node (lf 1237015) (lf 122605478772744) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 11140726822) (lf 68723839311917) (lf 68723839311917)) (lf 140754200477940) (lf 1135009371618508858)) (node (node (lf 1319067) (lf 1099000916034355242) (lf 1319067) (lf 1319067)) (node (lf 1513271052884099088) (lf 134155183489116) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 17249018097) (lf 6862963498122637312024)) (node (node (lf 31338833174537) (lf 129755190755408) (lf 31338833174537) (lf 31338833174537)) (lf 106994141370981130044981282) (lf 3277113) (lf 6715389554328785485864))) (node (node (node (lf 774704907479523466) (lf 9298023806540972556346) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16376021156) (lf 9395814412) (lf 16376021156) (lf 16376021156)) (lf 17181843692) (lf 3187075)) (node (node (lf 10330428900450345598996) (lf 120952453586952) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705601568) (lf 909820588183748650) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 68727732019261) (lf 7084252365015470014480)) (node (node (lf 2214830097) (lf 14966997074) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045589) (lf 6979977276) (lf 64327672045589) (lf 64327672045589)) (lf 3293449) (lf 9297996766251510611992)) (node (node (lf 90068884478223274941366282) (lf 76971182751752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16040911015) (lf 3211591) (lf 9297996775047603634216))))) (node (node (node (node (node (lf 155653) (lf 9298023796645367906344) (lf 155653) (lf 155653)) (node (lf 102815948431499) (lf 9932275720) (lf 102815948431499) (lf 102815948431499)) (lf 13282196226605860044900) (lf 3195211)) (node (node (lf 5301723147) (lf 136351925076026) (lf 5301723147) (lf 5301723147)) (node (lf 31339772796967) (lf 129751768203276) (lf 31339772796967) (lf 31339772796967)) (lf 7718199347) (lf 3539325)) (node (node (lf 1946378251) (lf 1004392886252634124) (lf 1946378251) (lf 1946378251)) (node (lf 140750441922720) (lf 120958225186866) (lf 140750441922720) (lf 140750441922720)) (lf 114852675792889672658419772) (lf 6715371526736136437776)) (node (node (lf 10805813401) (lf 1826920) (lf 10805813401) (lf 10805813401)) (node (lf 12618104422856248573974) (lf 990907372917112912) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326221) (lf 9298023787849274884120))) (node (node (node (lf 2483200005) (lf 9150404810258172526636) (lf 2483200005) (lf 2483200005)) (node (lf 33538124849165) (lf 11408850952) (lf 33538124849165) (lf 33538124849165)) (lf 15772246187) (lf 3539287)) (node (node (lf 87970662170764) (lf 981897974504915022) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524279136281) (lf 9932767252) (lf 66524279136281) (lf 66524279136281)) (lf 16980549875) (lf 864780749122306076)) (node (node (lf 15944730714125) (lf 1099000914021089292) (lf 15944730714125) (lf 15944730714125)) (node (lf 15772377291) (lf 14093533244) (lf 15772377291) (lf 15772377291)) (lf 974959) (lf 927820693713305616)) (node (node (lf 10773348921001831055364) (lf 122610311200824) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 9224371956933029675162) (lf 3359007) (lf 94568469331996))) (node (node (node (lf 5033271307) (lf 136350985551916) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 120952453529608) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 139104396091565) (lf 3178857)) (node (node (lf 15944596496403) (lf 136353804124246) (lf 15944596496403) (lf 15944596496403)) (node (lf 1126004372998078634) (lf 11006705700) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2039929) (lf 11543085091)) (node (node (lf 990879889489084564) (lf 105014367158308) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535523139655) (lf 14093533264) (lf 44535523139655) (lf 44535523139655)) (lf 1958079) (lf 85772107743256)) (node (node (lf 127005338427527) (lf 129755190755398) (lf 127005338427527) (lf 127005338427527)) (lf 778331) (lf 3391789) (lf 113260167282716))) (node (node (node (lf 9887652997286160605194) (lf 12214501430) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12550824083) (lf 1062964968028782600) (lf 12550824083) (lf 12550824083)) (lf 16040911023) (lf 3539313)) (node (node (lf 10268893319) (lf 12818284552) (lf 10268893319) (lf 10268893319)) (node (lf 532543) (lf 990883183661121574) (lf 532543) (lf 532543)) (lf 8255135803) (lf 13825761358)) (node (node (lf 1269911) (lf 778300) (lf 1269911) (lf 1269911)) (node (lf 102158438002440724053245970) (lf 111055640952888) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3187075) (lf 9297933715856727310360)) (node (node (lf 57727112224777) (lf 1099000918718709842) (lf 57727112224777) (lf 57727112224777)) (lf 133056612319394) (lf 3277117) (lf 9150368779262130241576)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116985074618368040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 945837291111350280) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 13282196226605860028456) (lf 3178833)) (node (node (lf 11745239183) (lf 113262583201856) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258023) (lf 990868890009927692) (lf 65424633258023) (lf 65424633258023)) (lf 16443662515) (lf 3441023)) (node (node (lf 6107389979) (lf 9396019212) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 491576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 141304224719085) (lf 756683907872915472)) (node (node (lf 12953329817) (lf 16376127604) (lf 12953329817) (lf 12953329817)) (node (lf 2040023) (lf 134148204068944) (lf 2040023) (lf 2040023)) (lf 3178773) (lf 119856968712216))) (node (node (node (lf 4764852231) (lf 9297996777246626889772) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 573448) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 68727060930605) (lf 3539291)) (node (node (lf 1204243) (lf 8855419053356566134862) (lf 1204243) (lf 1204243)) (node (lf 66524279021593) (lf 129752305074196) (lf 66524279021593) (lf 66524279021593)) (lf 8121147479) (lf 837761900606865448)) (node (node (lf 51129237020685) (lf 122605479182356) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053962173398212746) (lf 16375513148) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2105591) (lf 9664364560)) (node (node (lf 1368103) (lf 122609103093820) (lf 1368103) (lf 1368103)) (lf 68725718605909) (lf 3178789) (lf 9150404801462079504412))) (node (node (node (lf 10403029131) (lf 117659421818926) (lf 10403029131) (lf 10403029131)) (node (lf 855780147877691534) (lf 111055641034760) (lf 855780147877691534) (lf 855780147877691534)) (lf 7584211051) (lf 3309929)) (node (node (lf 10182981044251920580612) (lf 138553095848026) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738222026797) (lf 945846087204864036) (lf 35738222026797) (lf 35738222026797)) (lf 13872528070710259515496) (lf 11678277678)) (node (node (lf 270363) (lf 12819185706) (lf 270363) (lf 270363)) (node (lf 122059683872910) (lf 16375513168) (lf 122059683872910) (lf 122059683872910)) (lf 8658067521) (lf 6715371531134182948888)) (node (node (lf 8486285992611741450374) (lf 1004418179181199434) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1827031) (lf 3440943) (lf 117658213859356))) (node (node (node (lf 95118293049483) (lf 131953610063926) (lf 95118293049483) (lf 95118293049483)) (node (lf 133603213598867) (lf 6051198665889813790732) (lf 133603213598867) (lf 133603213598867)) (lf 70926084186193) (lf 3309941)) (node (node (lf 12282159239) (lf 14965850120) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 11408965674) (lf 1581247) (lf 1581247)) (lf 16980598971) (lf 14362632278)) (node (node (lf 1237135) (lf 13557555274) (lf 1237135) (lf 1237135)) (node (lf 119861130453138) (lf 990902974870536248) (lf 119861130453138) (lf 119861130453138)) (lf 3285391) (lf 819738700702728216)) (node (node (lf 11342758052) (lf 1099008066416705644) (lf 11342758052) (lf 11342758052)) (lf 7852630117) (lf 3408193) (lf 100066832859176)))) (node (node (node (node (lf 1335435) (lf 131952670539816) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 90164651393032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7449960523) (lf 3162451)) (node (node (lf 13892706439) (lf 117660629778496) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974220161174) (lf 1098955282677628940) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 9224480056519836713138) (lf 774708755769425936)) (node (node (lf 14698127515) (lf 122604942229516) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519692063694914) (lf 14093533240) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1153060609606975708) (lf 94567664025616)) (node (node (lf 352291) (lf 1004418177570586674) (lf 352291) (lf 352291)) (lf 1794139) (lf 3375385) (lf 138548666662936))) (node (node (node (lf 11208417415) (lf 9298023798844391161900) (lf 11208417415) (lf 11208417415)) (node (lf 95119165653132) (lf 14764703752) (lf 95119165653132) (lf 95119165653132)) (lf 13429788193594314407980) (lf 3318163)) (node (node (lf 5570453523) (lf 14630469716) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 990873288056635412) (lf 1531963) (lf 1531963)) (lf 16712130803) (lf 11275624488)) (node (node (lf 85837127663781805736280076) (lf 1004423673115541524) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14832722061) (lf 852038) (lf 14832722061) (lf 14832722061)) (lf 2056439) (lf 119856431841296)) (node (node (lf 56628540203047) (lf 129757338239036) (lf 56628540203047) (lf 56628540203047)) (lf 1567303803656110108) (lf 3309861) (lf 8855274910680699322396))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 990902974870536200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7449927759) (lf 3244397)) (node (node (lf 10537312403) (lf 14965850175) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860077) (lf 765703200144965670) (lf 68723570860077) (lf 68723570860077)) (lf 13872528070710125199416) (lf 1135007172595253302)) (node (node (lf 221199) (lf 1004423674591936554) (lf 221199) (lf 221199)) (node (lf 62127843434513) (lf 134154512400466) (lf 62127843434513) (lf 62127843434513)) (lf 17249050873) (lf 8855193843688383250456)) (node (node (lf 31338833174565) (lf 1099000918181838922) (lf 31338833174565) (lf 31338833174565)) (lf 876647) (lf 3227955) (lf 138548935098396))) (node (node (node (lf 10537279629) (lf 105565599039546) (lf 10537279629) (lf 10537279629)) (node (lf 16443138197) (lf 93467883945996) (lf 16443138197) (lf 16443138197)) (lf 140753663541484) (lf 3449251)) (node (node (lf 31337759285257) (lf 12818448392) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 11409358890) (lf 1581121) (lf 1581121)) (lf 16846250171) (lf 83572547584016)) (node (node (lf 1826959) (lf 778320) (lf 1826959) (lf 1826959)) (node (lf 64327672045651) (lf 1062970465587003448) (lf 64327672045651) (lf 64327672045651)) (lf 3211529) (lf 7084387477402337886232)) (node (node (lf 32438747504683) (lf 76969572139016) (lf 32438747504683) (lf 32438747504683)) (lf 7047274567) (lf 3522881) (lf 7084387486198430908456)))) (node (node (node (node (lf 1409359877) (lf 9298275998224501112872) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 990882084149297160) (lf 59926403964965) (lf 59926403964965)) (lf 16846266603) (lf 3359063)) (node (node (lf 44531361882121) (lf 138551351017536) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558553) (lf 9932570644) (lf 35737953558553) (lf 35737953558553)) (lf 13724918087124272316500) (lf 756694358065217564)) (node (node (lf 14698111115) (lf 122604942393356) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385788735498) (lf 16375513144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1056887) (lf 7084387473004291375120)) (node (node (lf 1400995) (lf 14965850168) (lf 1400995) (lf 1400995)) (lf 104576584825608357357895706) (lf 3375389) (lf 7084306414808068325404))) (node (node (node (lf 9740061028098481635332) (lf 8855401020266358947884) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062944631225090188) (lf 4698079240) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 132507057873069) (lf 3228003)) (node (node (lf 14161191059) (lf 16912449620) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 11006312484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16577880247) (lf 819749701120606252)) (node (node (lf 121506840682645) (lf 14966620196) (lf 121506840682645) (lf 121506840682645)) (node (lf 1941645) (lf 120959835799626) (lf 1941645) (lf 1941645)) (lf 2023663) (lf 138548129792016)) (node (node (lf 100616656707719) (lf 14965932102) (lf 100616656707719) (lf 100616656707719)) (lf 139103053766813) (lf 3260715) (lf 105563585773596))) (node (node (node (lf 15944059559941) (lf 8855301946572114755638) (lf 15944059559941) (lf 15944059559941)) (node (lf 11289920815357025861650) (lf 6979977224) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 16175194287) (lf 3285391)) (node (node (lf 3691192343) (lf 122606552645640) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311901) (lf 120957419880486) (lf 68723839311901) (lf 68723839311901)) (lf 2056315) (lf 981890282822516800)) (node (node (lf 1319063) (lf 12819251250) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 15838576744) (lf 1728595) (lf 1728595)) (lf 17249018049) (lf 7084324427007554584600)) (node (node (lf 57728185999399) (lf 129757338239056) (lf 57728185999399) (lf 57728185999399)) (lf 1925351) (lf 3326265) (lf 7084324435803647606824))) (node (node (node (lf 1171471) (lf 12482936890) (lf 1171471) (lf 1171471)) (node (lf 16376021140) (lf 111060070252556) (lf 16376021140) (lf 16376021140)) (lf 1990771) (lf 3219847)) (node (node (lf 10268893333) (lf 122610311200776) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705568800) (lf 990885382684377130) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 68727329366109) (lf 7600761199080276983824)) (node (node (lf 4362346525) (lf 14765514844) (lf 4362346525) (lf 4362346525)) (node (lf 1531287651155091538) (lf 1098999263142838332) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3326217) (lf 8043645190834743672856)) (node (node (lf 90068884532266470469812234) (lf 945832893064773640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 16577781927) (lf 3227975) (lf 864783493069537320))))) (node (node (node (node (node (lf 548869) (lf 113260972589096) (lf 548869) (lf 548869)) (node (lf 129205167038635) (lf 81368558239752) (lf 129205167038635) (lf 129205167038635)) (lf 13282160193960349040680) (lf 3244363)) (node (node (lf 5301723143) (lf 138550948364346) (lf 5301723143) (lf 5301723143)) (node (lf 31339772796951) (lf 134149814779916) (lf 31339772796951) (lf 31339772796951)) (lf 16577896691) (lf 3359103)) (node (node (lf 3959660571) (lf 860280996711710732) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 11946229810) (lf 581699) (lf 581699)) (lf 114852675792889672658288700) (lf 6862945479326081286160)) (node (node (lf 10805813393) (lf 15839256684) (lf 10805813393) (lf 10805813393)) (node (lf 16577650899) (lf 115455700910160) (lf 16577650899) (lf 16577650899)) (lf 3375377) (lf 113259898847256))) (node (node (node (lf 1105927) (lf 7084387488397454164012) (lf 1105927) (lf 1105927)) (node (lf 59927477723173) (lf 11945787400) (lf 59927477723173) (lf 59927477723173)) (lf 9224444023324234301610) (lf 3359067)) (node (node (lf 9731948684) (lf 13825114190) (lf 9731948684) (lf 9731948684)) (node (lf 35737953443865) (lf 115458653700116) (lf 35737953443865) (lf 35737953443865)) (lf 16980582645) (lf 10940022812)) (node (node (lf 18143888187405) (lf 12819005460) (lf 18143888187405) (lf 18143888187405)) (node (lf 14698504331) (lf 14764703804) (lf 14698504331) (lf 14698504331)) (lf 974943) (lf 7896134284241535614992)) (node (node (lf 10773348923200854310916) (lf 12818645048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 9224371956933029609626) (lf 3473695) (lf 9150359765465805717532))) (node (node (node (lf 5033287691) (lf 138550008840236) (lf 5033287691) (lf 5033287691)) (node (lf 96218744414351) (lf 6979780616) (lf 96218744414351) (lf 96218744414351)) (lf 16175177901) (lf 3211625)) (node (node (lf 46731190542357) (lf 138552827412566) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078618) (lf 129753378816036) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 66528440393785) (lf 11544059948)) (node (node (lf 990879889489084556) (lf 1062972118612672548) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 100949364644900102929465358) (lf 14764703824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9445859000902036996286) (lf 9150287705672744402968)) (node (node (lf 127005875298439) (lf 129757338239046) (lf 127005875298439) (lf 127005875298439)) (lf 778327) (lf 3457325) (lf 981870486714220572))) (node (node (node (lf 9887652997285959254020) (lf 1116992771199762486) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308986035) (lf 1098993765584617480) (lf 16308986035) (lf 16308986035)) (lf 16040714415) (lf 3178869)) (node (node (lf 12282175639) (lf 14965768200) (lf 12282175639) (lf 12282175639)) (node (lf 516155) (lf 1062940778772791334) (lf 516155) (lf 516155)) (lf 16980599027) (lf 688163)) (node (node (lf 1269903) (lf 1826876) (lf 1269903) (lf 1269903)) (node (lf 102158438020455122562727954) (lf 120952453562424) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3195139) (lf 95667712540696)) (node (node (lf 57728185999369) (lf 1062972122370768988) (lf 57728185999369) (lf 57728185999369)) (lf 7315726437) (lf 3326269) (lf 6863008542915004121128)))) (node (node (node (node (lf 1138823) (lf 1134999473396285480) (lf 1138823) (lf 1138823)) (node (lf 8633913991695816810658) (lf 990873288056143880) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 8255283307) (lf 3211601)) (node (node (lf 11745222795) (lf 12885590080) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 1062926485121630220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16846315731) (lf 3473791)) (node (node (lf 10537361555) (lf 14966423564) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106338197510) (lf 573496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139104664527069) (lf 92368640737296)) (node (node (lf 12953329809) (lf 16375513183) (lf 12953329809) (lf 12953329809)) (lf 1761433) (lf 3195157) (lf 9298140881439586730008))) (node (node (node (lf 4764917767) (lf 105564659515436) (lf 4764917767) (lf 4764917767)) (node (lf 95119232770189) (lf 13556596744) (lf 95119232770189) (lf 95119232770189)) (lf 13429788193594314408036) (lf 3277149)) (node (node (lf 1812111379) (lf 136353267253326) (lf 1812111379) (lf 1812111379)) (node (lf 11511056563710617518104) (lf 134150351650836) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 8121147447) (lf 864783498371137576)) (node (node (lf 51131384569877) (lf 1004413777510744084) (lf 51131384569877) (lf 51131384569877)) (node (lf 1810635) (lf 655430) (lf 1810635) (lf 1810635)) (lf 2105583) (lf 1080943082922999824)) (node (node (lf 30239724216359) (lf 14965932092) (lf 30239724216359) (lf 30239724216359)) (lf 51133398294557) (lf 3195173) (lf 7084387479601361141788))) (node (node (node (lf 11476770955) (lf 131953073193006) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 120952453644296) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7584211047) (lf 3342697)) (node (node (lf 10182981046450943836164) (lf 136355548954736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 990882084149657636) (lf 35738222026781) (lf 35738222026781)) (lf 13872528070710259515448) (lf 864791194952532022)) (node (node (lf 270351) (lf 14966669354) (lf 270351) (lf 270351)) (node (lf 1071978770998050958) (lf 120960372670546) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8658034801) (lf 7084306412609045069848)) (node (node (lf 8486322021408760414342) (lf 1004423676739420234) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1827023) (lf 3457327) (lf 119857237147676))) (node (node (node (lf 10537246859) (lf 136351656640566) (lf 10537246859) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 81373255860236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 13577380161132323242064) (lf 3252619)) (node (node (lf 14429642887) (lf 111063492804616) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 11408998442) (lf 1564859) (lf 1564859)) (lf 16846315739) (lf 14631067738)) (node (node (lf 1564823) (lf 14966931530) (lf 1564823) (lf 1564823)) (node (lf 133055269986450) (lf 120952453726264) (lf 133055269986450) (lf 133055269986450)) (lf 3318163) (lf 100065759117336)) (node (node (lf 1384614) (lf 666609712007053320) (lf 1384614) (lf 1384614)) (lf 7315693605) (lf 3440961) (lf 8855256902879259574312)))) (node (node (node (node (lf 1335443) (lf 136350717116456) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 909817289648668680) (lf 1417261) (lf 1417261)) (lf 8255266891) (lf 3227987)) (node (node (lf 13892968591) (lf 119859653066816) (lf 13892968591) (lf 13892968591)) (node (lf 1107989974220062870) (lf 90169885884436) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 2007157) (lf 837759150552727568)) (node (node (lf 12550627475) (lf 76972189859852) (lf 12550627475) (lf 12550627475)) (node (lf 12175256455500754599946) (lf 14764703800) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1153060609606910172) (lf 95667175669776)) (node (node (lf 417827) (lf 1062972119552196658) (lf 417827) (lf 417827)) (lf 51133398278219) (lf 3408153) (lf 9150666008041444212760))) (node (node (node (lf 91269532598407) (lf 113261241024556) (lf 91269532598407) (lf 91269532598407)) (node (lf 129753983303844) (lf 851976) (lf 129753983303844) (lf 129753983303844)) (lf 13429788191944845590572) (lf 3514795)) (node (node (lf 10134659219) (lf 1117012562409111636) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 91270471270436) (lf 33539064487979) (lf 33539064487979)) (lf 16712130791) (lf 1080956280485314600)) (node (node (lf 86322065875085) (lf 1062972117538930708) (lf 86322065875085) (lf 86322065875085)) (node (lf 15906463885) (lf 15838576710) (lf 15906463885) (lf 15906463885)) (lf 2056431) (lf 8855419019271705673744)) (node (node (lf 100617059377319) (lf 134155384815676) (lf 100617059377319) (lf 100617059377319)) (lf 1567320846287716380) (lf 3326245) (lf 9150422815860589019164))) (node (node (node (lf 13624500363) (lf 9150422830154240180278) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 111057654333448) (lf 1466419) (lf 1466419)) (lf 16175194347) (lf 3260781)) (node (node (lf 10537345173) (lf 76972189384712) (lf 10537345173) (lf 10537345173)) (node (lf 68723570860061) (lf 11140530214) (lf 68723570860061) (lf 68723570860061)) (lf 16712130805) (lf 864793393975787578)) (node (node (lf 778263) (lf 1062954526829281322) (lf 778263) (lf 778263)) (node (lf 184725470322766) (lf 14764802140) (lf 184725470322766) (lf 184725470322766)) (lf 17249050865) (lf 9150341748868272947224)) (node (node (lf 22542605918217) (lf 122609640030288) (lf 22542605918217) (lf 22542605918217)) (lf 942183) (lf 3326259) (lf 9298239962830412316700))) (node (node (node (lf 11611021453) (lf 8855301948771138011194) (lf 11611021453) (lf 11611021453)) (node (lf 16443023509) (lf 9395699724) (lf 16443023509) (lf 16443023509)) (lf 16175186156) (lf 3506553)) (node (node (lf 84626873552489231146975240) (lf 14965932040) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705601592) (lf 129753781469226) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16846119099) (lf 9297843639466133225488)) (node (node (lf 8191210140627507527822) (lf 1826896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132995624981) (lf 1098999263142838328) (lf 51132995624981) (lf 51132995624981)) (lf 3227913) (lf 837753099212242968)) (node (node (lf 32438747488267) (lf 76970511663112) (lf 32438747488267) (lf 32438747488267)) (lf 7047274535) (lf 3547567) (lf 102265856147496)))) (node (node (node (node (lf 2483101701) (lf 95669054717996) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898317) (lf 90166933094408) (lf 33538124898317) (lf 33538124898317)) (lf 15906726059) (lf 3408215)) (node (node (lf 10035389081661512728588) (lf 9150666030031676768320) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524816023607) (lf 9932603412) (lf 66524816023607) (lf 66524816023607)) (lf 13724936101522781798484) (lf 774708756574732316)) (node (node (lf 14698373275) (lf 1004418175020449804) (lf 14698373275) (lf 14698373275)) (node (lf 14698537163) (lf 573500) (lf 14698537163) (lf 14698537163)) (lf 1056863) (lf 9297996761853464100880)) (node (node (lf 1466531) (lf 122609103093816) (lf 1466531) (lf 1466531)) (lf 121510733439179) (lf 3391773) (lf 92369446043676))) (node (node (node (lf 9740061028098951421958) (lf 119858310889516) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 129753983254668) (lf 111055640920072) (lf 129753983254668) (lf 129753983254668)) (lf 16980484331) (lf 3260771)) (node (node (lf 14161436819) (lf 1135039055815114836) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 11006345252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16577781975) (lf 837764099630121004)) (node (node (lf 121506572181645) (lf 105014366765092) (lf 121506572181645) (lf 121506572181645)) (node (lf 15906611341) (lf 13556842570) (lf 15906611341) (lf 15906611341)) (lf 2023647) (lf 6715317487938654404632)) (node (node (lf 127005875314855) (lf 122609640030278) (lf 127005875314855) (lf 127005875314855)) (lf 16980353181) (lf 3309867) (lf 8855301932278463594524))) (node (node (node (lf 24740957921293) (lf 9150449851752004452406) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550856883) (lf 134148203872264) (lf 12550856883) (lf 12550856883)) (lf 16040943823) (lf 3375473)) (node (node (lf 5838675991) (lf 1564680) (lf 5838675991) (lf 5838675991)) (node (lf 68723570745373) (lf 11140923430) (lf 68723570745373) (lf 68723570745373)) (lf 8389615707) (lf 12886237248)) (node (node (lf 1319055) (lf 1564728) (lf 1319055) (lf 1319055)) (node (lf 50033618231379) (lf 16375513192) (lf 50033618231379) (lf 50033618231379)) (lf 17248952513) (lf 774702704428941336)) (node (node (lf 57727112241161) (lf 134155384815696) (lf 57727112241161) (lf 57727112241161)) (lf 1990887) (lf 3359035) (lf 94569274638376))) (node (node (node (lf 1140973575) (lf 1135009369000935482) (lf 1140973575) (lf 1140973575)) (node (lf 134152365310100) (lf 9395896332) (lf 134152365310100) (lf 134152365310100)) (lf 7852679251) (lf 3375485)) (node (node (lf 10805780629) (lf 129757338238984) (lf 10805780629) (lf 10805780629)) (node (lf 12953567392) (lf 11945836594) (lf 12953567392) (lf 12953567392)) (lf 68727329366077) (lf 702640712344371216)) (node (node (lf 2214797329) (lf 14967079004) (lf 2214797329) (lf 2214797329)) (node (lf 1761367) (lf 115454224498758) (lf 1761367) (lf 1761367)) (lf 3178765) (lf 105563317338136)) (node (node (lf 102816082665643) (lf 76972793364488) (lf 102816082665643) (lf 102816082665643)) (lf 66528037642343) (lf 3293511) (lf 105564391079976))))))
set_option maxRecDepth 524288 in
private def p17526 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2f520fdc41903f518de1118bd28873058421c4635860e2e7a315c191179509660cb825885fb0b9417e424385d6090a0fec19503f90c76184831c8bef060c5cd430d860e0c32188c30706210a3e174828e848b0bac122431986120c620d2c1910349069e0c881a684bb065c12e42f985ca0be217bc2e505ed0d961858364861f0c1c187439d878a0e721a3c3c9068d16962fb85a48beb17dc2fa45d18bee17420acc63702b1168631b85a08c1718dc30545e98c6e18aa2c5c6370b15179e2f485e68b6f17a42db45858bd216122bec5e90af9175e2f485d68c6318d431845838c6a160a330c6630cc1173e33185ce8b8f198c2e346218cea1882335c6830d0118a634186288c371a0c30d45e18d0617822e2c6830b8918fe344863e8ad71a242b546278d12189a30ec6890c39177e34485de8bb31a242ec465d8cba19aa317c65d0c5d179632e85e48bb719742ed46118cde1842303c66f0c0d160633785808c1f19f430746398cf618e22b1c67b0ac5185633d86148a531a3c294468b8d2614a2343c68b0a51190e34885288c831a34294463f8d0e14a21edc63f07b518f631e83da8c7718ec1ed46398c720f6a2d5c64307b516a632083da82b316a40ac45a78b4e05622d2c5ab02b115ae2d28158801b15ac00645678ace00322b1c56300190af617382bc857f0b9c15f439b878a0e6a1c1c3c707050e161e3838486930f241a4431786120c5a18dc30906350c56184831486cf0c2c1b3482b85de20aa5f7c2ef17dd2f7620c8bdc86e7124c1b94baf87de2eba5cec2ef1739093e179824e84ab0bcc12a420d833a0832108c19d0421083e0ce820e87430f2c1d0434d879e0d321a5c3cf06950d461e7835085270bc4149429785e20a5a14cc2f105310b2e17782ca858b0bbc16242c385de0b0a0e7c19b039d072e0cd81ca83a3066c0e84213833a084a0e4c19b03910e2e1e6838a85230bc4148429585e20a52137c19f04dd08560ce821486030bb418042ff85da0bfa5ccc45b17310ea61e583a8874b0f2c1d243a387960e8a1d3c3cb074d2f9e0ce8be6982b06245eb4bad85e22eb2609c0a9006607322ccc6750b31188e31b862298232c6c27f8b1c981f00e45144c0d831602a2605c1130281302601c8a2a980f06241824c058b2619b2049c093011e0062601caa9164e04ac5404c0182fa0b3c5ffc1070265168e2fb85a297eb0434272835f073520ae27682c48ed70bc407382908ce719d4339474f8ed620ac3a7829f0e9920ae15582a50fd11dae15682a305521daa3c1c49317e91d5e3c187568f4f20ac3e087b7059a1e9a5fac0bf06dd20ae5fa8833059e20aa42fc23303550b1e17782c68fe3056c0b281008b8317a42e047838f060a9c14e87f08f07200c150885e8ee3058c0b881008eaf1dc43ab829b0f052ff65fb818502ca05125fdc3cd07250dae1e583cd06d52fe61fe83fb0a8d096e0cb825a97ef06140804bf585a60b6443c4bf3845629ca5f8c0bd06dd2fbe27682c697db0fd40158409007a2fae326857b8c6a15ea32fcb3916860d145a6430385da063418145c98cbe17225f4c08104890b2617782c897cf109402b821284a70bcc1294be585da062417f446594ea29e41108a8488c3119423083e497c7065402181fc8aff2e8c2bf4be19452027453b4bdf8a96141a304c309083218245eec195009207f22c9c6350b2529ae535837b06ee299a535ca6106f229aa5edc5590a2d2f6622982eb0102090a5ebc55906092f562a682f897a7010c5e045dd87da17722e9cba30b59139e27385550a8d07ee02481fa815719ec2e940a78156057c0534373817e0dca135c01901ca09ac14a4bd18bd62f3e34485c88b3f05840b980a489d31a0c2cf44e789d2139c1f24bcd811a02a20d5c199035507360cd81cc86a7114c238414b879e025c1a941498292056c0a54bbd87b62ef421b4bcb87d606925e4c1a300762f1e2d785758cfa15d25e2c6550b612f0e0f281a29783006c04e8062977f0f6c5dec6510cf618e25d7c19100462eba5ddc46b177310442194bb7817600625dac4ff07a52ece03d8137027605da32ac66f0ca92ec627f849e975f08a40d34bad898603c414a4bab86f202cc0674ba9819e19de2d985918cba1642301c6030cf615fa2cdc12d00d111ee2cd86370ced10e60af815d04a614f414b4435809e01ea1e9c43907a610d223bc4770a5e11ea5d3c411086d2e7627a82c48adf0f54203451b87ea15bc5d0425185e609421a9c46706a5146628c852b0a35001e0038003173917fe0738100869f0f3c1a745d58c6a17fa2dcc5d50b71197e344865e8bf319ec30145658aca17e25d2c5f90cf619125d1c67b0b7115be2ff84090ade193230cc5fb0c09177627f84368ae315c42ee456d8ada18625d0c00700022e7e1fa830e8c8f10242b4c5690c8d17ee2b485fa973b104418c46178c0e19bc30b4609863216fe2dd85be8bab19ec328424d85e609322ddc56f0c1103be2ea866f0b7503ae07580ef0031039607680e90031038e07280e300310c161768304973702040504b9987960c7c1a742fb85ca0bea5cbc15d02ca051a5cac15f02ce051a0d1c19103452e4e595846b16512e46584846b160d29b6019803502ed27be5c889ef0036007c53649ef9722280c01189ee97230074010802513e12e3e115822114e92aee11082271575) (q (ReplayFast.packedGroup 6 0x46c1614ce38aa20be42eb84ce99b302ac2d64ccf987e332e2b585ea98af05f462b4bc5801609725d8c413086d175e2fa86788b5709742eb85aa974f15445d0c4cf0cf217d417e49eb8aa20bf2416c2dd1059276e214823692d30f84254474d81ea1d324abc37908fe2ec230cc4cb0939001e4ab8006880f01141cb831a800f1864003898107d6237c00f81a30b5a16d42d785650af615a44b9896907ea00ac203803b06aa0c3a219cbc50865028e01580a293a30e3425449579302001c0f288de92930fd42358406920f00ec5f584068c6b0fd401583450aca0c3a30cc0071292241c30c8634920f252410b8cc9000e086c4a646359292085c6648007120e08746714619867a0ccc66c8ce281470d1418740078146255c4c0833312da25a431a80a312e60d1400386191741271630386488c6b028c49d863512af237c00d890a8c6b000c4a48333067a276c4e889eb138a0d145d085fd0c0e0c6420c8957045e3322051c635014623d619e8986814718d405181d3130225a446f8333005623d44b9896d0c8a0d146654635814618d44c0898703a62e9c326857b12d2237c485802b19a200ea5d3c1d312d223d61fa83e7080e11ac4b948ef87ea101a474cc51174d23961f383f508d6101c32984328c6b028c4c0833103a6239448588df19a200ec2b9856512d225cc4b683450c69239646f802b12d1028e051893a91c7186418c40a381460bbc179894905e2072c1ee81c9001e08544a640a3930223d44a481ab042e0bcc17882ef03960f740e4800f042a333c0b98161014608ec67388e911c6239419888ee99cf0bbc0b0816912ba258c4858339056e051c4be8cd102621be2672c66f12bd23d64a481ab199e1514299823308ea3392477c2b711ea23bc1a2860899cb257419d85330a76145c1778973130e258c4be846b056e140c4444ce39292085c6648987129a0cf410d890a99c3122c1b745d5847e08d420f82148b5317542d445c1883217045ee4cc985de0bc4179820f1992083266fc57b19b909be05d826e88f711ec07d48678536219a66ec02b0079326e01280f503c2326a667c2ef05e20bcc0e481cb0022333a66dc02b01ea00f266cc53b05de151417882f3042e33641ee842703a2003c1064cd985de0bcc10b821d041e253266bc42500ae085266ac01f0c5518ee31d840899a7106418c4cd1813a25ca667c3df04dd31261f58c490c5533362fd85669997159431a4677804a03d433b4cc987ba003c0e84cc787de069c5e28ba6998b16b42da85b10bf2160c32a831900c60d542194cc387ea0c32660c46b086532fe0248419063532f602280669977050419d81449973122c2544cb785de0bc465ac0bf092609ba218c655086132ce17782f3186930160668c05093932c615b841317c532be2c085b0995b013c1064677819a19dc3154cab87ea0c460158310995319742d94ca785ce138431f4ca58aa6027e0c1809e849f06740cd824e9947157c181450989c21422650c15f069d327e296853d08e9061e03a8187028d06360c682fe993b007c0f083f1193700f45e3cbc703493266044808b00312f2e5e582fc992f041c64ac4e10579324e0f08ac4992328a458c81e51579323e0c782fe991b039400c82610529322e1d883af11793226078838a990f044c1644c85919e1cec1aa88ae9907119c04b83509903086c49d4c7f957e29e410d8aee98fb14bc28a4c79857e31e417d4c7b857e31e62f085ec8b8f107c10845c388a60b340fa822d0b86171c5e785f10486053c5e94c1b89ca306a63bc11317dd31d60c18bd90aa62f3c2f582fc983b0c9c08f8c1d059131ce126816d053131c626f85088bc7178c0994c6f83e61a42129c09304a531b60fa8bd898d7052c5f38690864f0c9c08e83a698d3059c1a74c61860a14b42978c608b47168c09a45e38b42178a633c5e10b95319617385df0ad60af406d82570529318e0b383a68c7715a431d45bb86920d1c1fa85bb063531860db825302da0a5a62fc1ff0d23025c3484c5d835a07ba62dc4f5040e0b2262cc16701512fd62758bf4983b084410684251839315e17d8135187716842f9439d8c120e7260fcc1f03fe0c140ad815f187530de0838c36821f043c0888018986f0b5c61b4c55831e2f5a629c52d0a6a145a628c5850cb5313e0fa8aee897712ec2a34c4d8312312e2af830498931024623c5690b5d311629782528b7716ec2d44c4389ea0b22620c1f3085208ea61fc2dd0a9a0bea61ec5590605307e0ff852b0a5e0b240b38c1e9877307c61cc537059130de27082be986b107c1074c338a9a30c617d8509185f19ac2f64c2d80ea029a615c11517e9194e2b486528b0f2f3c2c34c2982da0402613c4f707510e1625980e10709309622384769847039c14a4b9f88a22e7a610c081013f0bec5e5809e983f07fc1284c1d823e0e9a2d1c5a30d09306e086839c983304541d34c1782120ec426f839c97eb0c7c1d34bf3823e13dc1d34be9818e04ca5eac17d17a7154c17d4bcb8b1617ca5cfc083068d19962fa8664973713a42cb47578212137c349c35f07351a4623382508d1f077c56245c18b8216aa346c1590c851a2622d83508d07020c050445d88ba093a340c50707da1422135c2f104d5166e010859a8cfb0f145fa46098092182233dc22717e519d61758be88cdf1d3c3ab466385ca) (ReplayFast.packedGroup 6 0xddc47c89e3067a0cc44eb80a5123e050c4e686fd868a027409686fc8cef0de424e4567995206921fcc5750b1d0d8e32a842e804f0fd44ce80270f2a23b40f385670e6226fc05983630cee09cc1fc47318ace009c13a89288acf0fd44ce88ed03ce272426583c304360dcc48c83f9003e240c19e883c878714c429f84db079a030c3b88392804f0fd401385670786007447643c387ea2674013856711da03d40f383c307f21dc429c853102d614fc5fd84db06c61d4425381a9058e26ac3c5875f05aa1dda1b1c3f506d626fc476854302ea14c40b183770e620cec19c89bd1232029441e847306c50f0e1fa899d03c60f440d285af0ad216cc2ed85b50af6164c2d680ab004e1dc42b383d7078623544c980b104ba096c14388ed01ea03245fd8107098a103415980411936154c167817d00fe332c17d402782e214fc14a83f707ea26741e883f3018604fc1fc81e3121e03cc476801f034a16d42bd894b007a009c0f881ce921f0fd44ce80c3027e0fe40f18bfb098a195c41e8903003e2382481c3f507a206942d78569081a11ac4de48bf8a620f3429f84db072521060f28cd48e6f013c10846018afa180232cc3cb079e22aa32bc21b067a243a1b9c65706760dca09fc65706e60cfc13b865706e604fc29c8531079624ba32bc21b121d0dce29c853106e6145c49483730cae09dc32c873393da27a428189b68cb31964397c4fd0a0226d232cc9e709fe26ca32bc9290a62261429f827709b626444b084cb11a516ae4e9839713c50dce10d837304360cf4481441f816a12142d543738a8614e42988373083e08c413b851508f2112a1b9c65702d614e416489850a6214fc13b827109b6145419e8909122a249448883731225195e19e892086e7140415b84cb1115086e1b9833104350d8e235809d0e5d086e494836304360dcc32b89851a1624e4209822307ce250c66086590b0618dc46e465786e60d8c13b8cff1a1626142a185390a6205ac197851108e609c416487331082065411184130cae26c44ca84ff056e221a32bc3e7061611fc39b85dd09fe195c5de865d0e620dd424f4737935e1cdc4d9473392b627944db8999090a02d4399484192a625544a8873789fa0dd423588be86c70dcc49b821b128e342c19789e712b214e4298816b04ee27b42888271059226d44cb82b70a02221a10dc373130a1cdc1b1821a907b0fd44e3421b9a16086c01188ff0e52079445b85b50af600ec04e89dc88eb0d7c4534363925224b41b98d0b0e6e086c4c281a100b6150c298847504720d8c67f897a86c706441f5896b08260fd44bb830b079a0f2c2358cf1107a0d8c420492d86e6342c4a7421b8452086c4ac473786620dce1b9892d0672008c4c283eb12de262c1148baf0822011439b492d925a006c470472f879a0f2c397492d925a262c19c837280630d14018492d925224b449e8277132124b61b9892d12de125c20889310b0a196c2ee89669263011429884290a720f2c0338123125f144c1e0492d8456259a495c3450ca2236e2fc8cea8e6f0f2c2da85b10b0619540338437024613e41e04733856e33d2397c72f0e6e0d7c39948b787d62f0a394c02b138d1c9620f821287f30fd44a0437387f224d41b9892e8acf0fd44964373930a0dcc49983971262016c0ba816307960f3c49688db014a34321b9c04506120f341e5837312560db40cb80ad11b624b4498801b068a00ac2b385fb19d90fe6392805b02ea058c1e783f919fe267c05287290e4a0fe44cf88b706ea277c02d817502c6272405289010e4f0d1404e8726916f1c941fc899f072e2684298853f0796136c45b49a187f21c944cf8cff00b626140ba816307960f3c05289a113ca24044ef89c9072e34324d0c3cb079e132c4d189a1133a0dd41cb88a5868a22924cfc98513aa272c4e184cb133d272e298853f09b5270e4ea8cff139a0dd445d43f999fe27844e7805b02ea058c1e789d9014a0fe2398c3f513851cae20f844a8e4b016c1a0836b02ea058c052872b139a273c4e588f30e4a027439683cd06be1cc2395c05b02ea058c052836b079e1cac4f089d907f323f41fc89c28e57016c0ba8163014a0dac1e78725072e1ca64eb88f9137e02741a2872a8e4b016c0b1816b0e521c941e588b507960ecc41f844911991ca602d817502c602941e5872900be1cd2394c05b02c605ac392c3cb028e1f3a320c4cd0ce619021fcc09d068a1c9c392403180620fe4187400d801a181c6754727879a0f2c1e7872706be1ca2016c02d0ac5343604e83450e511f1e02d816302d60f2c061812d02860e5c1bb87c69a170f2c1e786ff80ae10941964087813a1bfa042c085010e158a3cac3cd07960dca3c7c295052e098c3bec1bf07c91d163a2878d07621e523bcc3cb1a161df43bc82d10f1d342e3ca83ad0f11342622184749a0f150c29884749a0b16042bb4d03985e141a680c65d0c9533fe1e683cb19f90dae245836a99fb02f41b64cfb89ee047c1644cf985ba0b5c3ba4c318a9a137c6184cf7833606640f54cf584ba03bc5f14cf387b20d9a662c045082233125d4c225175133c65df8cc099df04ac5d54ba982562ea40d34063808a018a675c04519d533b61fa802b061d33ae208831881470fd4051495792ae04ac336859317552f8e209822317c533a61fa84089913130c6444ce7840a))) (q (q (ReplayFast.packedGroup 6 0x267c13d48ed867614420e6c3fb0399075e0eb88ec8d1f11ac51c41d98d1e28dc0ec8a108d1f26d43478ab6936b07940eb8ade936728dc0f18a1083b307940ec8a22935711fc24f44d1880613424c9c1e511cd1d1e167874692ab1ffc3cf82cf0fed0926124895491cf007c47349918926264210ec9930f79086610e8abb15ee0864563422395de088c59549a7843e2e3c57b421d95de2cac10e8abe934b14dc2978516932721d4169882e8e8f041c62b473f8e7e1d1a268c55109a20bf239fc2ab0e7d021e043899305561dba4d1c55305f921a6256886893432a0c2658a8688df154c237486d90da0a743c8499f817603624ccc9990f660b343d2499d894e136a4cdc31f0699266616c82cf10511e3e2a884c5095e021c5d0477d82a61e3a078c15301e20a5c28e877c932f265c16882dd0f65265e44382cf0fa9265626f810907620e6a3a3c7ad053a1d1a4c9c08710dd1f663ec82d105ba1eda3ecc7d9059e222a2ebc6f90e4513462eb84d08473111c11c471d833a066411a46fb87662fa237cc6f90df60b5c38e46f985a20b7437c4991817e0dc24c5c0d717ed252612f8949058d1cfe3a1829f0e7d25ee3ba829f0ed125de12f8ce692df1ef443a82d7113925ae05e80d892cf154444c42f98aa20be24adc01f179125662d58c8c90ef0ebc44b47bf91421efc16b8876926b057449a4239833a066411c4957835207c203bc077014d21a6257886880970134025817692ab1084108449581c6125400c495187f607ba33fc4ad0cfd253e06b8bfc9297097c5f7894982ca0a524a3c01301b1250e0ad8c5892730a9449c40fb855603ea107c421041d24e62a48179018e126449c48d584ce23524a0c19d0336067c6394663867a11da24ac0d302010da61b4849481f7031c0c082dd0766198c2f785f30b32168407d493981ba12bc23d421b877e110c10d4937852a0a4c07681cc80ab0b1402a82c6926b05b4054430b832e0c2a499c0c708f5106e20d844a9263044c497c25f058d054e0cd819f052503ee0a980fa8eaf14dc29785128cff329c27082d70cfe141a343c3c70eae137c314c6290d0d0dce2318372925b099c1634923836e098c1494921833e124c1f2491f98c206dc21c451d84c60a5226ac2631845107e0ce819b083d134626a851d09a1014e0298210923b0b743d2491b822a0eec1d343bd877a306248acb9b01ed11ee23d84ce81c303841c14913908a0a94411490f8036243a488c17f0e1d243e0158cab0c0200ea484ca9309962a52482c52f0a7a136a481c35f0705240612f8bee91ff059414c48fd874e0e8408c836e91f30fd462448d98056236447745b1823e045c1b8429781e20a5a218c4310b6123de31485ec91e7008c0018caf0345168e08485a318e123b600f802911cf2f1c01d415382a604ca42ec2a310b91fbe400829f0fdd1e06156878085f30be42eb84d291bb15cc01d48d997d600ea034c01300f501961dc8120800701a4001806491ab044c163441f811a093202ac05504210c2e185841e8b830c242e0461987d21862462c3ed12ad22de27b8c1c915b060c61048a5804a069241ec02119dd1f1e1f389488f570f9c5dd4795844232c23abc3af0ead16ae07685aa8f17007c45b477985ae325a3bbc17d187d1dc61dc8bf48ebf0eec61541fb832a07ea09fc0c3027d1d163a2875f0db60b3c354475f85a20b7435147458dae1b8c16b86a486470c8c048834c8e6311dc37ec33d014d16de08a83a48b5706f414b453f83ce324a0eac00703b207544d34407878e23121b9c45f07c90d26041835508a20d221b5c48d0951084e0278212843714bc29b851082eb157418140a589da097c16381650521021e14f829d0f25009e2a185310436009c043842908e61bf44bb4087843614fc00e802706e60dac04389d71286277405983eb067a24745d489ae810f009c061896b02ea058c0b58407014a16ac1a2896f065e050c1988923010e279a2d5c3cf114d101e1e583cf06760ccc19e89e713a616ac452421b92d60dac1e583cf0436195c20389dd12460cec19989e713a616ac1a288aa880f086c29f8373080e25dc1f3896b1292191432785650b6e33b41a28731120a246c00f81a31a1608744844731866625ba29fc36b12d60f2c1e788f90a7e086c46c833d06760ccc68388ff11fa23cc47b846b068a0e5c456453f86d623e401388f70a7e23fc68386fd88d622e229fc33d06720cc446c88fd0f8e23ca1b9c3730186009c3b8878911c20dcc07a8960880f101c1b9802704ee0dcc29c81710a620f340b1816b0a7e09cc1828771052a0b1c1c984a70eee051437e81e711ce23f43bc812f05421eaa37ec99b134a04bc3e4440792c2078c0f388dc87870e5c6798406810f04b4043402792d60f0c1b586fd01860f340b1816b0ee20e4c2538777028a009c39889a503ce23f2398c3cb06ee1d1447c80f51345009e1e680c30ee20e4c2628027081219342bd873106ee1d7a3bbc16302d60f2c19d814107811d7e4d2872711f91cc647c89a30e4f007466d46fd818605d40b1816b079e0f9c1f48727120227b419e83390662050c49289e913aa029437e89de8e4f05d40b1836b0e621d7c19d832f0672248c47f89e313a61c9c4ee475f82ea058c47e89e113ce0cf41988921139e2764393c0a50e4d1cc61b580c302ea058c0b583cf0756) (ReplayFast.packedGroup 6 0x14d4289493382b60c12496c079047d245e0ad852b0609243612f827a88e7156c239445b88b60d2a47ec25f0bf923c61688508911311041f247bf8f7e23c43da82dd111123c6167899691d7057c297825086e3122c1b8432b81220caa250c4a107c9232e108820d08460b1a461c06d128d2306296853d08f107f615b8bc503f90cae195834e9167269c232467b8cf62b1c1128a84915f337c2da45b9859e2f5221bc221086e16e45ee45a38762168a107c20d0122083a25dc3cd097511be1aa846e913f11fc0598c0491032bb457f82b7161900fe2a785ef0be219cc330803f09a5218e17480dd0b491f3645c88a706aa1cb23cbc165058d1e3e2a681090762315a3c6c08313091e2e1678bd5020e31ea2aec55d0601157e2af83008f0313c449644f387de13ca3b8c9911911096e05a8cd904b51bb624c88608dd30aa43c046138f2e0a9c44f44f3804608a42794255833a09522fec4b9052916de13082908acf008409580668a4f0a6c0d78ad68a3f2bdc537812f14f1133e11881aa88f70fc42b389aa880f02cc1bc83bd88fe0d9a1acc3eb03ca1e2c6238ce8862b0eb433e415782ba0c120a8c35907920f1c454838d078e0f241ac88a9077a1f1418a852702a2055c28f88af114e11ec24b848d071e1e1c2038932823b0ee41934119823a046223dc3c7079222a424b852702a2055c28f838d071e229c25488af0f0e031c23d82ab15262232203c2a5175a218a1dec35907920f1445583bb062a0d641e483c511560f1c454852702a2055c28f85b7071e1e1c2038497071a12a445784eb077a0cc40a48bdb01862ff444644078b6e0ccc1de89d0874717f428243598c260e8c37684cf078a0f1c460852f0a5a0e3c203878d13220d62267c6ed098a1ba41d18315092e149c1e281510a3e133c33c84a90bea0bf42ac88968ddb0e8c18a83c509b2232a374c613062a122c1d1852f0a5a0f141e384071181184e1d1852f0ee117f661782fa880f17f41a843a3862a101c309848b0c1a0e8c1e2831f1169184e1d186130dd21e3a309c3c5074622d2291c31f0bf5101e1e388b30747101c2628613062a23ac29183a28b6f122424585b687470f1c1e288c1063e32e41d14685823e13bc3c186ec8a470eac20384c5062a23ac30983c7118e0f1446084970a4612a4244848b063e0eec1d484ef0f9a059c4408b9905ae230c5ef86850bea1ddc180889491d70f141e3861311820c541dc83c5078e2304275831f11fa122c1d1486b823e1bb627b82c6880f184c2038315078e1bb41e288c109461e3e1b987708c27184c3c783c5071a232a3c7c613071e0c5424b8527078a05440ab851f0f1a235c43582a508f6031c3c786110f9d235e64489911759184e3098771863e0d2a309c38d0a7a184c0b6838b062a122c0b387710951184e4cd861290db21b444c468987c612a2309c613078a1bbc317c37306a1184e18a84970a4e0f140a881570a3e122c1c7838d0f1a232c3448c89119221ac152847b099e031c33c87cf0bea268c308cc07112d046608c80188c1b0d2c1a6853d0bfb05b41c54315862a260a2fdc34b069a14dc63143a387420e8c29b8c6889e733145d744ef823e309a1dbc4ef09e60f921acc2a5175a21aa1abc01701b10c561ac846b062a17ec4c783c9078a0d5c30686130aca18bc61089c1137213f419983b7122e04c44d445fb86b211ac18a85fb06b211ac2fe45fb865e26e21acc989067a0cc41ac860d0aca17e42fd8c1d11ad17ee1e3861111e10d6648686050bf6235c1ac8c2111d5235e1e388d71956245a486c90d06b230744784611995626e21acc3c9013a0d6218ac3c9062a0d5c307c60f0c0917f661085fd0c220f241ab4011802203625dac22b176930761e483c5183930ae04e8a6c862b0f241e28411062930861e483c71985078e0f188a4983b011418b4bfd855611ea12dc48504b52fd61df85e097d3104418d4a6d803600ea107c20f19ae0d3a0e8ca6d03a1174e2e981a68bc7041c2f18c36979712242438546896f035404944b5896e12d41f24bc983520a025e3c55d180d2f0e25684d28c07018c3018cea87a7060c01c8bcb014101062aa8510807f1494238400387a6314400140018082000401f4bbb813a2a1a5d4cb17163613f458e4255833609525d0c18305f52e6e06b81488cbf126432f498586aa32922f0c4490a31172e0bd82df00be168a20ec41d0895053e03c8148829b2e4c59140d1894e1462065c2cd03ea154c22980cb0486053c0aa8c788197172c5e785e10bd60afc0a68bd2804f009c4c2400581a200140654b8f85a21e6a57bc12d02622a7a55dc79d100a0b5c3fa499785a21f5a4b7c99712dd2a56409881907621e7a462c0211189259e2a7896695271564180451d897a1472491c4bd1245135625e84d491ab13c446a43bd89d60ef214bc4c3052d27a65a484cb1699018609680cf001601824f3c53718f927961d7881293c30aa43c949dd853e1faa4e3c9c705360aa443749d987f6072a4e9c85b05421dfa4e7c7e7059e1e62473ca291632077c56b47e187d600ac47347dd854e0a6c3b747db8fba1f8414f87da8e971f743a582ab0fc126665ae8a3903ca2b1a10ec999043911be2378bd2938f226c151885a8ccb1ffc3f6829f102d11be332846e9387012466949b7833a066411b482185520a8c41049b58502)) (q (ReplayFast.packedGroup 6 0x103621d83e4881710fc25a43e386aa22e21e9c4a307c907f624083ed09fe104c24f8667174602ac0fe43d19956079c4cb43c981ea227a1b3c0930ad50d0618f834086af0ec42e5411f823e13dc4974353821e050a02bc057084a084219fc1850fe20502195c09500310c1610383e4860716c45f742f786aa1c3a17ac46b16450aee2d4830e857302cc1b34299881a0f4420542938b920d4a01fc403007d0a36003894503ba24fa145c53708f109ae0c182fc849f15341e9424d85ba0a4a11cc54d11e101ce1f1807283c70fac0f141f58306268a0cac0e90b6d054622f832a812705444ba407d848201f40494061804201820bcc2f50e7d03be0bc86fa81b706542e04073897a09aa00bc1e50fc1005603e819d002e03bc6278239002a036c03986c7002e036c1ab801481b700541268c15033206740fa80171602093c077807d05d6067c0cd819d0d2a1b2c360808108a6060c2a98bd315de2b644b285eb05720aec2b5828b0c7e036c14c86bc849f03bc00b807d033a313a077c017033e0674126882b03320bdc35f8219067a300a00bc28d060603bc00b82cd049e33dc3554017802e1b7a077c017060a03bc181819f033a2202077c015033e06640778bc50d3503be0cf819b05420ab436780ef0dc10c161468303059a08e600a82390d8d0c0e0cf819d049a20ac146819906061afc221821886070054091819f033a09344158199088a0c1411e428d802a093460a86df19ee0a3400a819f033a093441583030d5a1ae416684a717ea1aaa146c19f033a09344158cf706061adc14686ac860706640cd81d8851b0054166828d08062ffc355428d833e067458382b715e907d611b84490499005600a824d089226dc00ac0150d8d005e126819f03322e6413c4015802a067c0ce824d105601f40fa86d8802b093400a828d067e156462a830305ee01ec34f8017033a2bbc53a812b01b22a6219fc28d033e0674126882b05ee0cfc36042f797fa0932146c19f033a093441582f7051a0f2436b428d842e067c0ce824d1056005420f807b051a29d217bc19d05ee0b4c577441f98aa093217bc41f049a0bdc1668c550d49107e10b801500f61a9c1698c028793085c0cf819d049a20ac19fcc1d15dd0bde0ce8aee849b01f417b824d03ea06741e48aee849b1b640cf819d0586044c4dc833f049a107c353424d833e0674161811308ba016c126833f0a9a040c1e48c570d4d093612686de88bb0f2460182f687930cfc17b8217049a067c0ce82db05be301402386a4867f0bdc126819f033a1b8c19f82cd05b21b6c02386a8867f0bdc03e819d19ee1aec5ed81af0daa0f2462786da85ef33dc36382f70e3a01e4353430580f21a8a17bc24d05ee048c3a286f30dbe1b1c36c87770bda19ac270854d15ee168c28242f785ee1aec1e486d500fa0934371819b0a4d0bde0cf819d0586044c1e4824d00fa066c17b830508ba0cfc29386a4867f01f4126819f033a0b0c08982f7060a0f2422e81af1372066416e86c10dba0ec42e9823503361a5c19f8adc8d2f066c19d8aea8ba7093416e86c10b4706740cc89da88bb1b3c16e86a0860b1abc16e869c85ef093403e830505ee06bc22e86aa860b067c0ce82c302260b1426e83c91372066436786bd0da21a840be83b1060911760cf819d0586044c4dc86af0d621a742a6817d0b450c163c7830518650bde0cf819d0586044c353819b05ee2b9c22e833915c911764dc841f87621bba17bc19b0332093415a89b9033e067416284dd0586044c56a8ab913b61b0435586c30d3e0a6c1d8817d0f1e0bdc618802307e2174c5f143c9833e066c0ce82c5058614d447f435780ea300a126c199033e09ec1268688860b10a402d823c8597067c0cd876a851b1a8c02f8696849f06640ce89aa849b2f1c0cf819902ea0d5c13c409796060adc578407d8d9a025c372845d0de211441e4819f0336067420f824f049a1a64610853d0a5e14dc03e816702be250416586d30db20a3418286de851b0ba40cf819b033a154c0c18b0315e22b6c15c828b85760a2c146868c88bb066c0ce845c853312ac14c4c218d321b3404b83550dc9307660e869f059e1afa60ec2cd05b21a8a602c6c10dc60b5436b446f830611ba1e9c2d11741095615383d2812f025c2338254980706640ce8c7e8b4706640ce8237046a10a402d85a2847301e411c4bff80f21c72149c3b1052501ce039871c97fb06640ce8449046d2c060cf8b0097b7066c56c4bd58a9610b42824bc581ae09e25cccc15187a0d5a57bc19f0332125c13d491582f224544c449b9823e26e24e8c19f033a20aa499c5350a5a24cc1634737858e0b0c211873689b3135c26c854685ef153468182f693830ebc1d988cc8a3f147c601417b82fa05ec39049b9833e067427b82ca9357111c11b499b8966266a4cec22f03e117de2aa899c8b0f17dc2c3867493530b940848cce8cff14d428a44d1855213421e3c3c70cfd0be620182f88c5312b4314867c934f06044d1499b86be03824cbcba519d1263e1d98b2693130b5c5ff49178586245c162446f88a211ba242c2dd0f1d02d624280b4826705f408481328527137c2a6850684bb017c62b40ef89720a4a05ac0b5056e09740778bdc808f044c161402d808e00b2219c01f07de10cc0d1479784be0a4c14885350f2d261613b81489307) (ReplayFast.packedGroup 6 0x5c60f2817087930de41e4402d860e00b22e0c17d0d4d091e12385c0815f008405740f1898603c2371c4f10dc51bee117843488bf08c4395408f811e117a379c0e71315103600a840c8de30d545cf46ef802a0f92353c3c51351097616c825c8bc70b5c2f1415382a6323222cc4590e9509b608b826c82d705ac42c82a31121039614a815301c915ae353856a8c8f191c0cd8290884f07cc21346a78d4e0a9c156889a8ad71ffc40b82ab0ea5021e043856a8dcb0a7443242c9901a27743fe426d802a09b416446e384ce0b1235bc6b70ea11b860318c5117711b7e153829b0ed91b762ad84da8db31f0415187a88daf1b6436b46db8fea1f9c14f87f88d771aec3c245b78b6e1d6236ccabb05ba0b3c3fd46d78f462e3c3ce426584ca0b0a36ac8bd10fa0b44447426d840e09b4163461199ee062c30846d38ec22114155882e897712ec1e546cb8d961d72363c6c7105d1b460be82fc8d9f0b5c41346cd859e20b2365c76505a21d6a363c91d108d1b0e06a80188d83034c00c44f3904220cc14d882488b3116441982a70ec5116615482ad0eb9115e22b845909e51afe03a867a819f0ddc06746bd82ca016407246bb900a0a8443046b98ea61ffc14e87ec8d6f1ff414e87ea8d63097c61143c387863242357caed16262b5c5888031161d1ab63d08799053e1e72355c3eb03ad1a5e0cc86988a0b077c282460f87be12a21e4c01d07910d6e1a2835b0c1e270a018c41900920d1447180308cf719ec34b87af05aa1f0a354c34519d6183c1ad46a793c21dfa352cb0d157a089c58d46a39216261c114893a8d431fcc402829f10391a7e5948a2b03be2b6234ecaed16360884586446594ee2c6c1158b0c844722cc11184648d372afc59481e514551a660c584948d2f0b3416d87b88d2b094c3a4467b85b20b7c169887a8cd32a0c1158b5c8923124413d4657842e32cc32b4225961a29dc1128abc8cb319ec55f8a7904522caa32bc94d1902242a323c56d052918f62b68c228c23303404580890929181e2a784d28ba7130c4ac45cb8a6a109c2b6428b8a560a2a2e4c03503910f3e1e781d08b8333240af805307ba07422dbc29d0fe512fe28e81ce897712ec25f83e48b531c6414f87208ad7216c2b5889a8943128448245a389960f4227ac4f507c90da61db83688b1b320c37f456d898212f41f24119876e04641d3456b854a1dfa2acc16102e602a21b1c3630c91151e25a84da82ef03f407f81768a872424545453f85fe0c040af8c448a73144c29a85f6841b013c39b820c809b013403d453190f20b54451451792b20f9429a853d084d144e25385550a250ef600a83bc8a2314d429584da84db09b41f243cd896a0f32285c50d0849141601483f7120d13ce1e98904800315ec00044e789fa140c59643a582320e9226cc05900310e861db83a0886f0fc445243db882610da146c3b7074d064e208830907da11fc5df8bb88017001c0c9898712da25f44c6800b12f1033e059812d00420a342c680ce80170fb42088309072e11fc31e83db0c0e15b400544b388260c2a24fc117003111d60af8c2888e7034c03e415784be055a22fc209023630e4128445d8fde0aa442e4035806a00cc0bb444583ce1c9a0c4c1891815009e01384d88097009c0254425804e2f2a0e8c02703a10f8e0138bb2879f009c5fc43cd804e139a1e5c0270a8d05de0138176878714fc4d94147804e066c285850d087e2fe41f2412587d2051c24e40af815e0494067414587aa0c6209fc3d90631009e4708027027e05144bf833b06720cbc1e683cb07850f3607988be879704fc4b081e1003e0fc40d285b50af6327466e8729123226f427989ba827f04fc49e43c393be275449284f313d905c600f8c4882c7027400b41478c8e19a209fc17102c60f0c09f81468787009c4e543bd8f020f92196c41111c90a362fc86150785061e1fc872680172fa400583bc828b009c0a2416b8552219a0a2c145075614e429885110662061a0a2c145051a05ac45e428d8796270414683ad0fa90a361e589c10f9d061e0a28187051a0cb41e783cd075e1962196c9d506ea0cb21e7c345079e0dd44e4432d939a33fc19643cf93920cb467f89be879b0f3c3e2428d851a275c67f89df065b0dec494428d86ea277a0c3c3ab0a7214c40b58515117905ae0a287c907960ec445a414782022fea0a2c18702d60eac0b1814700f20514196828d135d0cb61e683cb107620fc1af8838851b0a340a284250a720b6c16a832d072e0eb422f887d1a16321a196c531079618420a2c1870756058c0b5814519fe275a0c3c28d0756058c0b5814519fe051c03c8531030e26c41f1832d1072117445e43e38a620f2c41f88cd05b61842196c3cf075a22c4423832d139a0d144df432d9a160cdc4a9822113c5061e1e683cb079e061c45584751151061e146816b0756061c2128163028e01bc1e58445116a1cb41cb83e308be0cdc397832c88bf05ac1d58163028e01e441c8531135a117616d8c07111d111621283cb075a1cd41aa88c9067a341a196c3ab0a860f2c1e78337065a11cc4b48732884b0f341e588c7119a0d7c45e428d8756058c0b581450a7214c41468516883f0d54453428d8186195a0eac1d50519094e67c874105a21d0a0cac1b712460654230825281c312cc07041579266252414a852b02ad)))) (q (q (q (ReplayFast.packedGroup 6 0x1efc2a18131089b1da43e44267952a099a0f0c1e114b5099e5b78a5b17162e245c08a91159e006c26583f117d90826133820884d31134227863880fb127c1a68269065500f603e803d06720c0417f852d0a56056c0ae833107260e9c1c5896b0d290f8e2658b28879f0c0447582fe86d30c0417f852f19410446421871506aa20da03ec07d022206ac03e811110be00f400a8449088208c42b0833906620e4c29e83cf071625ac13e8369029d0f3e0b2816d0e650da605f860c866f15b42304111807a26d203ec33d007a00541c98339066201f44b5811084df147c2a041c593ce106a088c39304fa26445f98cb502220a5a0a7c51f0a821f2a03ecc8906fe074c03e41398d7604c40978a708233147c0bc411189861b642d581bf023100f65f2803d0726005408881ab0b6e0a0406a814f066e01bc09b813b01d6006409c85c7006a0a5c33786ae829f044401e833903562e5419883c3069a1c7458989e9102d044619e811082730bcc00a84b707c504460e9833907260dfc0a481f104e22eb403ec0870ee229dc58c8b0f121e28a201ecbe5027201e42208449042e0e4c00a85610a7a0ce40a78b95172e0354137823104e22eb4023866f0662044400c80370066036c03e81c506d21dc439a8b6f16ce2ddc642803d0ea9036e0e58aff11022c745888b1915da0fcc24080da84df04e41e18079042e048c2b58abd14ee2c643b8872e827b076438e4139802a11041c980f1035201e4224827b17ca158409c853d172e0e2c65b879d1242254425d4139979206a409c813d01aa0e4c03c84490ac207a422080f1035206b40038035003208d4249820504de0f3a35dcab116ce04b454440b7816e0e2a230c6bb0529092e40b87ed054a1d4a029c24b00a509461ef84bd126d01f603e846104a1025e04b8b228e3f14b429e46f981ce175e2b6877c8927080439e44638bae1be438f82cf0e050dce231834a8223044402c40bf892602fc1b947e195e6182459e47cb8f962c8a3edc7d516451f6653c8a9f16422c9c0678b248067052c01947598dc61d640e383e48f972a945a68b470faa0dec3e541cd829607321b9c32b06e60d3a3eacb4d0a022d1a0b1ca8116ae2b0c51a816316651f4e51a809d15010a365a78aa906f22d6a08accfd022a0a323e8ca3b146a0dd451947cf95a22e0c52f835917191f1652c8acd16fe0d645c340db87d2036a3e1cb4d168e0dd45a247c197762d3205acb0b16aa2be405a8b428bab09b42ea435186560d422bfc57f17b900f624c86d4800b001401e41df95b62d240ef8a308e6b1cd4396473d8372006239ac73d075a1cd23dfc8bb0fa60ecc469406d80da00620e6c34d069602540e6428d97e233f41ef828c8f771d9c01c87e28283059c0af81408f7301f412847b795862d5c0f28a348f632dec5248acb06b22de2019c1c913b200cc1a747918762232444b88ab08de1cd23c3c35511191bd637a878706aa1e42195c091065519fe296867e8f5f12bc5d347ad8f5a21c416b88568e67016407545b190321ccc3ff448f99f6264416282c3091e16c23b4c7d5075a1f3a2a0c7d10e020d543e2453d8a6a14f42a084ba8e7f097c358853505891b6639f8bac83c307840f38ad2876f1f2402f872c87530edc1d446ad8ed22fda164c6d90d5905ae0b582c88f530ecc3cf46d98db20aa414d87ac8d8f1b1c3d4889d05be1ef23d4c2db05b21f523d1c88f10ca0a7c45d47a18826104457d46ed8dda0cfa3ceccb509ee26423c2c82f108a0a7c411477b94f22c8c3bac09d14551bb606b877485471b5c39484f305520a8c376433f81ae0cfa3bac06d0edf038c5fb476980de038a3a4c0fd009601ea1e4c4cb07d20f222a6c3f702e10e8e2a683a2853b0a743b047098e120a9c15088528e131dd414d87688e0f1c4c38482d10e0d0a76417829d10451d0e5968b2b092313f4593426f892209ba35eca6f013a2a922dbc2ed0b6d05e60bc87a90e860a943e046bb82da1af216ac76f0f0a0b543ba426f84f609bc1404433882210ca34ac99104f910c621881a284a7094c34a8785059e1dea279c7d90e91108e27987da84071aec21182028f1f079c3344773958228c40f08b128ee32f84589476f85b60b343bd400f801e048401a43f985461dba002c3f900090d5e216854b06ad1db65b88a4103ca2b223b2c08d00a5127e1b9834a84130b141638209093d1d6e36b87bf0eb6100c3a447638f92223c167887c8ebb259c46747498e9221e416b88a28eb325dc24f82c28e531d64394889305ae21ca3adc6d70f7e100c3ec47598e520b74167887e8eab234439e835511611d4643e8c1b11691d2e3d2810710511d263ec87c08d4f059435347198e322c623a2c46b16b11d062358aac8b9714f42e5473f8ee20e4a38cc46b163500c659c8ae315f200c45a145b785e233921cfc5410a66136a1b6c39f06d9151e2aa85468a2b155428a44d9821e1362211c2a705361dca101c5b70d75070e10181c2804f108c01346e98972054a001c5030262000a309c6130eaa1c6440046138dd2184a39bcb1b162611ac58c473385a21fda36fc6d716451ade36f86b68e5f0fac47946df8f121b7c15088588e531ec43e582d10f751c7640a82f7100d1c66155881a8387070c1f246ff855232122dfc4030f6d156e0fd85bf197d115e2ad8479002a115a353c15d0281) (ReplayFast.packedGroup 6 0x9c40078277045e08cc0328be50aba2a4c48b80b90496034c15683f881a71e4c150871b0f5a302205ccb0d163a2c6c44084ff110d019603c8271001e09dc0ea822f04660a440328203161a28a406c80b904ca05c2032c05b00ca0b14288866f182207a2032c33b042e01944b5833305a2034c27f849080cb054c0bb84e702e22caa025c301079e09c42968936801f09c41c8827700b608cc11781d5031a07a410b8015001e0ad441581c90e7e123c1f9804b02d601945858af916c22d5420981cf0615019606984ff00ca1a8451281e715e9034e5a9837506762d62032c1cf09fe2ec4350865b0bce0b84154829b10e1012e57f8b1d15da2c6c58a83ed0965003e0b980d701fe005407e804b092a034c02d8233045e075413b818d03d2003c0328b1d11022bb458d8b1907da13fc1ed875b16220cd428c400f83961dac31e8325001d019613b806505e613ca032c27703aa08bc119845d00ca100c26586db16160adc57c406582d605cc5af8b0716ba2bd451b849907da0a8c15b851900ca1b6c1ed8335006a076c57441e994562c345948b2d03ce132c40d88030e222e4c2a988ad0f1a1f94348880883ab08cc23b41738ab207a40ea8333131a14ec2a281730a660a0419d88f512e60d3c4be84fd0ea907a62a2853308f1075613b895f091207a40ea80d704ea001c17782f105da25744b18285139e1fa2244c1e9000e0bc4176895f1276260446f874f0a9907a600381ad03d1121e03b802080a70d2c029834c878b0b9c1e2447388fe19da1e2c4e5078a18a2230c12b0f49117e07f818b0e9111062c18bc0887b027431b8d0514d9070e0cc820100e6070a171c795056e16f42f282e2886711ac21944318a5a260a1fdc021047d0ea61d4807917ea09dc19b43a9889224b21d2c3ef08610e860d4866e873304243494209837206ec10483e485fb0a9c17e436385da0bc4337435983161cc4436431d92261d82021c0431015068e01181a28573105c1cc82b90c2e0c7219bc3bf0291071619c81c4800b007400240c182ce0302191ca7313e60794541403b80762fac67442f3867a0a4619d851885030cf4476427983161d82136c50109ce2d82128cb5909fe2d6a0ecc6cf1069073e1f683e716bd062e0c581cf015202240458696839f18440c580a908ea250c5e68559126a02240458493039e17240ec86b50d3108d61f3846b06c61f1a118c84707661e920fec5750c09019628c882b00c9078643b87bc83bf1c7c1c5415382a628e20e4cb9d0391073e148829507fa304a0e5c5cb1845072637183e4818305b4060832a838f0ec44094177964e2d6c5ac8b0503fa2bca0b8c4d90dad054e5128a2b147607f4513414f8e421e1c44c412185b630ca02ccb1f16422bbc3bd835a80871ea440c40218892008201bc4b908c100c6009826d04290086018802103e100c60108031002a00dc179833106720cf411a81ff0402010c5cd80591112122c24683a104f2034c239812102ed01661c8860e808700c4010803700b20cf411a820103fe111c198814b088200541e1804311120f4c243848d01ca19bc3b887071619010e1f9860f098a010a02cc55d0952183c1b5805904f1025e5d6839280b32f940c682ff0a7e00440ae84be806f00540188447088200841988339067a00dc26283d307e60dcc021c3c30e3a2b045a48171146100de00a84a90c1e32e41b5848904a20e8413c81cb03b200dc02180d7152a01f438740438cde2af456b8b1914521dc4355403797ca06344a385d501b1008622084470062085c00a823104e608cc13b803707a60cc419c83730292147c2a08aa514fe025c5788b3b0042010c2bf8066806f00c413b81a9046609cc1188441088e0054254860f19721b8c1988339066e052401b851f0fb20b243ad8b18806f005417f83cf02b605740af81cb0182016401b8018822b071c0a940db8c1e32e41d440318892111c01840b5975a18f41c9407d8fa62d1a018c115007a0ce4198833d12ae03cc00a838f0062117c0c686ed04f60f0c3c1807d050213bc38e81e08063045401e833906620cf44ab8441002a1bb40188475069a053a018c015046a0e3c07f82710c7a08d413880150dda063410b81c9096e00c43e6816b162500c605a8cfd091e0e54018824112de2bbc2ad8b20816b1f0c3aa8c850a8212641d980b516f900c61408031138e036a0e4c0d3046a09c400a86ed031a12541918ce70a2e00c40e783fb0f720722018c1df0d3e00c415188e685a302d459642818e1e1b5c3bd4115889204541408339002a10f45e4885f06620524482834b029d045600a843d0672255c1c8838d0aba085c2148511120a0d64118885f04e20cc4220833706960b1400a8115002225ac1d282d112de2c8a168c7550a8225bc3c88b26822b0b1400a80d5183212ec08a87b901b61adc35c87d103ce2d5c1688b2886b3005421e833912ae0e34262821704f60f0c3c1833100fa1c741ac87b10f9e1f142808375101d145e38e86de887b10f425a86dc89b3094c01c846289871f744e942d184061c241d682d1112d12ee5cb8b95006e05245ca80d509b10d665c08a5b159e0d645c44195802a06520fec22103f912de04a834c8843195c351424782ce091a029c42100a5124e0cf8bb6889f066428b42bb860e0aea182c9d10609099e4e3866483c3099c34d876d03c2)) (q (ReplayFast.packedGroup 6 0xa0c0e9846916522a7c14c864f0ae20ac4190c0f51455025e22b830b04e2025a188c30b051624c2187caf509962be2182c3050617115c6268086860b115c1828275012d01be03788c112b10c1617e81f1060a327c26084bd08190b3616d82cd0556222a182c273052a039403786a685fb115c23b82fd05160cc41c988d70672306217ecbe50cdd0bc626186b885c7037c4814121885a0482130c92b0f55074621f81d084a32d240f38a308493060c6714025804a10dc2da85930b5a185423d840707622eaa10dc321093d083e635820e82d705ac19e824882d705ac128821b094e09841d48c1505c609d41c98bad0cde1a9417842e382d60ea412882610492086c2538c1509f20b8c2b586a485c711645148b1b157a2a7400e8cc706662c42124c2490436129c130816b07523054171850f029209d41c98bad0cde0894178c3c30fbd0b8e0b5821b094e09841d48c1509f2048c32c8459066e09d463b865914ee2af458d8b0d15fe28a400d82e3175e2bb42da8be70b0632f4588426182d60ea40d5416b8436098428781f104ee0cf40a44093812605aa177c0930d190bb6049886285c3024c32042d581263192169c0930b4d0566049815885a3024c2d242cb812614a2160c0930d150a8e0498642851b024c31f426184c20efc629825103a60054037895903e2086c19984a7182a13e413b839306fe0a140438b1b16222c640f48b0e850b2c4c552807514622cbc18886010e4d09861df821b130a07c2128c3bf129d086e1df8519185a086c4a7867f0bee00f210dc55704363422124c0d7066d091e5b78b7508d62dca110cd01093508665298a6714ca28344fe82651495085626a83050e7d084e233884a842300a405441d189420742106c6e50f1107761018bd10545076614681d9154e0dd455741db9082007c45741d9851a0ddc1bd8b5483af2abc2658aaa800f001c28541d1800e0f320e5c007084906ee00381d0833b001c1e54027800e267402781cb03de0924013819d042206ec1e941cb933a013c0ce860f12d2084c10883bd058208240f74179889a322c4e088b482e7030c13e4147800e051a0b7c67b0f4a1b340ec411587fa04520b6ca3901ea2ab20b4cac5044e2d720b0c49704f9043e25283e4811306a404440d39102094205cc38f0f0502660878cba811b023447381e703b62b7a046ca23146e0774473408b84561772029cc8300ae014a018c01507ca085427880308113005425c8797121a25240df84a309e901d65a483f5165d00a610b80290116066464c808d0132058403a8b2315de2e4c58f835b017101d610b8029011602340cc8c9902c202240b681ab00ea06fc28e8333089d01d60458029042e02340af82ff033232640b0811700ea14e435f40758052085c04681991932022c0b0815f05fe034c08b807481a7034c58d416182ce0834130824681a7088457640b986662c8203ac075031605e410b87a705a602e44bd408b8052085c0694029842e08643b283dd011a02240af816700522b045638ac508d60f9c465816f14222b14045808901322adc282801d09262a5a014c161005228e41138a2a82c30fbc1f58b5c8053085c10c876507ba057c0b4817302c200a40b78ae082c305840b44173842e02640e5817303ae2b6a0e5c227003e085c3b283dd02be0264235850502de2b620b9c76507ba057c0b7c1f1039505a65ae82271651058604c8992801b16cc32e847280170c24022800c800f257c4c08007035a05bc177816102d20bb40ee828512ba05cc005827303d6258c65d86d7094e04041b1400b850a25740b98927196e25e400383f7131a0fa4265847306f219b42c98963107a242c19d8333067a002a0b9c007035a0bc4176817304e209d40f58421073e108c0b8c17107f50a1600381dd035a0bc414282cb02e6242c0f788df0b3e334438242cb800e0a14493800703ba06b40b7816105e207bc46f81010e990b1605880c88547154c36842a18996079c674429b86560d32140ca85013a2d2a136c46b013a1b82132c22b082201142ee8c510acd00ee015803a84a31e6c2df87b4846b2f9c02b886b0b1908c654f82211531080e2298244803300ac00c41e9882208d20eac1a90dad072e5e68c128393060417e419f85961be20bbc3af0731045e08b8264817f067c05f40038456000a0b8c6fd047d05ae1748549095e14a20a9ca6b141e2abc1ba8a0c827304e435d8a8d02562aca0a2ca37013a2d220a1c231107104ee3e68755075a1cd4455835511910066022801b013a006446e41378056333465540ff82ce057c0a140fd99420d4a00cc5f90aca00ac1a28145061d003e0b9800f003201a422f80d8806b1d0c1368250803305cc09b813b002a03540378019006a003c069c1ef035502e644282a510a901960a7875505b60442025c2d50d95003e0d4800e80232c9c58282b715e5003e0088015045e09c403280b900f2003c0258b0d145203f40b84011802a08bc1388065017201e4007804b04ee075411980d3002203f412986d709b20a9c5138a25056e21ea07ec23304ee09c4032843100e20392008c07900b6230c00886e903d1034e138806500f2003c06984b9128e0392069c4f9002a08bc1388065017201e4007804b03aa184c06986d70eb6136451b40d38466053205ccb9d0eb21e5a025c04b05fe0f740ae864680cb) (ReplayFast.packedGroup 6 0x60c02088bd00661e342428135114e22d41d5852280671f24010887d0aba223c45c872d0b7217ac2ef8041117a1de412b8c3703e613842f6866b0ec6060c00a805b076e20e4024823908de0e8c0bc88a7092e0c7c13d8037035221940a580331016149c4254049876e20e402d87c9004221f42ae888f117216e42f585df008222f46208c36808f03cc0c182e510ca083406e8367013603da020c55d111e22e4010887d0e5a1f242dc85eb0bbe17cc2d081070ec6154c00a84a7008e20e41db825d0f1a0eac4538049008210a405e85c30425012645c84dd01961e2c637884a808f129c08384490bc2144c1d584dd180205cc15e40218aba008402388bd094e13b428983390a29011e3e4872d111e22e43bb85ed0b8a011c41c842d06ae05a414388b4808f1f243bb85f10cc217b433585eb179e17cc30585e90b16168416e84f9056a154c0c182e50dce085c14d8cfb116a05e41e08109032626542428289049a137c57e8133009202cc02e81370c11008614a855d0e5a223c45c816b117a014c16d8839004202242f58bcf053601e46438047047a14d4295827309b5022607989a703920834044880a80a71574396888f030622e45e98053114e020c2ae872d111e060c45c8bd30be219842f9860b0b16048c14a8553098a014c3e688a704aa027c050845108de0d241a38045003611c421483e719d214e432688bd0b0610b403340538bd62f3c396801500a620e408b829b83e607fc5ec884a80a7085c0298117990e045c29b8350852b0e443c4417384ae05ca146c2d50bd50a260c98995072e30c207ec4b701f90a1e0f98cfa843f2bcc540821f164d0a161a2831684eb1a3c51b425b88d601d20e2c34b004207120c9c77711ee305a0bbc1770a420b8a09bc08306ce064c2288355069211c43418381026d064e23f83ed03262ee422a8651051a1854258836484b31a843cc82dd0fd10946379826684970cfc06b80150d5908b603c833e81e303c40cf8392837706ec0f74221888a2fac477421584561182108c0150edd06760ce86b0828f14340a3402586ea0092104c3e9054107262a981c88337066c10441fd85520be209bc307026d036e34480da83c7120c15c41cd934229da0cec4c10429065e3bb82dd187603ba0bec211014d05a616c805f0459041653e89f3150629ec543832307d223bc5d280a2819b0bec5e9875c81930ecc2f140c1802a0a6a05ec55508160672058c5510a9e20c2056c111039a02343ef40ab82d22ca2045c49f069a122c24680c0810b150406386f4801b003421b407580ea02b40428277169a2c4c5918a3106760ce41978b49165e29fc5a58b3b07ce0a8420886530115021604280aa80eb07c403a40ad815602b4042caa500ea074c5898285020a0212056c07503e22d2405580bd14622cbc13b8b4d07d202b41b7847d1626132c150864b0cba1f6c24d40ad84ee2d341f48b2f14620dfc2d18b1280eb01d45a48a31019a02b40f38b12815b01d45188b49165e2a9400e80ab16260a1407a844506fe15e46708591015a02c40644075969202ac51880bd00ea2b043b9801f16262cbc0948b4d19c20e1c1c4838f071a09d414a824a8253132c47c4075969209dc5a683e9015628c45898b2f00ea168c0828b0280eb09dc5a68481032e2d24265825107d202ac05e8a31165e01d418385a3054218ec1bf864b0cba126c59187d509fe0db45a58b3b099e1064578410586fe1e0a066cb4d16262d2412884cb056102c6591812f02562d1c19d8a7e81572d140558b4d08fe28c45a48b2f019a2d2c19c8b230faa02c2066cb23165e2d245a280ab169a11fc51884ff01632c4c1f484cb04420a82055cb45146202c458980ab04ee2a941bb8b4706760ce4197825114fe2d2c59d8285165e01141af872703fa2fa2055cb4501562a945188ac1003e1dcc5898b49165e09d4581862b11f204140ed40ab94622b0400f8773162603d45a481e30b6a15ec05540b18162094458940b1968a28c40588aa516262d245978277158207c400f83eb019a09d44068b0303b60694082c2a504b50336518801f098a23e2058cb45016628c400e8b1301ea03342c7857501573374597408594622c0c0e98b49010a03d400e80b1020a032459784450ae615e405585db04b20abc1678b22820b163c2ba8445165d02165818287051202c40cb81d3169228c407a801d12e2030c1428b2f060e111401585730af2158c2b285910bb633b406680c9010a04140948377168e0cec1978a7f008a2cea094c3830c3e189430d82d102fa04a415984cb06f90a3e16985cf0485072e25280150662127a0a3c1cb028d0a0e2a0811105b2053a0e1c17b0f7907060e081c284d72c340978b1684c7154426986790bea09aa114c4fd1551082e3a28b56835f2ad45b78b8514b62e241e48b8a801308a400441a382de2c9a08dc5d10581025e0d786750a4a0a3a004c09d07de068c4ad85b500121102037c16f02361e041f2820b1885012e6128c4d08ae1b4c0378305165a01bc1f1804a80df0c1402582fd06160c440ca8097061e087c4d0801500dd07ae5b084cb16b9025e61a8cad134219a411584cb16c1012e1888457189a05ac04b804b059a14c204bc2fd06160c1404b81eb037e09ec131840d08ed025e04b828285632a945188b4d16922cbc07a801d07d22fb2141c2fd0616))) (q (q (ReplayFast.packedGroup 6 0x9439d409f804a1ce204dc0250e1d01de012871280e70094380406b804a1c82019c0250e0500a63918025985a00a437e8033191e00940c58539010d00ce0198029805200540c580a703de06f4039806b0ba60e4a039c0a700d61ba2019c033191e01d401286fd17260d62019cc8f00ee1b1a012c0a7013e1bf46168c8f00d60cec012827300e614e462984a5006602bc1c58303161a01dc10e4073813e30b40128277153a01cc37e8029004e1a72012c07506660cec37e8c2d191e00a40e982f31752026c012817917e619ec5b48b2916ca07a45b1402580ee2d9c123802480e701dc03987a4813f07c4014409b80ee211a014c0a701361bf4014818f00ee05f43ef40298dfa026c03b87df005202a403a873101361bf461688150316057413a87190d72027c2fe899f0ea605b407a846b155502be0c5839281432ca40f38a2a813f062c2b5409b878601dc0d5406785ce019a020ccb912d20102044c055102902161538c0e80e709e4063883880c72d745af84fd16ad017e0f0888e801b23a40314007801a1bf40034059908a0aa44174055801a11da025c2eb051d00f637e800d000e01d2006c4570096157c01e833d0672111c2218731035601d400684a90786058c0bc873511aa16c43bd400d83560cc4006404b8672111c1988bf30516306419383a70e4a056c19e844708860cc42348c4b02de016403a403d83de012c19e83391736110c0bc8ca3071e0e44223833103a610ec14581f1033e068c01e819b00a900f61b5878304e206bc01e81d90f45012e19c805f0cc6012c3b8828b03a6110c39880750662306439a803c80bf198c2af88c108761cc401780f102321dc409c8700807b29145b58b6d00322a32006c00708b60cf423481f10786205c0068105013a1c2c386865f0e25001e04d803d000e07c41e1871c800f001c04d843f0672121c00a81ab13ce2544087403d8662072c0e24007813610fc2438331002a001c0d5803d029612dc1b9834f01220f940b3815f00e606ea01ec09b087e121c003808906720cf400a8111190a021413b8271007a02d40b58c3d039a1504141805f0b522c32042c14904dd001e04d8007028e072c0424007800e09ea042c1ed0279001e00a800701760d4404d8487022210fc00a8547067a00f461e81f100460892003c09b06720cf41988007069e05ac137400781360ce419e833101fe10fc00a8475010a0f7c00381d10079021623a801507ca0dcc3e686f5010a2a7404f81f1029e0a9c38e409f82be2f5a04dc09b090e106c198834b0672121c3e687550222150416f898e8137121c395844b083a106c19e83390662005460c809b022204ec10f409b896e03f40a886c28113066425a85f70895019e083815880a712bc15140458aa602c4419402f81b225ac05b8392805b0f9c2b783a4804b1cc442187d705b22282011c14f0dfe1c72006ca3b00460ce40068a0506f628d2006c33d004627bc03383f1034a16b42fc805306720cc40448025008a00345078a0d1416281c1cb8284801b011418483f1034a16d42c985ad0bf20644057809b148a23ec5278a5b14c20d140598bab001a078c18c8563005a049c26384c9082a00bc177409b819e28ca012ca55141200945294089867a008c033805306720cc45178a2d008a0d744f783f1034a16cc32e85b50b2616b42fc8089148a23ec5078a5b015e0d1418c831707b2105420b839b093a17a426384c90545022650289ef07e206942da8631025a09fc4c883950769019e01180530662285c5108045143e0ce450e8a0306f60cc450b8a1907d2284c2658a1507ea019c4e2840880cf0fd41a2813f0249008e02983390662008c5098a1f142a286450b8a21143a132c1f483f5008a0d1420486450aca17e4186831706fe0e541cb8cfd1435008e02983390662008c0338a3d148e291451f8a4107ea01141a2862b0b5a15942fc830d062e0dfc1ca839719fa290a033c05306720cc451d802307e206942d685b30bf219740338a51149e2934265804518920f541eb831b0c320eb424d406780460fc40d285ad0bf215940948a5714d22974022834506320c5c1ea8395072e0c34531837f19f9014e198833d13f628044f889f513f20fc44ff84cb13ee0d1428d8128809313ac08e404783061c52020c1df072500de028807a8067062c1c9801501d50086010816b006500860198123004221f445c855d111e154c3968183117a1b54270824f0be617b42c5860b0cd601040aa810d021622d402383bb0092125c5ea83a30a0e10a41da80370c66329405085850036019a024c51112361d7c18986f1114d011e12785ed0cd6138402d80470f1a125c45385110ebd01062ae888f0e5a008443e88bd049e17b433585eb0bbe138436a80331172325412b8041008e125c13e800f04f5011e5ea807910710106010887d117a157436a888f0e5a093c2f585df192a095c1c885ef0b3200cc26288b90082030c0248789172e17f410680471511012643e84e1049e17ac2ef82bf03e632542f6866b179e17cc2f4855303061b9c37583ab024214245ef8681107210a42158481093a0eec11e86670ea206a45d182690c72202c0fd81b10ce90106447872d049e17ac2ef8c9504ae17b433584e1117205241d5816117bd00de1a0841e8067157444788b9004221f439687c90b7217cc2d081070ec6) (ReplayFast.packedGroup 6 0x184008805f002e003c071807b00d2013434e8231005e33841b8838d0092036a017c02f16ae0ddc5a8402f87ce00bc1bb8a3504420ddc599405580aa04d2031c0550239018602a88b880430154010405f80aa210a02dc05500c9014602a80ac80830154066403b80aa043201ac05501fd00ce02a80d88057015405b402980aa027a00fc0551131006602a884e802701544674009818204646418373002500060008019001200f400b400996be10a40048a8306660cec00f40098852002200cc055000206841e181f1102a001e03a8005800e000e23580168003001403a8007002e073c2358019000228ec58e81e7167200ac11087c7155e1934007857b150e1f045364001803201d40028007002e11ac0e78001001e000c5878a2d14f6132c0f382990c9219545da8b1e8007003c03a8007002e11ac1fa8003145227cc26584050c9219545da8a2a8007003c03a8007002e11ac0148a7717c21aa4588832f161a000c58b4029805601d4003801708d6132c0f382090c8a193432586490aca15ec32e8655014600cc014832f185629f2019c4fd085e0f6424d4029950201f4536400180aa006403a8005000e005c23588b9039e00a40178001153a075c5028aa107a208241bf86450c961e0c2b2865d1536028c2408aa309360cbc114400180aa001c00b846b11720dec0198b0f166628b426581e701ea0cec14c8a7b0c9a02740004033800e005c23583f5006628a451a84cb065e0cec2028a2f13e619141a288da8067001c00b801d0066074c0f381ab162e085c008832f14ee09b45884033803a001c00b846b044223645f0833b162d00be58a8a3316622a9c0f38220805301d4003801706ba0de40ec8a0515420cbc19d86bd15461aa4537401980ea00140038017001b11ac0964005958a2cd4006803d146e01d4002806306760cbc5418019167d001603a8a3716322cd4015803d002e00340028a83028a006421e8a6d167e2bd42bc8577065e16442c08b57005209c428c8235035201da014cb5f15560dec0304005946e2d7c19d800f16ae2aac1bd80f5000a04bc594400d946e074c0d580111506006c10b803d002e0034031832f00ea051459f8603068a2cd2006ca371632003455580f503a606ac01e8017155600445418b5f165209f413288c5167e2d4419780b9028a1784054400d946e074c0d580111506006c10b8b1916be00f400b8b29005e05140e784ff001a2cfc1978b570bc204c40148033054e08b40544023846e004601a80bf00222a4c0d48273046601c419d8b0d0062314c0728266802300d405f8a93035209cc117803b006205ac02d8233092e085c011801100a20cd462980e504ce015458c826b01a5004610b8233045e00d402d80bf035201d424b816b006200ec1398a93004601c419d801118a604bc07287b305922202011c00f15322a6c54e82b700ea015402380230f660d0c3048aa3063e0cd4554805f0082279205fc33b066600d41398233002e08bc10b807900ea02fc3d08b29024e239458f40bf80aa01d4008850302f217ec0784011967a00441a28b3280b7015401a800f066601d404580ea807709cc415403580f208cc01d80bf00b600d445e405b846608bc01d80bf042e016c19a80551172005c03a846d07560f040758cfb06d2015407583430f92223c39487471642182457740bf80aa14643ab833500ea0d2c075403b84660a4402a8233001e0ccc19d827d006a076403a80bf01e1004600887e0805f2f940c6802e805b00b4004c05503420f0c0f88815002e01d40048274805b015400b81a106462a0c0f8825b1029007e0d0801700ea00dc00f8a350f6e2d5c2198b3c803f005c27e807503420fb400f82750259007e00f81a7198e16bc59f856903ca11ac01640378342089c0a6812c802f28e401b801704ee00ec0f58b1a80772c6c00b8b5d03ce00dc13b8b6107d200dc00b800f150a006c5ae828100762cda00bcb3702422b1c5ae8281002d04864cc8333168201d4563801f16ba18ac2d68635166d00de51c8b1b006e079c5ae403782422c6c09c8b5d155a28e407a801d166e33742b985790afa15942c8864f04122d841398b09165601d4162812b0146048c5428037168104e658d821716ba2ab451c80f5003a2cdc66e85730aee15942c0807501462d04199832f150a0a042cd8b5882432c6c5638b5d155a28e407a8121166d045608a86ee826f1dfc12587bc805f1574180852d005d04d60f883c301b104b60f883c3011104a63dd80ae824f0284586404588d20112018c03d0a71004e0098030824b07540b7411987c20462090c1e503b5045e06b821080a70ba402940478196011c08b411d816e0aac07f407395561d0403a4047830601ca020c88509a2220a00ac015008100960128046806f009401b4023804a008a010c025004101960128064815b0094056408b802a022a08cc0150435045e01281c280df0054037406d802a01b204cc0150131044600a862e801f0094007410f802a1b02086c025029d042e00a8350820b00542eb40ff804a1bd2034c02500d103f6012846281e300943aa40eb804a1f32071c0250df50366012871c809b009402640cf804a0bda065c02502f502f600a89588177009448840b7804a321205ac025086902ce00a80e280f7009403d40b1804a1c52057c0250e2d02a601286f6814f)) (q (ReplayFast.packedGroup 6 0x31403f80830015011640c87770be6026c3fb80670102020c00c8c83100d008640c801f0f3e1ddc2f58bcf001a1f7c04d8089008a1fdc083819700410116017825f11fa05941614041807a007c006801b0112011404d87df0b62011c0fa85eb179e0102023c11318b623541788977022a1e5a022c089001a1f7c03a8079013600f4594846b0eea2a3a020c023005f07cc0ff8bd90031006e0b587530f3e00c440580c700362a4c2b54017805e30f4018816b105e017c42280170fbe0aa42018b18802f03cc0e9800f043a00f400b81b7011e06e43c2810f153a085403d8a76805f02c441c802f071e20ea017c031187a20bc0c180410be617a42f786730c42211401e84ad005e125c28c843107560ee441f899b0cfa208c4a58828805f2114417818300be07f43ef8249008a06dc3c2402d801e121c01680190112007c01782510136014463a402f805e003c243802d002e022400f85530032114c40b82eb0136020402386d7004607cc1218c750ba20a7c12c86b109560b0427d8818808f00b400f800f090e006404d80890aa62e842f58bcf00a22f62017c02d001e05ac24380170112007c2a9801908a6205c03a80330f3e11ac405804913ca0e3c40884ad0136098c4098267078a06743fb400f801a1f7c1c8802d001e0034029816b0f4a006402b8019001a003c0b5804708a602c4417808100c2018c02284ab0a42252c3a5821d005e20a2022c00d108a20bc05886c90d8a003c022803d002e05ac023801908a60bac266840107fe07bc0d68675179e173c2f582cb009a010441f821d077222da031c0470ce219e45e785f50cea01040d680a50439018624b800080af02c4040882f0f0a31740ee4053805a0034029812301ae0e440c285ff026e1e1402ac025108e2114411883909321eba029c00d108e00b4006882f001a1e9400c800f00a61ddc2f58bcf08a602c462e867480a700343ef402d803a30f4016401d803a00b6016800d0ec100760ba802d001e00b40298061001a007402a87a4803b035c00e4055908a0e3c41d84ad0a960064229838f10760064175883900aa1a1c41f4053803200b4229838f00a6039c4c5800d0f4a050c41c8847108a20a441d84990a960f1a029c38f00a60034414405380c2018c029882310de21a402b4053810213842a5845305d6003442286c50d9220ec43480530126188c2f4860b0b9e080c5ec8839036a06cc0fc849905c20e1407081f7062a10041b082bb06aa16ea031c00d016101860068846805b06344ab8752804f2f646338c36803300b400c89570fc500660e98027031a04a4013855d00321f8c4288403146d00b6006881e804f00b400f87e3015e0e44013402d803e00642a987e3015e21440c18403055227ac2f78673178621341c78027810a1d9a00dc0051539001e1298125010a03f2002c027000a07c41e1800701110016013803d158a00240164003807a005c006800313e629dc19781e714f60cb453e4003807a005c0068003065e28b41308a2e800700f400b83e700060014006801b04da01841978b1080c3079c0d48088807709442b5401f803e00ec03a401f80d6007c3ff806100720e443bf4061801a20bc00f8031113a018c065806b0ffe00841d983910efe031c030885b05e2037407b89150b2a21d45e785d9012e317c42440618062227403680c70766032c03085950b2e187431384e902ee262444b811f10e9018e035813702fe1ffc01c801f00ca018c01d888d0d0616242cc80f901be01b61c6889480c7018c3de80d5003e01b413b8905021501b61e187fe80c7007c09b806b0ffe00e40108063071a007a032c01f00420e34061813700d61ffc01c806394522254006882f003e1ef403587ff026e00e4079803d05e2018c2fe8783125a00f4008827302a60cbc1dd821906be225a031c0e901da01b4353401f80ea007c01d806300ca099c034c0e70a3a04440af8091012a043c080406580ca320c01d406580d6018c44d87ff080621242298065035a19d41c785cd112a19cc256860680cb02343ff406380d61ffc2b58c0f0efd018606f80c701f1016e02f803d0e6d015e22982eb0a96138408d8c6c80ab33ec02b8684803b00740c4405183e6008a027c1ff0045013620784df09c62ef2024c3b90a4500de2a984530b0e19d40f382928047008c11d4003801a000c02f400f801a017a004c0750012004400e400986660cf400e8055001208da006c00f007a005c03a800d0155003e007802784ee0002007c001009200dc0078217007a119434e802703550126007803d042e119434e80b5009e045a007c03d042e003c0e981aa801f003c00b8049002e0144026805b045627ca02dca2b009b005c026805b16520f9c17a822080b7013400b866907ce096c1104051953e08ac537404d8f1e0282024ca7b04562c7a01bc037009a00f44d280d1152605ac10b8069016a042c03a80490d39013619d8037807a088c0188075042e2a4c2328087006e0126031803a806f083c4a58901097a059c088402f851a2f4a00ec01d007a005c03a8333035604b42358ac5006e014200ec1d303e2003e01e800f00ea005c000833b04e600bc38c827500e611ac1058b91029a007407a8b35025e061c162402f80020ccc007808b00220cec0d5801700ea017c017816b17ca253c013869d0462016c1908034805f) (ReplayFast.packedGroup 5 0x3400b8001031a003400f800500160024003803900050016000800d152600540008005008a0062002c001001a0c04297852b0a5a0bfc0ae81d3003e2f9400d8a93003a00240028001001a004c5f2801b007a055c08280bd001e0ca42138026800b003400889390009006600f8013001a00f400c8736803f15740004013801a0082001c2ad14510006000801f001a008c01e8021004a004c00189a30e3200fc0044003801a000c009c001001a004a012c3910002003400580070002003400f8085002d000e00180588047000c01240218006017a00dc0030f490066001831c802f000c05840158006211a009c0030fbd00460018822801f000c414400980062112003c0030ec1001600188388003000c000800d000a005c0f740058006000407981d3001e011c1c88003001a1e14017400180060004006805a8003000c00686d30006000426b81f104e600c401e800503de003402f8007037a06fc05e85fd02ba0264037814c800f000c006829c8007000c0c682ff02ba157454980150001000e0028013002200244ab81710016007c03a80010946001c0a081490222000c01a82a71631001e00481710022255c00082730946004c0058127003e006c24380230062001c103820510d604541e0817905e22c5a009c3910023004400989570ad5004e07980190022255c00f802d055202340d682670026029c079802d055200dc034802a8033001400880190036121c01083a10092008a010c3c303e2002a00cc011090e255c0118041003202cc08082670092010a00cc4870022255c01d801907862554019401b83de006a008c0210022121c39b8771005100660278018803b090400e402d848200b2007c241001d01260e08018808f065400c4045923e0062021c4390031010610080188043008455e4033957e00860048021001a06841e1803d047e1f7a017c055105d00860d081f080370234005c00b00362f943cf401b8036206404d800d0fbe1d4c05d800b00ea00cc40580c7005e00640208081004101060818109020e204c3fb831f09ee0b1c62d8373124213ba017cc1f0d221fdc0f980c88043006c091808900ea010c40580cf0ea602ec00582eb08a60084077859d179e0d9c12280dd01be06b43f68297102100860448453001a02ec16b87f702ae00843f6881301ba0bb426f804b0c5a0e72010c0810112114c05d8cfb03e6012c06e81570fd9002e3a9801f0036010440c879f0016205c07d880a8017006c3a980411032007c3cf87770bd62f3c2f985a105ba00343ef86b30136060404480210fda0374022802f19f6071c4098485032604cc2e08c3100ba)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17526 : (runProg 6 (evenMask 217) (s17526,get4 s17526 0) p17526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h88 h90 h92 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u98 Z1846 98) 100) 108)
  have u116 := (R u108 (R u100 (R u98 Z1858 98) 100) 108)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s17526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5265,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1052,(R Z6730 u68 68),Z1052,Z1052⟩,Z2658,Z3651⟩,⟨⟨(R u15 Z308 15),(R (R Z5694 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R Z6955 u24 24) u88 88),(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,(R u49 Z2921 49),Z3874⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z6028 u68 68),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z7490 u24 24) u88 88) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,Z3196,(R (R Z4764 u48 48) u112 112)⟩,⟨⟨(R u15 Z764 15),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2204,(R (R Z7778 u99 99) u104 104),Z2204,Z2204⟩,Z3375,Z5009⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5341,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1085,(R Z6763 u68 68),Z1085,Z1085⟩,(R u113 Z2739 113),Z3719⟩,⟨⟨(R Z378 u24 24),Z5751,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1402,(R (R (R Z7086 u24 24) u88 88) u99 99),Z1402,Z1402⟩,Z2992,Z4138⟩,⟨⟨Z669,Z6088,Z669,Z669⟩,⟨(R u102 Z1900 102),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z3237 63),(R (R Z4855 u48 48) u112 112)⟩,⟨⟨Z864,(R (R Z6468 u92 92) u104 104),Z864,Z864⟩,Z2342,Z3456,Z5071⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5409,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1129,(R (R (R Z6822 u68 68) u92 92) u104 104),Z1129,Z1129⟩,(R u102 Z2789 102),Z3773⟩,⟨⟨Z455,(R (R Z5853 u48 48) u112 112),Z455,Z455⟩,⟨Z1493,(R (R (R Z7208 u24 24) u88 88) u104 104),Z1493,Z1493⟩,(R u127 Z3062 127),Z4270⟩,⟨⟨(R Z718 u94 94),(R Z6200 u99 99),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z7544 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u127 Z3259 127),Z4909⟩,⟨⟨Z960,(R Z6587 u99 99),Z960,Z960⟩,(R (R Z2397 u106 106) u112 112),Z3525,Z5146⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5607,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1264 90),(R Z6870 u68 68),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u127 Z2847 127),Z3829⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5976 u24 24) u68 68) u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1522 u26 26),(R (R Z7318 u24 24) u88 88),(R Z1522 u26 26),(R Z1522 u26 26)⟩,(R u63 Z3128 63),Z4546⟩,⟨⟨(R u79 Z745 79),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2086,(R (R Z7566 u24 24) u88 88),Z2086,Z2086⟩,(R Z3316 u112 112),(R (R Z4948 u48 48) u112 112)⟩,⟨⟨Z984,Z6660,Z984,Z984⟩,(R u113 Z2534 113),Z3591,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5290,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1063,(R Z6740 u68 68),Z1063,Z1063⟩,(R Z2671 u36 36),Z3668⟩,⟨⟨(R u79 Z328 79),Z5706,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1345,(R (R Z6971 u92 92) u94 94),Z1345,Z1345⟩,(R u113 Z2943 113),Z3881⟩,⟨⟨(R u15 Z622 15),Z6044,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7499 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3201,Z4773⟩,⟨⟨(R u79 Z787 79),(R (R Z6395 u24 24) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 Z2219 108),(R (R Z7827 u104 104) u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3394,(R (R (R Z5038 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5359 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R (R (R (R Z6794 u24 24) u68 68) u88 88) u92 92),Z1095,Z1095⟩,Z2753,Z3735⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R Z5824 u48 48) u112 112),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1412,(R (R Z7091 u24 24) u88 88),Z1412,Z1412⟩,(R (R Z3012 u106 106) u114 114),Z4186⟩,⟨⟨Z684,(R (R Z6116 u24 24) u88 88),Z684,Z684⟩,⟨(R u102 Z1907 102),(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u63 Z3247 63),Z4878⟩,⟨⟨(R u90 Z901 90),(R (R Z6499 u94 94) u99 99),(R u90 Z901 90),(R u90 Z901 90)⟩,Z2347,Z3465,Z5116⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5460 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,(R (R (R Z6832 u68 68) u94 94) u104 104),Z1168,Z1168⟩,(R u102 Z2799 102),Z3795⟩,⟨⟨(R Z480 u26 26),(R (R Z5863 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1497 u94 94),(R (R Z7231 u92 92) u104 104),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z3084,(R (R Z4299 u48 48) u112 112)⟩,⟨⟨(R Z722 u94 94),(R (R Z6238 u24 24) u88 88),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2002,(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),Z2002,Z2002⟩,(R u63 Z3265 63),Z4920⟩,⟨⟨Z964,(R Z6600 u99 99),Z964,Z964⟩,(R u63 (R u15 Z2421 15) 63),Z3536,(R (R (R Z5174 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R (R Z5639 u48 48) u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u90 Z1271 90),(R (R Z6878 u68 68) u116 116),(R u90 Z1271 90),(R u90 Z1271 90)⟩,Z2859,Z3843⟩,⟨⟨(R u79 Z550 79),(R (R Z5994 u68 68) u99 99),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7374 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3152 127),(R (R (R Z4658 u48 48) u106 106) u112 112)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z6366 u24 24) u88 88) u99 99),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2121,(R (R Z7641 u92 92) u94 94),Z2121,Z2121⟩,Z3320,Z4979⟩,⟨⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z6700,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,(R u49 Z2543 49),Z3613,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5299 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R (R (R Z6750 u24 24) u68 68) u88 88),Z1072,Z1072⟩,(R u49 Z2706 49),Z3691⟩,⟨⟨(R u79 Z341 79),(R Z5736 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1388 u92 92),(R Z7018 u104 104),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2956 113),Z3885⟩,⟨⟨(R u79 Z646 79),Z6052,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z7504 u24 24) u88 88) u92 92),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3224,Z4782⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6400 u24 24) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u108 (R u100 Z2288 100) 108),Z3417,(R (R Z5051 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5370,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1109,(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),Z1109,Z1109⟩,Z2775,Z3747⟩,⟨⟨(R u1 Z414 1),(R (R Z5834 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1418 u26 26),(R (R Z7107 u92 92) u94 94),(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u63 Z3035 63),Z4234⟩,⟨⟨Z691,(R Z6144 u104 104),Z691,Z691⟩,⟨(R u102 (R u98 Z1956 98) 102),(R (R (R Z7533 u24 24) u88 88) u99 99),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,(R u127 Z3251 127),(R (R Z4890 u48 48) u112 112)⟩,⟨⟨Z924,(R Z6512 u94 94),Z924,Z924⟩,Z2358,Z3491,(R Z5131 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5504 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z6853 u68 68) u99 99) u116 116),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u63 Z2814 63),Z3810⟩,⟨⟨(R Z485 u26 26),(R (R Z5870 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1504,(R Z7277 u104 104),Z1504,Z1504⟩,(R Z3095 u44 44),Z4450⟩,⟨⟨(R u15 Z730 15),(R Z6324 u104 104),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z2028 u99 99) u104 104),(R (R (R Z7554 u24 24) u88 88) u116 116),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,(R u63 Z3271 63),(R Z4930 u106 106)⟩,⟨⟨Z969,Z6622,Z969,Z969⟩,(R u49 Z2509 49),Z3543,(R (R Z5187 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u102 Z283 102),Z5652,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 Z1322 90),(R Z6889 u92 92),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R Z2884 u24 24),Z3858⟩,⟨⟨(R u79 Z557 79),(R Z5999 u68 68),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3163 127),(R (R Z4710 u48 48) u112 112)⟩,⟨⟨(R u79 Z753 79),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R (R Z7670 u92 92) u104 104) u116 116),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3328,Z4989⟩,⟨⟨(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116),(R Z6714 u68 68),(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116),(R (R (R (R Z1022 u68 68) u88 88) u92 92) u116 116)⟩,(R u49 Z2550 49),Z3617,Z5245⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z5309 u48 48) u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1081,(R (R Z6757 u68 68) u104 104),Z1081,Z1081⟩,(R u49 Z2719 49),Z3703⟩,⟨⟨Z353,(R (R Z5747 u48 48) u112 112),Z353,Z353⟩,⟨Z1393,(R (R Z7068 u24 24) u88 88),Z1393,Z1393⟩,Z2977,(R (R Z4034 u48 48) u112 112)⟩,⟨⟨(R u79 Z657 79),(R Z6068 u99 99),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1894 u38 38),(R (R (R (R Z7509 u24 24) u88 88) u92 92) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z3228 u94 94),(R (R Z4834 u48 48) u112 112)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6448,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2312,Z3434,Z5060⟩⟩,⟨⟨⟨Z158,(R (R (R Z5399 u48 48) u106 106) u112 112),Z158,Z158⟩,⟨(R Z1125 u88 88),(R (R (R Z6804 u24 24) u68 68) u88 88),(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R Z2779 u38 38),Z3765⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1464,(R Z7177 u94 94),Z1464,Z1464⟩,(R u127 Z3051 127),Z4246⟩,⟨⟨Z704,Z6176,Z704,Z704⟩,⟨(R u102 (R u98 Z1967 98) 102),(R (R (R Z7538 u24 24) u88 88) u99 99),(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,(R u127 Z3255 127),(R (R Z4898 u48 48) u112 112)⟩,⟨⟨Z949,(R Z6571 u99 99),Z949,Z949⟩,(R u102 Z2382 102),Z3517,Z5137⟩⟩,⟨⟨⟨Z244,(R Z5601 u106 106),Z244,Z244⟩,⟨(R Z1256 u26 26),(R (R Z6863 u68 68) u104 104),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u127 Z2837 127),Z3816⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R Z5956 u68 68),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨Z1514,(R (R (R Z7309 u24 24) u88 88) u94 94),Z1514,Z1514⟩,(R u108 Z3109 108),(R (R Z4498 u48 48) u112 112)⟩,⟨⟨(R u15 Z741 15),Z6344,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R Z7562 u24 24) u88 88),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,(R u127 Z3294 127),Z4936⟩,⟨⟨Z974,(R Z6640 u104 104),Z974,Z974⟩,(R u49 Z2518 49),Z3572,Z5192⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5661,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R Z6948 u24 24) u88 88) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3864⟩,⟨⟨(R Z587 u44 44),(R Z6008 u68 68),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1629,(R (R Z7410 u24 24) u88 88),Z1629,Z1629⟩,Z3177,Z4756⟩,⟨⟨(R u15 Z759 15),(R (R Z6378 u24 24) u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2146,(R (R (R Z7698 u94 94) u99 99) u104 104),Z2146,Z2146⟩,Z3355,Z4997⟩,⟨⟨Z1038,(R Z6723 u68 68),Z1038,Z1038⟩,(R u49 Z2610 49),Z3642,Z5256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5266,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1053,(R Z6731 u68 68),Z1053,Z1053⟩,Z2665,Z3661⟩,⟨⟨(R u15 Z309 15),(R (R Z5702 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R (R (R Z6956 u24 24) u88 88) u116 116),Z1341,Z1341⟩,(R u49 Z2929 49),Z3875⟩,⟨⟨Z618,Z6032,Z618,Z618⟩,⟨(R (R Z1655 u92 92) u94 94),(R (R (R Z7494 u24 24) u88 88) u104 104),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,Z3197,Z4767⟩,⟨⟨(R u15 Z766 15),(R (R (R Z6391 u24 24) u88 88) u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2212 u44 44),(R (R Z7781 u99 99) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3378,Z5010⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5348 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1086,(R (R (R Z6765 u24 24) u68 68) u88 88),Z1086,Z1086⟩,(R u113 Z2744 113),Z3722⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z5752,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1403,(R (R Z7087 u24 24) u88 88),Z1403,Z1403⟩,(R u90 Z2995 90),Z4142⟩,⟨⟨Z671,Z6096,Z671,Z671⟩,⟨(R u102 Z1901 102),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u63 Z3239 63),Z4858⟩,⟨⟨Z887,(R Z6472 u92 92),Z887,Z887⟩,Z2343,Z3458,Z5072⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5412 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R (R Z6823 u68 68) u92 92),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u102 Z2793 102),Z3774⟩,⟨⟨Z459,(R (R Z5857 u48 48) u112 112),Z459,Z459⟩,⟨(R Z1494 u94 94),(R (R Z7211 u24 24) u88 88),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u127 Z3063 127),Z4294⟩,⟨⟨Z719,(R Z6208 u104 104),Z719,Z719⟩,⟨Z1977,(R (R Z7545 u24 24) u88 88),Z1977,Z1977⟩,(R u127 Z3260 127),Z4910⟩,⟨⟨Z961,(R Z6588 u99 99),Z961,Z961⟩,Z2401,Z3527,Z5147⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5628 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1265 90),(R (R Z6871 u68 68) u116 116),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u127 Z2849 127),Z3830⟩,⟨⟨(R u79 Z539 79),(R Z5978 u68 68),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1525 u26 26),(R (R Z7319 u24 24) u88 88),(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R u63 Z3136 63),Z4550⟩,⟨⟨(R u79 Z746 79),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2095,(R (R (R Z7634 u92 92) u94 94) u99 99),Z2095,Z2095⟩,Z3317,Z4950⟩,⟨⟨Z985,Z6668,Z985,Z985⟩,(R u113 Z2538 113),Z3595,(R (R Z5218 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5294 u48 48) u106 106) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1069,(R (R Z6741 u68 68) u104 104),Z1069,Z1069⟩,(R Z2672 u36 36),Z3686⟩,⟨⟨(R u79 Z331 79),Z5707,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,(R (R Z6975 u92 92) u104 104),Z1355,Z1355⟩,(R u113 Z2946 113),Z3882⟩,⟨⟨(R u15 Z632 15),(R (R Z6046 u24 24) u88 88),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7500 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3208,Z4776⟩,⟨⟨(R u79 Z789 79),(R (R Z6396 u24 24) u88 88),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2241 u99 99),(R Z7829 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3397,(R Z5041 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5361,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),Z1096,Z1096⟩,Z2755,Z3739⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R (R Z5828 u48 48) u112 112),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1413,(R (R (R Z7092 u24 24) u88 88) u116 116),Z1413,Z1413⟩,Z3018,Z4190⟩,⟨⟨Z688,Z6120,Z688,Z688⟩,⟨Z1913,(R (R (R Z7520 u24 24) u88 88) u94 94),Z1913,Z1913⟩,(R u127 Z3248 127),(R (R Z4879 u48 48) u112 112)⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R (R Z6500 u94 94) u99 99),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,Z2348,Z3467,(R Z5120 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,(R (R Z6833 u68 68) u94 94),Z1171,Z1171⟩,(R Z2801 u114 114),Z3797⟩,⟨⟨(R Z482 u26 26),(R (R Z5864 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1499,(R (R Z7241 u94 94) u104 104),Z1499,Z1499⟩,Z3086,Z4302⟩,⟨⟨(R Z723 u94 94),(R Z6260 u99 99),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R (R Z7550 u24 24) u88 88) u104 104),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u63 Z3266 63),Z4921⟩,⟨⟨Z965,(R Z6604 u104 104),Z965,Z965⟩,(R u127 (R u79 Z2443 79) 127),Z3538,(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u102 Z277 102),(R (R Z5643 u48 48) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1277,(R Z6880 u68 68),Z1277,Z1277⟩,Z2871,Z3847⟩,⟨⟨(R u79 Z551 79),(R (R Z5995 u68 68) u99 99),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7393,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3153 127),(R (R (R Z4659 u48 48) u106 106) u112 112)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z6368 u24 24) u88 88) u99 99),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z7656 u92 92) u99 99),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3321,Z4980⟩,⟨⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R Z6702 u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,(R u49 Z2545 49),Z3614,(R Z5240 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5303 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1074,(R (R Z6752 u68 68) u92 92),Z1074,Z1074⟩,(R u49 Z2707 49),Z3692⟩,⟨⟨(R u79 Z343 79),(R Z5737 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1389 u92 92),(R (R Z7019 u104 104) u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2958 113),Z3886⟩,⟨⟨(R u79 Z647 79),(R Z6056 u92 92),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z1871,Z1871⟩,(R Z3225 u94 94),Z4783⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6416 u99 99),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R u108 (R Z2291 u106 106) 108) u112 112),Z3418,(R (R Z5052 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5371,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1121,(R (R (R Z6800 u24 24) u68 68) u88 88),Z1121,Z1121⟩,(R Z2776 u38 38),Z3749⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1420 u26 26),(R Z7114 u92 92),(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u63 Z3037 63),(R (R Z4237 u48 48) u112 112)⟩,⟨⟨Z694,Z6148,Z694,Z694⟩,⟨(R u102 (R u98 Z1957 98) 102),(R (R (R Z7535 u24 24) u88 88) u99 99),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,(R u127 Z3252 127),Z4891⟩,⟨⟨Z934,(R Z6520 u94 94),Z934,Z934⟩,Z2367,Z3493,(R (R Z5134 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5587,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R Z6857 u68 68),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u63 Z2815 63),Z3811⟩,⟨⟨(R u90 Z488 90),(R (R Z5871 u48 48) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1508,(R Z7287 u116 116),Z1508,Z1508⟩,(R Z3096 u44 44),(R (R Z4454 u48 48) u112 112)⟩,⟨⟨(R u15 Z731 15),Z6328,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2029 u99 99),(R (R Z7555 u24 24) u88 88),(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u63 Z3273 63),(R (R Z4933 u48 48) u112 112)⟩,⟨⟨Z970,Z6624,Z970,Z970⟩,(R u49 Z2510 49),Z3553,(R (R Z5188 u48 48) u112 112)⟩⟩,⟨⟨⟨Z287,(R Z5656 u106 106),Z287,Z287⟩,⟨(R u90 Z1323 90),(R (R Z6903 u24 24) u88 88),(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R (R Z2906 u104 104) u116 116),Z3860⟩,⟨⟨Z565,(R Z6000 u68 68),Z565,Z565⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7407 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3164 127),(R (R Z4718 u48 48) u112 112)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2135 u97 97),(R (R Z7682 u92 92) u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3351,Z4990⟩,⟨⟨Z1023,(R (R (R Z6717 u24 24) u68 68) u88 88),Z1023,Z1023⟩,Z2594,Z3618,Z5246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5310,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z6758 u68 68),Z1082,Z1082⟩,(R u113 Z2727 113),Z3708⟩,⟨⟨Z354,(R (R Z5748 u48 48) u112 112),Z354,Z354⟩,⟨Z1399,(R (R Z7082 u24 24) u88 88),Z1399,Z1399⟩,(R Z2987 u26 26),Z4078⟩,⟨⟨(R u79 Z658 79),Z6072,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z7510 u24 24) u88 88) u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z3229 u94 94),Z4836⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6452 u92 92) u94 94),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2318,Z3437,Z5061⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5404 u48 48) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z6805 u24 24) u68 68) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u102 Z2782 102),Z3767⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1465,(R (R Z7188 u24 24) u88 88),Z1465,Z1465⟩,(R u127 Z3056 127),Z4250⟩,⟨⟨Z708,(R (R Z6178 u24 24) u88 88),Z708,Z708⟩,⟨(R u102 (R u98 Z1968 98) 102),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,(R u127 Z3256 127),(R (R Z4899 u48 48) u112 112)⟩,⟨⟨Z950,(R Z6572 u99 99),Z950,Z950⟩,(R u102 Z2383 102),Z3521,(R Z5141 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z5604 u48 48) u112 112),Z247,Z247⟩,⟨(R Z1259 u26 26),(R (R Z6865 u68 68) u104 104),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u127 Z2840 127),Z3817⟩,⟨⟨Z512,(R Z5960 u68 68),Z512,Z512⟩,⟨Z1515,(R (R (R Z7313 u24 24) u88 88) u104 104),Z1515,Z1515⟩,(R (R Z3119 u92 92) u116 116),Z4510⟩,⟨⟨(R u79 Z742 79),Z6348,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7563 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3295 127),Z4940⟩,⟨⟨Z978,(R Z6646 u104 104),Z978,Z978⟩,(R u49 Z2524 49),Z3585,Z5195⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5662,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R Z6950 u24 24) u88 88) u99 99),(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3866⟩,⟨⟨(R Z588 u44 44),(R Z6013 u68 68),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1630 u24 24),(R Z7436 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z3186,Z4757⟩,⟨⟨(R u15 Z760 15),(R (R Z6380 u24 24) u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2155,(R (R (R Z7715 u94 94) u104 104) u116 116),Z2155,Z2155⟩,Z3357,Z5001⟩,⟨⟨Z1046,(R (R Z6724 u68 68) u104 104),Z1046,Z1046⟩,(R u113 Z2633 113),Z3644,Z5257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5267,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1057,(R (R (R Z6734 u24 24) u68 68) u88 88),Z1057,Z1057⟩,(R Z2668 u36 36),Z3663⟩,⟨⟨(R u15 Z315 15),(R (R Z5703 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1343,(R (R Z6957 u24 24) u88 88),Z1343,Z1343⟩,(R u49 Z2932 49),Z3879⟩,⟨⟨(R u15 Z620 15),Z6036,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z7497 u24 24) u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z3199,Z4771⟩,⟨⟨(R u79 Z785 79),(R (R (R Z6392 u24 24) u88 88) u116 116),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2214 u44 44),(R Z7819 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3380,Z5011⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5350,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1093,(R (R (R Z6779 u24 24) u68 68) u88 88),Z1093,Z1093⟩,(R u113 Z2745 113),Z3724⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5818 u106 106),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1404,(R (R (R Z7088 u24 24) u88 88) u104 104),Z1404,Z1404⟩,(R u90 Z2998 90),Z4146⟩,⟨⟨Z676,Z6100,Z676,Z676⟩,⟨(R u102 Z1905 102),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z3241 63),(R Z4876 u106 106)⟩,⟨⟨(R Z888 u26 26),(R Z6480 u92 92),(R Z888 u26 26),(R Z888 u26 26)⟩,Z2344,Z3460,(R (R Z5084 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5413 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R (R Z6825 u68 68) u92 92),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2794,Z3793⟩,⟨⟨Z460,(R (R Z5858 u48 48) u112 112),Z460,Z460⟩,⟨(R Z1495 u94 94),(R (R (R Z7212 u24 24) u88 88) u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z3071,(R (R Z4297 u48 48) u112 112)⟩,⟨⟨(R Z720 u94 94),(R Z6222 u116 116),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1978,(R (R (R Z7546 u24 24) u88 88) u104 104),Z1978,Z1978⟩,(R u127 Z3261 127),(R (R Z4917 u48 48) u112 112)⟩,⟨⟨Z962,(R Z6594 u99 99),Z962,Z962⟩,(R u63 (R u15 Z2417 15) 63),Z3528,(R (R Z5168 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R (R Z5634 u48 48) u106 106) u112 112),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u90 Z1267 90),(R Z6872 u68 68),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u127 Z2850 127),Z3832⟩,⟨⟨(R u79 Z543 79),(R (R Z5986 u68 68) u94 94),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7349 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z3140 63),(R (R Z4634 u48 48) u112 112)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2107,(R (R Z7635 u92 92) u94 94),Z2107,Z2107⟩,Z3318,Z4951⟩,⟨⟨Z986,Z6672,Z986,Z986⟩,(R (R u113 (R Z2540 u97 97) 113) u114 114),Z3602,Z5220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5296 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,(R Z6742 u68 68),Z1070,Z1070⟩,(R Z2673 u36 36),Z3689⟩,⟨⟨(R u79 Z334 79),(R (R Z5728 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1356,(R Z6978 u92 92),Z1356,Z1356⟩,(R u113 Z2947 113),Z3883⟩,⟨⟨(R u15 Z634 15),(R (R Z6047 u24 24) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z3214,(R Z4777 u106 106)⟩,⟨⟨(R u79 Z790 79),(R (R Z6398 u24 24) u88 88),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z7831 u104 104) u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3412,(R (R Z5047 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5362,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1100 u24 24),(R (R (R (R Z6797 u24 24) u68 68) u88 88) u99 99),(R Z1100 u24 24),(R Z1100 u24 24)⟩,Z2768,Z3741⟩,⟨⟨Z406,Z5829,Z406,Z406⟩,⟨Z1414,(R (R Z7093 u24 24) u88 88),Z1414,Z1414⟩,(R u63 Z3024 63),Z4206⟩,⟨⟨Z689,(R Z6136 u99 99),Z689,Z689⟩,⟨(R Z1923 u97 97),(R (R (R Z7521 u24 24) u88 88) u94 94),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3249 127),(R (R (R Z4885 u48 48) u106 106) u112 112)⟩,⟨⟨Z917,(R Z6504 u94 94),Z917,Z917⟩,Z2354,Z3488,Z5125⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5495 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),(R (R Z6848 u68 68) u99 99),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u63 Z2808 63),Z3799⟩,⟨⟨(R Z483 u26 26),(R (R Z5865 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1502,(R Z7272 u104 104),Z1502,Z1502⟩,(R Z3092 u44 44),(R (R Z4354 u48 48) u112 112)⟩,⟨⟨(R u15 Z726 15),(R (R Z6294 u24 24) u88 88),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z2025 u99 99) u104 104),(R (R (R Z7551 u24 24) u88 88) u104 104),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,(R u63 Z3268 63),Z4924⟩,⟨⟨Z966,Z6608,Z966,Z966⟩,(R u127 (R u79 Z2446 79) 127),Z3539,(R (R Z5179 u48 48) u112 112)⟩⟩,⟨⟨⟨Z281,(R (R Z5647 u48 48) u112 112),Z281,Z281⟩,⟨Z1280,Z6884,Z1280,Z1280⟩,Z2873,Z3848⟩,⟨⟨(R u79 Z555 79),(R (R Z5996 u68 68) u99 99),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3154 127),(R (R Z4678 u48 48) u112 112)⟩,⟨⟨(R u79 Z751 79),(R (R Z6370 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7663 u92 92),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3324,(R Z4984 u106 106)⟩,⟨⟨(R (R (R Z1020 u68 68) u92 92) u116 116),Z6712,(R (R (R Z1020 u68 68) u92 92) u116 116),(R (R (R Z1020 u68 68) u92 92) u116 116)⟩,(R u49 Z2546 49),Z3615,(R (R Z5243 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5307 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,(R (R Z6755 u68 68) u99 99),Z1075,Z1075⟩,(R u49 Z2712 49),Z3697⟩,⟨⟨(R u79 Z344 79),(R (R Z5739 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1390 u92 92),(R Z7021 u104 104),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2961,Z3986⟩,⟨⟨(R u79 Z648 79),(R Z6060 u94 94),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1892 u38 38),(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z3226 u94 94),(R (R Z4795 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6428,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2295,Z3432,(R (R Z5053 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5372,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z6802 u24 24) u68 68) u88 88),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R Z2777 u38 38),Z3756⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R Z7154 u104 104),Z1447,Z1447⟩,(R u127 Z3045 127),(R (R Z4238 u48 48) u112 112)⟩,⟨⟨Z695,Z6156,Z695,Z695⟩,⟨(R u102 Z1959 102),(R (R (R (R Z7536 u24 24) u88 88) u99 99) u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z3253 127),(R (R Z4894 u48 48) u112 112)⟩,⟨⟨Z935,(R Z6528 u94 94),Z935,Z935⟩,(R (R Z2370 u38 38) u48 48),Z3495,Z5135⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5594 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R Z6859 u68 68),Z1181,Z1181⟩,(R u63 Z2823 63),Z3813⟩,⟨⟨(R u90 Z491 90),(R Z5918 u99 99),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1509,(R Z7296 u94 94),Z1509,Z1509⟩,(R Z3097 u44 44),Z4466⟩,⟨⟨(R u15 Z732 15),Z6336,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2040,(R (R Z7556 u24 24) u88 88),Z2040,Z2040⟩,(R u127 Z3291 127),Z4934⟩,⟨⟨Z972,Z6628,Z972,Z972⟩,(R u49 Z2514 49),Z3557,(R (R Z5189 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z5659 u48 48) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1324 90),(R (R Z6932 u24 24) u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R (R Z2907 u88 88) u116 116),Z3861⟩,⟨⟨Z579,(R (R Z6002 u68 68) u104 104),Z579,Z579⟩,⟨Z1606,(R (R (R Z7408 u24 24) u88 88) u116 116),Z1606,Z1606⟩,(R u127 Z3165 127),(R (R Z4747 u48 48) u112 112)⟩,⟨⟨(R u79 Z755 79),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2142,(R Z7683 u92 92),Z2142,Z2142⟩,Z3352,Z4991⟩,⟨⟨Z1025,(R (R Z6719 u68 68) u92 92),Z1025,Z1025⟩,(R u49 Z2597 49),Z3619,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5312,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1083,(R Z6760 u68 68),Z1083,Z1083⟩,(R u113 Z2731 113),Z3716⟩,⟨⟨Z366,(R (R Z5749 u48 48) u112 112),Z366,Z366⟩,⟨Z1400,(R (R (R Z7083 u24 24) u88 88) u92 92),Z1400,Z1400⟩,(R Z2989 u26 26),Z4122⟩,⟨⟨(R u79 Z659 79),(R Z6076 u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1897,(R (R (R Z7511 u24 24) u88 88) u92 92),Z1897,Z1897⟩,(R u63 Z3233 63),Z4838⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6460 u92 92) u99 99),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2319,Z3451,Z5062⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5405,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1127 u94 94),(R (R (R Z6820 u68 68) u92 92) u99 99),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2783,Z3769⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R (R (R Z7203 u24 24) u88 88) u92 92),Z1470,Z1470⟩,(R u127 Z3057 127),Z4262⟩,⟨⟨Z710,(R (R Z6180 u24 24) u88 88),Z710,Z710⟩,⟨(R u102 (R u98 Z1969 98) 102),(R (R Z7542 u24 24) u88 88),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,(R u127 Z3257 127),(R (R Z4900 u48 48) u112 112)⟩,⟨⟨Z951,(R (R Z6576 u99 99) u104 104),Z951,Z951⟩,Z2384,Z3522,(R (R Z5144 u48 48) u112 112)⟩⟩,⟨⟨⟨Z258,Z5605,Z258,Z258⟩,⟨(R Z1260 u26 26),(R (R (R Z6866 u68 68) u104 104) u116 116),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u127 Z2841 127),Z3823⟩,⟨⟨(R u15 Z518 15),(R Z5964 u68 68),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1516,(R (R Z7316 u24 24) u88 88),Z1516,Z1516⟩,Z3124,Z4534⟩,⟨⟨(R u79 Z743 79),(R (R Z6350 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,(R (R (R Z7564 u24 24) u88 88) u116 116),Z2083,Z2083⟩,(R u127 Z3297 127),Z4941⟩,⟨⟨Z979,(R Z6648 u104 104),Z979,Z979⟩,(R u113 Z2530 113),Z3587,Z5197⟩⟩,⟨⟨⟨Z300,(R (R (R Z5689 u48 48) u106 106) u112 112),Z300,Z300⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R Z6951 u24 24) u88 88),(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,Z2912,Z3868⟩,⟨⟨(R u108 Z595 108),(R Z6016 u68 68),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1631 u24 24),(R Z7440 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z3194,Z4760⟩,⟨⟨(R u15 Z761 15),(R (R Z6386 u24 24) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z7729 u94 94),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,Z3359,Z5007⟩,⟨⟨Z1048,(R Z6725 u68 68),Z1048,Z1048⟩,(R u113 Z2635 113),Z3645,(R Z5261 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5288 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1058,(R (R Z6739 u68 68) u99 99),Z1058,Z1058⟩,(R Z2670 u36 36),Z3665⟩,⟨⟨(R u15 Z318 15),(R (R Z5704 u48 48) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1344,(R (R Z6958 u24 24) u88 88),Z1344,Z1344⟩,(R u113 Z2940 113),Z3880⟩,⟨⟨(R u15 Z621 15),Z6042,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7498 u24 24) u88 88) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3200,Z4772⟩,⟨⟨(R u79 Z786 79),(R (R Z6394 u24 24) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z2218 108),(R (R Z7820 u104 104) u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3392,(R (R Z5032 u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,Z5352,Z88,Z88⟩,⟨Z1094,(R (R (R Z6793 u24 24) u68 68) u88 88),Z1094,Z1094⟩,Z2750,Z3733⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z5819 u48 48) u106 106) u112 112),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1411,(R (R Z7089 u24 24) u88 88),Z1411,Z1411⟩,(R u90 Z3004 90),(R (R Z4174 u48 48) u112 112)⟩,⟨⟨Z682,(R (R Z6114 u24 24) u88 88),Z682,Z682⟩,⟨(R u102 Z1906 102),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u63 Z3242 63),Z4877⟩,⟨⟨(R Z889 u26 26),(R (R Z6482 u92 92) u116 116),(R Z889 u26 26),(R Z889 u26 26)⟩,Z2345,Z3464,Z5086⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5414 u48 48) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1167,(R (R (R Z6826 u68 68) u92 92) u116 116),Z1167,Z1167⟩,(R u102 Z2795 102),Z3794⟩,⟨⟨Z472,(R (R Z5859 u48 48) u112 112),Z472,Z472⟩,⟨(R Z1496 u94 94),(R (R Z7213 u24 24) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z3075,(R (R Z4298 u48 48) u112 112)⟩,⟨⟨(R Z721 u94 94),Z6228,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2001,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2001,Z2001⟩,(R u127 Z3263 127),Z4919⟩,⟨⟨Z963,(R Z6596 u99 99),Z963,Z963⟩,(R u63 (R u15 Z2420 15) 63),Z3531,(R Z5173 u106 106)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5636 u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1268 90),(R Z6873 u68 68),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u127 Z2852 127),Z3842⟩,⟨⟨(R u79 Z544 79),(R (R Z5988 u68 68) u94 94),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7351 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3151 127),(R (R (R Z4657 u48 48) u106 106) u112 112)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2108,(R (R Z7639 u92 92) u94 94),Z2108,Z2108⟩,Z3319,(R (R Z4962 u48 48) u112 112)⟩,⟨⟨Z990,Z6696,Z990,Z990⟩,(R u49 Z2542 49),Z3604,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5297 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1071,(R Z6744 u68 68),Z1071,Z1071⟩,(R u49 Z2705 49),Z3690⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R Z6990 u94 94),Z1366,Z1366⟩,(R u113 Z2955 113),Z3884⟩,⟨⟨(R u79 Z645 79),(R (R Z6048 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1788 u36 36),(R (R (R (R Z7503 u24 24) u88 88) u92 92) u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3220,(R (R Z4780 u48 48) u112 112)⟩,⟨⟨(R u79 Z792 79),(R (R Z6399 u24 24) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u108 (R u100 Z2277 100) 108),Z3413,Z5050⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5369 u48 48) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,(R (R (R Z6798 u24 24) u68 68) u88 88),Z1108,Z1108⟩,(R Z2774 u38 38),Z3746⟩,⟨⟨(R u1 Z411 1),(R (R Z5833 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1415 u26 26),(R (R Z7094 u24 24) u88 88),(R Z1415 u26 26),(R Z1415 u26 26)⟩,(R u63 Z3025 63),Z4210⟩,⟨⟨Z690,Z6140,Z690,Z690⟩,⟨(R u102 (R u98 Z1955 98) 102),(R (R (R (R Z7532 u24 24) u88 88) u99 99) u104 104),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,(R u127 Z3250 127),(R Z4886 u106 106)⟩,⟨⟨Z922,(R (R Z6508 u94 94) u104 104),Z922,Z922⟩,Z2355,Z3489,Z5127⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5503 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R (R Z6852 u68 68) u99 99),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u63 Z2811 63),Z3800⟩,⟨⟨(R Z484 u26 26),(R (R Z5869 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1503,(R Z7274 u104 104),Z1503,Z1503⟩,(R Z3094 u44 44),Z4426⟩,⟨⟨(R u15 Z728 15),(R (R Z6296 u24 24) u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2027 u104 104),(R (R Z7553 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3269 63),Z4926⟩,⟨⟨Z967,Z6616,Z967,Z967⟩,(R u127 (R u79 Z2447 79) 127),Z3540,(R (R Z5183 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u102 Z282 102),(R (R Z5648 u48 48) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1287,(R (R Z6887 u24 24) u88 88),Z1287,Z1287⟩,(R Z2883 u24 24),Z3854⟩,⟨⟨(R u79 Z556 79),(R Z5998 u68 68),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3162 127),(R (R Z4694 u48 48) u112 112)⟩,⟨⟨(R u79 Z752 79),(R (R Z6372 u24 24) u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7669 u92 92) u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3326,(R (R Z4987 u48 48) u112 112)⟩,⟨⟨(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116),(R Z6713 u68 68),(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116),(R (R (R (R Z1021 u68 68) u88 88) u92 92) u116 116)⟩,(R u49 Z2548 49),Z3616,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5308 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z6756 u68 68),Z1076,Z1076⟩,(R u49 Z2717 49),Z3701⟩,⟨⟨(R u79 Z346 79),(R (R Z5743 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1392 u92 92),(R (R Z7039 u24 24) u88 88),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2965,Z4002⟩,⟨⟨(R u79 Z656 79),(R Z6067 u99 99),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z7508 u24 24) u88 88) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z3227 u94 94),(R (R Z4809 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6444,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2300,Z3433,Z5054⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z5393 u48 48) u112 112),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R Z2778 u38 38),Z3763⟩,⟨⟨(R u65 Z434 65),(R Z5845 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R (R Z7174 u24 24) u88 88),Z1452,Z1452⟩,(R u127 Z3049 127),Z4242⟩,⟨⟨Z702,Z6164,Z702,Z702⟩,⟨(R u102 Z1960 102),(R (R (R Z7537 u24 24) u88 88) u99 99),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3254 127),Z4895⟩,⟨⟨Z948,(R Z6532 u94 94),Z948,Z948⟩,(R (R Z2372 u38 38) u48 48),Z3496,Z5136⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5596,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R (R Z6860 u68 68) u116 116),Z1235,Z1235⟩,(R u127 Z2834 127),Z3814⟩,⟨⟨(R u90 Z497 90),(R Z5955 u68 68),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1510,(R (R (R Z7308 u24 24) u88 88) u92 92),Z1510,Z1510⟩,(R u108 Z3100 108),Z4470⟩,⟨⟨(R u15 Z737 15),Z6342,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z7561 u24 24) u88 88) u116 116),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,(R u127 Z3292 127),Z4935⟩,⟨⟨Z973,(R Z6632 u104 104),Z973,Z973⟩,(R u49 Z2515 49),Z3561,Z5191⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5660,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 Z1334 90),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3863⟩,⟨⟨Z586,(R (R Z6004 u68 68) u104 104),Z586,Z586⟩,⟨(R Z1628 u24 24),(R (R Z7409 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u127 Z3166 127),Z4750⟩,⟨⟨(R u79 Z757 79),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2143,(R Z7684 u92 92),Z2143,Z2143⟩,Z3353,(R Z4995 u106 106)⟩,⟨⟨Z1037,(R (R Z6722 u68 68) u99 99),Z1037,Z1037⟩,(R u49 Z2598 49),Z3620,(R (R Z5254 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5323 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1084,(R (R Z6761 u68 68) u116 116),Z1084,Z1084⟩,(R u113 Z2733 113),Z3718⟩,⟨⟨(R Z377 u24 24),Z5750,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1401,(R (R (R Z7084 u24 24) u88 88) u94 94),Z1401,Z1401⟩,(R Z2990 u26 26),Z4126⟩,⟨⟨(R u79 Z660 79),Z6080,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1899 102),(R (R (R (R Z7513 u24 24) u88 88) u94 94) u99 99),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z3235 63),Z4848⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6464 u92 92),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2326,Z3452,(R (R Z5069 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5408 u48 48) u112 112),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z6821 u68 68) u92 92),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R u102 Z2787 102),Z3771⟩,⟨⟨(R u65 Z452 65),(R Z5851 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,(R (R (R Z7204 u24 24) u88 88) u94 94),Z1471,Z1471⟩,(R u127 Z3061 127),Z4266⟩,⟨⟨Z715,(R Z6186 u92 92),Z715,Z715⟩,⟨(R u102 Z1970 102),(R (R (R Z7543 u24 24) u88 88) u116 116),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u127 Z3258 127),Z4908⟩,⟨⟨Z952,(R Z6580 u99 99),Z952,Z952⟩,(R u102 Z2394 102),Z3524,Z5145⟩⟩,⟨⟨⟨Z261,Z5606,Z261,Z261⟩,⟨(R u90 Z1262 90),(R (R Z6868 u68 68) u104 104),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u127 Z2846 127),Z3826⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1520,(R (R (R Z7317 u24 24) u88 88) u116 116),Z1520,Z1520⟩,(R u63 Z3127 63),(R (R Z4538 u48 48) u112 112)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2084,(R (R (R Z7565 u24 24) u88 88) u116 116),Z2084,Z2084⟩,(R u127 Z3299 127),(R Z4945 u106 106)⟩,⟨⟨Z980,(R Z6652 u104 104),Z980,Z980⟩,(R u113 Z2531 113),Z3589,(R (R Z5204 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z5692 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R (R Z6952 u24 24) u88 88) u104 104),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,(R u49 Z2920 49),Z3873⟩,⟨⟨(R u108 Z604 108),(R Z6024 u68 68),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z7489 u24 24) u88 88) u92 92),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,Z3195,(R Z4761 u106 106)⟩,⟨⟨(R u15 Z763 15),(R (R Z6388 u24 24) u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2189,(R (R Z7776 u99 99) u104 104),Z2189,Z2189⟩,Z3372,(R (R Z5008 u48 48) u112 112)⟩,⟨⟨Z1051,(R (R Z6728 u68 68) u116 116),Z1051,Z1051⟩,Z2652,Z3649,(R (R Z5264 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17526 ok17526)
