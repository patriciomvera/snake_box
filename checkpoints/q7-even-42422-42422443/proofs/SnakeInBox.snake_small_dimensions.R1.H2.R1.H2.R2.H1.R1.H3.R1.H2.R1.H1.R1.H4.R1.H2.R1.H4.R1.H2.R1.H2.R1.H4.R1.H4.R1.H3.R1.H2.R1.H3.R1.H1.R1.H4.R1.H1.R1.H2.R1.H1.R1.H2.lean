import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s27293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 58827831894059) (lf 7379535384781250838556) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 122607894986788) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314358860) (lf 11140562982) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13490069641) (lf 3482023) (lf 13490069641) (lf 13490069641)) (node (lf 31339638579237) (lf 117660629778496) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 115461539381308) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329300565) (lf 12348751928) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1204243) (lf 14362632278) (lf 1204243) (lf 1204243)) (node (lf 68723570860085) (lf 9298077846437966217268) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766813) (lf 1062977068226936936) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366077) (lf 111063962566726) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682637) (lf 1008923975214694486) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 8855401037858544992332) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 108861046964236) (lf 6778560549) (lf 6778560549)) (lf 3293449))) (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 1941675) (lf 8043699236229295472668) (lf 1941675) (lf 1941675)) (node (lf 12322920488879339945998) (lf 122609640030244) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211047) (lf 111062083518506) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508531) (lf 123158993305676) (lf 65424767508531) (lf 65424767508531)) (node (lf 1549291054346977352) (lf 945863680263340100) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 7986798679) (lf 909835981346619452) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147990661) (lf 981891933230809140) (lf 12147990661) (lf 12147990661)) (node (lf 1564847) (lf 7527136375461634375738) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 8560090965708674318344) (lf 1827031) (lf 1827031)) (node (lf 1153060609606910172) (lf 945866978328461386) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237135) (lf 98965710602256) (lf 1237135) (lf 1237135)) (node (lf 57729259970569) (lf 1135030259721961556) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 990868890010189836) (lf 16577798375) (lf 16577798375)) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3178845) (lf 13221568645) (lf 13221568645)) (node (lf 1581231) (lf 123156980039726) (lf 1581231) (lf 1581231)) (node (lf 102157552558725185994768402) (lf 1004423674323501094) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186217) (lf 1098976173398392882) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537279629) (lf 10469269532) (lf 10537279629) (lf 10537279629)) (node (lf 35737953558581) (lf 131956025983066) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 1098987173548294214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443580601) (lf 127550328864828) (lf 16443580601) (lf 16443580601))) (node (node (lf 12416376969) (lf 1008913531397734458) (lf 12416376969) (lf 12416376969)) (node (lf 1630403) (lf 8043699256020504772672) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 129751499767816) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 129757942218856) (lf 2056383) (lf 2056383))) (node (node (lf 15100813469) (lf 9298023783451228373008) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385855918146) (lf 891817738707189768) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175145191) (lf 1098979471933243428) (lf 16175145191) (lf 16175145191)) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319405306755432466) (lf 112162400469046) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995625029) (lf 1004418177570586674) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 127555295051826) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 1080953531236483100) (lf 13892706443) (lf 13892706443)) (node (lf 67623924949035) (lf 7896071253637961613364) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 14967079004) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 115461874925636) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 112163272949836) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878448541828) (lf 981894675970031688) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 8560090967907697573900) (lf 1990891) (lf 1990891)) (lf 17249050849)) (node (node (lf 1315106069256880132) (lf 113260167282716) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1679437) (lf 1004411577950584844) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 14093533220) (lf 15906726059) (lf 15906726059)) (lf 3277117)))) (node (node (node (node (lf 155655) (lf 3424585) (lf 155655) (lf 155655)) (node (lf 10994736881380117200906) (lf 9297996768450533867548) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629957) (lf 107764957872164) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484331) (lf 107763280150566) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 138551351017536) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917328870719638) (lf 122610311200828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13724936101522781798452) (lf 134152767569976) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1466515) (lf 15033983072) (lf 1466515) (lf 1466515)) (node (lf 68723839311901) (lf 1080962874132299828) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053652125) (lf 74770817515528) (lf 139103053652125) (lf 139103053652125)) (node (lf 114852675792889672658288700) (lf 120959567364166) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 1008926174237950042) (lf 221207) (lf 221207)) (node (lf 8486430125394151096454) (lf 9298239989218691383372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 909804096448970764) (lf 16443613413) (lf 16443613413)) (lf 3293453))) (node (node (node (lf 1597579) (lf 3195219) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 981870486714220572) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 122610311200804) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 134151828045866) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559941) (lf 3539327) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407855638) (lf 123159127523406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 1004423676336767044) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023639) (lf 111056580591676) (lf 2023639) (lf 2023639))) (node (node (lf 5838921751) (lf 1135006070465789987) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601592) (lf 9298023806540972556346) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976450695256) (lf 990866690986704904) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056879) (lf 8707854105766852788298) (lf 1056879) (lf 1056879))) (node (node (lf 1826959) (lf 9664364560) (lf 1826959) (lf 1826959)) (node (lf 128106595147973) (lf 9298167939321234718810) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 11140382756) (lf 16040911015) (lf 16040911015)) (lf 3260709))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 1974465) (lf 105565196386356) (lf 1974465) (lf 1974465)) (node (lf 133605361377491) (lf 1004410480452206634) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657395039200723048) (lf 882803389405626418) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13758472325) (lf 864780749122306076) (lf 13758472325) (lf 13758472325)) (node (lf 12416639157) (lf 9297969756748374245422) (lf 12416639157) (lf 12416639157)) (node (lf 53332555817045) (lf 1004418179181199434) (lf 53332555817045) (lf 53332555817045)) (node (lf 140753999134904) (lf 1062970465587003452) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 101165808402568) (lf 105558753935395) (lf 101165808402568) (lf 101165808402568)) (node (lf 46734412161093) (lf 927847081992372288) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 1098953083654438920) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 9003002015344788996178) (lf 1958111) (lf 1958111))) (node (node (lf 15100813457) (lf 8265060158517142978576) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 9127583752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145161) (lf 5906071588) (lf 16175145161) (lf 16175145161)) (lf 3195187))) (node (node (node (lf 7305658333200028598407) (lf 3260777) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816485367955) (lf 131953610063926) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327672078421) (lf 122607895019576) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577896691) (lf 990889780731117618) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 12080930868) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816351084699) (lf 7600959377255090946100) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556749) (lf 15838576703) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250203) (lf 129755526299716) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025421) (lf 1008918479804039244) (lf 33537051025421) (lf 33537051025421)) (node (lf 47833655336967) (lf 8265105225299742343240) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990819) (lf 945832893065166860) (lf 1990819) (lf 1990819)) (lf 2105537)) (node (node (lf 56628540203047) (lf 123155772080156) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625469003) (lf 1004418175020449804) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 15838576676) (lf 16846250155) (lf 16846250155)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 8265006121918684200988) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472097464516) (lf 122608834625572) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177933) (lf 11140792358) (lf 16175177933) (lf 16175177933))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299813) (lf 117661166649416) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332287348821) (lf 891820491177246788) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662517) (lf 891820483057057852) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (node (lf 11658900734477227950108) (lf 9298140896832749518900) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1135028616763637916) (lf 74772696563720) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139105067180253) (lf 1098987168514900038) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319063) (lf 1135030264486920288) (lf 1319063) (lf 1319063)) (node (lf 48933166964805) (lf 1135020364117213262) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 9395961868) (lf 1892455) (lf 1892455)) (lf 3490065))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 8265123215508996046876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998050958) (lf 1004403883113906214) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 101167015591986) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474236461066) (lf 10939924496) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 135802102669479) (lf 15033172052) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 13289119814) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781975) (lf 14764703804) (lf 16577781975) (lf 16577781975))) (node (node (lf 1761431) (lf 864793393975787578) (lf 1761431) (lf 1761431)) (node (lf 12953526433) (lf 1008908577555513402) (lf 12953526433) (lf 12953526433)) (node (lf 12987084341976450662432) (lf 108860778528776) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105595) (lf 129756465823826) (lf 2105595) (lf 2105595))) (node (node (lf 4362346525) (lf 138548129792016) (lf 4362346525) (lf 4362346525)) (node (lf 127556839325892) (lf 1004393985495842824) (lf 127556839325892) (lf 127556839325892)) (node (lf 9076870068535266164902) (lf 97860561813540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 32439284441139) (lf 12080283700) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954113218) (lf 122607492366386) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194345) (lf 891810588660383794) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154255887) (lf 85767544397852) (lf 3154255887) (lf 3154255887)) (node (lf 1515703) (lf 7527109350565335220276) (lf 1515703) (lf 1515703)) (node (lf 51133398294605) (lf 1099000918181838922) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056315) (lf 108864805060676) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 1080969474624847936) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 8265123235300205346880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 9395535884) (lf 1925349) (lf 1925349)) (lf 8658067569)) (node (node (lf 319523) (lf 1134986279256752144) (lf 319523) (lf 319523)) (node (lf 120410282221707) (lf 990896930509520904) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 13153894436) (lf 7315742795) (lf 7315742795)) (lf 3424567))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 133603213598867) (lf 12482936890) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308438262711230546) (lf 107764957872188) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880275) (lf 8707908135768241799218) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784716) (lf 12885426211) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1126004372998078634) (lf 8855337974269622157364) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 105181121531399715726983244) (lf 16376127604) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2072701) (lf 8707809066472044118084) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875817996) (lf 117660831105108) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98531217821732469624815622) (lf 927853679062138956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 7453367388276404027404) (lf 7852597349) (lf 7852597349)) (lf 3187075)) (node (node (lf 127005875364007) (lf 7084360458003596869660) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 1044957718492545036) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930667) (lf 134148203937828) (lf 68727060930667) (lf 68727060930667)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 8043681221830785957916) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854107422429315212) (lf 1564708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 801734196187250730) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 16443187381) (lf 113263388508236) (lf 16443187381) (lf 16443187381)) (node (lf 12691792317210438565960) (lf 13153894463) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16443547829) (lf 107758045659196) (lf 16443547829) (lf 16443547829))) (node (node (lf 1482899) (lf 98961684070435) (lf 1482899) (lf 1482899)) (node (lf 516143) (lf 981884780365381686) (lf 516143) (lf 516143)) (node (lf 778327) (lf 7305712368694143107080) (lf 778327) (lf 778327)) (node (lf 139104664527069) (lf 120959835799626) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269911) (lf 7084252365015470014480) (lf 1269911) (lf 1269911)) (node (lf 48933166964745) (lf 1008926169741606996) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 134149814779916) (lf 7047274535) (lf 7047274535)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3293529) (lf 4630618117) (lf 4630618117)) (node (lf 11745419407) (lf 98967723868206) (lf 11745419407) (lf 11745419407)) (node (lf 50033618231379) (lf 12819152934) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 945853783786094642) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940491) (lf 963877532305375248) (lf 9731940491) (lf 9731940491)) (node (lf 9076653869361651925142) (lf 123159664394326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 122608834773062) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577896633) (lf 115454627168316) (lf 16577896633) (lf 16577896633))) (node (node (lf 14429642887) (lf 107214866645050) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 7527172407557188288576) (lf 581699) (lf 581699)) (node (lf 1153045214564941984) (lf 115457848393736) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105535) (lf 16375513176) (lf 2105535) (lf 2105535))) (node (node (lf 6510092321) (lf 9297969740255699828752) (lf 6510092321) (lf 6510092321)) (node (lf 127556839325832) (lf 105012487749640) (lf 127556839325832) (lf 127556839325832)) (node (lf 13282160193960349040712) (lf 1098976173398310948) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 63225878437907) (lf 131953475846196) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 891817741525762098) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731837160) (lf 909824987169898546) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 963877533110681628) (lf 9731956871) (lf 9731956871)) (node (lf 1531963) (lf 9297996781644673400884) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 778328) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255332411) (lf 7748542345840383574084) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698127515) (lf 109964249694280) (lf 14698127515) (lf 14698127515)) (node (lf 1026932878649893058) (lf 918844280784126024) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925351) (lf 93467883945996) (lf 1925351) (lf 1925351)) (lf 8657969217)) (node (node (lf 1400995) (lf 102265050841116) (lf 1400995) (lf 1400995)) (node (lf 8043708269824413548682) (lf 122604942032908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 13288128548) (lf 7181262891) (lf 7181262891)) (lf 3359035))) (node (node (node (lf 110510650499207) (lf 3342701) (lf 110510650499207) (lf 110510650499207)) (node (lf 8929061900174174208146) (lf 109964048269376) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587159) (lf 111057050353724) (lf 48934106587159) (lf 48934106587159)) (node (lf 16309182643) (lf 990893079265771576) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 13423370312) (lf 9731956873) (lf 9731956873)) (node (lf 35738222026805) (lf 7896125296833490157620) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218715) (lf 1004423677276291154) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889558125) (lf 1098986069003272260) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14832345243) (lf 123158389325908) (lf 14832345243) (lf 14832345243)) (node (lf 113812943986823) (lf 1008918473160163404) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315693637) (lf 8117450174931155845132) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 1035923583015338118) (lf 8264952078723155656732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249052438445024641036) (lf 122606955348004) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429788193594314408036) (lf 97867675353126) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260741))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 10994520702000933650442) (lf 837755298235498524) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306960629963) (lf 12818284580) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091627) (lf 945847186716327974) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 900799099506311300) (lf 3506545) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864371) (lf 119859653066816) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 122609640030268) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329300533) (lf 120958627840056) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5570453523) (lf 14362894422) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860061) (lf 927840484922605620) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 630578717038575624) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727329235005) (lf 8707773038774536716358) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832345229) (lf 1008923977362178134) (lf 14832345229) (lf 14832345229)) (node (lf 118211393151111) (lf 8265123241897275113548) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906709733) (lf 8707754992490189996044) (lf 15906709733) (lf 15906709733)) (lf 3178765))) (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 15906201741) (lf 8265060165114212745244) (lf 15906201741) (lf 15906201741)) (node (lf 12322920488879339913230) (lf 12818513956) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 120957688315946) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508519) (lf 131955086458956) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054346960968) (lf 1004418178778546244) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 7986667575) (lf 13288128572) (lf 7986667575) (lf 7986667575))) (node (node (lf 98966516678788) (lf 1008905283517022260) (lf 98966516678788) (lf 98966516678788)) (node (lf 1581121) (lf 864793388674187322) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 101164197019656) (lf 1827023) (lf 1827023)) (node (lf 1139548161054703836) (lf 8707809069770579001418) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1564823) (lf 105562780467216) (lf 1564823) (lf 1564823)) (node (lf 57730333745161) (lf 1135039055815114836) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 1062926485121859596) (lf 15638257863) (lf 15638257863)) (lf 3178789))) (node (node (node (lf 1155205) (lf 3244381) (lf 1155205) (lf 1155205)) (node (lf 1433745) (lf 138550143057966) (lf 1433745) (lf 1433745)) (node (lf 102158438002440724053245970) (lf 1099000915765919782) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242088) (lf 7305793456577180106802) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112710479126669) (lf 10940022812) (lf 112710479126669) (lf 112710479126669)) (node (lf 1405158271937331252) (lf 131956428636256) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9224371956933029609626) (lf 1099000917913403462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248886969) (lf 129749620555836) (lf 17248886969) (lf 17248886969))) (node (node (lf 1319049) (lf 1080966176089964602) (lf 1319049) (lf 1319049)) (node (lf 1663171) (lf 8265060184905422045248) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 134149546344456) (lf 827459) (lf 827459)) (node (lf 2023663) (lf 134155988795496) (lf 2023663) (lf 2023663))) (node (node (lf 1319057) (lf 7527172381168909221904) (lf 1319057) (lf 1319057)) (node (lf 99739700883462732043010058) (lf 1004411577682149384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257865) (lf 107756703416356) (lf 15638257865) (lf 15638257865)) (lf 3506479))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 102816619602099) (lf 12214501430) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045651) (lf 122607492595762) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896947) (lf 129754318340146) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 1134996726765027356) (lf 11745222791) (lf 11745222791)) (node (lf 67623924883483) (lf 8265006135112823734324) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725987057741) (lf 15570821224) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980598971) (lf 13154058308) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 963882483530252364) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 1008916274136907848) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 101164465455116) (lf 1925315) (lf 1925315)) (lf 17249050817)) (node (node (lf 10773348927598900822020) (lf 10469670940) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688581) (lf 12818939916) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 720932) (lf 16040943819) (lf 16040943819)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3162443) (lf 155659) (lf 155659)) (node (lf 12550791339) (lf 7379562406379015110684) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 122608700391460) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 108862791794726) (lf 15906726093) (lf 15906726093))) (node (node (lf 5033271307) (lf 3277173) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286629) (lf 112163608428616) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951382) (lf 127556167467068) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724904574675183108148) (lf 945857082723811384) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1728659) (lf 16107462768) (lf 1728659) (lf 1728659)) (node (lf 68723570810909) (lf 1135006070466052148) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520908) (lf 882780298319003656) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 114852675792889672121417788) (lf 127556637229126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221199) (lf 1008926176385433690) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 963883575726997582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 8117477196528920117260) (lf 15906676933) (lf 15906676933)) (lf 3326221))) (node (node (node (lf 1335443) (lf 3227987) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 1008892084881096732) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 127556167467044) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 990885382684606506) (lf 16175194343) (lf 16175194343))) (node (node (lf 42332338626565) (lf 89620667195420) (lf 42332338626565) (lf 42332338626565)) (node (lf 101717107957927) (lf 131955220676686) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 1044942878508122180) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023607) (lf 990902974870536252) (lf 2023607) (lf 2023607))) (node (node (lf 1237139) (lf 1135006070465912884) (lf 1237139) (lf 1237139)) (node (lf 96718788228421268288241696) (lf 9298059835337991585850) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12986944728738600517664) (lf 1044909887320457224) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1007727) (lf 14093582418) (lf 1007727) (lf 1007727))) (node (node (lf 8191210140627507527822) (lf 117657408552976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 110514274869385) (lf 1004379691844468744) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 93462515236900) (lf 16577781959) (lf 16577781959)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 1974417) (lf 109963242962996) (lf 1974417) (lf 1974417)) (node (lf 120410953375891) (lf 11409285162) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657395039200706664) (lf 8560172053591711318066) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13758603405) (lf 900827138327379996) (lf 13758603405) (lf 13758603405)) (node (lf 12416639157) (lf 918829987132964910) (lf 12416639157) (lf 12416639157)) (node (lf 53332555817037) (lf 122609103208522) (lf 53332555817037) (lf 53332555817037)) (node (lf 135256306679992) (lf 1098999263142838332) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1269787) (lf 105558753960000) (lf 1269787) (lf 1269787)) (node (lf 97926681115943860034904130) (lf 981890277923520576) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876611) (lf 9003056017858387312648) (lf 876611) (lf 876611)) (node (lf 1958079) (lf 1098999263142838360) (lf 1958079) (lf 1958079))) (node (node (lf 15101075617) (lf 8855355968876922372112) (lf 15101075617) (lf 15101075617)) (node (lf 120410416455883) (lf 14966390792) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080992019110461640) (lf 120952453562404) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3227955))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 133603213615283) (lf 105565599039546) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327403610181) (lf 1004411580903374904) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846332147) (lf 1044932977064869938) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (node (lf 138001260109995) (lf 900818887158333492) (lf 138001260109995) (lf 138001260109995)) (node (lf 51132995575837) (lf 15839256684) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250171) (lf 134153572876356) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477261) (lf 113262784577614) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821735768226848834) (lf 8265123239698251857992) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8929278100447367282850) (lf 990868890009960460) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17248952545)) (node (node (lf 10847144907794593103878) (lf 131951865233436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458688525) (lf 122604942458892) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 16375513124) (lf 15772246187) (lf 15772246187)) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 15772115115) (lf 8855301932278463594524) (lf 15772115115) (lf 15772115115)) (node (lf 990904631520952460) (lf 111057050353700) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590605) (lf 120957419880486) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 11363716799950966136868) (lf 123158724870216) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48934106603593) (lf 1004411581708681284) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664576181) (lf 909834881834975292) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161240211) (lf 107214061338670) (lf 14161240211) (lf 14161240211)) (node (lf 532543) (lf 9298167918430513791028) (lf 532543) (lf 532543)) (node (lf 1135030266232406172) (lf 1044909887320260616) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 141304224719085) (lf 9003056051943247773766) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319055) (lf 85771570872336) (lf 1319055) (lf 1319055)) (node (lf 57729259987013) (lf 8265123242996786741326) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 120955675049996) (lf 7449944167) (lf 7449944167)) (lf 3522833))) (node (node (node (lf 2483101701) (lf 3178841) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 9298140883638609985564) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998018190) (lf 122606687060006) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 9002839868166017318962) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797112474035109892) (lf 837759150552727568) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 100617327796375) (lf 16107044948) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 13288333382) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781943) (lf 15570108476) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 900827140340645946) (lf 12282159251) (lf 12282159251)) (node (lf 17248559289) (lf 1135009369000935482) (lf 17248559289) (lf 17248559289)) (node (lf 140752589668572) (lf 9002902895471056437256) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105591) (lf 14764703832) (lf 2105591) (lf 2105591))) (node (node (lf 6509830173) (lf 7084360451406527102992) (lf 6509830173) (lf 6509830173)) (node (lf 110514207752328) (lf 860280996443275272) (lf 110514207752328) (lf 110514207752328)) (node (lf 1908841) (lf 11945787428) (lf 1908841) (lf 1908841)) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (node (lf 63225610018867) (lf 117659824472116) (lf 63225610018867) (lf 63225610018867)) (node (lf 981902380672499858) (lf 882810542271004722) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175177961) (lf 8560181060790966075442) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301739535) (lf 89620667334684) (lf 5301739535) (lf 5301739535)) (node (lf 12953526453) (lf 837768492375031860) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605909) (lf 14093639762) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615723) (lf 8707755023276515573828) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361555) (lf 1135012670153392192) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115943859833552900) (lf 9298167925027583557696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 6567788564747913576460) (lf 1990885) (lf 1990885)) (lf 8658067553)) (node (node (lf 352291) (lf 8265123208911926280208) (lf 352291) (lf 352291)) (node (lf 129206375243915) (lf 1044940126038065160) (lf 129206375243915) (lf 129206375243915)) (node (lf 7315742763) (lf 1044942872669356068) (lf 7315742763) (lf 7315742763)) (lf 3506487))) (node (node (node (lf 1188989884648439812) (lf 3244397) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6863008549520194945170) (lf 123157785346106) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308438262711230532) (lf 122608700391484) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16577880243) (lf 882806686598266936) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784712) (lf 12886237248) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1126004372998078618) (lf 9298059832039456702516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105180088500219139439820828) (lf 16375513183) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 68727732084845) (lf 9002956971651933814852) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164998020239958042) (lf 119857706909780) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 98531217821735768159698950) (lf 7896134317226884448332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 107761535320076) (lf 7047258181) (lf 7047258181)) (lf 3219847)) (node (node (lf 127005338427527) (lf 7379508363183486566428) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551661581) (lf 1062972117002059788) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 1098999263142838308) (lf 68726792478797) (lf 68726792478797)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 129204361715851) (lf 8265042150715703230492) (lf 129204361715851) (lf 129204361715851)) (node (lf 1062970472097415308) (lf 778276) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368016167116) (lf 801734198066298922) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 134152768102578) (lf 13690896460) (lf 134152768102578) (lf 134152768102578)) (node (lf 12691792317210438565960) (lf 13154902084) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664461493) (lf 990899676335603772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286277) (lf 98961684193332) (lf 1286277) (lf 1286277)) (node (lf 1581247) (lf 1008906378532257846) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 97865662087176) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 127556905664586) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269903) (lf 702640712344371216) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 1080983764853276756) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 945832893468000268) (lf 7986798631) (lf 7986798631)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 105564793733166) (lf 16040452263) (lf 16040452263)) (node (lf 63227757764691) (lf 14966636582) (lf 63227757764691) (lf 63227757764691)) (node (lf 8855513644349823500462) (lf 97862440943666) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246859) (lf 981874338628845584) (lf 10537246859) (lf 10537246859)) (node (lf 9076653869361651826838) (lf 131955757547606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 990900776048754758) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577798329) (lf 990907372917112892) (lf 16577798329) (lf 16577798329))) (node (node (lf 14429905047) (lf 963877535123947578) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 900825484228100160) (lf 614467) (lf 614467)) (node (lf 140752589668512) (lf 9127526408) (lf 140752589668512) (lf 140752589668512)) (node (lf 2056439) (lf 127558113624156) (lf 2056439) (lf 2056439))) (node (node (lf 1319069) (lf 7084387473004291375120) (lf 1319069) (lf 1319069)) (node (lf 127556839309448) (lf 882810539452432392) (lf 127556839309448) (lf 127556839309448)) (node (lf 1621353597059760200) (lf 101159096746020) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 92484965266054652776169490) (lf 138550545711156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51133264076883) (lf 1004411580500721714) (lf 51133264076883) (lf 51133264076883)) (node (lf 1990771) (lf 115460666966066) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 981874339434151964) (lf 11745239183) (lf 11745239183)) (node (lf 33539064487979) (lf 7379562419573154644020) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 1826904) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255135803) (lf 909834882774548548) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 963880284506996808) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 8265060189303468556360) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990887) (lf 801717703512834060) (lf 1990887) (lf 1990887)) (lf 8657838145)) (node (node (lf 1466531) (lf 105563585773596) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 1004393985764278284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 108857557303332) (lf 16040960235) (lf 16040960235)) (lf 3391803))) (node (node (node (lf 13490004103) (lf 3285391) (lf 13490004103) (lf 13490004103)) (node (lf 8929061901273685835922) (lf 112163071557696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 516156) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 1098979471933276216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940489) (lf 13691543628) (lf 9731940489) (lf 9731940489)) (node (lf 35738222026781) (lf 8043699249423435006004) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 1099000918718709842) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558077) (lf 8707854102468317904964) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 121506572230797) (lf 131954482479188) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023060679) (lf 1080976068271833164) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 8707745985290935238668) (lf 7315693605) (lf 7315693605)) (lf 3326211)) (node (node (lf 1035927981061849222) (lf 9297969746852769595420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601103884) (lf 105015306240036) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429734148749317144652) (lf 801731999043043366) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 10994736881380318601250) (lf 8264979100320919928860) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121509793849485) (lf 6375833636) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177963) (lf 91265371176998) (lf 16175177963) (lf 16175177963))) (node (node (lf 1138699) (lf 3539313) (lf 1138699) (lf 1138699)) (node (lf 33538661834789) (lf 123158187999296) (lf 33538661834789) (lf 33538661834789)) (node (lf 118211661586583) (lf 12818513980) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329169461) (lf 127555697705016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237139) (lf 14631067738) (lf 1237139) (lf 1237139)) (node (lf 35738221977629) (lf 981883680853753908) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890863261) (lf 7231754255613330292744) (lf 123709890863261) (lf 123709890863261)) (node (lf 68726792364093) (lf 115462009143366) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084556) (lf 1080981571400237142) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466157489772093634) (lf 9298140910026889052236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443580645) (lf 111060070252556) (lf 16443580645) (lf 16443580645)) (lf 3195149))) (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 1941645) (lf 9298077833243826683932) (lf 1941645) (lf 1941645)) (node (lf 100949364644899552838074382) (lf 14965997604) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210991) (lf 127554758180906) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 138552156323916) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 107758515585092) (lf 1794139) (lf 1794139)) (node (lf 2023667) (lf 13556596796) (lf 2023667) (lf 2023667))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1237015) (lf 1237015)) (node (lf 70922862567481) (lf 8265006138411358617658) (lf 70922862567481) (lf 70922862567481)) (node (lf 1843297) (lf 882780298319200264) (lf 1843297) (lf 1843297)) (node (lf 1153060609204256988) (lf 9002956974950468698186) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1826967) (lf 109960827043856) (lf 1826967) (lf 1826967)) (node (lf 12101532535098123534344) (lf 8265123247394833252438) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638257831) (lf 1098955282677694476) (lf 15638257831) (lf 15638257831)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (node (lf 1974447) (lf 100067638165556) (lf 1974447) (lf 1974447)) (node (lf 102158438020455122562727954) (lf 93464864194602) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657386792662171752) (lf 107764085456946) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758505101) (lf 10469531676) (lf 13758505101) (lf 13758505101)) (node (lf 171527639580724) (lf 138553498501216) (lf 171527639580724) (lf 171527639580724)) (node (lf 9224371956382669815962) (lf 13556768842) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140753999134952) (lf 134148203937852) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1515681) (lf 1135009371618508858) (lf 1515681) (lf 1515681)) (node (lf 1728707) (lf 8855355995265201438784) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 8117513223126915891208) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 134156257230956) (lf 2023647) (lf 2023647))) (node (node (lf 1581217) (lf 7600977371862391160848) (lf 1581217) (lf 1581217)) (node (lf 99740291179273090748661770) (lf 909832137216704520) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145189) (lf 111055640952868) (lf 16175145189) (lf 16175145189)) (lf 3522863))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 100617462112403) (lf 117659958689846) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158341) (lf 1004423675128807474) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332403) (lf 134152364916786) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 11678277678) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 9298023803242437673012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555702301) (lf 15570108511) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315739) (lf 120959433146436) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 981896882039767116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 1135017065582329928) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 891789696731414540) (lf 1925283) (lf 1925283)) (lf 2105585)) (node (node (lf 10773348927598900822020) (lf 117658213859356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710789) (lf 9396019212) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 14764703780) (lf 16040943787) (lf 16040943787)) (lf 3375425)))) (node (node (node (node (lf 548875) (lf 3195211) (lf 548875) (lf 548875)) (node (lf 11745452171) (lf 864776895999770652) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 108864469516324) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177957) (lf 111061815083046) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885804043) (lf 3342709) (lf 2885804043) (lf 2885804043)) (node (lf 64325524332597) (lf 113263120072776) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553853078) (lf 134153237332028) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676543674628493180980) (lf 990893079266000952) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013723795) (lf 16912449571) (lf 12013723795) (lf 12013723795)) (node (lf 11658900736126696767540) (lf 9298122882434240004148) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1008927827197264028) (lf 891787497707962376) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 139105067245805) (lf 129755660517446) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664369572614215221262) (lf 1080987066810892384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 981897974504915022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 8707773006888699510796) (lf 16443547845) (lf 16443547845)) (lf 3375377))) (node (node (node (lf 1597587) (lf 3277139) (lf 1597587) (lf 1597587)) (node (lf 61026049810471) (lf 1080949679992766492) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998051014) (lf 134155384815652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 828760191998033970) (lf 16175194319) (lf 16175194319))) (node (node (lf 42333143965709) (lf 1335363) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669491) (lf 138552290541646) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 1062972120760156228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 14093533244) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237127) (lf 963877534855512118) (lf 1237127) (lf 1237127)) (node (lf 11806492703664705601568) (lf 9298077849736501100602) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106390194929471084095537184) (lf 7305793433487435923464) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974959) (lf 120960372670546) (lf 974959) (lf 974959))) (node (node (lf 1318945) (lf 123154966773776) (lf 1318945) (lf 1318945)) (node (lf 128106595147913) (lf 105012487553032) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 11408850980) (lf 16577781927) (lf 16577781927)) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 131954281660560) (lf 112162266251316) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605092909203) (lf 1044940128319766570) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192107241) (lf 9002893911361545863218) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7526974222789667537028) (lf 918823944650850332) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953526455) (lf 7084387492795500675124) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 1004423676739420234) (lf 68725987057755) (lf 68725987057755)) (node (lf 140753999036600) (lf 1099008059235991612) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 3959660571) (lf 981890282822516800) (lf 3959660571) (lf 3959660571)) (node (lf 97926090784102505085681668) (lf 1008911876090396736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 76969840771084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1827007) (lf 1099005860212703320) (lf 1827007) (lf 1827007))) (node (node (lf 1335331) (lf 981863889644453904) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 945860934235734024) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 129749620326436) (lf 1925227) (lf 1925227)) (lf 3326259))) (node (node (node (lf 40133315338245) (lf 3342697) (lf 40133315338245) (lf 40133315338245)) (node (lf 102816619585683) (lf 109963645616186) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045637) (lf 14966784056) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 1098976173398622258) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 12215148598) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001260109979) (lf 7896107282434980642868) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556701) (lf 15838576735) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 945863679793578052) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 963883583041880142) (lf 51131384569869) (lf 51131384569869)) (node (lf 98530627489893313900199942) (lf 9298140907827865796680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 1098955282677465100) (lf 1876069) (lf 1876069)) (lf 17248821441)) (node (node (lf 10847144912192639614982) (lf 138548935098396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710733) (lf 1004423672578670604) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 120952453791780) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 15771984011) (lf 9298023790048298139676) (lf 15771984011) (lf 15771984011)) (node (lf 1062962225558880396) (lf 122609103093796) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484325) (lf 129753513033766) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 12416622771) (lf 131954818023496) (lf 12416622771) (lf 12416622771)) (node (lf 53332287348809) (lf 909834883244310596) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549861) (lf 13153894460) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 1008913530592428078) (lf 14161436819) (lf 14161436819)) (node (lf 516155) (lf 7527109351664846848054) (lf 516155) (lf 516155)) (node (lf 794719) (lf 93467615510536) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 115462277578826) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564833) (lf 6641530507245635469328) (lf 1564833) (lf 1564833)) (node (lf 40136939708425) (lf 981902372551442516) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 127552744914956) (lf 7986815079) (lf 7986815079)) (lf 3375389))) (node (node (node (lf 4630585349) (lf 3211609) (lf 4630585349) (lf 4630585349)) (node (lf 11745452175) (lf 9298167905236374257692) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 1004410480183771174) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 882803388063383602) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474236461060) (lf 918823943845543952) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7010591510958326464662) (lf 16912449620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 14966898758) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577650871) (lf 15838576700) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 918836589504331834) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231119008) (lf 9298167921729048674362) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123709958095008) (lf 111059801817096) (lf 123709958095008) (lf 123709958095008)) (node (lf 2105583) (lf 15570108504) (lf 2105583) (lf 2105583))) (node (node (lf 4362346513) (lf 7527082309176361648144) (lf 4362346513) (lf 4362346513)) (node (lf 1044945627757707400) (lf 860285394489851912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040712) (lf 97862440861732) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 63225878454323) (lf 119858847760436) (lf 63225878454323) (lf 63225878454323)) (node (lf 1089988771729391762) (lf 882803389875388466) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952557) (lf 111062620389426) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 85767544659996) (lf 5301985295) (lf 5301985295)) (node (lf 1515701) (lf 7896044232040197341236) (lf 1515701) (lf 1515701)) (node (lf 51133398294557) (lf 14966997074) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 9002902928456405270596) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 918844286085726280) (lf 10537361547) (lf 10537361547)) (node (lf 125907840344261) (lf 9298239982621621616704) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 747674507984289804) (lf 1876163) (lf 1876163)) (lf 8658067521)) (node (node (lf 417827) (lf 95667980976156) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 1062954524547579912) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960491) (lf 1062957271447273508) (lf 7449960491) (lf 7449960491)) (lf 3211577))) (node (node (node (lf 1188989885118226436) (lf 3260781) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8929061901273753084066) (lf 131953878499386) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 108864469516348) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 12348522552) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971768328) (lf 12885450816) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1126004372998013082) (lf 7600977391653600460852) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 105181121531399715726917660) (lf 16376389748) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68727732084797) (lf 990899676335767620) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736280076) (lf 119859854393428) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 963882476215369804) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047258149) (lf 7748515293456293724172) (lf 7047258149) (lf 7047258149)) (lf 3285391)) (node (node (lf 819750800901554310) (lf 7527082315773431414812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625468941) (lf 122606686879780) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930661) (lf 1062977062656868388) (lf 68727060930661) (lf 68727060930661)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 9298059818845317169180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 1826852) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 11408998442) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977364) (lf 13154115652) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1135041812513980596) (lf 1044942872669356092) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1482909) (lf 107214463991860) (lf 1482909) (lf 1482909)) (node (lf 1564859) (lf 1135007169977679926) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 801715506368626696) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975724) (lf 129755928952906) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1564827) (lf 8855139796094808195088) (lf 1564827) (lf 1564827)) (node (lf 57730333745221) (lf 1135026961187029076) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 8707809035685718540300) (lf 6912794663) (lf 6912794663)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 16040452239) (lf 112161863598126) (lf 16040452239) (lf 16040452239)) (node (lf 47834460741651) (lf 1004418176765280294) (lf 47834460741651) (lf 47834460741651)) (node (lf 1974385) (lf 990889780730888242) (lf 1974385) (lf 1974385))) (node (node (lf 13758472331) (lf 1008895936393117712) (lf 13758472331) (lf 13758472331)) (node (lf 9076653868811560468630) (lf 138552827412566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 1004423676470984774) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248985321) (lf 1098993765584617532) (lf 17248985321) (lf 17248985321))) (node (node (lf 1237129) (lf 981886984287633466) (lf 1237129) (lf 1237129)) (node (lf 680003) (lf 9298059838636526469184) (lf 680003) (lf 680003)) (node (lf 843877) (lf 120955406614536) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 129757136912476) (lf 2056431) (lf 2056431))) (node (node (lf 10805813393) (lf 9297996761853464100880) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 882780300131205128) (lf 1663051) (lf 1663051)) (node (lf 1621357445551800392) (lf 12348489764) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (node (lf 92487031319406406334308386) (lf 105565330604086) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972369477) (lf 12819251250) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986913395) (lf 11946098738) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892722831) (lf 1008895937198424092) (lf 13892722831) (lf 13892722831)) (node (lf 67624059232299) (lf 7527136372163099492404) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555767885) (lf 14765514844) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599027) (lf 8117477227315245695044) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 981894683016511560) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 8855355999663247949896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 97865930522636) (lf 1892547) (lf 1892547)) (lf 2105597)) (node (node (lf 1315079680977813508) (lf 109961632350236) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8634058123378647646346) (lf 1004400582834143244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846266603) (lf 1044943972181000228) (lf 16846266603) (lf 16846266603)) (lf 3506491))) (node (node (node (lf 9731907717) (lf 3375473) (lf 9731907717) (lf 9731907717)) (node (lf 1482805) (lf 113262583201856) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 778300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 13825761358) (lf 10805715085) (lf 10805715085)) (node (lf 68723839311931) (lf 8265060178308352278580) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766861) (lf 129757338239064) (lf 139103053766861) (lf 139103053766861)) (node (lf 70926889492541) (lf 9003002007648207601732) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10805813389) (lf 138551552344148) (lf 10805813389) (lf 10805813389)) (node (lf 118210990497927) (lf 1135019264605585484) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 9002893890470824935436) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 8486322024707295297670) (lf 819740899725983772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 97862910623780) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314408012) (lf 8707664934791293583398) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 90119) (lf 90119)) (node (lf 10994736874783047434250) (lf 8855274910680699322396) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130305886871693) (lf 14965768228) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1062940778772791334) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 3178869) (lf 1006739467) (lf 1006739467)) (node (lf 64325524299827) (lf 131954281152576) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951430) (lf 120959097602108) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13724936101522781798484) (lf 129754720993336) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269907) (lf 15033720928) (lf 1269907) (lf 1269907)) (node (lf 68723839311925) (lf 1008905279020630068) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218653) (lf 76974940848136) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 13288276038) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270363) (lf 1135024766928781398) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 9298167931624653324364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241477) (lf 7748542315054057996300) (lf 15638241477) (lf 15638241477)) (lf 3244301))) (node (node (node (lf 1335435) (lf 3162451) (lf 1335435) (lf 1335435)) (node (lf 15839084684) (lf 927827290783072284) (lf 15839084684) (lf 15839084684)) (node (lf 131405532717255) (lf 120959097602084) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 129753781469226) (lf 7449731119) (lf 7449731119))) (node (node (lf 42332338626571) (lf 3506559) (lf 42332338626571) (lf 42332338626571)) (node (lf 65424633258023) (lf 13825114190) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 122608700555332) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023655) (lf 945866977925742652) (lf 2023655) (lf 2023655))) (node (node (lf 3691175955) (lf 1080962877555081268) (lf 3691175955) (lf 3691175955)) (node (lf 11806208975238779568160) (lf 8855301948771138011194) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 53332555800609) (lf 9127297032) (lf 53332555800609) (lf 53332555800609)) (node (lf 1056891) (lf 1062960569982320714) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 112159850332176) (lf 1564815) (lf 1564815)) (node (lf 12101532535098123517960) (lf 8855446081551400173658) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040911047) (lf 8707854071681992327180) (lf 16040911047) (lf 16040911047)) (lf 3227941))) (node (node (node (lf 1613957) (lf 3342685) (lf 1613957) (lf 1613957)) (node (lf 1581201) (lf 102266661453876) (lf 1581201) (lf 1581201)) (node (lf 102158438020456222074355730) (lf 882798991828877354) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200723052) (lf 7748515314347014651954) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10537246853) (lf 837759151358033948) (lf 10537246853) (lf 10537246853)) (node (lf 171528109367348) (lf 138554572243056) (lf 171528109367348) (lf 171528109367348)) (node (lf 1810525) (lf 14966931530) (lf 1810525) (lf 1810525)) (node (lf 1153056760913526968) (lf 1044956066809086012) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1515657) (lf 918839888039215168) (lf 1515657) (lf 1515657)) (node (lf 1613893) (lf 9298077853035035983936) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 9002956938666584981512) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 1098993765584666706) (lf 2023615) (lf 2023615))) (node (node (lf 1843361) (lf 918813494458548240) (lf 1843361) (lf 1843361)) (node (lf 99740291233316286277107722) (lf 12818907144) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638241481) (lf 491556) (lf 15638241481) (lf 15638241481)) (lf 3162419))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (node (lf 133602945179827) (lf 123157516910646) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133264076869) (lf 1044940128856637490) (lf 51133264076869) (lf 51133264076869)) (node (lf 7718199347) (lf 945853784188928050) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 12080021539) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 7527172400960118521908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 15571083368) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 127556503011396) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 1008918477656555596) (lf 1286173) (lf 1286173)) (node (lf 56630687899719) (lf 8043744296414825070664) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990851) (lf 9395732492) (lf 1990851) (lf 1990851)) (lf 2105569)) (node (node (lf 1368103) (lf 119857237147676) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 14966423564) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 15570108452) (lf 16846250187) (lf 16846250187)) (lf 3408193)))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 15772016811) (lf 8043645193033766928412) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629901) (lf 108858027065380) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980517101) (lf 115459861659686) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033517067) (lf 3252619) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864357) (lf 13422461000) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 134155384815676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 1098979471933505592) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (node (lf 11658900736126696767516) (lf 8265123228703135580212) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1135030266232520860) (lf 9127100424) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245789) (lf 134153707094086) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319067) (lf 1080987068958376032) (lf 1319067) (lf 1319067)) (node (lf 1646665) (lf 1008919572671791182) (lf 1646665) (lf 1646665)) (node (lf 1099008067021611204) (lf 115458116829196) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3457297))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 1134992876326518812) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 1004400584578973734) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194287) (lf 7231952437086679138354) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797105876965343236) (lf 734172510832263184) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107859607) (lf 14362001492) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 1099000917779185732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 720956) (lf 16577880247) (lf 16577880247))) (node (node (lf 1499287) (lf 1008913531129298998) (lf 1499287) (lf 1499287)) (node (lf 11806492703664705568800) (lf 981886979388637242) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12987084341976450695200) (lf 107761266884616) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 127557442535506) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830097) (lf 131951059927056) (lf 2214830097) (lf 2214830097)) (node (lf 128106595131529) (lf 122604673597448) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 828760191729549348) (lf 15503777959) (lf 15503777959)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 113261777895476) (lf 1466419) (lf 1466419)) (node (lf 133605361344659) (lf 1004403883919212594) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194349) (lf 108863597101106) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 927831143905607708) (lf 1171471) (lf 1171471)) (node (lf 12953526455) (lf 7379535397975390371892) (lf 12953526455) (lf 12953526455)) (node (lf 53332555816989) (lf 1044946177043005514) (lf 53332555816989) (lf 53332555816989)) (node (lf 140753864818872) (lf 7453376426261984362564) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 6107144219) (lf 1008911880586788928) (lf 6107144219) (lf 6107144219)) (node (lf 97926681079912863791333380) (lf 1135012667535818816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 882782497342259212) (lf 1892581) (lf 1892581)) (lf 9445859000902036996286)) (node (node (lf 303139) (lf 1008885487811330064) (lf 303139) (lf 303139)) (node (lf 113813212455051) (lf 74773166751752) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255283307) (lf 134148203708452) (lf 8255283307) (lf 8255283307)) (lf 3424565))) (node (node (node (lf 1188959098322862084) (lf 3178861) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133602945163411) (lf 112162668904506) (lf 133602945163411) (lf 133602945163411)) (node (lf 12544200349672429731908) (lf 1099000916973879352) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16443662515) (lf 9003001997752602951730) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143082815497) (lf 12483584058) (lf 18143082815497) (lf 18143082815497)) (node (lf 855786745484361882) (lf 8265042163909842763828) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718491165) (lf 15839518828) (lf 68725718491165) (lf 68725718491165)) (node (lf 9298289549712696230074) (lf 8117513256112264724548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478020867438799962124) (lf 1008919579315667022) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98531217785703672605851654) (lf 9298167929425630068808) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 7305793435686459179020) (lf 7315726437) (lf 7315726437)) (lf 3162371)) (node (node (lf 100617059360903) (lf 6862999529118679597084) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468997) (lf 1044940126306500620) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 127550328864804) (lf 1941613) (lf 1941613)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 102816082649227) (lf 7527172387765978988572) (lf 102816082649227) (lf 102816082649227)) (node (lf 1062970472097464460) (lf 516132) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906676941) (lf 134151559610406) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 16443154611) (lf 138551887888456) (lf 16443154611) (lf 16443154611)) (node (lf 53332287332425) (lf 1004413780731969604) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549813) (lf 945863679390810172) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286291) (lf 918841538447507508) (lf 1286291) (lf 1286291)) (node (lf 516151) (lf 864791189650931766) (lf 516151) (lf 516151)) (node (lf 778331) (lf 8117333079141820743688) (lf 778331) (lf 778331)) (node (lf 141304224653533) (lf 13556711498) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1826977) (lf 6862891436130552741904) (lf 1826977) (lf 1826977)) (node (lf 57730333745223) (lf 1008923970718318676) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 129751768203276) (lf 7047274567) (lf 7047274567)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3277145) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 9298239962830412316700) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1004411579695415334) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 11945869362) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 107212048072720) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651925158) (lf 119861129461846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 1004418178912763974) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577896681) (lf 16375513148) (lf 16577896681) (lf 16577896681))) (node (node (lf 12282159239) (lf 927843788759089210) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 9298239979323086733370) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 8117477194329896861704) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 15838576728) (lf 2105567) (lf 2105567))) (node (node (lf 6509830161) (lf 810727103401459728) (lf 6509830161) (lf 6509830161)) (node (lf 1044945627757707400) (lf 1004400582565707784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1621357445551800420) (lf 990889780730806308) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 63225610002451) (lf 123157382692916) (lf 63225610002451) (lf 63225610002451)) (node (lf 1089990970752647314) (lf 1004410480989077554) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17248952553) (lf 7748542335944778924082) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956875) (lf 107212853379100) (lf 9731956875) (lf 9731956875)) (node (lf 1581241) (lf 8264979113515059462196) (lf 1581241) (lf 1581241)) (node (lf 68725718605901) (lf 1564760) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615675) (lf 111063828348996) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 927851487487967304) (lf 12550643867) (lf 12550643867)) (node (lf 112713432342661) (lf 7600977402648716738632) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 91268860657676) (lf 1876131) (lf 1876131)) (lf 8657969249)) (node (node (lf 1368227) (lf 98966515908636) (lf 1368227) (lf 1368227)) (node (lf 8634058124478226456770) (lf 1098983321566609416) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255266859) (lf 1098986069003108388) (lf 8255266859) (lf 8255266859)) (lf 3277113))) (node (node (node (lf 9731907719) (lf 3309933) (lf 9731907719) (lf 9731907719)) (node (lf 8929043885775664726162) (lf 138550948364346) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 122608834625596) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315699) (lf 101160975827000) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956877) (lf 13087801408) (lf 9731956877) (lf 9731956877)) (node (lf 9224227823600260169882) (lf 918833285667848244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977997) (lf 122609640079442) (lf 123709890977997) (lf 123709890977997)) (node (lf 68727732019261) (lf 1062957271447437380) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537361549) (lf 123156241842260) (lf 10537361549) (lf 10537361549)) (node (lf 127007486189767) (lf 981896874993287244) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852630117) (lf 882782498684698636) (lf 7852630117) (lf 7852630117)) (lf 3293443)) (node (node (lf 1035927981531652258) (lf 810733700471226396) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249124504285601153092) (lf 93464864047140) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 7231925408891845099558) (lf 68727060930637) (lf 68727060930637)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 1400973) (lf 918820091528314908) (lf 1400973) (lf 1400973)) (node (lf 12322920488879339946054) (lf 115461539381284) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211051) (lf 107763548586026) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 119860458373196) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549287205854937160) (lf 14966882372) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 7986896951) (lf 1098986069003108412) (lf 7986896951) (lf 7986896951))) (node (node (lf 1482885) (lf 963877534721294388) (lf 1482885) (lf 1482885)) (node (lf 1564855) (lf 7379562422871689527354) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 8117369107938839773192) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975708) (lf 134153975529546) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826971) (lf 9297861653864642740240) (lf 1826971) (lf 1826971)) (node (lf 48933166948361) (lf 1080987063388209236) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 9002956940865608237068) (lf 16040927463) (lf 16040927463)) (lf 3490079))) (node (node (node (lf 1122437) (lf 3490139) (lf 1122437) (lf 1122437)) (node (lf 8781505959233624260750) (lf 11677630510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 122606687289382) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856946281) (lf 1062947375842558002) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940485) (lf 1008913528579162128) (lf 9731940485) (lf 9731940485)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 1044943978019749958) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248985273) (lf 120952453791804) (lf 17248985273) (lf 17248985273))) (node (node (lf 1515671) (lf 1008908582051905594) (lf 1515671) (lf 1515671)) (node (lf 1614019) (lf 918839882737614912) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 127552476479496) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 134155183489116) (lf 2056415) (lf 2056415))) (node (node (lf 12953329821) (lf 864770298930003984) (lf 12953329821) (lf 12953329821)) (node (lf 50033081294923) (lf 1004410478170505224) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621357445551784008) (lf 101160975794212) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 109963377180726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 11946156082) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679251) (lf 120958225186866) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 1008913529384468508) (lf 11745222795) (lf 11745222795)) (node (lf 32439015923739) (lf 864790090139303988) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 14764728412) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 8707773037675025088580) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 1008916280780783688) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 9298077857433082495048) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 801717705391882252) (lf 1892515) (lf 1892515)) (lf 17249050865)) (node (node (lf 1315106070263537698) (lf 112160655638556) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 8634058124478159274122) (lf 1004410478438940684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 13556596772) (lf 15906726091) (lf 15906726091)) (lf 3178813))) (node (node (node (lf 13490004101) (lf 3457393) (lf 13490004101) (lf 13490004101)) (node (lf 33538930286643) (lf 12885590080) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215052822) (lf 1826876) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329415221) (lf 909828285704781880) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 720655664502898824) (lf 1597524) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064504349) (lf 8855355988668131672116) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733389981) (lf 134155384815704) (lf 121510733389981) (lf 121510733389981)) (node (lf 68727329366109) (lf 8707908145663846449220) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832378013) (lf 981902379597906006) (lf 14832378013) (lf 14832378013)) (node (lf 127007083520135) (lf 8265105227498765598796) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564517) (lf 7453376395475658784780) (lf 7852564517) (lf 7852564517)) (lf 3211529)) (node (node (lf 1400875) (lf 7084387479601361141788) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 122607492284452) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590604) (lf 882796790993616934) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p27293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeda82ac0670b5e0e32829c0e301be00ba1a8c33706a141462ae80231fc5413e18f86ab025e0ae2826c5150eb614b26dcc15f1b71412e17d9046a0931b84280871e88ab0d1422a504789c240d2822c131206d410e0d882fb208305340b9503f82c2035c0d547b383661eca3cdc7f10f3540d60dc9034a07b1b8c17845318a2a14c21afc04106bd40ee31586290ad540e618f812f0569115633c8454a06f1484358837b0919115608a8454a06b14543ad852d1f960cb2819c3430bd615aa29bc51d038e1d8429b4f99808a3e62179c31d05e51efe3f187be86c30ff41b050318216115a817c15f05e940b602d81faa057147c2908450a05316b42d4874ea04f082c178425f83aa097a812c34502161152811c6e305e53f0e3af8fc2866b1d8c19a5021868a115280fc59700a216ec039901d90d61e064248780a037070c0a45019825e0aea7c0c1d70b4a07da3e0c31b038a0cd23becf810f81198e06882308b37166c33182a70a9a07b43be886085eb0c7417a5017863a1b8c17a4da782ae06126c5c5730b75080e0e98089040535ee31b86330ad50d3619b834c9af3074c04482089ae335c46bd8d7907ca369a6bdcd711b160f8c6bd4d8d874215cc1a84d8b87d235c66c68d8b07de35c280ac73b0e621b32809c13109153bee1f583e71df5404618e866b0cde0bc2807c1d3011e08227afc57906a51fee42487fa90bb063c0cc81488caf195c328874e8f7b076c096810d03f6156c13b47bb8ab2156c37747b3909a22643cb81728f3b16bc7af478f8e821cf40f9823e8eef1d8c3904127836e1d5c28a86250632034416c884b10a22284440879d0f82227c3c7887f045e08c407880f30c8e19240ff8599009e022401885d30ade08243de87bb1092223c3bb885d0f6600442a681ed024e1a7c0c6872f02961b4417a422f8c4a0c64068822e86571d54195500d8a2a1d5c29747258196030405d872500be00ba805c5770e0217fa804cfe70eba1d3a3b6c3410a4614841c641cb8eda072a803c6bb0d861d3a3e3c08f040d14ee44987c6839714740e5853aa00b070c801c0dd01fd40068008ee90afa3d12800c5770af23baa22cc11508b10aa618b82a89fff1dfc3fa4fc986263f227fec035069d3fee1a0806101ce0e320fcc1d700ce08ec0fc426f805e04cc13782b89ff33b8c1f98d909fef025c1ec4ff591421f027f9c195034e03fa0b8c5150a5e05c47f8c84d1fdf22643cb4fed826205227f5c7570a2a188c21186491fd33e0440d4fe78dbe1b742b54fe58bc618ea7f1c1d703f13f8604b83da9ebf075c7af4fd59fbe3ba47ea8ed69fbf3f7c1f383e51b2d3f7e78e83f31b093f762f383db07ae009c372856a9fb734bc6a083e51a693f6618d83349faf1b8428087209fab0fb41f28d728863148c07384309fa7025c1ee4fd19fa23ba41f88d969fa30fbc1fa8d729f9f364c79e83f31dc93f3628a81b91f9214bc7e5c7ed10a721544294fc983720cba7e3c12f038a0b340a446db8db605441724fc5863a1bac7e1c6290e9d3f0628f831d0dda1d3a7dfc679022a09da7dac54d1f6a17fa0f1c57503c53ef62ce805506e13eee3d2877f912a1dfa367c05100e514460b384a50de21442365c6cf0e661b2a7dcc8730f4d3ede3b887f29f6b21bc449885883bf073c0ef41e5839e00dc0f24fb38ba217ea7d8c1cf1f5f0a440f24fad8ba617ea7d5c7010bf93ea63fb8873911e21ca7d1c2910e021a323dccfa30f713e9e35a813b05713e960e781e49017202c7d1c8930fe53e8600e801501053e7e40588930f453e760a1813d03553e6e2b385531f33102c1b04f978d6a04ec2454f9583660634296879d1142212a7c9c80b11261e0a7c8c6b70d7a1d3a7c7c6e109813e3628e853a9f130d0c7c446018b4a0abc03181fa8bfb180429f85fc9f17051409f81aa9f1317ac05083da9f0f1bac1784f858a8a16e2082c107020a06aa218c63908613d56291863908690d6e19f835a8e4b05dc0be80bb035604147aa47238e461cc43924f5583ae0334017817702fa3d527abc1db052e3d5a3dbc52308611df63be87b6900f21244034f838e5e192444f8f81914221f27bfc89310151ffe19f83608ee31dc43ff4f6d867e3db27bec8930f713dee13e81229ef32004406482d826206aa3bac77510593dde2cb836e90cb10241b047738ee621927bac5bb0a8e1a1a400c77310013dce407888f10553dc619f835e8ef31de43de4f6f8bfe202c449886e8f6322543d84f6d8b1a0d82409c10902451de63bc88128f5f224c3d747cb8f96223c3dd4f6b8216048a07ac0f51ed321447b3c8810f1d3d9609a8139005d04ce09b8133005d3d8e096812b005d3d86370815909813d7e03381fa865b0c4c1964f5d813208d410e4f5b852a042413b4f5987de34f27abc1090cde09da73dc19103320612720c1bb025e0522719c15502b20f726ddc7390e6e05e40bf81aa9b5f064c0cd818483c3073c0f04d6d9b5e38cc6dd4d5b9eae356c13f828b1b65356e71b82811b8d35366ad8d4d051235b2719ce331b9e0a047204db98e721cc410882f49b5f36bc146827f051636e2719c283051e36c26e0c4a712c936ee6dd8daf9b820a1c1488dae9b8337041428e329b7736ec71682891cf53d5e7188dbd050a39d27aac06303553d460228f509ea7010c0914f5188020d827a7c1b90655) (ReplayFast.packedGroup 6 0x43b63b98870a1d70ef421050e9808a0d6a865c7592195439e0c590cea1cb1eb43fe50e3841e17b2870c1330575437e0d884e72031437637684c4817302fc05c802ea1b71a8c094847ea1b3053427387b2a1af04bc15c508f8c46423a86ac0d308460e6c32450d381a2433a868c0430199433e196909501e1433631290cba136227644286468f371e6c44e50c982a212ba863c117005d43162d290c380b63f8a860d06d0a5d42fe2d28fe2a17b162c1ac50bb8eaa0cb285cc76b204d42de0ac84c2a16b062c859c623084142c62d7838aa15f066c07f50ad838e14d2855c14f09b61b54257448188be1202854c3cb0985429e2818532a14b15ec83290a39f7217fa848c1b3212142861e58430a13f0dd4217464b8e861232322c64b0e52191284ec1b30a5d426e0d890998eb20cb284bc0d3065a03cc84ac7910fd9141e2839084a1271d6c1965091a0ce3fc40ba50198eb64062847c0d30841423643f8648a11705d47f8852ea1131b8426150878c460d9421148858fde2212842c1c10a71420e7e88082a103053c83fc6d5087212b283ec52f20f7214c44150798c4e08c283bc5a5205941d60798fc30c9141ce3ba87f8a0e31b54256506f83420522836c70b20c3222c426505da0ce40fe7b480f2a04f071c7c6501f83823e3280cc32d1ffb1fb4429852e8f3f1fec3cf4fdd883610541e5850e9fa3015c02c81aa81eb03d48334fcf831a21827e6c0f10c8e3f0e3c988849f6318b432c4fa386ea12327cac0d301e53dde3a984e70a593dd608a867904f13d7e009801f0245049e18e81268e4b010c392426f863e09ba7a7c5151f293bee2b88f748b370c7c80c41d183a2166a6c6c39b203d05c60d981709153075c82e48a78afe3e8a452c3131f99228e7e88fce91430c7483048998a3e40fa44bc3ed1df5225601a8d8c91271b7c7e1436186860d82331c3190cc5224619090268f7b04bc3de432b86260caa447c3371ebd220619b8ffc8f8f17643e3485586723dda424c57f1f61078e0e781e2907f0d0c7ee425b83aa096a0eec1cf03b90cbe189832e840b074c102420983a60822103c1d3040d0f2619d83c88a5f1454297436b86720daa1b8c33906e107b60e881ec83d707440f54231863208c21e2c33b078909860ea826084bb075412e47f186263d3a194c31306510c9e1898326869f0cdc1a7434b866e0d2a1a9c33706a5110e19e844286db0ce41b6436f86720dba1b9c33906e510fe19e843e888f0cf42234441867a1102255c517095512be28b84ae8843146c210477b8fe21dea3f7c7f10fdd1f163f887c48f271fc43c9418d90aa06323ccc8550f31206642a88189047215441147e390aa20fa3c8c8550f2100463f180108f5b1f8c3d6478b8fc61e2a3e6c7e30f9920e642488388f1321243c4487f910221fa410c881104120be448882e8f9f22443e74831912220c2404c8911011222e44c8896907b226441e48179132205a3edc8990fb5216e450885a9077228441d481b9142206a3ecc8a10fb121ee43d888a908b21ec422483790f620da3f0c87b0fc11f5e43d87d69087223c421480f911e203a3c3c88f0f0d20d644a88348fab22543ea4859912621623b7c8930edd209e44988268e5f2294397489f91521cba430c8a70e5d217e451872e90b7227c397454d90b6153242cc8590a991e86430854c8f3f217c2a6418d8f3e06323bdc7a1031900463bd80108edf1dbc00847978a2a14bc42688990f2e4102835c41b07b93ebe0e785771f5d41a602387fe85cb0c5417242e7862a0b9a256c517095911f628c847c89031464240447f8a3211fa212c51b0849107e28d841e8847146c21143c386760f0a1e3c33b078d0f0619d83c0888b0cf4222452d8a2a14b2294c5150a5114ae28a852a90cb0cfc43250598a3e4162826c1b9209940f618e903c86bf0cfc1af4f8f8a3e3e3a19ac31b066940b60eb902c9f330cfc7cc50138a42404a819c1d92065408e18e9022a0630d1481847c185a61f02833c1b720193f263ad8fc8a01f1764807478f81c61e3a7fbc3431fed116633c84589fa70d0c7e950658af6079236dc3150db53f861a18fe09f7b0ce47de4f9b808a3e6a7c3c31d1f0d3d862808f60847f0c8411f44358a4610d27a8c3431ea10d7619f835c897b147c25e4359867e0d621efc34307bd0f661a183d887af0d0c1eb4f5b83b63d6a217c523085d10b6291842c8867148c21942b7863e0ada15dc31f05750af618f82bc88a30d1422842f7863a0bda178c31d05e10bbe18e82ee83f7075c0fd41f783ae07da0fec1d703f93d760ec8f5c84e7076c139427783b609da229c34508a507d60eb81f487170d041c5448f8a42123a246c5210919122e290848a856b0c7c15a42b9863e0ae213dc1db04f509d60ed827484f3076c13c421d83b208721c6c34107190e261a08388870b0d041c2438786820e1a1edc34307b50f761a183dc88af0d1422b44878a42121a244c5210911131628f84c48983147c26044bf8a3e12fa261c51f098538ce1a18e328a6b147429a45338a3a14ca29cc51d0a7141561a09054a09f0b44827502b868a40aa7cbc5211f2d3efe0ed8fbe9f4f0c7c7d3460183ae1802831c0471ed907e62d781f88fa322443e8506184160bba82fc1470775417602f90531fc521962c58864a0b7071c0a4505982c23e3a82bc05b00ce)) (q (ReplayFast.packedGroup 6 0x95c6048c53050a31c212bd19d04ae09f42c491e7181a466c5d68051006a30ac1c9859703461d1c2468c23178a1c64613846706a21fcc3b8837108ee446460f425784fa2f4412b8285233a16245f78bb8978b0c7c1908bc50d392ee601d91e7191631d41c98c8523362ee4900835108ba1a743368c8097df00ec8f38719191631d46438393190a119c1a8920117ab466c5dc425784b2479c12b8c6700762f340f04bd18cfa46725e6c7a517671dcc8d44b15863a0c7c1908bcd03e9094e18e831f0642094c6718b1517662f3600f827b178b156c0fb4bb3863e0c840fa4b15a3ce0c7c1908c5318b22fec0fa803b00b62ed48fe81e084b30c7418f832104ea09cc2ad801f03f9095e18e831f18b246d4660425587260e8412a4253a3ce0c7418f832103aa09646558cbf1856340419b919b17a60e5412b8bef07e622043f987fd0f5a419412981f503ee00742ac8591043a21642e98c4c84af479c65f839500a200ec18f8321162a333c0fb831d064215642c88257189a025410e4b15a3ce1d2c0d3831f064207dc2ac84331fc1215604480ae84b3480c12c885523362eea42ac85523362f5242acb15178a47dc42a85d31765215658a8bc5240a199c42a4bc5a3362f1242ac03b23ce0c7c19081f503ee466c42a801d0ab22f045e6877107ba0e4c3f984b1069e0fbc5e85205962a0cdc90281d50a9a200442ad1e7063e0c840fa81f72336012400e855917822f141ed8393083a215258ac03b066e48140ea83e50ba22c5412987a124131eb40f05205a3ce0c7c19085910b2e07f402d8bc0962b0f9401d91e71f4a1eac3fd834f072609568cd8bc084a70c7418f825504a62c525d9d19b17650966901919b1759095e2e9833703aa0c7418f83e5011e0d3c3f988590ede096412b8b14a407480c9025207a3260d3a902d1e71961480e8ff8c18a3fb00d48fe52018066464a8ffc03303c247f61cd805123f71eac8fcc78100e547de18e832123eb17ac050821ca3d330e418f832123d2153c0fb51f38cce45ba8f8d1e5187147be00b87fea3d347a461c51ed8aea441c0f14fbb9f7607828f5c51b01aa06328f4c31f06421ffc00981f4a3cf0c7c19085af00ce07f28f2c31f06423e028f1c5c90d893f4e2ef8fd2a3c30eac1af51df803a03328d1c35323461ff28eec58720d1476e04591d98f561e2405951d78b2e0daa8eac4b11fa5474e02e838aa3a3023c2ec83c6a39f022c05951cd85f60c2459951cb8b1a3e628e4c7a910f61a228e3c40d0ffd471608a867904f5470e2ef861a86bb0ebc020835ca38301143ff51bf90e617e28dec787015d46ee206835ca373000c00282090f9609828dbc87d0c9146d6337827495b30bec56c51b3a22202ca8d8c089016546be16d91ad8ba635e23c3c7870f4d27c60c18f5293df27c44f782fd13f546ae2c6835ea3530e4c2cb8d8aa34f168c1c551a58cce040c221468b8d1621ec3d451a1875e4682446c68b111a468e3d68fa4a343161c1af519f8cda40c28cec7390e8e1b128cdc31f0642466602d81f4a32f18943234315862a1b5c42d4acfa32e2b6c17e8acea32f0c041838b1ea32b1d64867c1b5219d464e87281e0a323113424751098cee44228c7c6d70e15463605681af02e945062d99141076d442e06a910aa3170e746c55189806615fc147918780e646167dd8fa49fff013c01a80731ffe0d328c1c1630dda13028c0c7670d9145fe06b80d9005d42163b39084a2fb01f403b802ea2f7053436b82e48a07140c3b091798c321c828bbc1c91f1945d60db9122a2e706dc298517189ce05d28b7c7ad0f413ca62738ab49e4f16041a84265826600bc13282b89dbb35c444b8edd07e63ca277bc113021e06aa6d1cf271b460f9c77b516d89c6139426e8a2ea2d70c740ab81aaa2d3055c17a51678c72039c219513f825244fa8b2c27d229a35b2173c2e70fb71f6c3f35139a2720d3a849c1b92125458e0ab9022a22f216c88b50f7815a43da8b0c0d321ef06bc87b8f699ed203c28afc1572239457610582f4a2b7088c17a5159809e07b28abc1b321ed45564108850a2a70ad43578278a2a3094436d514f84a20b928a6c10904e5452e09d848ca29304c42465061a0c21c22860c7532181451e1a28343097d44fe35182a8903f0f2c89f447f88fe207a8a2c1290d463f3a8a1c15d0355450603580f2a27f1cc439a84c303361eda89ec1311f4544ee3c587fca27316ec89bc7730fe901e66d7818500f203fa87ac1c121e901e601f8079223544d610982f4a26700fc7e8802ea26301041ad512f8c1e1962854c6e1215144b63b5853288f31f8c0a786d5031a11e4256512b8ec2409a894c83d1099449e0dd8184a24b0cb40ba87990fd9429e3b090a6a247034c07851218416089a88fd0e506a1141e3b08506a23b082c80b511b82a6055401751198cda409288bc87d0c8d44560ab9016a2271ccc39d8720a2231e2c43c510f8eaa0bf4867510d8d5a1d3a885c62708414426339874ea20f16ec882c7730f49440e3f688530a61440601c80b2a1ff17a410e50fd8dc213e439050fb81a218947e650bb861242ea1d2c84f10120e9286cc30321b143e606880f0a1ef139c3a9852ea1bf0c2486f50f58ed614e2416c521105943ce3aa832d0e1643c644587e6a18f046c863447f906211fa877c1b9203141b63ab906d20cd) (ReplayFast.packedGroup 6 0x147c38c8cbd0a1e0f840b380b301163052608c787249e48e46058c11197a0f846244cbd8a3a147c38c850a9893339c6688c0a8f0f330c927923919ce147428f8575006e312438c850b0a1e0f840b38cbd0ffa334464b8c5718e6022c14280b30f0e4982668c34f073a336a65ec0370aea4822624c03719ce15d49278c49195e464c6084c49806e339c2ba8cc3249e312460887fd0f5a49841488cbc9893339c2ba81cf1986493c64b8ca3186a315c19d8667051249843d188590bb208846244cc3a49e339c22c8ccf04422fe40e78575006e498c3d187ab0ff6304464b8caf194630d4624833b0cbe176442c4c119822330c664846519a1330e6618ce6a4c700dc90ec57503c130469258cc697f314842918c0b185a308460a8bf9066e15cc01c865f08ca492c0e985d90fe621645fac5990b2e2fd482a8c10999f19bc14b8cce9987330c1f3839d069d33fe0dc875b065e3f2c8264cc3994e332c67f8cf708ca492a5cecb9d0e6e1d143624c93a472335261ac5210a4616642cb8c3520aa324a65cd239194530fe2908523187e415465c4c438a42148c6219055198533360848278997b0a246284c418a42148c2cc85971882415465e4b9d973a3384666902b0e7e498c9338cd508c24872933c3eb2056029439f851d032e067c28f8ca3094e48745c184e1030a2882931c0a50825333681580a51992333464b83f108c2104c28e8197033e147c5bb8b79099e061450f4b9d814a418c20b8cc719c240ac5ce84a719a92e76052819720c60f840cf8b9d030a498a5cec51d0a3e499c5cc84e70c322e72933c51d0a3e138427686191751499611981fca4c7147428f8a291462288426f8619146549862ba81e4888b129c222525f85b6403a92ec66f02120a5c13c525b880648d28e3c0450b16471a92cc3e50ba220ac3ba880f0ff20f1c001888ea4af01743b652558ba20fa425383c0a4a7147428f8719081e142a928c40d20c5493e204924d8b1641a2925c3e706a5492628e851f145e2e742678ba0a48f147c2919245814217ac1ef52438de2143a920c51f0a460f641eb80150aa21ffa878d0f10e0d1166290851f08b148fe0d992310a5d48f624d923b906a1fd291bc75720ce48c683d8648a11b1d641944bf1a11a1faa03acfbb00e921ae5f5912517e248c42b9886aa24b117491c8be890d7449443587fb246e0d4291cc5210a3e2f82815c66d20552f86085845288b30d1422c4bdb97c241545ed523780762f6291ac51f0a4648ce2ef83d6a4631484291838f07420e4c5d58be1245f01741c351258ae6148429191a917c241545ed85990b760e3c1d0838700ba2eaa873c4ef015a06bc3a8830921ce4492916c4cd145148ae376816305e942c603390b0a4531d943665137a26e16e2857c18f215d489e02a81ea84b3022c1f58258a44b168c1c452238eca1b14910c7430cb1487621b84c72439487e37084bca43b12f425383eb16ed486e2538b76a433156c0fd52178bbe0f6a90ac6870bee16d2909c5eb07b9484688281e0a41f022c1f680aea41b142c0ac8512a417142c289920582b213121e2c08b0ba20f121b7c597073601441b75203855607ea900c6e30e3945662cc9158878b0fb41e251fd826212228f8c69b0e3947a61c2838d00ba0eea7b7c08b0ba20fb47b783c49a0b00dc0198d04a3cf08440af82ee9fa7040c14282611fa63e928eac581007607828dcd07306a546d6336919b896240c2887c58100763e927e9c53b0f45362e0d891249a0306c43ac9124888b040c3338444999f1c64660c5890d3932fe1f285d10bfd32c60058260995710148ea4c9184c21f343d04c8b81a206d48874c8786062c8a642c7af03d5320600b8025019931d61a88c71a0e6110a633c24b0b95317639c87470d91313602780729873101c7e94bd186420c6c1264259894e0f1a129c25318720c7c1908c5d04b22f1c02d81fd0ab62f4212ccc19189a15d461c825318ba096413e81df0f4a1dcc8f38cb11847165c1cd85ba97ab077c5e2cfb90bf509561cd86ce84a7094c12a8bc5081a1d2c39c91f10cb20c8418d8c52978b308c1298c3923363fcc190831b0c22093212acc9b18ce3064626857504aa464c5e2425598ce30646268575187209547d2828517a9095660c8c4d0aea094c1f08c3923ce1eac3fd8255069d319e61c919b183200cc5e34c5987723dc2629c0c5049931368f88ce2978b3064019825307c22f141a74c2b85b646e2613c5970b71308e61c91f123361d2c39c832106363fcc32c824c983f0c84604c31b1fe609325e2d1f11872479c1d08395197d094e61c91e504a52ee601d803517592c562b0821c8f731ee41a742578f021b3a129d1e904a6095c2ba85731811095e65585811855094e8f48c3904a6095c5e28bb92336479c65f8cab17a60e54028803b063e0c840fa81f7162a00742ac859118ce0c74190821d189a3e9464587a305b63df43b8900f06de333c20e83da977330e48f48bc504a6095c5dc4bbb8ab2186a5dccc3923ce0c7c190919b03ee16445dc8c39233647a48f38c9117760e6c60f4bb980763e945dc87a517821dcc1d08d8a983f30e48f391e91922165c606d10703bd2fee3d681de97df040c3b74bd1863a0c7c5e6c10904f51df68cb877d0cc52f1660491e7181a30ac8cd8bad006a36325dcc03b179a3e9212bc27d04b2))) (q (q (ReplayFast.packedGroup 6 0x224661477d8c4a1df2869c1b322e143363ac90cc99f306d48694c6588d633e2621c59f18c931066218c40833b04440ce4c2f836e30ba5edc58117b543e601b81e0a1eb00e492550d58b32462a65fc579197d42ee18c91eaa15306d487c5019836e4062840c4d52101254e2c089529a0b00ec6824fbb8d5a46427bdc30322f5140e37185029ec306c485d47c789fa42a20e9c1d30f8d1fc63ad87f08f831d8c3e04d2d8a3e3d824a9c03b069d25162cb85991c15238e4a98d2d128a0bec4714d2d85fa0c2446349539262254c18188c899fb15cc9044cf98afa0e7c1a84cf789620f72668c5690ace3d94017837d0919332e082812280f306f403c4cc9807e16341d58f70996f1ad48a54ca78b3e16843a7435d8b0e0d7264bc4e720d93226105922a98ef13ec87a4c758a5e45542114c7182b21302635c5e307bd31962ed85830ad5318603081aa98b7316c6308c4307363b9a630cc411a5d316e62d8c411a59316e6218ed098b30e4c6ec4c4387420e547854c419a7e0e4c6984c3f94ae292c24b8a50987b3eec037419d833e067461dd10904f130de29180dd0355210e421882a986717ac05085090a020f72618c62301a61fb43f58791104621fc86a80f28c6318c42b5481f89ee0f2c40f8539031e064c261873d0f6d30be0688f6920cd22963ad88a497d3034c311842297bb027c25c83dc97b700ec8d14bbf8eba1b1244cc1c3113245f428f9142818706f406190029767188c91b4b95836605ca5b3c4530aa647ba435c86b186122568158cd490d721ac8158cdb16ce472c9218ce1112a33542538cc6912b3354290851f08ee116c5ca486b96ce0ce4039851f0a4616cc7bd8bbf0ae61e1c435923917b622545f58c2519fa33dc63181cf0076199c5d988590fe60d3c1f083e51fee332a5d9c5cd0ba2496c665489597b616cc91c8787177e15cc5b38f7b112a2f745f48bd9224a199c0818477007631d244acbdb24722efc5b38f7b067230cc0a38bb317fe308444a84770cce040c22e8c70976715cc01d8c2f17661fd261ac477234930be28e851f069e0d441f08c2f186922565d78c2108ba225261ac45d08ce33e25edcc3b1eae0aac6194bbf981615d45b38bdb23fe2efa618c5b318531e1c5f34c1580020d425e1c01f24312ec6019921c96cf32d4291852120aa30ea3b6c03d01f6020a039c5990b2e01cc5d8876d178630c40a38c148edb16442cc859700e62ec492b8c3d24ae30d2039c5990b2e30fc61b807317861db45b38285185130fe2cc859700e62f0c3b685210a4641545b3828518ed30c63b6828116cd01ce03581a5032e01cc0a44bf9855609dc00f920280e7165c2cc853d16ce00cc6188c431eae0aac61b8bf90b221e040394c3196ce16642cb876d052230c25e1c5210a462f0a61ecc150eda165c5b3828b18ed1db62cb8599187e1db461cc7450b661cdc3624c35986e016c901476d8eda2f6c5b385990b2e2ec42c6853d0b2216cc0198fa50f561e04039804718b12f6e0a38c328edb30d41ce876d186616cc14c905f15d51db62cb85991872310c8158bdb0eda117461a4c398b2e166422f92390ed92f6e2cb85990b6640ac3b6845b0f0e31048e58bda986716cc3a287370d9930be0c1850c9787316c82a8c2e8edb14842918c3d20aa32da039c5210a460e143b6838f009201ca5d8c5210a462f0c82a8bb0986331dc614c5210a4641546194c158a42148c635905518612f6e290852317b52fd601991fa97db3eec0394b678a42148c5fa486b8f0e339c28f923910d630845ec8c3924a2494c60a8c0b185215cc1f1846106961fcc413844517fe49743c38bd90e7e067c8ad486b90d62d9c5f692530e7e067c6448285194e31925f6c78719a22fb25b3c86b19ce15d43c3851f24c2498c61c8c6116ce325c01d84611907464c1a84c61a4721cfc0cf8c83050a3184653d15b24b92d9e253926110d6148428f8523194e33245b3926720aa486c64f8c3b17960f8c7ff526799b611dc65a521b8a42148c9174cc98a42148c1d883bb20aa33240a38c50999306943a28f57028e0aea653c461194d3146664828105163142664cc69050a313a653c45b194d32f623083e3243521ae673857524721e1c28f9267007621ac7d28c390f561fec1a7835107c232f4664846119c1461e0279186a4cf1e1c933926117bd499e9288c9e999333e41f18cc8a4c721ac5ef52618f0e49445f351bb8b1601148dd525b8a3e148c04b83dea48f01147b852438a3e148c2008ff69ef70e5c1c98ca681eb06dc07a4cd190d6493c5ef4c918206199c6484cc382da02ca3c3c78718392e7626d84e7173116d62f885b48f0f1e1c5ce9247195302941134b9d8f0e48d41f0803719ce15d465487fd19a22e72654c51f0f0e148c2ef83df004a021400a923507c200dc673878b0f5a02cc93081671ef52e7628f87870a46177c1ef8085246a0ffc92d803719ce15d46548b9d18e71e245fcc7ab03c12e761f08037016605b46394787973a1e1c6778ce70ade2fe4663808b0ba20fb466192431839330e28e851f0f561e9c3c48cc2a48733bc673856f17f20782904c3a11101330e43980b30bfe31260b392429823166402781ea97f300dc60e4787973a493c673878718222fe42b98c0a982300e46054bf9973a1e1c60887fd19ce1e2c624924f247208845fc4c498a3a) (ReplayFast.packedGroup 6 0x171c7f3532f8eba1c6a996c68f177d4cae354848c889f113c2625329808a4c9e2c38f70a64b177c1ef53238b561d3a982cacf26094c862c58f70a63f046c08b832120a606ac0aa90c6a63b075c11f531b84f235b20e0c1c10a0a14d298cc061070d4c5e180830716454c560da832ca60b2cf417c8b2a986306d43ac8c310659442e313910b260a08c2989c66d08a149ce2af9272a623020c02b805d08654c3e02e80828fa3186439143d7808e0d6a154c5e707ad06263f487e50fa21f640c482a8a61b1cf43988658a617071419a530986460932983c5c50b823f9a982c8230f8521ae4358ce6a607071c44ec7671f190ca63ac889d06514c062d183ad0b9548fe2ee90069e9b1d5c91f4f119e9a0e6c78852ff85fa276297bc34125ed4bf653689dd05f629e294dc9db15120c0c5354a3785fa28da502ca0525352d563ab875316a9283e27084c9141d4bee55f8ac509b627a296ac4e125a940be108902e9beb16046fa4c65806a319297cc57b21f1495e3579256a16f1b8485b51ef8d6a47ba8adc5af22b53eee09a8fba88f3145c23c52bda57a489a964c64d25914bde2d3856aa5eb3a1c6b183f31cf90d2e7d4834aa5e7076411352f193be29bc17d8a7a9e173c2c76883971dcd4bbe04e82e902220592785c391073a3c2a976cd911e2e0f9c77152eb8b3e18ea974cb4d141a133c5a552e788d2119c77552e58b160d7a971c05b25a14b861f18d848b5316a40fb507d8eae41f43235217a42e4aca96fd03515254b7653c88a515254b6e90b9098a5af06e496b52d9950a06c44f452d78366276a90bc8852205416682c9216a5ab13244f3511fa21e160401d911ea1cb443c8728952a5a71c748e587209beb15e42b98df49dff15d42bd85811dfd4b462d48fe2a59f37a41f28ddea59b13f40b2468d8cc21a32965c65f0d194b262cf92c78b06172a61ec04f18794ae617d92b8a58b2a144f482fb14e5494e5478a9309c2277268ad2531a294b0e6938eb307423a52960c4271fc9351e7b181488cf311742358d46822b19e408a458f8d36163a95fc5e50c754af63ab923097e31d645f8909aa577133c5bb52b9829a362a95bc01325294ad677b8452a4cf1d0c2d3926724c531ce2ba8c72a5671d6419752b18b0247aa881c7590c8d41ee83d86449f97440c7e4453183721d6c2988fcb2125190e3ac8642a55f1a5c36352ad879610ba955c7590c86221484c41918322068407f52a186820cfc1d94a05a5420bf41848a04a5432cd417d8a34a407031420a44ad8daa053c26d84aca11718dc84586932541464e40b884ca1171cf439a871d23261a4c6bd4edf8b4e480a4e0c99713813b760cc81a101463d8a0c4c18905c935c60db908a912f35c476e889707ea0fc476f4b2186022c82845c0ad09ca422a4d9c9c1061626ca02ac05503d926ee39e87350a1245e24cbc99713320c0c4dd52a9a06e15aa50ac2ff06022852953c03d0199265e17e8309132d4a962ed861aa54718643bb52a18bb64a7e30a856a8fe31d6c3f84115822a115a4cad29f060e0c244ca529f933e0c144dc40279dc63cdc1f28f168033006401380cca53b0de403451df8026477a8fdc69304ce0a6a3a4c74b0e9204348fd529b94222c941818b52a53339941428deaa52f371c71b82891d6d280617e8a00a52b169c1c6529381ba10ba695cd2b073a0e8c6924d2b9d3a0e7c69552919a763b8c1ca8f06a51f133c2708b60a50f34ec77183a11e69498e2d38384964f153c9434a1396aa284c1818b269ecb498c7b24a0985f20c141838a08a51b15ec03a528b9e2e3b8c7958cbd1e654a26179821ca50f154431d528589de136c5c152838bc60f6a940c093012206aa93fc013002a03a289fc251227d49f622784c0a4f7139454d5279823200ba7a7c4cf029e3d3a93bd1e9076149d62cf85caa4e700841c45271821227c292bc2c924ad49be224867aa4db156c2b0863a856f0ae415b81371fc532460ea8c9082e7053417f8172a4d7075c0ed82b68c6318d4318526984d60bca933c48b090e04e41c45263868a0d04243526183b60d1433c856aa4b71cd43a181310d8a19b4245501b825e0b4480d525784ce435a7b2cf650919492e0ac84568fe306e418287f08f37123492584868e133cd477183931e0d0d9606a812906c9108e36a814f0e121e6c0b9436586ca1a8c21143fb86920fea85bc501216d494e71283a11c3d348609d82bc88fb04a423e47b38f6614ba403c8072349344e68982891a4111fe3a984df0a59108e23f8422a49704d422b5243898612f40ae90208fe313943f84ffd8eb61fc67fe87f0a44f1d5c298521b9a1e37441d08de6a30b461403752198b2e47b2904c03b06a5481e17481aa80eb00cc03a520386ea18ea8fdc111035547c60b1815b08ad47be09d82ba990b32143d151eb8076481a8dfd1bf0f4d46962ce9226a34720f43f34c73806e31cc42a40b1806e31cc0584f9f9f3e0f1a8c9c73d0e6a47c28c8c001069d462e03181faa2f713f438d51719bc637441cf8d0ea2b7019c7f142af80c60aba7decfa9111d201e3da88071f790abe15781faa2970e446ec40b5821209da058c0b5000602c28a1c3ad00ba48927f0c4051fc144de02e8388a24b44dc1a7472583ae1c9261ec0331879324619e8c9097ab15ec5ea4fd38cce3f4a137c56704dd33463568cd09987)) (q (ReplayFast.packedGroup 6 0x1562ce8054a82f1cec38e512986820d0c9494f69836e3da429750818196104a296c4e703661d4c2489081225214b2a0ac341068650024aec2b103f524ce1a18345126643744ae4335837e0cd2a09cdaf047d504612088f6a43f0d0c1a2921ea81f503c27684e712f1503e46b84df11bd503627d9402a167034c1f383f321663fa499e540b86820d148fe54098c720d041a180e70869501e08e869ca80b0d1424b849327ce260aa01c159228d5006316842ca7ff047448e4f5581ce3d526dac2911b694ff633a8450a7f706ec8b54ad9861227ba504c9ef14122b629fcc4ed14454bee7448deb05163ada96ad2d525f512ee3a784bb0ad94fde38b87110e9d4fd616690388f6706cc26787b2a31f0bf48c753f38996139426e8a28a3a7027c1ef45ab8b561aa48e9489d839222729f8c5db0bba1d3a641c58119054fbe2c4931f8cda1a72903c28f05163b1277fc6170c1615aa159c2b3240d2cde398867a946f1d743664a138862396a503ca13146e281c1848b36946f0bec51b4df58ece407a09ac13527c937563a187350d99374e77f8df51baa15bc6e952018d1e1a542b54c838076320a167c769059d36960dd931e96530c2c59447638ec648026cdcd9f1b3611946d253ed8ee64ec2226c34106f604d4245844d0ad54fae78b83e71b2132c616d8cb104114fa620191c2a7cf04c49f2c6a9091545560698495210e455499952278366133c29743a5874a489a690c12f23151ad635a8d20a76f12c408a52158b3216ea72dd3b720a90cc6198824c801f0fcc0078e448d0f179c25b83dc8b6b17149a0456da68a115a221c4b70551003e00783e107ad003e90a83ed07ea0f841c78e5f1caa41a483191dd0ada154c7328e612336396c72e84770b2e0ce422f865f0886003c0048371100a1dc4400887b10c615342da8686a42b0f841fa83ed07ae48542b7838f1cbe395483490630aa6399472e8db325f21ea43d2887b0ee616fc2fb8efb08be466c72d52159cc20ea472744438cbe165c2bb8477088620a44138773110e48529f1c58d0d394f8633693df8962115a99cc6ab26714cee99d93dd84c6413a9edc2fb21354cfe3b4933e93ff15442b0869c93df27bc5048a1513fd4f660658184a7af022c0b683eb01654f568d782851efa1e8c83250eb8fda208c31180d321d6034c3f687eb0f2221fc078933d014a17bc20b4e2d84a238b2886c52122194f4e2a9861aa7a308e47f152a9807e4aa29e7c755029e136c6c5519581a646529e6c52f225212ba173c2fb2136053417352698dce49a29e5c54f0ab61a7283dd07b20cd4f262848722859f0b3c9e3c6ab0d9948c6312875724624cca9e1d3c31b31097e081825ea78b15d40ef53c39dd60fcc7a253c18bbe0f729dfc413264a106a9dec3f31bd1367e22e846b1b3d4eee2b285570c354ee62b185550c354c760ec931ca76f3e5c3ce53b58d56166a9d9c57b178a4be29d8c5990b714ebe18e831f052a09ca9d6c03f199605e47ce4627825e0c7c3a7859b057a0b24176819c86cb189c1b2539b8d2e4e6a9d5ca1f16fa139c5bc513ba2760d329d4d1a119cd162e2c591c28803100402280cca3d716041cf91eaa3ff15d48ff4c85990a07829cec3210c6e1d3a1c2c5a3070913e63b084f882c305849ce5373807a4dca9d3c5890c3513e627c853298e319ac3368c70a747058c86e845527454e960b193a38dda0bca9d0c5a323a53e8e3548fa2a70b0ec49c283b8a73319b480953378e6a1ccc99b43818ab6157c1c09398a73f0b5c126539d82ba00ba9cdc75d05aa1b229ccc631085a10cc1ea81a1269615aa9cbc62d24e94e560de9002a72717dc87953918c321c7286ec16321b94e3e2f784148dd31b94374856aa71b011c7b8538b8b421ab42b553898466456a9c3c6ff0bf94dd628d851726e94e1602087fea70700e49b3880b069d4e06327874ea6ff00dc42443c98a36145c04785d907914df628d85170a3214545d2837517254dee3b0917690834da44209370a6f31d9432c53778d521b127b7cf6f0d0a41929bac8030ee2203c3f983c300060d3a9b3c51b0a2e4d9a9b8c5170a2a4dc2421c5170a32197c21f44f18a2e146432f846309e2210c21f44f18a2e145437f846309e14dce04b802ea6df024c7ce488f8a2e1464232865f26de223a9b8c6ff09e14dbe839843ea6db20dc402536b8122025c3db53698a36145c2e883c0a3af146c28c91d6a6cf022c1e148419efe2102954c10b005d0d5619f835525514d963b58fb0a6c701441b65361808e162c1ff87fea6bf199c223425f8cce097a3e8c5090fa14d7625a845708a61ab48a4535b8ba20f1a9acc03100e14d5e3d68bb09e9b188c2708f4ca6ab1c042bb85f8a21703548854ffd83723ff29a9c68f0d2a18c29a8c31f0d561d3a909c0a124254d36033934ca69f17142e0856aa69b16bc1c4534b8d6212329a4d10904e94d1e2bf888ca68b19d4338874e891f1ab43a78675091d4d0e2d281fa8cd319ac334874ea0c3172432c45298ea6137c34286d720c214a283cc0d520f13f2e0dc8fcaa6831a9c352856aa53f182494f533f838a0b5c7ec533d8c46191a99dc6ab209e0b4492e9180a0eb06d406987590c4641d299cc2d10b354cde1ba8fa3034210ca99ac5c924514cc62e193308f371b8436e873b177e1a543cd837b1fcd4cce3ab9172a663) (ReplayFast.packedGroup 6 0x24b43be84c7067e0d0c3cb893b271e41ea49dc491116d1e5e3be849509221e5c4ac492da6061df44b4849112c1248619f8341068a24b4490893b07da256c6ba492d86820d14496895307ce367423b8d8292b711dc6b7493b867e0d041a183451ac924861f983e5124124b619f8341068a3bc423b8ed292430d041a183451afe11dc6c3477da8161df248fc3b10ca610523bec77d2606260a3cbc33f068225923bec505049e131c3be88d90f2e22e699f88f706120c144c3891f0d2e0b5414d477d8efa24844b1477d8a0a093c827892d06860d143be90dd1276094408e891e8efb25c424b895b0a4a131c19f8341068625fc56c89871172142a282d40b1aee1df446c8ad90a0a258e4c3933f023a23dc183891e8acf3af422e8e9e8a0b4cfc47b897115b2261c263833f06820d0c2b389630a0a13fc4c1940512fe256c45cc6d507620ecc20a85c9010217bc4c2906d1171159e4b8896b15b2261c2638567281a1d9c4bf86d5077e25b48bb9415117226140da939292d70cfc1a1834512d5159e1f0897115b2261c2638567005a15541a183451306142c0dc90dd240a1b4408e90c10d3a09e40078d7c95b3131c19f8343068a141c28490b712e2260c4b1897f267e23dc4908ad912da0efc4b5cea708ba3a4a490c567267e23dc016811d123e0be449d915f22c6414413b477d9aee4c0c3be84c70ace15541a2892112ea25ac6338d891b4611ac22e94071d7924864be84911242235a4bec8df0a1225a24bac991092225f24b5d33f11ee0c1c3ed84911c86235a3edc8df023a24923bed30306860d141f084ab0efa25ac248850b1322437499f87db128125ae3be8d77260612ac7238e4312f91f6e17e88f68efb0d0c6bb93031c8e42dc263833f068a107ca02849112be262c21c933f11ee244c4c7896b077e25bc89488bf0efa0fb41f28d748efb06d41a190b713160efc4b79409122a034431287590ace00b47e6877d242e0f9c0f382bf0fb64ed408e827692d70cfc1a183451cae3b646c383f308d63c8c6678dc092270cfc1a0941c883f0cfc1a0897912ea12544ac933f283a23dc3ad81b9092a25644bd900d1096214440d883b1ece21fc73f891312d642d420f491391ee06e44bd900d10a23d9c19f8341281244a448988b70c4a03448a092369cff0efc4b594092252244c45b919707da42a2723c8df0922235a721d33f11ee0c1c9ff495386820d0c1a28f2308ee3c0a255c4ab12a60f9c6334e39a67e23da6d1c02d067e006c1a28da31d2e38d422f8123052e3a7a6e0c33f06860d1479283e71de5367e19f834108ba117c23b8ed49afb0cfc1a28d9f1aea117c6be4d77a60635da6d1c02d00360d146d14d7782ce502c263802d00360d146bb8d6918ce36246d1c45d08d638e475e82970245362619f834112f212544ac933f11ee0ecc0409019116d35a60b38343068a362499f88f705f60c24182893912fa35a448e4d8982ce0d0c1a28491267e23dc17d8309060a25044c88d69124935de0b384c706860d144c1933f11ee1e5c17d8309060a24ec4c3891f1ad34374371875d0d2e4e442864797a67e23dc3ad879712fe1ece0a787b28f2f06cc1a1834521ba1e5c49d4d659db211dc7674c67867e0d041a28e9708ee3a4256cc3410686406494988b892a70d041a28d6508ee35a223cc31308f2254a504c0ad185d259604083b292a71fb47b044ab86820d0c1a28ea108ee3a9a20fc4af09561cac23b841e91f3022c2ec82088fb70cfc1a083451c8e11dc72147c98fb63dea222c03b0b0211123d8c3b112b111161f191b90889015614f825f0f921ec402a47cb82060b6c13087cb201d00a60ab82ee804700a419f83410e1200a41c788f9004615542ae801b12a5255e28c8517088d254e63380829267073c2bd85d122de3e92490c50912c109663c18f7f04b1245e1a1834512ea487c8a39403097a25f40c787310a72503a014c029122e248479994031266132c26e89749267500c49990851322135c4c54933a806141c4c584d111fd24864908183122d2486014833f06864bb2465cad914111fde6d18d891db60fb46bb40299bc600a419f88cb1d32254c3fe87f70f5a21cc490893306863aa419f8e990ace155434e86f1197e18647614933867e3a6488788f91d8a0a3c0a38e7692430cfc74c89530fee21cc1a28eb912423b1423289609243159c2aa869d068a3ae41a18ea9067e3a643788cbf1d861c6475f921f1b81232e4658917805200b400d81229197378c47c833f0686245c4658edb12a61ff43d6910f0516051c73f491791f20cfc1a28eed12a61ff43d6910f0516051c74548cb9bc600a44658933122e13fc48e89210872502c48f493385160a4449988f90ace15541a181472816258474789630d3a10e485b8964926723e42b385550a121a740a38e8e91970cfc1a194031196129c8408964919723e419f8ef512a61ff43d6910f0516051c7464029a83e09f41a18de3223e443c3d587fb12a63c849f5802903063cca014c34327d60f8447c80290036033404083431e2e0d0c9f580c111960d049498957077e091c4998eaf05f623da6c4c3e51b11507e19f8ee2a83b17241d8541b806615ec5e281e09b130fcc6c454198ba20f942fd48f9867e0d0494892a111f1414682893389e430d0c1a283e308c23c827dbcfb706a1167639d87310d91)))) (q (q (q (ReplayFast.packedGroup 6 0x93446186d70eaa24e463b8905116223ec98a84d70fda1f8c86441d185ee07441738425921e0bf447741d183a20b9e0df88f283a3243c0df805305ce1f9c44581d1062b03d411488c3120e138c4b288fb037a24e412642e7a126241a0e8c75500a60bdc07a81d903a21c2c2f78227014a43bc49f88dd0182322c45e41d18dae43bc49f405385ee014c0a688ee80a706fc17b816711c6243c02981d10fda226c7b0894f05ce3fbc426915685cf0764498894f0dae1d4c86989550fa9074642981bf05ee059c471890f00a607448ab894e83a31e640e8893f09ce2e520e8c94101ab139c276897680a7243c0df82f702ce238c4b480f5115a23cc477890b0eaa06c47b086d7029a189417389410fda1f943f3820109de136c4118ff50fb2222c47d89051ef6207c4b588fd0bde146c06a90bb084a41e49558707062a014c2b881d092d703d411481d918a6089a4b4c1bf02ce238c47781bf11e61dae3b58941098e14ca4a0cf610fce222c3aa814d03b2463c4aa8d8a85ef243c0ed81d905de055c0df894105ed257e3338c2b1fa52506479830911850bde0df81db03b20bbc0ab82f10da20bdc4798905118606c426d93cf12aa43ca0dfc2470492072c48380f503b222c4485890f036e18944a088ef12be230c0df8965185e255483e4965898e1334271890511f605649ec495f8dae076418184e7029a325c84889558bde32a24a0c8ad01ea076c0e681d90052049c8ab88c291cb076c0eb93f4884304c499540f591ca03d412188b0854f0c5c0ed81d703b238dc70e82a71c0103d607a88e5048223ca07ac2e1036e23944a0875b12ca1084877909301ea23f2210c8e512aa034c4af88e505c2259417d82fd0c46243c46189690842209440d8793109621f44b5917520ce107c1fa88fa92d7075c0ec85091376032ca094969877a42dc48283bf11f614240658619082d2596122890a92bf257c4724955928223f207ac7eb10fe1fb44118791098e188c8ca8c3101ea43ac7ca8be90c920fd403583630b660ee44aa495f92be23ba170d303120d0a9e16f82a585c20a941538fce92c71d948304961837241f2469c8d31312258446e48d392c6236c26488d292c7133c270897292c313544bb495f83b6076417782f103361cf498e495b834208fa4acc1b501e9254e17e93149283039c31c931c9277429c00c493981961844979492f9d96372c1448e3c925b139487748f78c3223da17bc16305ed2496319823e816f006c0e1811b218e45fc05b80fe924318e4941425d83da151c12e491f8306247604b90d0922f2dbc50d84db16d524562cc85750b75244e47d890b0bee243a484c7430e6a1b12481c6a70b6123fe57788a515b5235e0208082917f4a4446b88bf072234c247bc0cb25e5237e00d86e70dd64d3a46cc289268d235e69788bf87320e7c76848b988d2119c22d8ef2916f135427684e117511f6e1818ae485ef076c0ec86ed05ed1f56273870a8f971f2c1838305145d1f2e585830913ed1ec62c1861a8f2f15f41a8477d85ae0cd2321c4dd1149158e3b291e28abb1d6c7e5433f8d460cfa2aac75d255d14163ea87a489570c2481a447d8d560aea20fc62322050d36417846e868b1cec38f43419b3635ca19fc43908f9036e1128412805b06dc81f40238606410200dc0232816036c856841f003612ac4c8401b883e036c85689790682237c1a6802d067e006c1a2921f131610e426a8eef08d6048c34b8f488957036c856841f12f20d0446f834d068a503c3d88c6708ba3aea20fc34d09220d0446b834d0922149406d841f0f624cfc47b830505f612ac3ae891d12721a5c371871e895725d41a6441f883e133c1a684910a4a362220fc34d0922149406d89171b110d364b880db069a42b44c1434d8682236406d802d067e006c1a284e102460d34777846b1e920a5c45c8eba869b006c1a0802d11b2138409180db067e117422f8efd052e22e474d43419206036c84288ff0922242207ac62325b5036ea0580db12061e5c981855d01b74c0c48489132816240c248897b2816240c24880db014a131c19f8341076601ac04080f5116d0d0e33387ca830f48ec1a640db8a0a1df498180db07c224840c3841f12f20d0c38c8d9f1afa12ac6e08d69050e1f6a1a1c24f209e24bc1a183452772144c28585c921ba48144a0901504a20b54492441f830e4c0c2ae41878efa124424a89590efa124406d892107c24c0c26385550ac60d140c3861b0c86107c723464381b61df425593031ad1061e19f8341030e0ec220fcd2d083d061e3be80db0ca6248206dc33f06820d0c49680db123e1df43cb93030aba244c06dd303067e0d040c380db0c860ec42aec55d12bd1ec61848e388f2f125424889588c871df424a8491067e0d043d84187a6061df44c7849112f5036e981879701b624542d9892d0efa0cfc1a08343082a061c949896f01aa22fc4418642917f0d041a1929312de0cfc411908712ca257a321c5ef1276190a0c3c5ef0b660cfc1a088bf01a215744af83b300d6061a321c6431c71061e263864511061e443f180f3030e06bc46f897d09fe25d44bc907f13151576a02897881b74c0c3cb893b0b661df4a04941112de1d6406d88bf01a6192483a888300d6208c950908712bd036e06d85550aba070c07f80810b9524ee311862512de502448a47978b66) (ReplayFast.packedGroup 6 0x14bc42b87ef1f920afc1608a650d561b2210cc8ad0d2e294c3ae933f150224040dd88b1057e0b04532831f025e4ce4827925d0dc6445445987e30432430c0a448b383ce40a42d2886a916344646968ab7155e132499f88a5150122be072802e915b141c55c48ab829e06cc9e648a9836e417244dc24523e922662af85a50b4601a4017488b8b8a237c3748164903f1b8438e45bf8516077a05bc117016d16f62df853d0b791f9e2d393228037006c6d247e3803648023eac01b1dfd1f1e00d929e8f87006c84545b5803616d23cdc01b25511dde00d93728dd3006c374438180360e023b5c01b2715058600d81608e53006c88d472580364cc2385c01b0f351c1e00d93068db3006c9a046d78036438235ac01b26a51a7e00d934e8c63006c6a3458b80363b722b5c01b24f115a600d86308acb006c44c4079803601e226bc01b1885132e00d917c889f006c8bf426580360992222c01b218d109600d8d7a8847006c89940b9803602e2200c01b11510cbe00d903a8653006c39243198036402218ac01b1fcd04ce00d813285ef006c7b1402f803600ba173c01b0ad50b9699b902685c7100c91942e18cc2236216fc75f225d0af62308444854f0c8c46542a587ce4e0a137c49506c905462b48150845b025c200422b87fe162a0aec15d089d0806352932c83d31d6c5aa41d182124eba0e6c01b045203d482941c189b6108a0a8c6af04dd049617c8a1480a7039494e401985c2014c092875f0032183c7eb81d9044e0294124824b02a207040e684cb024a09240a890ef11e507360e688fa838303d44a688bb0eb633e2092c12511da075c99c41258032049406081d9044e17bc0e8815101ea23cc485862506520b040e088e883a3091c09241cd803223dc029418d81ba1eda0a8c01902a2014c0ec824703b640f4477818d11e5070608e801882a300641738151031b0be408e88e882a305444794175836a1e347b38ff50fd6198c394832e82a30924092d33f02a1006609288b100324dec029416f8ec243f2092c0eb267e04920a8c0f504520932092c01900a603d411481d9049a183c49d82268033076c0ec8053207a04940b78019127e0bdc46e4019803205bc0a8812503b60764029903d1286238417f81cc803305bc12381d901ea05d411380a5003230bc458401982de091c0ec82270032014c26384d7254505d63ab80f50c4a05d40b78323024a014c2f7861920fa06340e088cd02da43ea0c6c17501ea18942f7907d09ca230a0a8c12503b60764029903d031a230c17d88ee824b049447681db03b2014c81e815111dd07363e089268383251c12388b482a3075c700842501ea080448381750a2a014c378831903b60734116822b03d205446d881c111e61d6c84987e503a215940a682e307c21864455885b1c7e1a7c2bd8fb483a3424c3f287d901ea07a402982e50db2074430c831483a31d6c0ed8db100a61bc40e681d9044e38fc052857b118622b495c84e51f6907060ba85150492242c3ab82a682a303d4115822d0a2a0c6416f82a50eb605440c6c24911e505d60dc81b70366232412388ae82a31d6c3ab933f12a104960ec80f511ca05444a788dd02ea22f4125898d0c4a1d6409280a5044e17bc8654125824a259c0ed81d900a640f449f92b909d625da0bac15111ca253c46e812512ce076c0ec8053207a24fc21280f503ae03ac05680191aaa089c116860f131a07049ed412583b6075c35a89810a3206c40ec8053207a24fc0a680f50c32089c05280c5117a034409287ed064e0afc81c412580a603d418c81db03ae1e640c68175024a0af20a8c8e503b60764029903d03a2052c36b85650c32089c05280c521261fb43c88707118e22bc0a8917511b61f1c46747078296076c0ec8053207a05340a788b3127a45d43e389368acb076c0ec8053207a159449a814d11991b5e498814d119115962b2814d118515960ed81d900a640f4463892d126107460eb80f5084a07441158e0083a323940ed81d900a640f40e888c712621d6c49689350c32089c052896b1b161d7c2b241d191ca07422b2c053098e1c8426bc6e111a5074602988f309ae092c0e8831489af23cc3ad92d71186145402980f5063208a40ed81d703b20934849860f0fda089c0c680a5024a4ae415ec2bd098e444a212c16f049205bc02980f51186241c48582470c4a1d5c458822f0f863fd4429887d20ce489c32384c7120a17bc370877685ef0bfc3e0892282df23cc173816f05f6230a0b7c2e7120e06e484987ed0f3205bc17b8315918624b447d42f783a2014a0b7c1d900a6183c11380a502de230a173c1db03b2014c81e88ee83a318644b541c18fd621fc3f6879101ea07648818955215106fe17c82c11c5903562f8885880a70bdc0df80f500a60354479890f11de1094125896b0dae242c2f790cd121e06fc47981c1120e0c540dc90f281ab014c17b81bf01ea08a4126893901a905be0a6816e81ab06fc47188f3121e23bc46189410ed60352029c1bf11e60bdc0df80f50452155c2b281d900a6093430d82270182238c4898eb480a70bdc029824b03b2243c477842511f622c43aa89530fce222c0e882270bde463c1f58d6683a322c407a80a519f1014e17b81bf00a607444798425121e23bc17381c18aae15940ec824b1186030411381c10c350b9e0df80f50452)) (q (ReplayFast.packedGroup 6 0x1f8a5dbc5e70a412ebe35c86bf0a412eae4598f5a95cb0264074437180722b92000c00106e12e7674a8eb307263a8a5c2cd27170a3aca5cac6d90d8d2e161cd8ea292bb3e247ea455596aa1cec2aa45ad8b5a25725aac69703031d7438e417b830205ec0d547f598ca25bc3fa427184e20b9a584cea31a4e0e5474a4aed8db20c62572c57322492b6693684d6957b48a436585890db12ade39481aa94cb042401740fd81fa03dc0d54a218b1a4c7a50dc75d062a1c6a50cc6e9130128560b084c09413028c01744bd8dd212f2500c5590439279e8ec81dc93cb1c143818f4493233ee49c3498fa6da12624c6c5d11f3d262e04f809b11c526266f18f39051239724c3c2e9044d261645982769117007c010801d0b82222a4c1c65124e926062f383de92ff3a0c73a87051d0d25f66f48de50e0a371a4bdc6e9098525e618e88df0a4125de27384cd143125d60af815b005d25ce26083de92e31b24352827692df1dcc2de4951808604f40a1890712a203340bb888c92db027c1ee496b8b064fa2384cf0b0e1125a622780fe92cf0c7c09781aa92cb48ac08a495f8232047c0e649538ed63d924a8c019120e010c22280cc929f0a640a4494d8b0248224a3c4251287073411f494180c6017c0d5493fa3de115249ec8f302ee06aa49dc09d035524e635486cc917715ec0ef407380e622ea3f3c0730fcd184e0398612926f01cc9a4493580e64fc225dc073097515b6039856c926301cc9fd492d80e64fda00dc07300350ace03982b2924f01cc9ce462780e6189a491c07326dd244e03993ac921f01cc95a448f80e6123a485c0731875241e0399280920b01cc9a2466980e619a2480c073210523f6039923e91f701cc9a848f380e6332a471c0731f3922f60398ca68caf01cc32b48b380e6442244ac07322d5224e0398ef6884701cc211488d80e63f42436c07311251e1e0399028865301cc194474f80e6401a18cc07306311d160398f908e6f01cc7e2452380e63e2a082c07302091486039874e835701cc0d5451f82b2140489343898db21b220d4c07311760e220d2c00b000a02ba0cfc76726ed01ce66d81a900e6339c0d2839d033d01ce0398523228632d20d4c1a50722067e0d2819f0352447c60e41a9834a0d1c0d4845d1129069664f80732752069461c43e38ab6154c2e541a5993e01cc1f18ce12342472c614407380e60afc0d2407380e6336a28ec7a508b31dcc613407380e62f2a130c66704c101ce63680730a41065e119822680e70b54436819f00e61b042e485c7183a00cc0cb81a90a3a15fc3c38459111914760cf911f195d06a60d48caf08ba48e467d41a988d6117c65c41978b6633d40cb845f1925065e0cf83e319c206a428e81970a463e645838b03161203fc5d989b680e721b40cf87370e8a339c36280730a3e00cc8f6452190da31b40cf851d0a420b5445e486d871e0e8c1cc8ce711c632d2435c033230d1e1e0cf911e834b06940cb814884ff0fcc958419f833e051c13f819f11e609f41f18ce110d62edc08489f117561b043c3486b90d621b4479827d07c633843c38c6324e22faa436c86b04fe067c28f886b19ce0e8c03985750b764d5c436486b84fe1b040cf427f84fe33d23a6c45d0e7f0e7c641427f98fe0a4460e419f84fe067c6378c69052230020cfc27f11e6313c0d28745033e21ac0f382bb1ead067e2c2827f11e6313c33781db04fa1d3439f81a50e6e067c3a28f5724ba0aec17a869d1166084c3f148f398fe0a1460e451f87c63384815851d0a3e339c3c3886b18422f6461291cb0306302c286845d073a051c1f08fff175d09fe47988fb10d60afc3a281a504fe0aec2d2926b0b0a0ae433782e70e7e067c89a925c91f70afc3a281a503ce0aec13f88f391e630b41468c0691ef00fc09148f3851e0a2c647427f857e3d5c6288bff04fe301a477d05703f523b62d1838c91d316942e548e585b6257a471c5210a460e12470c4cd13cd1a362bf82890d19233e4678a1c87c70f8c47084c70e7e1cdc8bc48e191c22394471924891cb147428f88b711ca13242698a3491cb147c28e88b71466137c51848e391c2147428f88e3245a28aa471c51d0a3e2e72470c3e3098e065c0cf93d887c7131c39f87370a3e148c1f187210e3e48cc815924d11c10f8e1f1851d0a3e237646e8b83170e134c5bc48e1998e335465e8c9e91bb237426f84c9170923765be84cd16ed236e26784e71709236646c84e12575236651084c9143d0f8e46c8cc707c6327c46d88d9198e0fac8e38be691b348d446c44598cbe1984651845918ad236e46c8cef07d2331a46cc51f0a463fdc92088d9195a0fd45ef48d987de0fc45f948d38bb21b22467ca011415184e32a93808c0f181c30986d8919b138c7fe45d98d321a4417342598bb209649eb48cb8dc245ea464c6a90d911e4e5fa8bb08c931d5c324422f81a222a2078c1b701a21d5c312882510361f143c9884b10fa08bc11880f301e24ccc29791970c92013c01883f50ba615bc1d185ff23f221da463c4e51411230e2c2869c917b2bb4577849115d522ee0328c60916b171c2e182e691631d5c84e48ad82c61bb48c1845505e506e627084df13ca06e455e42198e621cf446f865883730864557875d0a0e2ae40dc84c920922ada0dcc11d14a6086499f8a810a0e2ae40dc875b0eba) (ReplayFast.packedGroup 6 0x376e45e82e6893f18e424f4d119a220e6c6ed449f81ce08fa0c3c187093d0ade15b8f809e4f456c1dc4f258bca17a43a24f23808e4c9a790d18b09193c2e99e8fe917d13c0e1488e749dff250485f4ed98f3a462c9954e778d7a1adc73b4e8f8cd61c3c4614e77863219a44614dbf8b46172a6b4d2071b920a346f84c879b7e39dc1488e8e946722dc26f8a3296432c845a34ad795ae0bf45894b2d85f20c1c5964a1d8dd60bc23e5c7cb1ad22b7a505ca1d167a0c2c5054b5fa2ce09325a9c08b1c412ce63c88f94896f106c20a84b71301285e5af8b390612285a517ced9145e321c5a74a1d860e0c1450e4b3b952e0c244ee4b2596c6229459d4ae995d22b6a180cb2506022d4a77ed22b0a1d2bce567930515e52db626484df16d93b668e68a2e9aef19647d8928287d735dc76c83ea9def184420d4ef59dca43946f24ef39bbe0fb46f44ef18ab240b44924eef9dd60a2472248ab9e5a388c78c83431cbd1b5636a88aa9c7f38fc2d38cdc9c9b0a147264e3d8c1238f274bc46b08be3a5a76ec735047d3b6e31c92949db30fc49704ed586ee0f341734a1382c21312469ca1322b50436017810d11a525ce13d91c50ac225ca208c4110866474a769c7470e721b32767c767278d3b0e35586c49d7b07c44814ebb8aea441c0f04ea99492157452b4ea799ee15849ef43dd976e0f72750c5e30bce1d3a749cdd1277a3542363c75d0d8d3a461478bda9d1b07c43ea4e8b8fc6143a741d26d0cd12ede2f18bb6907f4a0c41f43eb9ae60fac76b4dfd850e0a446d94915922a15d49084d5393fe4e9a5f9c8fb17e52bc6100842519b92ba65788ae912c22bba5ddc6950631192e2a78bba891f192c247400f9aa6003c6fe4e7f9c5a1ec272bc72b21e5391e3ae8b948e3f1d7438f4e43a2ce09c271fc2010f8d20fe41f85209c7b185466e4e39a2b60ec258acb1504f5099635582649c5b15642a885ca9b831cec39886c49b6f484c9d291f488c311847a34a7194e229fc17e8ab4816315d40584b1f86122c7a66ec75d19b928be5018a2f05fa2832668ccd1206e1f526d2cee321ca378a6d1c56908652ca62b093d28ef3074c3bc91d08feb0e743fa49798eca25e2455c4cf1155248e048892295b31394594464d8c9a2b6246dc4e511b51f0e00c87c28703153c1c0470b8e4a1c2a135c6e704d5367e0d98f769b3b00ec793491f880a247a176c67705d9366e1d693a082bb1b940ae445789620ff42a883dd004a154c22b4d8980320b9a3c3c1e70f0d361e28c914488f3136c23c49618c462582159c31f056523f6089935c8a530c0429445db8bb623f203cc01900f1099693582649b0713a451a4d75944a2ca4515495d9f4e07c4930427187c225720adc15b04e130b600c8c2c87bf0f7c20a4c6798ce378a508cd7514220c1c18489f89aff0a441438db682670ae493581329afb00642224d7b87ee464c2974d779e32364c1f38ee494232b8c1858a109aeb28d45a98305162535be3e58d69969e0c2c5064d65a04a131236bd26b0dad122e482848a84e3006413882f491a704440d5426b84d60bc22dac5c10eca16d44694d478032113a698c9dd152e0c2453c4ba18eca1b1a3f8ca4b13ba2a4c3f88a7894ef2e8494d830905f629da5d0c9ed25fe276a594c4eb09de2e82195c75521e20caa566c723103e1432138c21304e20bca3edc7db159904960928b2899f747d4934903296570bec5954c2d865e30b2621c707188533e604e821c84df2a0453e8a5d04de28ea512c52522da28924f9c9f315b60c245794a25a756137c2708a2499eb10840989143029133be374832f0a411ac635885208e931d241394ce7a20a4752670c75f0e41337636c8c210e1a14821ecc09f07b1336e3808d4299ab12cc28547378e6e1a7a665c7071886335c3a24cc78e7a1c82449c89308ad32f60ad84ca869715e41a585fa99734c8463b4933a37e3e923c3c2530f0d0cee19d8932996b1d9432886bb12f132be54b8a9309ce2772656c019030a00fc394437b86f60df42614ca982c212fa507ca0f25d1329e79489e299474b5c96c4c1d8332028c09942ed85da044413d4b8385ea056c4c282f0944742bc7f990031839236627084df13d9135646c8b8316f2135451148d9a7e6236264fcc9f13be13744f14c9f89c249ea64bcabf09b227a2649c3f119b9123e247934b05cd323e00c87e30e39322e3af86590e7a4b4a63fc04311e525de0199184922f245c4bb928f143931de39c8c6f8e961962519c4c9146501960328131071931b6399922087bf0f7c25c841a98d304140174c67a2963742631ca790aba2a4a630ca4b14f20b0452f4c5794a6291451c8a5704de293a629ca91151e12445494c5194c22a8454c8a3d04de2a72627caa10a6229ea621c75f0e3930ee5bc88a5167d30e635790d69863011c9904c2fa6d64892241c4830a4130b62f682e6889b33442268fba8dd71bac37388b48ad7047c2b54c2b8e861cd43644c298b464d2a5efc31d0a421cdc5ef4c259e6e35041cf8ee898431b6436249398ed224e260ec0730719302e1e787b6980f01cc1c54c01804a03a25ffc94103e92fd63ae88fa85930b2486b4bf38f0e07ea5f5c1b3035e26b25f3c5dd17bf1b9c17346b1a21a1ac417346b38dd249ba357c6b30d5e0b9a261c6e902c2130a5ecc75d045203d435c8bcb924e))) (q (q (ReplayFast.packedGroup 6 0x18ee0bf81790355120e388892d0fce18ea232d0310966120c2324a719936335c1cf8391178128d664d8c83180528c619086150c121c443ae8af10db2249c2e54a2d8afe27d68e48fa493a33c6c1d08d34916f11ac64648998b323212338c72b0c850a1e3388287125d19c633889f4910b370c71a82891d3d1e7e8a68f5b0d0719dc8b44645945a28344cd8959144d149e4fb8af709b22c12276cb4f17462e444ac89d089a3373c9588e9e88cb241481243439a8a347c6948d17068634da230c46109da13ac552446193da13a44ef444d88c211920c4d0ad03110cae5958b3c84a32b6c1264189844a22dc0c482511cf636bc49882d12299062626888b7089a4cfc0a38221044a17bc15f825102ce00a40dd818502b21914341872b13121cb42938d4d05a2062426684e317360cac5a5472b961613345824683857e2d345cf8b0706022cc45cc908d0fca1f648a88a348c8b00641288225023606ec0c28155022e36bc73d81470c2a182436c871f177e226418a432b9f92221490b86450e56187c31085b3065634ac341867f1afe34246e18db111020cdc0ea879e8e5b4c5c5a782f9166509462688a3083132d3c5d18b33163a3f2490b82510e5a1cac0c44a3585a22c6a45ccb0713ee13942738af70c322c2a268c8b7089a4cfc11084d115de118645c846108da3bb2230c8b908c23be2268c671044208941438947005206ec0c2815909a2186418084c98992137c58844d189a22bec2648afc850f0a1c23384691c9a375a33ac23f04990c0633a8301060e0be459a48b7916e0474518c44d13f6186464f8ab0916f0474226933f044219c414a8a31116e28cc9158a76946319c41108619207a4b1426e92f093f7329c55849f9899a2d82338c67108ce11a474f46719d8a11b474c444da67e051c11282bf089a0b54321867113f23afc6948dcb0e7e3a6a4fccd6f1cf636bc4988a708ce30afc3218671125d1ac60dd8dfc8ce30b443ae8e1b0e3d190e56f88a5160d114e39986b0889b4cfc00c8221044a0afc2328643021606ec08e811b030a2bbc0aa8159125e40c422985610aa619c42268c3f1d5119d656b8ae28c870884232811513ea4cfc32182d515de27bc153892f0fb5190e23289f5267e00641108225057e1bc430c867505aa2bbc49789f9092e190c38f86e10e164ff24fccda11c5637b47a58cff1cd24dfc16d87a90fc20c3233ac22108ca04544fa933f2589045691581150ce927d675f8ecb08d63a6a4a3c94709ba138426f89f50c3227ea4a3c9f909da13ac589861915f919d617882ef0cea47c2232cf2d1e7e119477248b7940a48ac45b8a3509a628c2134c26b04d2251a6bacd752755386e39e87411c331b8c49b46b18e761d0c35844d189ba13445874aef95de04526fecda719992bbe9158f74925f2bbc4974df3a5623a526afc5db0f6109661428d5f1c3639647348e67006e09626f8c0391aa136d66fe92989aff00dc1448e191c6a44ec8d84aef9afe37cc1428e6e850f2bbc1438db495df39b41428df092db177c4b64aeba2ce1e7424f4adb893e1e747aa464395d62b9c577864315b53bb62318eec92cb25948e24e3f8b121ae46a989351c7d3f2e83b879d07613f160f7812f00352f165e285fa9f7b153c2ac855b199a30e2557ca4713ae0bec52441ad835a37540d68019155e06b49bc4fbb8dd213127dcc9db015a268a7dac4ed13d13ea618490ee9e4328949fc8b869d730c5438e4cefa1b62a0265bca791a6232bc96f41ad8ca606b2629cfbd0bf924ee04c893a985f257c11f4c298bfa3ee445d4c1d8212242a5e6c76500321a3c34a832f0cb11bbe17586ee93674e9428549798eca00644bc890a8e6f174c39b4999830643424cac995136626624f9ca0b13e52f167d4834e96fb144c1f54b75834230725aac09b03552cfe0e681aa855345a491582a891c3139c4704acb8ca62abe3028abc953f09148ad41ad835a3dda50fcaa114f6277c54f84cf11491dae48380cc835b42e40d6448b98520b9c3b5848a8e6f15ec5e28fa489ab3b1474c84651d71124e5578c5288f32f3414d43d580ce1b5a1c2ccb71e4106b612580190ca2172442e8f491ec606b42e285c119de11e47918c25117e0e2c1c28c070026007c3db81bb0926048c2da8fb507aa143426a8f3288f31cdc23c81ad0b921944124801918c22a3c5498a79023a27748238ccb1675124e1f08ff923be30bc06644799d0206b67b18f4910ba17243288249048a092c00c85c50b8233bc7918fbb117e0e2c1c28c070026007c3db81ad0376048c2da8fb507aa179c8ef850d16aa228c23c849709262dfa23cc9c715962df45bb8b75143e2cfc06884789f7717242e085c519de314a4c8c57b132207827dac38b070a01841e687b69f63135477a4f9f8af63eb27ced1bf03c1141616385051f493e464d28a79151a256454a46ef8bd21bba247c1310d62123c3a1939925ed3e2e35781f10b3535a602388f2935712444d58a8103724062643cd69190d298e5318a7f058229427bdc1c50c613dde6ea9378953b2a8454e849115352abe5578ab909262ac2557c495092e2aba39bc0190eca413c35586c924ba19bc39b4f63832a068c0a44cef80321d940988fed0d524f9446481950cda33bc8cf4f49832641ba7a3c37d00d1301e2d18c068437086c11f4f29a1b2367a3bcc4a70ef1) (ReplayFast.packedGroup 6 0x134c5874b1d9e1234f46f291ff1e752c6e1408e7291b733346b64777a3be1dda26cc8db09b10aa67c482a8946714945194b118c6e3af2132c2cb04c9086e06f821a94cb076c5324b0d8dd2359257dc019199524f6021893c95e70c5c6c348e5850a23924aec95d23dd2bc63ae8c8e95db22ac75846218c3e188442c472b8e562c1a4e6cae91399256e05a8d6c8577099c35782bb084a256a574c37913f12b860448b5293cf00dc4f34add9d2a43946e34ad78e52061256ac1090d0702d43418272822309dc13a8111202d25b64b68b5527812b4666680b5025e24c2194c1e704a60ca2547c1850e5201ec42e49c196022b7417e8ad0937b06ec0988fed00f6006a4cfc07f00f600ba4cbc99725f60a341478dc6932f4bec7818dbc925f182430a8f8b0f8d1e7e5f382f48987192c8e184c282b709dc0ad82748ce31d0c4a14635839a093226cd28509b113464e08997137a0bec4cf44a7a17a02da231ceb11d6e3a947568463094e19c2014c0b70052493c85642519ff6415411f41bd87363c22051d2c9047d00a605b8c31016e13b41ab82d5044200a4084812305a21e7a014c0b70c6a08ac11282d509da10241ab801904a208840148daf014639ec15f8145022e061466881590e9206f2128c0b709da0d5c20482d50c6a08ac11085ef02460b44083810b04a20bbc25f8125151e29c449784d108d23ada547c989114a3afa051c155014521ae6e38d271d6e21ac70046358c3213b692680b687171edc21786350715134632284d109d929c64528eb091af016c46b40e58862456c0724a358ad21eda518cdb9005d21ae2bf886a94233c446a44a098d5a404a4fcc0e1086527be7778dd093b30c7413949d382c23eea4e6c02f01c2302a4d5c661051224d24a3cdc702da354249ad1c903bd1dde00c8c810eed24b696a89fa87030c141c04905806601ba45bc2d51ea5176e64d85db19ae22dc51a44d9970e13645d448d987c2470c5be48cf8dd60bca45cc44505ee014a457c8d913f522964a388b88acf3a5c2b348859ebe23cc600812288cb241423247f1852a4e923f3c1851b4e33e23edc9f916c91f2e05d80c7005d1c4605d84448d6b1fc454546b385f22762216cadf16460bfc50640e5885e10b407292d08cf740945f0855b12f519c65c689cd169625645cd464d956a2ac453f90df13c5190e05689ec8a034a1c280839d074634ba280cee7073e34fa195c8cf0656140458f45db86360c74092450185b20c0c46741258a0227bc15381248a3f3acc6938dc723fe3a8a286c8a51491140615387db13dd134627384db174e2d445c9895913a50e061858a8881c303844574345999a1d22199d3f3192d0cc639a85b083131ccc1a240b7a67e08940a380b703120cc436083bb0d7e088415f83332586120c45f928705324fbc66090110cd2499c2138413098e4c0c18084970e5a190a199c225028e02dc0c4833107c21b0435c822105aa4fbc660901126060eec57983332026124a199cdf31b910cc635c86bf274e307c49a4189816e051c36083bb0c320cc40c48a8a8663186405b86970d7e1b040a38019090638fc45f4189816e006430487190c321b042c4822507d60ccc66e86b506620622199cc9b19262f8a198c69707d600643f19119233e042c1c083db002a147c09141bd9d5206f43388b06837b06f44d58a56837b0c042488ae115aa0bf45864189a0b248ca05bc221028e0b5416881bd066222fc0c4822509a21e7456d89092586120c94380b70666090411f930301be038c6be87ca8667093419981cb26ee1f9a05bc8bf0032091c44e90af038640140399225016e4b0c3e5928689a3006430a86090e2e308436c89830b9624b42d18a708907326c66b839f073a2f4a198d33f037a0b4416a8189098e006411082bf066228c498188ff0e921e7c77e914c86632b5c0de82d105aa06242638147044a17bc19883e3049a070c8018f5b0e922ba2198c18905aa0b440de8147003208841128145233a3704484824d1c7a03fc85780d701b20bd46be914d15e6144c1f08a4b151e13444c4846b110906f616882d50312051c0de848307664c0c110879d093e0c8400c833103760eec2e1806514210cc600c85130a1e185c305922b21421b641dd83b30b860cc445a4483837a0b4416a83210312051c00c82210c2a186430487110e2e2bc445a86d9124e1d3c11e863909060ecc032863a89074c0c00c850d076648ac198d14d1ebe1acc47641bda6060b4416a81470032088411283bb0766160c2e18c090bb60b9c504879f0312051c1dd83b3044a30242c185c30032176c1738a0905aa0b4436186bb0906357c27f81bd0e7a3b7c326842b0cf64e54198890e837b00641dd8c090b861b0c1d981bd09174cfc12641bd837a06442458a2289070894604801915da120c76f939506621402504c5c30d76160c16882d5031200641108a090a1e25ac91586e902ba1d3c139864d08562bea504c22103121864286922b0032170c3e387110c121aec36182d105aa1d3c2418a090856005c1398afb828a04fc33d84b503551d266da92968a0324d400c82210c2a1c44280892d0906445497b842b0e92243c33d4a09926a006411082250c2a186449684830a1a10ac213856906f205740b08a0895b7160c6df4a1182f201cc00d47cb8f96125c5084ad7913a09323f3c493250d)) (q (ReplayFast.packedGroup 6 0x92c04e85b307660d8c16a81c301fe033c801889d016e1aec06b85c70b461b0c41f8fd501fa22bc9f3901b1f7e42bc3608227145e280466a828681fb2dc45bd8feb16f1027607e808100fa01dc0e1818d22620d7c99080c50aae03e404e418d8cf2156407e807d00ee070c38480f91baa0d940c688e3013e006463446798ab21cc412380fd010201f403b81c30cf2227480a86cb0d2e0064634902f065604f42b289170a1e3ac204ecc6911c6027411348ad80fa070c07c88f28e63070c07e807d11e603e407e466b8356057c4de4559828e03f21b2c081245e44dc939855b112506a607b8c7e829715ec85192f881fb070c07e812b8172052207ec1c30256090c07e83d7008e4e3449380c5200a153c2ab90af035225a408c810902164f9c0a583652036227462b414b8386011c1eb80c5271a155c4b48119048e156207ec1c30172091c09582bf0a0219ac05280fd017e03dc10f814b11e60a54519824b26f645dc8568731098e0bc419589728cd7070c07f866b023e19e608c8d468cd71404123812b0ab3406c44e8a40825702e409580fd020e22da095c3bb0386011c095819182322392095c3b90486070c07f80d920060eec02380d714ca42bc07581230056042c44e93e714464a542a785590ab61ffc1f0812b249e4d841108e3d195224b4335412b82562ebc34e870f115904ae6e08a46817304ac09680b903210b8664d8bb903a2094c45b8c19021630f433c82e094e31b040a448938262224c9f24a378d9628dc34e4a6791861c3c3a24a47a512089a520cc611467494c96e4a2f8b864afc3a74a018032408c5008eb894234b3c6e848ad844e105c92288ad23e9281e39e871c93b300642b549bd99f2089a4c2c55f0aae172a449c1c30aca224a4b9ca7913ba340454a495b83ae019c017492f8e4640f496649278b1a4e323cfc0190f3d23be5939274859b0b342cd87331fb109ae7c3826a91db14048d388be8973350c68782891a350f6625c83d891cb351c07f48af8b46288a170cbb517ae0b845d6455da16208fc24f926284df09bc63140b9803202e21b2c55d06c922968768c268abb1574457839911490d9650888e506ca37ba472c72b051234741cd8e5091b3174c47248af9a26352a452cddd1e260a24729455d872e0e8c3958d19051234ca1b2c2891cd509be1b2855d04dd0d965208ab914ce0d94554426b84d60b9a3bccc5714951cae68883a3072e3432389c7410e3919ee10882f68cd73cec6f28d9318e6388a0afc15f197918de52490ef14ad162e7e082ad274913a65968b2089a33d6c4c444c393b2261225ec11d0a250a0e1478283199a36ca231d0c31f7a4662224c8af1f6a2b12198c7e30db2249a0fec78703f90ca634888b486031ccc19842bb828a010c09f811d0ed509b60db8d7a84b3045c194425184a22c1c58984e915f909461288af709be2c02128c4dd09c62c2a0dcc8ed07650576112825102ba184405b840904420f8430c861707fe09b414c93ef19820b5c00c8299279612f4808866f0d72404c856824d04520aec164825903723a9475687791c3906e63968301092206e212cc2591d5d0b2672f8eb1050a379215dc4c915d909b60ae82510c224cfc0144251a67e0942133d06320bd0946133815d0d820942133c15d0052194c128d24d20bd0576981825104da182c308861902ba09f41108019267e1764348824d0b86411431b901512be08fc2d783b108120ffc08e924326260a5c133425182ba046408f811d053609b430b860b0c22186411085ef00324cfc98186cb1856167412685b30b8622d44e6894304a249841359343205a007442e872b12e613042318a2f140e28142688a3320f509b6926801915964cfc126832102ba088413682bb0b121a5c9d3864b254a470c2ee874507620eec477895b00ba086c3cd42bb95d60a6c615811f023225944a18e5b1f960eca136c01915964cfc126815d044a0e3c35593390592495c097933b125e07bc00d82970a2609f400c86cb023e160c26188d91f61099e4968aec84a3185c30582bb04ce3a320aed33f00320894110826d0c32182c30b8611049a09440ae8449260633043379011024a356c538415da7de4f9c98184030812162c66093cb1ebe3a2c335815d1db6274c01f83b284a3265c00c8225044209b430c86110c16185c12693031856167436585c3116a094422488a50e2608ac1d783a9008e217421081230cf60424576471387c20e3c77a44498376046c54742518032100c204815d8862162c287815d024600fc42e83b3098a1124128458b8642045c0dd811b02f2162c59f426da67e0064565826c85eb194c55e426d84da162400c89bd0c121c4c36c82f4937b354c136495b886249dc1dd93e51f2e068477842f58032354c12686090e1a2f2a136c26d0caa1834302865300322e52136d33f003209b430486150eba0e22136c9bd165209341128221071e006492686cb185616742e391c304da256c1f58da515ee4b9c77a426d8d564ce486b826d199a00fc42e82f4937b26f4126426d8d56435c47d81ef04da33324dec6cb12d6171c594864b00324c0c289850b241a26f45864a31948e296c17e8a4884b309646f1426d84da28c2395c619044a088442e811f023a1caa595c57518192c7e5ba847c961f1f5c162472b8806162c7dd905b0a1d132639584c91626) (ReplayFast.packedGroup 6 0x130c0db84dd0a56213c418838f086e0f5c9f38a530022436c522933921623b42008ca51086e4f9c529843914aa10f41c783d714b61d4c526834900ee268426181b709ba14ac4268817109e202442985250a2a23ac473836906ce11ec1fc80a700da02ac3b78011074e218c3d085b70da6187c64c886080db01dc4d08a4d014e294421b93e714a610e452a843d14b61d4c1a4852511d6239c03680110f4217cc13683bd267e437403e43f994b62934528834907f60fe42fb83bd14b24374124807c89bb137452844c3871e37d461f415f8e761ccc3c3815e855b1ccc15684c28f7705742aac697066a15523c6d0151baa2fca3bed0650f561e243d18f7f006e174404583c7214a02cc2528c48890f00fc4a1445388a6121a3b1c57b0c551d7e01b828f0ab2152485247318afe00cc1478fa48e4b01dc1d6930e8e3b0e7c626471b80b61db228ec15d258d0e6e2ba8bb107361472389c0510351020e03b80828ddf184405b4307860e0c2c1848a48860f275c18389da8d3f25049a1463b8fc20c42303c2330499176e0458cbf22224402208c6df21c509460d6824c818f038484f40b98d3e02e42c680790032418c02380cb0a1226ec7b891131b5e39ec0609163082e089c2f580a123ea08cc0638cc904a222e492242518b1a011c7b890630a1234b463883552231031e21985b1248a31c481940c18cde0a5c56840b98e461f448348551008e1044113809f00f2176c06081a1034e3d748b1810901720942060c7230fa241a42a783d70822089c619809f00f21edc060813d00ca0ee2060c7230c7636ec389407980f2089403c817d0c0e030406386ef17a202ec065801912a20bdc5384675843e19d2377c0790823060c391438b8e66505a19ac019071501e603b80790b06161439182270aa2181c00c8bd104a218ec19a820d02360bda19ac0790b061614391860717a2154411382510c76093409f833484a308d47ae87630499063603b815c80f301e43038411031a01dc0ae927517a20942208c77d00ee181c5e88411044e01e400c824d041e08cc11a8237041a1b6418c85a30dde1c7473d806908891bbe11382350eba3f5c30385070fa21c8c90984c7023a1bba208c60700ee2f4401f8077003210440c087230e4a05fc0bc89008823181c980803f00ee1d747eb822700f20064283919f0d821adc3478f2520260cd417388b5037609342cf8901046a1c74208921309264a2a377c5b30302027c37186dd086a09c41a28aff15fa2bd45d989b480f3161c9c685870cf21bbc19a860707521a7c1138079049a083c10691670e351c7638a870f0cd2376a38dc5870cf2006483480470a121f4420b8953248a4464696407980f214248ee46ef8b0e1b043e890688d3f186492646798196031c3ff462b809e06a2303c60f0032181c04f86290c561f8a303c5db0b8a181a335d18b0291181e2ed85c10c0e1d7c2838fd70bb6158457d85c920624f9c24946078ebe00643f18eb88bb71d7c32c45a78af63e722d0d19f20621b7438d4565806e476c87c45598afe0a3c4fa454b8d3e37022a1d0210899132e09e801a8977154c2a78bf88907079c12981d71775113e1df878d1036423a224ce6b050a3b020dcc1b90775103625b84151fca14821c5c72503010d9674586b70d7a2eda1afc5d304110b865628a7313d20ac63e48f60850f15fc49a42678ba2402a128c6150b9616843ae85210e1a1b22123c735198d07de22489fa819f033c21941c380ee0aea0d4c03317d9068e49f89648323005c00f8082831b183c05b40e980ae03a20afc2b103ed05066778a5c82571ccc59b410780322efc6e08607030103fe3ae809f1c32060207ec40d08161c8a07cc5a7258103de45986ef0a4102762a585430bfd02062cc81ec80ef092c0158077023a03dc04e8081028e335c769858507c64c0446184210a0e124a07bc077013a051c62e407d946201f206cca9d189d01f6128863680ef027407d809d00fa01dc01581c3027a045c05c8cac813b00ac060809c81af458c4d940b99a8e18ea04fc735140d027601581c301fe035c06c8d7c8057070c125802b0e72335c7c6809d013e020405c8c5d0b0a4c0406ec421092502e60a3809f813a070c0158cd70346069c0758f6301fe089453880c5013e3c8c80082e0813f1ce43a0871d1ec60e3c2e382d520d2176a04ec02b1da6051c0e1802b0e723e340d3831b1ec603fc15f809d233a0b5449380c509061ad204ec02b034e070c07f8f63233a0314133402b8486027404f8f23013a027c8d081c30172052404e809f0b0e46840e19069018a011c0c8809d013e161c8d081c3017241a40238a71048e0e3c4098f5f0246041c85f85c3005608843cf8619024a1d24435402b813a092c04f81c3008e204c091802b1ad203dc06e80d7020e233c11390ff145d027e04e824b01fa01dc03e8081218a0f8c7168985267203e409581190996113c449813d11c615940af809f071623bc23c85d90d2e1eec3a2412b915a03f207cc09d01fa092c04089851c5a070c0a080b701f203ec33540fd838604ac0e180fd05aa06a404e889d05ae0afc0e1900301fe036491288bf146503f60e182d50352070c04e83b30d861aec2d1824b016e22bc9f3810b01fa480c96084ba81fb070c07f80d720060b5404e85c70d861aec1d985a3049602dc41f8fd5149a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54e96e8a971516138c54940118442183c125815d0c1a181430881bb02a612f4285922b032a006436c86130dd21b949e583450021054e1128185032a092c0ae860d0c220d6430786050492054c0ac81571c6605dc327865507d60474274819d0ada0af475840f7832a050c21140a7828a029c0ca86c3052a1d3c60e86e3032a0a5408482ad03a230742c580f6814f0a543618899028e087c08482ad1172029c801848a91730654328897891330654105823718391ee62ba88988f2706540dd8ab68ec705748dd474b9daa28d2358c7df0fc23df43d481df03ba14fc001820883cb0a140f242bd9c6e3ab474a8dc7057a3a921fcc6b11025074e2bc83e50f72074a062c36f236d02fe2c380bf018a1ffa190c5870ffd0c6e03b80cc84a700cc1d18914832b0fe418d832104a632e40ca471d809e1e4a1fcc04703290c861298f230329094e1fc8252863f01dc33a431d8af606a2129c31d00d63fcc0ae8ceb071e094c3b18c18863b06545e38077075e0c6c0ae8c76802f0ff400b41a78ae644e20cac19519c6326c0d382530b3200e466b839d1d7630620cac1951831069e1fc8be2832b1c7436083f919360c743a581a7032a0c7c190831b0ca6089c8fa8fd5082a1edc9588cf52606314238ec3f919360c7418f83211172459438e80770636194c11391f51faa1054872838f1f42064458a829b14991c7638e8bc691731c740a38bc68e3b326c2c08253007607843d587810e3a335a45bd1e51dfd0ade2d282b6916722f4366442f81c210ba1afc4b12425023e16d808f06bd22be41a849a915b4c3c384489d9efa14ec3308cb0912b0ff46db48938b2e0e5c2dd486b8e7a3f8493e8c6a907f21ec453445787c2418c6ca83f503860f847a18f3b20d2115c6f38f2f1e6a197c22f883f0f5221ec4538eb2907f15dc87c401788ae1ffc00a80171d4d205e02891888dcf15ec46c447b813603841ed42a98212204c66682a901c21b9a0e1c47b1e360f947738f35102e472c6f383e11f363d0c0e18f2f08be20fc69f886180ee1d5241fcf431e5e197c0198077030632044f8827d268d070e7a18ce3087240c403b875504fa070c25989991a7e3a14817873108f21ea414e8b0e902f3c6c1f48f3a90130e3c87447d188be4b2a3e4c131120e00aa23dc47b1b291e861fc893c83a307445d542b5867a0ad226dc57b09b5029e2f280a68edf15e4a0c471d806a1c72166c1c505991b9e08e8ad080430084373475587f225423a3c3f912450ab63a182ac8e83017c9e8421b8c66086a39cc5851ced09a60ed8268868b09f41a2472b8af22f12388c31d170500ae01590d08dcf004c57446d38afe26aa35dc5710d11157e2af8fbc8d03006450e44e989d2270233dc18b1ae119ce00c81bb15ad19660238f6a8c931cac6f345f3973a2b72183c3071512296c18289ec8b6b1d741988e4681e703cc7e186488abb15746f385731ba115762ba85811dcd14e67908d748a5714ac3ac8755171114ae5a28751168d136e1f6808b25f226342e883ed0aca136c0a544dd8746485480e8c4c8987016c041447b87da3c6a0bdc1e704a6477c02f806302f511ce858849f2632157215ac1d517dd04de09b82b4882318cc208443d8eca1b2221dd113048e0c6221cc10b13e10fe61fc831b86420c6c1fd43f988720fe42e48f2287f31ce41fc8cd70e8e326c60c86c908761ff43d691d48877051c6788c65178d10e639c822518dd0fe603b83f904a6079c3a581a70e720c6c33a82250cb10fe603b832106361b0412886c107f10fee03b824c87f30c6c190824d0e8e0fec1fc93351f410fee3a38077266a06421fcc07717a21d043a587390e8e089410f8143003200fc017807b00ba45241fc891f13e217b42da865887f3335c39c853909250e9e4fc93be86d31d443ac830c86cf0064388434d80ee4e7a10cc56f1b19085e03f85ca821b273c87789be80230044525406d821a01b409f811b00ee006408b81571262073416b811d042e458c17986e71b82330410c824c85df3ecc04591b284df124c137421785a20b5c03b8f5b1eae19cc362876504990436036813f1262046c08b81cd05ae0c7403b80190d76093446f865680db046c08b8157063a06ec03680d7021a238c0488dae821b043408e8e4105dd04360dd831d02ae045c08d821101af0064211863080db046c08e811702ae0c740dd8019021a035c177834d05e63efc7ab827714121b2c615821706ce03844e68895180e04b40368434842f046c08e8117063a06ec00c81cd042e244c3184367823a0bbc08d81bb0032026433d8894813301dc7a4809901d10d3618e873d202a16743738a6685df055c56a82ee821b046c08b8157063a06ec03b8019267239044b38941039a038457290c5202a45a206bc11b023a045c0dd801901ae038444a82f723ce0c747ab827715aa30ac2ad85530ce6028408640d780320c7415480d71eae09dc56a8c2b0ab6154c339810d86320432136cf5712e1035e6fa80d6821b3efc7ab827705d619cc8c0920a8157093c82740a7846e4baa03ec037237a4be2036c1db23ee0284086401180224c0c52b4011949a01dc4d084c3036e1374295884f105e2944036843727ce294c21c843b14aa34b452d801106921a04239406d949a29441a480771342130c0db84dd0a560d344274011949a29441a480771342) (ReplayFast.packedGroup 6 0x30521f8c101018e317c66f83e7852e49c21a4c0090a823edc1b642a59ee60d4a0f1c5190a2a2da428c851516fe0d245cb41db852e19bc1fc40c181820af2080c1e317ca031c1f382a519da0fc40808c5f03b63d5c33782970d5613c421c8ce50d7a240435e88c31d1e1b943f143f1854a33b45f281e307e64ac460d410197ca0a9467683e7018e0fc4080810319a64f8421c43f197ca0a9467683e7018e31f40f18579183607943d18439104e0fc48da8cd287e3145c28c935e854b14641528cd30a2e0fc406383e7199e317c0818441105220d428a849d19b10a961f38019018e19b48cf82a5096611a467243f183c6117466c43e798fa12c466f81e3068e0fc45f285170a2a05b41f384f28963337c0f1846719b10a960f18573018e2f942588cc5054a13c61ce8cd88963100c2ef8cf7004a4f820f1c0c703c612661c78927193910e66628439183511a626b856c8873146c1e288150f5a4be21cbcf93239d078e5f280c7072e3274831892719920f841d48bc919ca3364018846919be306c0f1845102ce10e49ab884683c7146428a827d03c61eac41c84a088a3146428a865908a2334c414845b115d11a6063906307c2011c2c6924f06c233b46629369102a1eb45d88c1a889700fc04143979966031c64e906307c2112c672839723ad114602380c70a2e146432c82bd0246334c62f810126bd112e063906307c246845e481c9072f20144018845101e26149b38ced198a0ff466f839718f910e606385170a2a13cc27a845b0de2288466943978a2e14540b6870509e90d4e333810312ad0b964079368857717742b64289819a04fc0a288988393146c28c9362833f025c04a8972821f146c28c85150722126c41988370ee21fe42be40c799e6031c0878c9d08d63362087c28917ca031c1cb8f990b0e102c679810f19a610e403b82bb0d95043e22f8cd8818f25c46768cf3018e334c4218827110e197c60d88a718f9031e1cb828917ca0d4c64e840b008a146c28b85190a2a005c3ff835b0aae043c5c78b99172e112c063410f86a632741cb828917ca102c02287ff0b0e146c28c810f033e2e2a087cf9b081601141ad82e512a6408422884b5021e07244364353872e33cc4b88ced0aee0a245f28517183600ec2348cd309320d4c3f98f7f053e331420289b2893311a466983e5198a12c46558561206111a601d85171086223c92c83e1198a025c1ebc07713310e5e679897119da337c1eb8397193a0fbc9b883e7908a1fe44a68c1a872f0a245f28cdf07ae25c46768cf319b21bfc24c858719ca0e5c1f3846919662f2466983ab22620f842784499808a1ffc7a883e110823312234c39719660f9c5e491e100ba155c3a3879a87cf146428a83a3093220dc41a886911123bea1ebccf308d23362144c97119e633b41448cdf18363364234898b108e1eb49bf8c7c851333cc4b88ced19b2306c4088c9d08d600e42bb83f306a61ff43d680a507ce33141eb8cd320ca0a244bc481187ae334c00b8cc51836146c1e288150f5a1e2c1f683d719a600dc83289ab239d0f5e4c68c9d102233144c78cdf19b2117c4218829106a0ff428c851507ae0e3c24d498f87ea13c2408c51b078a20443ba8843131e306a4c6c039131926ce2588b76935709f40b38658931f0f1440a87ad0aee3dba4c6c3f3111d0e5e28c8515072e263c8eb498b87ea4dc24c2c3e107fe4d9c6624973988e0f2464a480d8a3614644068f7f10021fcc2becc1506d90f9e5f28c9d19b215f423583e69017232481243e787ce4d9c40590f487e32f9466f83f1193925c61128be518fa33cc03b822512e2057485e8973183525e69db8c5e92e733644b9846b193925ce9bf87ab1072146428a849c92e30f841108be51896306c63e803726fe1e8c3d58f7f0f124d9c6618cc50806337a1c9c39323ad13ee28d851900a20e541b6429f87ca4da212ec29f05020972228c451204213ec640496d80f611124b4c23b0b151a3637f84690d19254e5b384508e5b1cb456f8ad305fa2c2a4a8c8a312260faa49fc019039a083449f494184661f9a1b3c1bb06ce05dc039493f85ee06aa253c15d0c32129a49ec03f26211a961f186a5087924ee35392c68f9324dc3cd47878af6428c0f041fd8f0e07f417384250bd90f660cd83d917ba15846d14195832a1f22459c1951165035e0ca80d68877065421d4937832a262a49ac19512750d960ca8364881b06542064453832a114a3c6c1950f191a7e0ca869e81ff065407f42bb832a0aea498c1951ad1248e0ca8c7e922f06545334913832a25b23b5c1950ed511960ca8464910b0654442490f832a38f2247c195091d1ce60ca87389217065479243dd832a0f72483c1951d4124060ca8bb691e7065474148ef832a31a2472c195175d238e0ca8bfe91bf06544a04073832a01ca309c1950c2523660ca8936919f065448948bd832a243a45cc195121522660ca89068cd30654334488d832a2402436c195186d20b60ca88f28e9f06544164745832a238a372c1951179195e0ca8656884706542114655832a2232327c19510d9162e0ca874e8633065418c456d832a1d12291c1950a4504160ca81048a43065429041ab832a06aa11ac23524fd142e11d92e289c701743b642bd852e204a156d3030a1d07462878405142506760ca893b0439004632a901f0021)) (q (ReplayFast.packedGroup 6 0x292c0dfca7914be06fc536445b8b26165400244518c161762225c391186a41cc6ce435980f601fc4ba402980ee0d6414c82d3005206341ac8c31023a0b4c14c90ad028a04fc0a380770c7a194c2288501195e11a419587f10c22254450b4359a15a051c0c682bf0896194c22d86110c1a09241ac85010d6911a674d8ebf1a523b2c3fa8ec688b700442254451808618443b5444b831a30c405b4445824e4cca220c7330e761d0c8b488b8887f4cfc33a44399ebe112a14fc29f0d1e2ca221ac549145910963fd8c6482fb05f411341bd9a7a06f479d41138226492a208c7350f6d101e13e931a81fb1d8438c8532817f02fc0229329075e00642c391c1017a101c33c8f99215a03f47a8838f0b92170c16a824d0ad621742ce804912f645744968a771cf234a476591891b95101e1698f7a880b3ad41fcc6ff1d6103ce0db80f287e7083c12643f1949229644d09075149d0f7620a8fd513bd0f562bd856482031f1408043c9831a4b921e1c6b71202002201cc039006a00ec68143c19e7a1c0479f439380320f04363839307150f0600c865318850626030818887331c3c38a85208727180c17a437f838a04c416b8fa319ea24e21b9c93511320db60ae822686d713047c793cb0dd10d4e83180470cde0af414b850927c50d4603b80191fda404c02e8fa10f350d3e00e83d482fb05f43d0426583de09921a4c05708690a260218288865f0fbc6f242a59d6a371c6b3877d1d4909460e3896684371a54347842517e907f655781e313b60bfc53541e3860a1aca0cec4170ffd035e2c286e50b95018634a80610e1a006406b86030db2184a06bc06100321c3406b856d121d035e03080190d1e1a5434b874309ae01dc2538a36817700641974069845203d4212406180da01a403080190d2a089c0dd8117023602ec36c9113042a05e406b40bb80c201e434786950d2e28da05ccd5b149901a6030868f0d2a1a5c0c1911300f228da030c6c10d721d747eb801900ee01a405d80cb00c2087c1ee939f08222f643f1878f03c501a60dd80770d7204fc034939f0c9e06741134069827e02e40dd86b90eba3f5c00c868f0d2a141c3788167084a148418c870f0dbe36bc0c2919f028e404c0f1815503e601a4835837f09261fdc79b8d911e2e176c77141e3827e006a002c005222d067e0028f8282c3001442f4133800a1dea087c0050e5d0406002889e818f001442d40c194ca04ca049c11b0f2501861128bcc805f04fc0a287a08013161433482e6800b33640048093000a327408080c7017a418a002c10102fa063c0028043018e01dc0a181c700320304087802f02163274493822d00c1043e08080c7009232749288927179233b460d838f0639024e004800502020064049810f02ee01cc222410f80120064080804301260bdc00280c1193a031c664892719be253c1c784508183040406391cb1939024e08080c70122025c04989670e9e3d5c88c80c12396067c65082a518a9030628b85190a2a12fc29a8ba480c312fc9be4005800a32ca004c00926060404063866d204a01dc00c810b233e010c03080c1021e063c0be8f53028605140e2827d1f4e4e940b0802f012e02540f188150f7e1eb48878bfd180a304c92f8bf683c7040404a80970032031c28a81e3140a1a6c84486e10e321c540fe848f043609420f1cc79079231120b0c10123be0f8460d8bc9073e4392030c1010032042c0218005012200bc0308cb2821f0404063866d204a01dc00c919f008600140878199012605dc0b084b50f42033413e829907c23fb402e8c0f1976119c5ed410f818e19b43a7902480130024002810f071e0e7c6728cb3179201740e4d3e7234d043e60d803b19a6146428a845d0936145c28c8833106e209c3fc843f0a820d42004cc1b007600241ce85730202146428a80770eaa0f841a7810f0ff100265e4839d0ae6146428a8035001248f41a8400988ba334a002c00519ca002466c83910a3214541c98805021f20dc250400980123272002c00503c600240808c9d19b233b42bc8391039233142028cdf08ce043a0f1c3e10012040428d85170a32103c2038c9d19b2337c662839108ce078c29f853d07823de41b541e38a36145c28c9375101a0db400383c2800b031c0f180050cda33b4172c653053f0a7c15d801909ad0a7e9dd864b053d0aee386856c853f135c2c282bb05cd00160028cd283c70014669829f0012031c3368c9d19b20e440e48cc5020201dc3bb80970012327400c803d06c6031c35e86b71bea3d9448088b503c50a7e14f8009000a031c64e8cd3179215e40e4866d09f633143b887f311020fbc8cd8cde853f002414f8ca507322ef214fc39507222f3a0e4c51b0a3215e41f2829f26ea3dfc1b687f32321002600480c70b1a491c080400982020114063858d071e07241d78ce50012475a0e4c101008a031c2c68bc9039200268e38f6d1ea2200c67683e105ca3312002ccd9000a116c1b9835307e100160028c9d001220ac40780c70202472c66f858d0a36471c7a8834919d90dce415880f000a0404063851b193a49448e5858d19da337c7a88349a4aa3312004c005018e146c28b8519088210fc004854706e6201441b84990a32145424d40058a36145c28c8cd908ba0e441f98441087e00141a443f38a361464414877510021fe41b5836d0a7a) (ReplayFast.packedGroup 6 0x4d6a029c38f11ae1e743844011a67e01b408e81bb00320264008825900a601cc119809280e701dc039815d0376047408d811700da004402980b902fa066409e812f0f3a1a7c1dc40b983360734200855f11c501ce03980530022096404c806d023a06ec00c82450127118c73d814880e700440298117023604740dd80770c6a01cc126823302fa06640978d210d3e13ca039c3fb02364c84008857300a6096404c806d022e04740dd8e7b030a19cc0aa815903de08ec8a683a712a202e2029c11b00ee014c039815d264202da039c053027e004408b811b023a01dc31a860702f9014e0a38011022e046c0dd805300e6066c0e688b71e4d01ce03b815d027e051c036811d037600640d5809302fa0554033823302be43fc32b83b880a704fc00882590132045c08d811d0376014c6188f710a9e1544200894102f9014e008825901323bdc0088573027e051c12c80990376014c0d58159117e254454540538022096404c8dae80230364029809900da046c08e81bb00ee00440399321016e17748a68225030a36bc0aa8159049a08fc24f8c6b07d6104c05c4073822e046c08e80770032089c12687cb039a04b40be401181b2014c04c811702364c0c0dd801901c2044c008822702ee1f2c065807306b6316c0d682bf261a33840a94113823604740dd8077027a22340cd801102f9038606c8053023604740dd807701c204f44468653033605f2070c0d91e4601e40299303035a0afc329822701960d9c45f815281b3014c08b811b037601dc00c836d02ee1f2c065886100e6036419083b281b3014c03b836d019621840bb81bb0032045c3e580730771014e08b81bb0236038449f8159022605dc04c930304420664036811d00a6249c06c841b0a65036644b8419149a2a2c54d8a6f154229ec24b82f90a61014e08980e12606046c08b8099037624fc0bb8159044200643948199041e0734036811d00f6176c02991d301b2105c83140d9883609c45378a7b149a0be406c411381c24c0c08d8117013206ec49f817702b2088400c87290332083c036811d0e46044c0bc91d3082e1ffc2a98345026d05e68b3837907063dc42a98ccd02f20afc24989891d5105e62ef9165026f13245188636822706ec08b811b01c224fc04c930302ee0564110819900da04740b3841b0e4614cc44b84e911ba372c6b58ec907aa3aaa070c21f03760264070806d23ea046c08e930300ee1f9c0c285510ac20fcc2f48159022633844ff8137057e067420d8897089a237461d4137823a06ec04c87e701c201dc1f985e919c227fc0368561199a06142f2811b0ce636bc8fa9303026e35b442e848900f60d243bc40e1844617843f34099813208840708077023602640ae8865022e004412680b7039a08fc9648dd481c301dc0dd811b02f202640ae888d10ca0474036801911be15cc008824d016e006c2be88bf0f7a11a204cc077023a045c4f881bb02f2046c113893f049a180c31485e9013223941138077049a10f491140998032045c08d8179037604744f882270c06085417b81ab01c224fc04c460380ee047408b89f1037605e408d8227127e09340368f5d119e148c0d64489827a046c00c87450f26044c02e84888bbf454c2cd45dd822e047481c84410b3515ce8588131022e046c00c8067269a03840494053822e046c00c80e100a61e4a1d3c019074d0cc63ae83308937154c2b942ff85fe126a1eac3ed07a9112e22e844a8bb704e47a345c58d4e22ca0abc5c902ad0d3e009834e8043007c01045c1a79224ba141c27d050516ae1f6877c88c7051c23144d189a2321a265c019099509ae00c826a8b530e3c476457d83ae3f122b9c5610cde30e22abce5725b50d661ac885c8a870c2405945418afe15ec7a2453f81f61d1c953453d9fa6391229ac12720cd14ce4899213044d146e56c8d831ae914665a187b31681145e48582268a2b228c8e183ea8a1319a4660443d8bca17a42c54407a3f61f1a198c69506610626890812482af00fc0a381430106194c32a85150d4a055c08e808300b64ce423c829b02c64bbc1134157828e1454352843d00ee14248d0803f0106016c99c8057261e04f499581430caa06447af88cf2606055c0c48543080e4cfc5838b0b15be298c57b872d1199145601f80830286195432985c50b821d9435b85150ac2242c480864f185a222c08e89fe8a2b17043b280190ca20022284c03f010601dc0a186550ca63e848d085c10eca006428485150d6e0f0c480862d07bd14560a385090ca617143b28019071217ac11345098ca6468420a45078a0e00ec01b8d728a0f37c46e8442b8856006433483190d3900e601c8d051a1600c46a744fba72e10ca27ac019028e30ac3db8433126e01742d58d9b0f36404a279c54f0ab61a9c51b44f1926e15aa26bc077262112c603b8069273d129e2c6866f0175069e2cb81a6893705348a743c9a2b616a421941db879201020adc5971d7505461a981da8083051c253849b2342010463693348083126c03d83ab00ee0e3c8d080410d96405499f858d1eda09340a8849d267212c46ad866f02b5054636580770f1a08cc399875d06da28dc9e580bd02a240b225fc92d1d6112c67598dc7128a2caa253c49b06e701ec03b80190ad6050c09e8372893b3754481449ba356468424cc1470d950d2602e834888d3))) (q (q (ReplayFast.packedGroup 6 0xecc0c6930300220e3c03b801900aa144c18c930b046d0156831885d2606004403b801912f6467c469933909163f541ee80190482090c02a84d90a56146450f8a6105823bd2032d06307664c0c00880770032010c99f891d23be093421882430372019428993e506f6467a091c5c90b8601dc360827910ba0d9410f80bd267e0934156858500321adc121801100864c0c7af8739024627fc461873d0c72042c435830703a2274c25f42ad8b0a00642e186b70486010c05e82f70d823d240c693030d7a00441c7827d06520a5c2b589010c66249415c80490bda1e741c286e927fa0ab4496834311563b2418e8dca86cb063400c83650a2e0ca21b2c0770032170c35e818d0d8209e47a493030b92004439c8237038a4c2c120893111863f744794237849a08dc1b64279831a4c0c35b86bd0b92170c008801900f60ebc01f814304f2105420d84f107860d9449b88cf047a0f2c206427980ee006405e933f11de15ac126823d0e71090e34780690631075e2bd8932836306d40d8899c82e73d646a0406380a20c7200fc01f0b060e2c9cd401f803e090c031401f8aa60de42a881d706fe09e400f8173217d0dfe2a98583071615440eb82b702e7091445a81728487051425d86010b0608cc11382430b4a1d04082889903561c8c2e0899880c7154c1bc85830e46154485f801d003e087413c822700c622dc2e0807702f5018e2c1838b1f02154c1bc90bf003e09e403182b90b4a1d040c7852286f3160c2a885a50dc62bc20b9c24302e50d9e00c87070ad906560e3819486bb1bac80a435189ca3da21a4c49522e50d166e38d271c023acc019804f0f710cfe0088658858f073c0ea8db285773b9c7048c111a5d00a615d802909d90aee0c68c310ddd0a7e79d81bd184e3c22141c6a92279088e9818ae282e705542ce818082ab1d740aa92c725921a9c15d86c882ab4c2c00c824d0c121854723870d0b69054e03b82d50f75002635e8008826f349c75983a31d5d00a63078011005242e4308851280bf07d402f83c881e7063405e841681bb456c3ce90b112ba3e5a067c769026d01fe3b4838880b345c44404055a2424bc200dd30310c201dc05b835d00aa3f5445180cf003606440128687003201ac2d985c707b201fc8b38e4312420f6c2c5856d0ac201644b693c30a26155480b828326160fc203fc8a3049a0d3400c896d00fd033e03b83ad1b3638b47d08cf727cd02de03b815d06ba02dc0a9401b80aa01dc1ae8fd51146006c7168fa107b6459c126834d002201fe98585128037006c1ae805511463f542b080ce80370d7428380551d263f5403b8019003641dc2e385c3116a40cc48385e70bc601642b690012786078414787a90fae01fc16389432611033e5ee801900fe11ec3a2401b86ba01544518fd5267243148b384430a16431402d835d114600645fa812f0036144a02cc15d25e9015602a803f0e4a108454e405580b201546f186c11d0229341458eae80ab09f41ae8ee300b20a6400888611bc63abc4ef8d9121ca05b41c780551e65016601f872500ee01ac2d9801113be01645508aa3134e2fac54d8c9f257a3d34454861d019e2a6202cc03f0e4a01641c780dc80b3016401f872506ba01dc2d980f325ce055402b807b09ea2d5c5ae8b5b1766270a0aac01113be016408c803f0e4a01dc00c85b309e210bc0aa89c513923d344e541558032016401f8725023213c4217835d25ce16cc550849102aa2ecc2108b8082ab10845b940f3823200640358b7916f6271c5ac80f300f62dc4278842e80b3051c02c40f381a6188c0794059807e01640aa8025002223da0aaca4d14ca35b202cc07b00b6016400f803f0e4a01dc1f18421185611f498882771ada2bf457f89b515ce2be48aa8af482a738b43d892c7053e1d7435386c8826304c400889ea826304c455d8ab300ee4c0c56184e10922054c0aa8a59267e4f745438a69209a213c418833f068a2b020aacab302622aec9818ac30922138499f835082a72acc0988abb26062b0c24884e100ee26bc0d78a7502a629640b982231fde2a1c42682d71b3e4c2c563415394ea2acc0988abb26062b0c2488f29158e1f048258a8682634c0c03b89af035e2acc56184e106922b1c098815314b21aa41b381c502a90d9e55984e106a32a1c182903482632b0c0988ab300ee26bc00c8497152a3e8c1bf870b0eba1aa42108aab150e14841b180d30eb6187463a415386922b1c16a815286932b0c1a4933f156613842558a8686932b0c55984e1092e2a541bf8fa9150d0d16644824c84b3053c056918d1b161e54393883b095d094697c8bb11e81088e8218ff1209907be009801d03de1b5a0ced03505c1066614a815e830b159c26a417d802210e20bcc47904e905de13e88da82bf0424008812282b31d2c6d1415588420dfc16b835082a71d7434b88c882270c2c089413f944a146c29c41378db21b32096c01107c204b423089e309de2ad2096c12d027e13ac09b8ab0827f04b44f48137898e14da096c3e1193d046e42e8f4904a1045e7b091a32155044e3a9867b21ed01562c285cb0b4623a493a86bd01ae0f8c08989170dda12cc13e91fd09263a047088f071e56015492e8e5c82271c3c28740e1880a3ada06ccf391bc60a4475740b988560e3204cc3b3017e0ee2049ce9d1bfe1c74692407387d2) (ReplayFast.packedGroup 6 0x22c1ea83c70f0e1444772400d8016000c0068e1e80f30c8c282402b9ba2002c773802b1a5e18f42ae80031c3e2ec41cd87a51da21dcc9c48e090a024ec2015c63d0006387c03c889b043e00aa044c1471cf901e631e80031c3e087c0158211000a002c03c80031c3e087c2838dd100163b9c90e87a50ee618f46b9800504963ba42ae93b30a8a16e41c78709007e4c3a03cc3e10eca35da015c0051dd23b5c2e88dd11ae63f549d9400d845208cc15d400b80aa3bac6e8800b1cfa0a3c0018e1f0442087c74a800d1dd1002e0148ee90016015477580031c3e374410f8e95001b35cc2838701145a152432f90a51dc20f847ea835f1145002e02a80031c3e029c4f740058006088470f40039d2a000c77480291cfa07fc6e8828b0032002c775857f000a1bc40068ee7278a0a1c36987a50a8e197c72287730b763b8438481a315de25942d78406801b001400580031dd20034772933f0e3e1b8c09680790c324bc2006c6530de23bac0148e7d1ba2186438b80b71a5e00cc2ac865b0cbe202c770400580063ba400282251ae500166e8800b1dd615fc0018ee9005239f41458c99006e02249bf87a30f561ea43d28f7d0f1221ec3eb8773005635e480782030a8a15242ea85d7001a3b9c34485b70ea21c0c0028647110621f440c8ff507ee02cc42a83090cc60a8c161400d9ba2002c775937f0f463df4015900f1dae35e42e6800d0f561e2401b80031dd21ec44b5808c8057003409882db1c8a0b7416c800d1ba2002c775937f0f521f5c43d87a31efa02242bf80031dd200a473e828b193200ac5948179053a0b0c06286250c3e081a062c32505fa001432e86888057000c7748dd100163bac9bf87ab0f12022401b857f005239f414583e101660bec282400d9ba2002c775937f0f4a1dcc01b857f00063ba431e86531dce056c2db8599153e3822005c0031dd200a473e8dd105160154773855d278a1e8c3d28f7d0ee6002c6b9800d1af21514015863d0b6d00ae0018ee91ba2002c6b9800d005600a473e828b00aa3b9c9e287a31efa35e42e688f91dae141c3d587890b12186c9f4808d87c2330c772402b9ba200a473e828b00aa3b9c9e287a90fc21bc438c831102da3b92006c2d905b64974722400b8006089477440039ba2174c0cc800b1a5e3a5400680fb005639f4145808d1dd6015477393c50d621e8c7be8209201e000c0428ed7123e3b94382878706220f840b392a6811b174c2bd8701011a3df41048003010a3e943d487a70fc221cc188900b02ce0f84868408d8e021f7c43783112016059c1f0853e8057002c0a38d2e801b06646e8857b1ae6141c8d68f7d0f460782005ce951ba20664019857b005639f40f087a31efa403c76b82c10ba608143128209011a021400680070f521f8429d87af0ee20bb46b9804319320a2c1b4800b1c8a0424080825b0a8e07b4704910b0462256c7fa80c51da1096e6e880330af607843d187af0086073c42c825b1dce015415c425b8102165c704895b1da1040614e8f570571002e1458209011a002c00382051962096c12e82a10cca040411842b99cfa374414580330af607843d388730f521f84775870120160c441f08167123a03ac4bb402b9ba200cc2e9857b1d2a00ac13e829505323e947228eeb113a1e8a015c2ed1ae63a5400880431ba200cc0cc85d30af600ac77580551dce2ec43d18f7d0f5e081411482b91c12456414e8f571c8a3f4c7b58ee080570bb46b98e950022374401981990ba621243d187a71efa21cc104900b010a0f8401542ed9ba200cc0cc91ad1efa1e8c5d88ee700aa3bac4248e948583374401981990ba615ec0f085a728361e8c1f08f7d235a08246b980850582092c09842c193323a543828ee4856f38e438d419985da3bac6e881991cfa0a3c16082d902120adc13d865b1d2a1c0414342b7853a37441768eeb033239f414788bb161e1ea20ccc2c1056e35cc021819885db0b0416c925c8583391416d8e9485733bac02a8dd122b63b443848712856f07fc4aa42ad8e120ed44d2415b9da23b9c384815a84f331b45d04237846e051c121c6cb0b3a1d742e28e2d258e2bc211bc69702f9085e0c8888d1f4205920f3d11908aa0a6a0d5c9a10262295c51c88eb11ce14d20cfc20d1285048e09692dc80ab048c02a80770b0a010c0cf88e90356020c4c18057087d06ae02a8585033e23a409181ab0b9507461958adc83571b047a480770b3e10fa0cfc12300aa1944008856d033e1db409e814300ae222c0d5419f8d8206b2091c6c10b0a048c0cf81ad0b0a01546df8122833f168c3928157042d048e02a8927024601dc2c2819f007e050c4c18083111a15b435e86b70842016c31382ed223238247088e0b1bf236a42258e0e833f015400c86c10b0a260c35e86b7033e16944748bdf048a497415b419f80aa249c360858508421af44c18f49035a4ce498188bf0866067a091c0550d82048c7a4858509f61b0409181e72672108435e8055124e06b498188bf033f16cc548813114be2a4c06b8a8d0c460c5c35187570da2067a091c1e700aa01dc2c291a1130606447d0812302ae15b400d84b704424cfc243824c824701dc49e40659c0a37fc22e8e0280ab1adc35e85c90b86004400c86c10b0a048c00d90630766015448083c30bb21cf42138f5f091e06e202ac06520c6)) (q (ReplayFast.packedGroup 6 0x1dfc9ad8071094a013c8cf88d31b5101366d9808b0062418c1f085b300d60ee404891cf0f063dfc026935b094a12a48cf8de0812336cc37e86f720c60f8400c830b0606024440a87bf0f9a46bc6d680c51bc2036619f91190cda12141be8355042a15aa062c10304c1024631f8c17011617442b7935b078a12945f4919f104237840878595192101360768c17011600c47bf935b078a12945f4919f104a3784099804d056901f604585d100620f842b785b3098e09442b293b300fa1e8c1858303061205a47bf85ab26b60f1429281cb17d2088c40e8299107a41c47e985051c6101066b38dc71d4a4be42b285d101161e8c9d9807d1efe1d4407781c126b5001e06286f100a216cc000806b07720034061856f249e131c1c780470022001c63d8d671b8e3adc01892f903524a3437986f91d761eac3d2804d01de164c2ca88390ee6031c0b085bd109620c480684a309021282003c5b30ade1c046f58d99006609440d4862b0f561e940038e170f121dcc0208e6527aa4e2471440418e0215bc409827d052a3a242de85050bee150a006c40b1f32060c2a7851300ee060c48f899923be0244813819508220e32000c051249e0e3c000800d00820eac03b87011e1e165c06c840b0ea903666f58d99006e3aea000c0510ade16cc927838f008e163483191cb06a60d841f080d901ee0ee419c859700820b1c080810700023c546c28e551bbe199c0f287a30f4a21643b985f1184d000616380011aba03ec6d9410788424462080c1471ab500062e88597067215bc0008d511b1e47cc45d40018ba2165c19c856f01f6378c6f084770cce324442c854d06061e0c4008001239d03ee01b921881ef418c1f080470b1a0d841a991cb1d463c046c08e4f1bb200dc14285650b560c0c27b8fd3233e3c1206cd06307c2011c2c6836106a6472c028856f0756349c68d8d071a6a343c01b82850aca16ac18184f71fa6467c69c4051a49e014407c80d901ee0ea475187011e1d03de07b8eb281f33d041d48f0c80a3493c1c780f91e820ebc6a0805100aa3d12028c0511bd215fc0d440f9a49e030c06c800d0082468407bc7011e85036683183e1008e16341b08353239601547598f1b1b2a39846f3857b006e0a142b285ab060613dc7e9919f1e5d030e1b1806b0772014406140c59d5e1c0479c40c380aa0e3c06187010aee06a46e340c3863a37aa060c09d000502c600889ec813b249c04e8047264e02c205bc9e5078102c60588927016e076c6938dc71d5e3acc1298e00816f00a46e0818100224cfc16a8306816302bc0238f710a9e02dc858892706b63c8c08383e1028e00a428f80b10022102c58e90ad03ed02c60589303092502de15793e51db20b2c19f40b181b23ce469d8de31e6e36440198701086a052a057c927013b3c8c365406780b6019c1dc408d833607344714089877e0962043c5710d164f12040c56f1bd101be023815e8057079c19f400d9a82336c693400ba6f2129c9114003800a3ba40058ee70006387c0ec8dd1043e3a546b992f90f461ebc015822904660834105800d048238242cc81eb0092132c2b581fc80573a546e8802b051639f40018e1f00de0f8410f80051faa228c2f58bdd04e210747748dd11ae64be43d1877100163b9c0a38d2f06de3b442148522805701bc0018e1f043e00147ea91f505b23ba46e88d7325f21ea43f08e9500560204186832307f50206037800500563ba42fb813080df000c70f8e95000a3ba403787011dd61bc410f8081082a47d416c841b098e0284283802b001615746e891b51dc23f4c72282eb1eae0a5c9e586ab2606056c07c88e51f2e47a473e834f01823f74145803f018606aa037c0031c3e087c0028081082a47d416c841b1dd237446b992f90f561e042838e9500163b9c03780eb01f6059c0438d2f0112261c046827d0516204c73e852304aa08d42148ed0811b000c70f821f000a020420a91f51dd237446b992f908360b6403780eb0f521f8474a802b26120c32044c00b05b237440018e1f043e141c74a855d1c8a4e947e98ee1233e1b4c775406f800a3ba46e880031c3e087c6b992f90f561e24283800b1dce02c4057800700de021e0018e1f043e059c2838e95001615746e8803f010e3bac8da82bd0a7a3b82043c0051dd237440018e1f043e35cc3af808880df00147748dd10006387c10f8d7325f21eac3c0850700de34ba040c0051dd237440018e1f043e35cc97c87a710e61eac3c487810f46209c3d787710a0e3a540058ee703b2023476b80a123ea3e249098db7083a12940b1809d01620694057816d02d605a405b8007010e3b942fe814b06be0424320863f0a92173c770844708ea2bcc04080f71c1234bc1b793591da20e3c858409d8006387c0468ed723ea0b6490980051dd2374410f8d7325f21e9c4398e95039e03142fe809d01f605b45528a3d02de14d455040fb81d600147748dd10006387c10f8d7325f21ea43f08e9500564c2418740c58006387c0468ed71b6e3e248fa80051dd2374410f8d7325f21eac3c485071d2a1c043828eeb1dca02dc4ef80b3000e00147748dd10006387c10f8d7325f21e8c3d7850700163b9c7ab817f053a0204704815b08520aca05bce95000a3ba43808eeb06160a5c526408d800a3ba46e880031c3e087c6b992f90f463dfc28385d109b6) (ReplayFast.packedGroup 6 0x5c6b1828d000235cc060818d1b2e15dc1c780471aa216fc14387a70a92151c439900b16560f841908d94802f00046b980c1031a365c2bb8d671b22354414881df0f521e9c43d88730fa2363c19f82951aba198434686bb1b26365400b91dd1b0a0f8413340d5871e0302062c0551b29030e0569122817f3e8402d89d88133026453640b9809a089a057c9dd14da2a5c1588a7881332a5c15889dc811b2fa45f880a90bea363203dd0951f2901be1c78c4101810136302802900320bd2015c9270535001e0378145015e01bc0a18145008e06ec0e28193031e009485680190056163415e8007067e4f9c1b5804d06ba0bca026c0551ebe418c2c68019077213cc1c681590d1e24b40928eb0800f01bc03b802b02a6011c0dd82bd038a063c0c6824d11420d1c0008006805701bc0a280250d960ea40c7859d0842013401584c0809b01bc0a28143031a009436583a900ee161c00c85c31436064c6158433009a02640238321082e49141b6404d868e0004026406f8186027403d82d5067e4f9c0a38011008e0b5c037904f00ee0ee43ce80bf0b1a1ae435f882d1ebe066c05c83772796221488e8229011902fe03d806f01860b540148025068e370499780be8187027403d82d5005201bc012834700321b042c385c3143602fe000874914b50286291810502c902360fe834480f70274008802500ee0064023808d045a02fc36590150b1a028403d83ab0f92285406180190bd649140678b5e81870274008808d00ee08b41b640a180ee006431880a106d902fe04e8011011a011c03780190b0e170c1d78f491fda18c4498832107a20f4c45e86d9116a176409586c8811b011c04e8025003202341d7863101e60c82046c09d0d960044023808d105a0064831802506e603cc318408d808e0274037904f1e920ebc1d580bf093a13cc08c808c817f02747a483af0d96163403d81a100de00941a38077003202fc3b188990ad600046ad843b14b502fe1d786cb20c601dc012815d082d01be04e80470022204c15e806f004a00643658c2b2342161c19080bf0b860524318885d031a089c20b812f2316005467d409580ee2232012c025012a01be16a806e804b025416a8019004a030c35c86bf0b1a0e6433489ff27960b9a061c09505ae0b5415f84c726061d242868a5680bf459c02f4025804a2424061873d004a025416a80190b1a418c1fe9303008e00440628a210a1e3d7c50940c5840212c2061c0190e6a030c3a185630e7a18a42c6848f0c5e18b401280c5270a4adc7b640c5812a0b541ab80770022051444240c3812a009401480c30b1a488a061c62d004a02ec92d809505ae4c0c168862f057e09ba012c58701864e3200ac025002a067a061c5c3012a1b0c81385870d820b540148019008e004419f8f5f06c2274c0624095812a01546158095013a0ebc2c3804706c2217403b85c90b86147498180110032030c19f87391f76031619a850e8187025404e83a9075e161c023836110ba01dc2e184212606004400c87bb0a1e1ba401584c4800f29dc0034095813a1b2c2c6933f1baa493c834896307c2011c1b091cb00a20044981901500ee09346ad82a5112229dc0a981fc81231c040eb408f9aa237a41fa8de4810f0d1c38492b11bce069c6ec407d9e1a456c70a40718c2a163a035cecf0d5601548c040678bee155a028c04702a101364cb8a5a80830634003400d8ade3e142d34007800e003402a8334801b3ad4759856f0eba076c693838f1b8e00cc1dc800d122a38040fc875d0b5e019c3ce85ad09063b0a006ceaf1d6640546ea84dd11f61e747004007a67e2a24008930303ee43bc562400181820004001818d001a001c38280410b1a1bc41c7804d0d820a6479d833f0d3a3cb43378e5f12fa0b243738b2b1c4616642cb8e1327123c22026c0c10002000c0c6800d000e1c14799897f0e0a25f42bd85bf0f4a1dcc0268d3d075e0eac79d88931e1101362bd85bf0f521f5c3d5878105161c141c78033035218ac36782c50092384c784829d0b5e07ea003c6f1215a001c7584041816e0fe475b400d8de23cf48568007802207da000c0c1000600049278f371d6a01440238de9000e3c741b080170b1a3cc47a2845f0cbe0a440434007a49e37a475a80510b661bc40038e270082365c205800d00ee1d541dc40418aea493c87c80410f463d147be835324be398a003c051249e37a42ba8eb5000e365c01b80411e8a418c1a983e11cc615941818fd31e6201c408340418aea43e43d28773006e33a41c786fb0dea3aec22d85bc800f102c04a83d68003000c06080510b661bc4023856f000201ac1dc800d000e19f42c6906306a60d841f08041009a36146a88d5d00662ec414287a31efa14ec0478d5900e2363c333825f06760a742c8859900fa355a026c0510ade000437885b300d60ee400680070cfa011c2c6836120c60f84927804106a60b1c1c7804d1bbe3954128828527aa1e8c3d28e210a761dcc0388f15067a199c12f829d012203542dc40918b6616442cc8e0d00fb019c9324071a0c6006406c404d800200c4028856f0de216cc03583b9001a001c33e80470b1a0d8483183e1249e01041a980c3071e01f46d98071012203bc0264091811617442fd82ef10de0c2c181853b1efe03149ad8de1094a467a038c08b0062483c3c187851efe)))) (q (q (q (ReplayFast.packedGroup 6 0x10601e804d098e00ec02a800d0c7a0114020878b0f1221e43d5938703ba37a2022c04f009a18f40b6894713223ad2020c03d009a089c122804f239e02cc042804505b2011c6e3863b0081011e01e803b00aa013431e85411f4a1ea461487e106223ad2022c04d0c7a226c10e8ddf1e3a17340eb4041809e013431e87a910ea4dfc7d58de8807b0134113803b00aa029c4cb403b809a002c7a0803d1c4a174c6f3863d044e3acc01d828b05220a147428f431cc2051c92e801107ce34fc91590b91e760ccca0d403b807a0134113800b1e8238946f3824b0c7a010401d873707c2070c1f7809713323cea020c00b1d6600f402682271e8238942e98de70af618f4001804517aa01f41f080b8807b01340058f411bce087c01e838f018900f60058de7043e0144060400d816e0382005c245008e002c2d9863d007a014400180c100020e3c006403d807a020406583e10b66092403c8047001618f40208347011d0106023800b0b66013431e80030182000464580d5008100f604080cb07c2092402385b3049603641a3803d25610366023800b0b66013431e80030002322c0ed80d593da0e04614408190c201e406c85b3009a011c0058081049618f406f834723aa023c3d283e507de1dcc9d885b90b220354706891f1c25037e001804d20c6488a06cc047071e036401d80c081b3011c026808103c21e9c43980d91012000a06cc047001616cc026824b0c7a0d1c3b7808f13a20e8448f817281ab456c7f1817b053d00f601e838f1159023e8ea87a710e64ac47cf8d1480fb4d541488bfb10f101e610f80790016011c2d980c480f3011c02880d4808f371c0268079048a013c00580190c7a01f41f093bd1d26023c77990630182011c8348deb01b20e3c2a98dbd01d6219c43993550ba636b444a8295055101f602682450016020431e807d018200041c785fd10e21dcc61393b11bb2456c6d4407d80f2013c0488d0f0062002c31e83a10e5615141b8407980f20e3c060838f0b660d1c62c84e3243501e6005821f1b5a0134040863d01be343c0a38dbd00f201f47d688710ee603ae02680810c7a309c9d88dd9153e36a203ec34700160134125807c80f3002c31e800301b201e206fc00b0b66087c6d685d30492013412280a5010231b4125863d01be0d1c6458001151226c452185f9215203ac43893ed02e9037e005821f1b5a174c026824b0c7a000c01a872b00fb284448f832e801701346f48575009a18f479b800b009e091404880371a820e8c90e839b00fa1e92005c04d1e6e03b46a083a301be000c2d98c6d0c7a16f43b286c50016218c10f858d1ea2398c7be8e271d6a497c78e40ed809a16cc63680eb028e3a1a075c5b3057e48a206fc575009a18f479b839d01be03ac70a40df80a20d1c2d980df048a0ada06fc04d0c7a037c6a040eb99ce4ec206fca9f07363c3206cc3e120c616cc15f804d04f1031631e805100060004006c04f25f21e943b987a710e600dc00684570bf901461a38051012209140278501009a18f40628581009a18f487c827f0f4a3d0422c8f0c818b16041b190f904fe1e947a0807da7da01f2028c34700a102460ab8090814f029c3a44091828e024205ccf6d1e8502062ba8080812301347bb40798ade000c0608001075617f44528dd880a309143b2815700aa00640268051035a194465a80791faa105416a88d90e92293203cc157035a006465a91f50171014616881570359013e0278d99018a005c07680090c7a354400b91d512de1e92027cd5101b219f4004804d1b2e18f400b83470a0e35446b38faf0e02024402787a70ba2174c236834110e636146ac8d930bfa0f841af404f9f5e02443d48549107d002606f8d990012005c6a88581068e141c0778d0701e603d402887311b021eac8ad87811aae013c48280eb00f2093207ac0f301be366400480171aa20d1c2838d630052365c6b38faf0e021ea43d387e110e632fc6c2807700520934191830d05b247d411340f39aa2037c06c8d9881df037c6cc8d5101de0a3c07940ef80ee002400b8d510b020d1c283824d0646051c2828d6281bf037c07740f3828e358a077c0171aa201546ca92b101db0e746c840df81be0f8400d8d950012005c6a88581068e141c0f087a50ee6364486a91a901da360206fc0df002e341c6c8839f001235442c0862b01db456c6ab40df802e341c6c8839f1aa216043898d8080bb01dc0c840099b22005c0048d810722354402e8d9908d6447c06cc2911acd01766c88017001236041c88d510b0201743898d0680bb08a40048d8100ba005c1a3803f00b6020c02a83b080bb36446ab8017072235448d288070f6a11d423b87fb1b1e367488c846b1b3100266c880171aa216041a385070012341c02e846b08ce11746cc8d931b1e46d421880551b2a0eec26e934d1aad017600b8d911aa21cfc68340099b22354400b80091b2a0e74641805d045203d400b846b08ce11746cc8d931b1e467c3cd84b501be1d12004c0d91ac6364411480f51aa2005c2d19143003610c431c83e1079a00246cc846b1d2103660a38d911a0e00a400b839f1aa20d1c64192b10e9a11ac7ef88a31b1e46d46cc4051872a205a00bcd73018200040c68d67071e365c00b906300a20f846ae8d510af60a140ef87a710e617fc2a280551656365200bcd991ace) (ReplayFast.packedGroup 6 0x13f420484ff01ba06340058221009a124c03f824108e629dc5848cb681bb001420193a2818b00a414d80388183088424f407fa67e0fea029c04d0052041a01cc18d018200e42c1804d11d2002c029802918560884716807f07f63d2411f40c18072014c0268029031a24ec8c040398072014e99f80530c3203f4002405380aa03141108029202a0304029818d00160bc46ad8469146204da062c0291baa1d9c28440c1809a00a4060800516520b9476740c180a600a42c4860b0189014e07280dd00a6042413b855b0052071c06040e5831a014c084802904ee002c139885d0aa6156c07241038c32001206ec053021209dc33b827301ba06342a9855b0052002c42e80e584421e7a06ec04d0396071c1fd822122ba066c76e8f8c818340b43354053831a4c0c0294017809a005c05c4053800a0134014860b0c2e030402988e90b35014e01c8005009a00a402a866f044240546ea88fb059e02e400b91ef060211cc1fd401783e20fea005c04d267e0fec00b800b00aa00a46ea8011267e001430c822100ba121c029800c802f002c02a80050c2e182c0149339020a005c06e8b11017102fe24e80be8017001401c91a1001500e601486ca805b00b49994009801200f2002c04d0052001401c818d1cfe1b2a01cc0050052182430a875d020500160c690bd009a01540148dd501ca354c08e804d000a01540148dd501ca08942c48513027e379428a8f3300723cea058c17103163da202fc79d00bd022e03483fa80e709cc5e1827480af1a5c14d403182620cb487787ed0fd61e44411887f00e600c402384df00ad01ce55684df154d00c6877812d22ea423c20f80310162022c266839700e501ee098807b00fa27a44f089db03d2425a03dc1171512011c556807b2135045e08b807914fa2a1406984e71151045e84d90df0fda2aa459c804e8203004408040198032267a03bc0770361033e00c80ce80ff006403f410f80320d62086c01906b9041e03b8154820b006424d405380ee014a081c0190711040603b828881f7006410d40f980321f2a07bc077021903d600c843a81e700642a540ef8032114a076c019163d03ae00c833081d301dc32240e58032243a070c0771f71037e03b899481b301dc7d040d580322862066c0190dd5031600c8c388183006435740bf8032176205cc0190fa902de00c87068167006436c40af80ee4c3a053c0190c61027600c8568812301dc640408f8032108a043c0190629021603b89b6810301dc4dc407d80ee264a03cc0771345018e03b89a480b301dc4cd405780ee26a2028c077137d013e03b89ac808f01dc4d8404583ee29dc0ce404180aa1b3200fc8e900aa007a00bc077002d00e61ce92b0805f00bc5b58b6309a62dba004c0770012005e026848a801308840c680770032090411c823b0012005c0204009847608e4120822100ee002200bc05b1f4215aa004c18d017e06349a6804d0262005c9268009018201bc01c82ad010e29e45468759216501068b38017005200642d7879d080e01042c486ca808301348e180e4802f063401486170c16005c06e8432802f063402685ef269a005c5c28f90802f18640c6827d002e29e408e8b3a802f0f840268709188219241158409002e06f40b68ae113cd00f603b804d091601dc0c682210032090424f9303007a0274280403d831a013409880290bde29e454689a515261d644b08f0b025a0d8c365849d08a22a2a01dcc111d6500de1de8116805f2db43ed402784fa00ba006ca9314f232bc69890ee8017002c03b8191000200fc041805b001a4cfc126820b12861cf4178400d807e020c02d8077028e06440068077000230ac4a1848a801b01dc01f930f0106015c0088143042e4ab44468fa1000212640068e2d043900361078221043e0f7a005c07703223e84000824f0022051c01f813d14ca08dc0a1930f111a016c005800d267e11f413d83e30e1202ba006c07700024cfc174824d1856250a005c0011eae4974166859b05d219c412640018076013431e800d009e024402a8037004e000400180511bd2371c6f5870118a611ac6f14001801a009c0278091006e00ec026863d068e0304000838f0752002c6f48d0f1bb217f412b887680170d1c000803b001a015402680c1004e0e3c0278091006e00f4005863d0a82077c61487ab1a82095c07c402780760f848ee804d00060144749400d8082000c021824b00760134006891f0306009c6f48f3723aa1eac3fd8045256230941c887251e190116026800300760f8429f80551fb631947a24027801a060c125891f0082000c01d804d008a0f841f28027142214fc8ea80551a6a1eac2128f1e808b01040018579001a092c48f80430c7a01142e8876f10ee21e43fd87ad23aa01643a3804680b3000c02c8d0e808f378c001803b049618f43928c67280209141a580e908ba378447e8744808b00ec6ef8f17256247ac1c88d350e4a3c02006c0410006010c006803b009a18f46f28f3d1e6647543d388730ede3c6404b8045256247ac1c88d3d0e4a3c22022c04304960f8400880cc8083003401d804d068e46842c380c11f320e3c1d48de51e7a34f40318f08801b00ec02a8041025a131c026800d0e462a94065912d03ed0106096804f012200dc01e804d098e00ec02a800d0c7a01046f58c291e8900de01b80311a1d)) (q (ReplayFast.packedGroup 6 0x14008930303ee000454480112606008404f8047121a24443ab8ca30a5e43bc53b8127021e04348ae8a4280430014562400180224c0c651809f0ea21bc401b88c113d2231403e89db0082008420e8001006229dc382810f021a01fc8ae89d48063276c4f48ca3006201ea000c09f0c461bc496d896114ee0004470403780224c0c651809f0ea200dc86f84e700f2013c53e805314f603840584053813e1d4402690a108622a0c1de86d4809f455c428887f1ece139c3a8862301a645845d98c751f2a4cf40548218806f00449818ca30de2027c0278a8500820c2484d80210fda1074311919512b2208c046807a80431bc401b89e913c2013431c90a10862008449683cf21de27641834037a1be2aa402690a1086200dc55f4041a6060044020805315410106008930319461bc404f812d0bee155c53b804d021e04348ae40018002010203dc00100f500c60008030800f00040034077800201da00dc0010035027e0008130813b000418f409b800223a204bc00107c5022e0008e2c811300041a64073855601ca043c0870bda3622042c2851cc9018616a86ca80b324b402c405f82462a2a02cc3070c6d014e86f89de80a3025c18d404199120fea01eca9713ba439c53c4025805e1b2a00fc229009900760e6804c8027004c00e81c7014d00160178005003e0e4c02f8242803f0b54002c02f000a0634037838b177d00160298005267e00bc39180250eba207c98184c703021b7c36e809f002216746e080f3069a0b4407f801f002a010425b898101920c7c01e80e3010501068b38f5f2062072201ed33f069a0afc20a80c9043e0c7c3a4894301c623fc08581350b510016017875d26060044002402f80aa0224017869700c21d748568009007a051416882470e42014437186e1069a005402080e70141010634b8061007a022401790ad0012051435c82d100a2091c00380410eba1c8437085a127ce1a5407a85b11ebe06e41c340519ebe07d40cb82391245010602a8147007b1a54347802f0d2e28dc01c9112805f1a3c34a80410eba1c3c01780d7267e00f434786950d2e014409b83fb01f603ac034820f11ca02cc088846880a308dc017c03d0eba1a54347802f004a4cfc02680031d5e0154034845d07621194756403da67e1a3c34a803d0176022a01ed33f0d2e1c3c030875d0d2a02cc0fe402f8d2a1a5c030875d267e00bc01e8051010a0164059842c810b00bc3ae80510d2e4cfc47288fb14c639d202cc0b30171014634b8039005e1d7404d933f0d1e1a5403480bb026228fc04e861d00c21bc402880592606328c55890ef01ee03c4463822f246e41f45a4908f17d215bc2e88c2321da17fa02cc051267e1a3c34a80bb026202740308059141a289c07481b520321d64196919514561fb441190a7211e0fb454d40518d1e1a5405d813100d228fc01e933f00c2014402c88d111aa28340da80b90eb201fc9818a2a80ff049c2974051a67e1a3c34a8069017604c451f8697013a00e401e8061060a2524216894b00a22d2403f80a3156101fe028850302de2a6c03f8b4a807b00bc99f868f0d2a1a5c030875d13ee021456f803d05f62b4c059809d017600e458181310e42131c055850302de2a6c582807f889e01fa059c8fb0a421c4410980b281572c1c48d8919010a01a405d8a3f0262028e09388b0807b4cfc34b8adf010a00bc3ae803d00122c1c80c809b898e1c82044c68f0d2a010605d836705bd00f634b803d09f22c1201ed33f0d2e2b7c042806113ee1a3c34a84a5008202ec1b390a7007a2a6c29380891605010634b806113ee053c99f8adf010a04c484d87ed0f3201048c68a9b0a06026c5694041898e42b2017c6970e1e00bc02090ad160d026e17d814d231a429c54d4041a67e1a5c0178adf00c227dc3718ad305f61b845828085099e4062017c6e3267e1a5c030802f017210b2017d33f00c20104651802f0fb21f943ee88530dc2026c0988ab121320144507906680831c3c856402fa67e1b8437186d10d2e0184051802f0081028e2168b231696028c36d80ab162d00be19180610e1e42b465186e10dc61b4434b82bf05a200bc0988ab10eae4acc3f687e510a61f6405b89f7244e2c1205bc323194602dc05cc2f9060a280a05bc7570a5e1d5c05b80a31632133c4fe40b79406489c59740a385fe4544514402f8d8200ba04dc0b7005d010639d875d008101fe0d780c280df063419a405f831a1552026c00107f500f60269364805f01349864017821209b2002c0051599002e981800980120014026801702760634110860b0c2e002c02a805f15b603ba005c0050c2e182c110818d0016002400b813b027200bc081803904fa0f84014803d03f616bc077806f022a30c406781d0802f06340048005002e4d2c24686ad0171005e0268029002e2b6c365405f92ca031200bc0090d52002c01c802900aa1a443668769007a00149a6801700bd00be08e8038801300e499f804d07f606340058009031a160c9c6804d031a160c474810304420154060802f00fe0014014809b081e143c09080ed018a0f8c13481788137036c002402f809a09f403f800507fe491499282e3013611cc017858311d2028a017c10300fe00141f08709005e3bd2060d16721620302004c225001101fe03f818d000a186401c811d092607dc799407f800a) (ReplayFast.packedGroup 6 0x9f405a4045a2ba01b2001c00322e1010613e882c807f2244036403d847a01b201dc119008d00e608f80468067000c6d8402f8006373a016c0031b9900ae0018dca804b051c16b8011004a001c2804025804a01fc13e82bf2606001401189f3000601dc3f487cf152e32bc5928685052500960a38040801f000c6e68dab03a63712005cdc70007002c015800f005e00b4015827d0006004401280911ea500960078021002200ac13e8003005e016c02e822700da418c10582411ba6140401d81fd0046003c0088025006500ae007802f00a600aa019c09f0eb206a403a804b036a019c32190ce80570044023811f000600ac831800f005e008442e850100da090445080330046029410f8051007229dc97e87c300c20edc2d78c2e8073027c3ac80030056418c6e980211a4e01d40d4804b219d00ce1138021001e21746e9802f0482228410689d9009206a4693805714ed00ae007802f00b5003e03f800f0d8200e400390010042000c0808d05005e07843d587fb13de12e44c48d4d073e319401f400f8006001c007804705a600aa007c0030202001c008933f044e09f40108023009a065c105800f03c6349a015c0210a020eec01e8a8a800700ac1c783e12562001c001402b805600cc1f0802f00b60154493803b04fa032406580bd043e04644ec8005267e1a4434c804d00d230bc4ad81f304d629dc2f9403b808a011a019c2d50056011c0658005267e0c1c011803313ba2a5c86f9303152500ce0178021026e1b043a4402b87c200ec02f8021005e00ac682827d00b601546e98fa50f561fec3d187af044e0474002933f009a08a40cb820b14ee349c759803319fa37fa02fc03b07c2011c031804580ba017c8f5804480c700ec017892700b500ee16a803b07c200bc023800700ca1b0403140658076001454b8007044e00840448241032e082c567800f1a4d018e95889ee80770b540178021008e001c01d86c113de12e41cf898880c31a4c038808680bf017c1428b1a80bf00bc71a828b1c5d01760108d270516348a022c02f1d020a2c1408e3a801f00a4023802f001e3acc1428d611c9639ac738839f04fd003e023805d008a00a4017871d00be47ac00782851aaa09fc703405f808e00bc02f82851bed0176017802125860e841d182851c910116023802f008a1c742244045805e38141428dfa807700842804039805e0a44042402f800e00ba019c03b1a4d00be022803300da018401784bb00e625a4066809a805f0114036803300c20b447df8055000a4cfc0088307030a00846938039200200bc1c7805c805f00cc022802e80c34cfc02380550042000402c885d0d4a45740bb404f80aa013a022c295006601b4010804510ba090402a8001009f0164352915d02f10116008824f0042098c7e3811b0046001400080450c9a0b8424b8098808b001499f9303008900ce036824100c6013c0148dd30042004403c8fbf000a0c1c6938eb3258600cc31581a91d7601242c881fb00ca018203cc2d1009d018e14a804f80da018c08480390d9649741058227009e3d4a031c2970d950116022802280c30084693805d9906017202fc021012501763158dfe807f09fc7664021828e00c4010817c807b018c1f0809f057e004402f912b0079008600380208037051c00d4021a67e050c0a3803f06e6130c00c8055012a006c615819b013900660a380190099006e005805d01b200fc0a1801b011d006602e80d9007e257c00c80af00c2008405f401b81b2006c02a808b07be30ac26b4077864e423403b4067813e04b4033406da67e0132029c05500b5013e10f80f90d0611040f7402f812e4ce405a402d80aa35b2011c079005e29e40028a89010200b45408495009e276c273809f0eae0d244268fef036e29fc2968a8300a6008c535405391e223d403c809f1912111451d404f800a2a2408e806d008e29ac2948a7e805f02040168a8100f2027c00082bf05a20b5452e8047005e276c0368a6b227e1f4c4299333092229fa017c00105aa011c03c8081005e29f40028a890226014c53d402f805a2a0400082d114ba04a418b80810a4a002404f8079036e1d5c069804f00f62a2453d875d005e2a0c53f84911e9d00b6040842106c601e404f85250eae06dc016837514fa034c3118c75002200140fb402d805a29e424b8a7e805b01e404f808301024f9c21b8079013e14940db93331096213441d8fef000a2a2400889db03ee12b45418a7f08de008c0168a6b2462322451d4083905e213c9998081a6062a12016c42106c601e404f93331096206c5f48a7d050629e41d08a7900f20014544809f036e00b421093e706c610dc53f849709be11fc1d2884f0b6620bc238867d0d0a1b2c03fc2d5008d00b653c8079013e1d5c540849506924554016884f14fa03444188a3b22ce0d8c8589339028101f60cb804c80b70a6c6b680468033016c01f80190105011e981804680b3405402a859c808f2944023801113ad011e52b84e1008e4cfc52b81b3013e40340b38a4921de437c00280df125624a409382a6808f295c0d9809f09c2403442b87ef008e00141208a4900fa292452b84e102ce406401b8c8900b101f67b08080808f001452b8ac921be011a03dc0ad06a1011e99f8a48805f00bc4654041800e0eea01bc005267e0492018d33f0001008610789248003))) (q (q (ReplayFast.packedGroup 3 0x4403f80230626015404b8007057e400400284d1009212e44f78337073e00d404f8a0b152e42343ac802d005e00cc379867f0d0a1f942fb85f10f2e07540c387f30c42216435080c6800300c499f8147002200040c6807f004e002c10f8101017a007c02580430d82171c2e18007071e05140268041097227bc340803d006a00dc2c580d5001d002e03f80010d8201bc0c680570015009e03f80010b86063403e8741004d000699f80250001011e027806c80330064023403784fa00da02ec19700d9005600a806c802f09f400b405780da09f40c4405380da09940234051897a011a026c27d02bd012e24f806c8093) (ReplayFast.packedGroup 2 0x7404e40098012000e00380028013002c007805500724cfc009805b000200440028caf0012016442e8047008a4ce4029832b00ba00ac05e8050802701540e3806b014e30ac00993430029003e002933f00720044005800f00020032007c1c70ece029c6ea80130f1a0052005c1470052009400082d105ae)) (q (ReplayFast.packedGroup 1 0xc002876700d6072c02c8017007e06fa002d33f0006000400880050019000e0108002800f002c000803b0072001c99f80090986006402a801b1856) (ReplayFast.packedGroup 0 0x58001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27293 : (runProg 6 (evenMask 217) (s27293,get4 s27293 0) p27293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h20 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h108 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1038,Z5128,Z1038,Z1038⟩,⟨Z1957,(R Z6188 u82 82),Z1957,Z1957⟩,⟨(R Z2779 u22 22),(R (R (R Z7346 u40 40) u94 94) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u76 Z185 76),Z3830,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1290,(R (R Z5262 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2215,(R Z6510 u94 94),Z2215,Z2215⟩,⟨Z2982,(R (R (R Z7668 u40 40) u104 104) u108 108),Z2982,Z2982⟩⟩,⟨⟨Z406,(R (R Z4230 u20 20) u84 84),Z406,Z406⟩,⟨Z1507,Z5558,Z1507,Z1507⟩,⟨Z2384,Z6702,Z2384,Z2384⟩,⟨Z3195,(R (R Z7769 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z712,Z4678,Z712,Z712⟩,⟨Z1808,Z5804,Z1808,Z1808⟩,⟨(R u49 Z2551 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5160,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2001 u40 40),(R Z6212 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2811 63),(R (R Z7461 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1345,(R (R Z5281 u20 20) u84 84),Z1345,Z1345⟩,⟨(R (R Z2267 u12 12) u60 60),Z6547,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u63 Z3035 63),(R Z7697 u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u74 Z502 74),Z4404,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5654,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6815,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3227 u94 94),(R Z7803 u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4770 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1834,(R Z5849 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2622 113),(R Z7027 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5218 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2105,Z6280,Z2105,Z2105⟩,⟨Z2870,(R Z7587 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4121 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1395,(R (R Z5304 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2344,Z6598,Z2344,Z2344⟩,⟨(R u124 Z3112 124),(R (R Z7724 u94 94) u108 108),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u76 Z599 76),Z4500,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5720,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),(R (R Z6867 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R (R Z7830 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4858,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1892,Z5994,Z1892,Z1892⟩,⟨(R u124 Z2678 124),(R Z7237 u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1260,(R (R Z5238 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2141,Z6428,Z2141,Z2141⟩,⟨(R u49 Z2921 49),(R (R Z7615 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4178,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1465,Z5536,Z1465,Z1465⟩,⟨Z2361,(R (R Z6640 u40 40) u104 104),Z2361,Z2361⟩,⟨(R u127 Z3153 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4596 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1763 u106 106),(R Z5769 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2534 113),Z6968,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5065 u20 20) u84 84),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1924,Z6068,Z1924,Z1924⟩,⟨(R u113 Z2733 113),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1048 u22 22),Z5137,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1967,(R Z6194 u82 82),Z1967,Z1967⟩,⟨(R u86 Z2788 86),(R (R Z7355 u40 40) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1297,(R (R Z5267 u20 20) u84 84),Z1297,Z1297⟩,⟨(R Z2237 u108 108),(R Z6520 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2987 u60 60),(R (R Z7672 u40 40) u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4240 u20 20) u84 84),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1516,(R Z5569 u106 106),Z1516,Z1516⟩,⟨Z2394,(R (R Z6753 u82 82) u94 94),Z2394,Z2394⟩,⟨Z3200,(R (R Z7778 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),Z4694,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1814,Z5815,Z1814,Z1814⟩,⟨(R u113 Z2572 113),(R Z7011 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3699,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R Z5173 u106 106),Z1129,Z1129⟩,⟨Z2016,(R Z6220 u82 82),Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R (R Z7473 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z258,Z3886,Z258,Z258⟩,⟨Z1364,(R (R Z5288 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2313,Z6556,Z2313,Z2313⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7707 u94 94) u108 108),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4417,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1628 u24 24),Z5662,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2475 u40 40),(R Z6835 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3234 63),Z7813,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1847,Z5865,Z1847,Z1847⟩,⟨(R u113 Z2633 113),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3493⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5224 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2121,Z6312,Z2121,Z2121⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7592 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z292 86),Z4146,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u76 Z1423 76),Z5430,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2349,Z6608,Z2349,Z2349⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7728 u94 94),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4525 u106 106),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1723,(R Z5725 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2518 49),(R Z6877 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z7839,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4872,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,(R (R Z6003 u40 40) u104 104),Z1897,Z1897⟩,⟨(R u124 Z2690 124),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u124 Z2690 124),(R u124 Z2690 124)⟩,Z3555⟩⟩,⟨⟨⟨Z139,Z3797,Z139,Z139⟩,⟨Z1267,(R (R Z5244 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2148,(R Z6452 u94 94),Z2148,Z2148⟩,⟨(R u113 Z2940 113),(R Z7623 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,(R (R Z4198 u20 20) u84 84),Z349,Z349⟩,⟨Z1490,Z5543,Z1490,Z1490⟩,⟨Z2365,(R (R Z6645 u40 40) u104 104),Z2365,Z2365⟩,⟨(R u127 Z3164 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z679,Z4608,Z679,Z679⟩,⟨Z1774,Z5775,Z1774,Z1774⟩,⟨(R u113 Z2538 113),(R Z6986 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z935,(R (R Z5069 u20 20) u84 84),Z935,Z935⟩,⟨Z1932,Z6080,Z1932,Z1932⟩,⟨(R u113 Z2744 113),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1057 86),Z5144,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z1971 u104 104),(R Z6200 u82 82),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u86 Z2795 86),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1306,(R (R Z5271 u20 20) u84 84),Z1306,Z1306⟩,⟨Z2243,Z6534,Z2243,Z2243⟩,⟨(R u124 Z2995 124),(R Z7688 u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4251 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1525 u22 22),Z5580,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2399 u106 106),(R (R Z6759 u82 82) u108 108),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3211,(R Z7790 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z743 79),Z4720,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1820,(R Z5822 u106 106),Z1820,Z1820⟩,⟨Z2594,(R (R (R Z7017 u40 40) u104 104) u108 108),Z2594,Z2594⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1154 u24 24),Z5183,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2027 u104 104),Z6248,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z7571 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z3982 u20 20) u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1376,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1376,Z1376⟩,⟨Z2326,(R (R Z6574 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3061 127),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4470,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u88 Z1649 88),(R Z5689 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2479 u40 40),(R (R Z6849 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3248 127),(R (R Z7821 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4783 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5968,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2645,(R (R Z7216 u82 82) u94 94),Z2645,Z2645⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1236,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1236,Z1236⟩,⟨(R Z2130 u106 106),(R Z6408 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2892 88),(R Z7600 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4161 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z5523,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2353,Z6628,Z2353,Z2353⟩,⟨Z3124,(R (R Z7734 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),Z4542,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1736,Z5743,Z1736,Z1736⟩,⟨(R u113 Z2526 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4888 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1906,Z6014,Z1906,Z1906⟩,⟨(R u49 Z2706 49),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3575⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3811,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1280,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1280,Z1280⟩,⟨(R Z2159 u10 10),(R Z6494 u94 94),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2952 113),Z7630,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4209 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1495 u94 94),Z5548,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2369,(R (R Z6650 u40 40) u104 104),Z2369,Z2369⟩,⟨Z3177,Z7757,Z3177,Z3177⟩⟩,⟨⟨(R Z693 u10 10),(R Z4652 u106 106),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1789,(R Z5789 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2543 49),Z6993,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3318⟩,⟨⟨Z961,Z5104,Z961,Z961⟩,⟨Z1942,Z6092,Z1942,Z1942⟩,⟨Z2755,(R (R Z7286 u82 82) u108 108),Z2755,Z2755⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,Z5152,Z1064,Z1064⟩,⟨Z1975,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1975,Z1975⟩,⟨(R u86 Z2799 86),(R Z7412 u94 94),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u74 Z1330 74),(R (R Z5277 u20 20) u84 84),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R Z2263 u60 60),(R (R Z6541 u40 40) u104 104),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3006 124),(R (R Z7692 u94 94) u108 108),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R Z4393 u106 106),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5633 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6809,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3220,(R (R Z7799 u40 40) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z747 79),Z4757,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1827,(R Z5843 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2598 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3730,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1161 88),(R (R Z5208 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2084,(R (R Z6266 u40 40) u104 104),Z2084,Z2084⟩,⟨(R u127 Z2852 127),(R Z7582 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4028,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1390,(R (R Z5299 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2330,(R Z6584 u108 108),Z2330,Z2330⟩,⟨(R u124 Z3101 124),(R (R Z7718 u94 94) u108 108),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4488 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5708,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2504 u104 104),(R (R Z6863 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3252 127),(R (R (R Z7826 u40 40) u104 104) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4825,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5986 u94 94),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2670 u20 20),(R Z7226 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R (R Z5232 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2135,Z6414,Z2135,Z2135⟩,⟨(R Z2906 u104 104),(R Z7607 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z331 79),Z4168,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1447,Z5531,Z1447,Z1447⟩,⟨Z2357,(R (R (R Z6635 u40 40) u104 104) u108 108),Z2357,Z2357⟩,⟨(R u63 Z3137 63),Z7742,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4564 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1759 u106 106),(R Z5754 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2530 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5061 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1919,(R Z6036 u82 82),Z1919,Z1919⟩,⟨(R u49 Z2719 49),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3589⟩⟩,⟨⟨⟨Z174,Z3817,Z174,Z174⟩,⟨Z1286,(R (R Z5258 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2193,(R Z6503 u94 94),Z2193,Z2193⟩,⟨(R u113 Z2958 113),(R Z7639 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4216 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1501,Z5553,Z1501,Z1501⟩,⟨Z2377,Z6660,Z2377,Z2377⟩,⟨Z3188,(R Z7762 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u74 Z704 74),(R Z4660 u106 106),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1798,(R Z5798 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2547 49),Z6997,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3326⟩,⟨⟨(R Z966 u84 84),Z5111,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1946 u40 40),(R Z6176 u82 82),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2775 u22 22),(R (R Z7325 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1044 u22 22),(R Z5131 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1958,(R (R Z6190 u82 82) u94 94),Z1958,Z1958⟩,⟨Z2781,(R Z7347 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R Z190 u84 84),Z3831,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1292,(R (R Z5263 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2229,(R Z6512 u94 94),Z2229,Z2229⟩,⟨Z2983,(R (R Z7669 u40 40) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4232 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1510,(R Z5559 u106 106),Z1510,Z1510⟩,⟨Z2388,(R Z6714 u82 82),Z2388,Z2388⟩,⟨Z3196,Z7774,Z3196,Z3196⟩⟩,⟨⟨(R u74 Z715 74),Z4680,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1809,Z5807,Z1809,Z1809⟩,⟨(R u113 Z2568 113),Z7007,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1112 86),Z5161,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2002 u40 40),(R (R Z6214 u82 82) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2814 63),(R (R Z7470 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1350,(R (R Z5282 u20 20) u84 84),Z1350,Z1350⟩,⟨(R (R Z2268 u12 12) u60 60),Z6548,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u63 Z3037 63),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z4406,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1606,(R Z5656 u106 106),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6822 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3228 u94 94),Z7806,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4773 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1838,(R Z5851 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2623 113),(R Z7029 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3745,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5221 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2107,Z6292,Z2107,Z2107⟩,⟨(R Z2881 u24 24),Z7588,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z288,(R (R Z4122 u20 20) u84 84),Z288,Z288⟩,⟨(R (R Z1416 u20 20) u60 60),(R (R Z5307 u20 20) u84 84),(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨Z2345,Z6600,Z2345,Z2345⟩,⟨(R u124 Z3115 124),(R (R Z7725 u94 94) u108 108),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4502,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5721,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2512 49),(R (R Z6868 u40 40) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3257 127),(R (R Z7831 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4859,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1893,Z5996,Z1893,Z1893⟩,⟨(R u124 Z2681 124),(R (R Z7238 u82 82) u94 94),(R u124 Z2681 124),(R u124 Z2681 124)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1262,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1262,Z1262⟩,⟨Z2142,(R Z6432 u108 108),Z2142,Z2142⟩,⟨(R u49 Z2927 49),(R (R Z7616 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4186,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1467,Z5538,Z1467,Z1467⟩,⟨Z2362,(R (R Z6642 u40 40) u104 104),Z2362,Z2362⟩,⟨(R u127 Z3154 127),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4600,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R Z5770 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2535 113),(R (R Z6975 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5066 u20 20) u84 84) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1929,(R (R Z6074 u40 40) u104 104),Z1929,Z1929⟩,⟨(R u113 Z2738 113),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1051 86),Z5138,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1968,(R Z6196 u82 82),Z1968,Z1968⟩,⟨(R u86 Z2789 86),(R (R Z7363 u40 40) u104 104),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1299,(R (R Z5268 u20 20) u84 84),Z1299,Z1299⟩,⟨(R Z2238 u108 108),(R Z6522 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2989 u60 60),(R Z7673 u108 108),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4242 u20 20) u84 84),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1519,(R Z5571 u106 106),Z1519,Z1519⟩,⟨(R Z2395 u106 106),(R Z6754 u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3201,(R (R Z7779 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z732 15),Z4696,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1815,(R Z5817 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2573 113),Z7012,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3701,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,(R Z5174 u106 106),Z1141,Z1141⟩,⟨Z2022,(R Z6222 u82 82),Z2022,Z2022⟩,⟨(R u127 Z2837 127),(R Z7479 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z260,Z3903,Z260,Z260⟩,⟨Z1369,(R (R Z5289 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2317,Z6558,Z2317,Z2317⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7708 u94 94),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4419,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1629,Z5671,Z1629,Z1629⟩,⟨(R Z2476 u40 40),(R Z6836 u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3238 63),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4778 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1848,Z5956,Z1848,Z1848⟩,⟨(R u113 Z2634 113),(R (R Z7191 u82 82) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5225 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2122,(R (R Z6323 u40 40) u104 104),Z2122,Z2122⟩,⟨(R (R Z2885 u24 24) u40 40),Z7594,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z293 86),Z4152,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u124 Z1424 124),(R Z5474 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2350,(R Z6612 u108 108),Z2350,Z2350⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z7729 u94 94),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z618,(R Z4527 u106 106),Z618,Z618⟩,⟨Z1733,(R Z5733 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2519 49),Z6882,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3261 127),(R Z7845 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4873,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1899,(R (R Z6004 u40 40) u104 104),Z1899,Z1899⟩,⟨(R Z2696 u84 84),(R (R Z7244 u82 82) u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3557⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨Z1268,(R (R Z5247 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2150,Z6460,Z2150,Z2150⟩,⟨(R u113 Z2943 113),(R Z7624 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,(R (R Z4199 u20 20) u84 84),Z353,Z353⟩,⟨Z1491,(R Z5544 u106 106),Z1491,Z1491⟩,⟨Z2366,(R (R Z6646 u40 40) u104 104),Z2366,Z2366⟩,⟨(R u127 Z3165 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z685,(R Z4624 u106 106),Z685,Z685⟩,⟨Z1786,Z5779,Z1786,Z1786⟩,⟨(R u113 Z2540 113),(R Z6988 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z940 u20 20),(R (R Z5070 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1933,(R Z6084 u108 108),Z1933,Z1933⟩,⟨(R u113 Z2745 113),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1058 86),Z5145,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1972 u104 104),(R Z6203 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2796,(R (R Z7379 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1314 u10 10),(R (R Z5273 u20 20) u84 84),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2244,Z6536,Z2244,Z2244⟩,⟨Z2998,(R Z7689 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z450 65),(R Z4344 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5583,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2400 u106 106),(R Z6761 u82 82),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3214,Z7795,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4751 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1821,Z5828,Z1821,Z1821⟩,⟨(R u49 Z2595 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1156 88),Z5186,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2028 u104 104),(R Z6252 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),Z7577,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4002,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1381,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1381,Z1381⟩,⟨Z2327,(R (R Z6575 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u127 Z3062 127),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4476,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1650 88),(R Z5692 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6855,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3249 127),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4815,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5970,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2647,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2647,Z2647⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1239,(R (R Z5229 u20 20) u84 84),Z1239,Z1239⟩,⟨(R Z2131 u106 106),Z6410,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u88 Z2898 88),Z7602,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4162 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u76 Z1432 76),(R Z5525 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2354,(R (R Z6631 u40 40) u104 104),Z2354,Z2354⟩,⟨(R u63 Z3126 63),Z7739,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4550,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1737,Z5749,Z1737,Z1737⟩,⟨(R u113 Z2527 113),Z6919,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4894,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1907,Z6018,Z1907,Z1907⟩,⟨(R u49 Z2707 49),(R Z7254 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3813,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1282,(R (R Z5254 u20 20) u84 84),Z1282,Z1282⟩,⟨(R Z2162 u10 10),(R Z6496 u94 94),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2953 113),(R Z7633 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4210 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1496 u94 94),Z5550,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2370,(R (R Z6651 u40 40) u104 104),Z2370,Z2370⟩,⟨Z3182,Z7758,Z3182,Z3182⟩⟩,⟨⟨(R Z694 u10 10),(R Z4654 u106 106),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1791,Z5790,Z1791,Z1791⟩,⟨(R u49 Z2544 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3320⟩,⟨⟨Z962,Z5105,Z962,Z962⟩,⟨Z1943,Z6096,Z1943,Z1943⟩,⟨Z2761,(R Z7289 u82 82),Z2761,Z2761⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1065,Z5153,Z1065,Z1065⟩,⟨(R Z1976 u104 104),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2800,(R Z7418 u108 108),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5278 u20 20) u84 84) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2264 u12 12),(R (R Z6542 u40 40) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3009,(R Z7693 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z4395 u106 106),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5634 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6811 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,(R (R Z7800 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z748 79),(R Z4761 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,(R Z5844 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2609 49),(R Z7022 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1162 88),(R (R Z5211 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2086,(R (R Z6268 u40 40) u104 104),Z2086,Z2086⟩,⟨Z2855,(R (R Z7583 u94 94) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u86 Z281 86),Z4030,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1392,(R (R Z5300 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2338,Z6587,Z2338,Z2338⟩,⟨(R u124 Z3106 124),(R Z7719 u94 94),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4492,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5710 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R (R Z6864 u40 40) u104 104) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3253 127),(R (R Z7827 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4838,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5990,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R Z2671 u20 20) u60 60),(R (R Z7227 u82 82) u94 94),(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1256,(R (R Z5234 u20 20) u84 84),Z1256,Z1256⟩,⟨Z2137,Z6416,Z2137,Z2137⟩,⟨Z2912,(R (R Z7612 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z4170,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1452,Z5532,Z1452,Z1452⟩,⟨Z2358,(R (R (R Z6636 u40 40) u104 104) u108 108),Z2358,Z2358⟩,⟨(R u63 Z3140 63),(R Z7743 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4568,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1760 u106 106),Z5757,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2531 113),(R Z6960 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5062 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1920,Z6040,Z1920,Z1920⟩,⟨(R u113 Z2727 113),(R (R Z7260 u82 82) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3823,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1287,(R (R Z5259 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2203,(R (R (R Z6505 u40 40) u94 94) u104 104),Z2203,Z2203⟩,⟨Z2961,(R Z7642 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4218 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1503,Z5554,Z1503,Z1503⟩,⟨Z2378,Z6672,Z2378,Z2378⟩,⟨Z3190,Z7764,Z3190,Z3190⟩⟩,⟨⟨Z706,(R Z4664 u106 106),Z706,Z706⟩,⟨Z1799,(R Z5799 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2548 49),Z6999,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3327⟩,⟨⟨(R Z967 u84 84),Z5114,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1950 u40 40),(R Z6182 u82 82),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2776 u22 22),(R Z7327 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1045 u22 22),Z5134,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1959,(R (R Z6191 u82 82) u94 94),Z1959,Z1959⟩,⟨(R u86 Z2783 86),(R (R Z7348 u94 94) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z194,Z3832,Z194,Z194⟩,⟨Z1293,(R (R Z5264 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2230,(R (R Z6514 u94 94) u108 108),Z2230,Z2230⟩,⟨Z2984,(R (R Z7670 u40 40) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4234 u20 20) u84 84),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1512,(R Z5567 u106 106),Z1512,Z1512⟩,⟨Z2389,Z6721,Z2389,Z2389⟩,⟨Z3197,(R (R Z7776 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z721 u94 94),Z4684,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1812,Z5810,Z1812,Z1812⟩,⟨(R u113 Z2569 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5164,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2003,(R (R Z6216 u82 82) u108 108),Z2003,Z2003⟩,⟨(R u63 Z2815 63),(R (R Z7471 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1355,(R (R Z5284 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2295,(R Z6551 u108 108),Z2295,Z2295⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z512,Z4408,Z512,Z512⟩,⟨Z1619,Z5659,Z1619,Z1619⟩,⟨Z2454,(R Z6829 u94 94),Z2454,Z2454⟩,⟨(R Z3229 u94 94),Z7807,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4774 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1843 u40 40),Z5853,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2624 113),(R Z7030 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5222 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2108,(R Z6307 u94 94),Z2108,Z2108⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7590 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4123 u20 20) u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u60 60),(R (R Z5309 u20 20) u84 84),(R (R (R Z1418 u12 12) u20 20) u60 60),(R (R (R Z1418 u12 12) u20 20) u60 60)⟩,⟨Z2347,(R (R Z6603 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u124 (R Z3118 u108 108) 124),(R (R Z7726 u94 94) u108 108),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4510,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5722,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),Z6870,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R (R Z7832 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4868,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1894,Z5998,Z1894,Z1894⟩,⟨(R u124 Z2684 124),(R (R Z7240 u82 82) u94 94),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1264,(R (R Z5241 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2144,Z6436,Z2144,Z2144⟩,⟨(R u49 Z2930 49),(R (R Z7617 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4194 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,Z5541,Z1470,Z1470⟩,⟨Z2363,(R (R Z6643 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u127 Z3162 127),(R (R Z7750 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,Z4604,Z669,Z669⟩,⟨Z1770,(R Z5773 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2536 113),(R Z6983 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R Z889 u22 22),(R (R Z5067 u20 20) u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1930,(R (R Z6075 u40 40) u104 104),Z1930,Z1930⟩,⟨(R u113 Z2739 113),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1052 86),(R Z5141 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1969,(R Z6198 u82 82),Z1969,Z1969⟩,⟨(R u86 Z2792 86),(R (R Z7370 u40 40) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u1 Z206 1),Z3849,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1301,(R (R Z5269 u20 20) u84 84),Z1301,Z1301⟩,⟨(R Z2240 u108 108),(R Z6530 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2990,(R Z7678 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4249 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1522 u22 22),Z5576,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2396 u106 106),(R Z6755 u82 82),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3208,(R (R Z7780 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z741 15),Z4710,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R Z5818 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2575 113),Z7014,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1142,(R Z5175 u106 106),Z1142,Z1142⟩,⟨(R Z2024 u104 104),(R Z6232 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2840 127),(R Z7567 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z262,(R (R Z3907 u20 20) u84 84),Z262,Z262⟩,⟨Z1371,(R (R Z5291 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2318,Z6564,Z2318,Z2318⟩,⟨(R u127 Z3056 127),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4448,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1630 u24 24),Z5679,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2477,Z6839,Z2477,Z2477⟩,⟨(R u63 Z3241 63),(R (R Z7819 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z758,(R (R Z4780 u20 20) u84 84),Z758,Z758⟩,⟨Z1854,(R Z5962 u82 82),Z1854,Z1854⟩,⟨(R u113 Z2635 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5226 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2125,Z6338,Z2125,Z2125⟩,⟨Z2886,Z7596,Z2886,Z2886⟩⟩,⟨⟨Z295,Z4154,Z295,Z295⟩,⟨(R u76 Z1426 76),Z5521,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2351,Z6616,Z2351,Z2351⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z7732 u94 94),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u15 Z621 15),Z4534,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1734,(R Z5734 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3262 127),(R Z7847 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z811,(R Z4884 u106 106),Z811,Z811⟩,⟨Z1900,Z6006,Z1900,Z1900⟩,⟨Z2700,(R (R Z7246 u82 82) u94 94),Z2700,Z2700⟩,Z3561⟩⟩,⟨⟨⟨Z154,Z3800,Z154,Z154⟩,⟨Z1273,(R (R Z5248 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2153,(R (R Z6468 u40 40) u104 104),Z2153,Z2153⟩,⟨(R u113 Z2946 113),(R Z7626 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z354,(R (R Z4202 u20 20) u84 84),Z354,Z354⟩,⟨Z1492,Z5545,Z1492,Z1492⟩,⟨Z2367,(R (R Z6647 u40 40) u104 104),Z2367,Z2367⟩,⟨(R u127 Z3166 127),(R Z7754 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,Z4628,Z691,Z691⟩,⟨Z1787,Z5782,Z1787,Z1787⟩,⟨Z2541,(R Z6991 u94 94),Z2541,Z2541⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z941 u20 20),(R (R Z5072 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1934,Z6088,Z1934,Z1934⟩,⟨Z2750,(R (R Z7283 u82 82) u108 108),Z2750,Z2750⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1059 86),Z5147,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z1973 u104 104),(R Z6204 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u86 Z2797 86),(R (R Z7381 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u74 Z1317 74),(R (R Z5274 u20 20) u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2247,Z6539,Z2247,Z2247⟩,⟨(R u124 Z3002 124),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4356,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5589,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6786 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,(R (R Z7797 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z745 79),Z4754,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1822,(R Z5838 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2596 49),(R (R Z7019 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1158 88),Z5189,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,Z6256,Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R Z7578 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4014,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1388,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1388,Z1388⟩,⟨Z2328,(R (R Z6576 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u127 Z3063 127),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4478,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1655 u94 94),Z5704,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6856 u40 40) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3250 127),(R (R (R Z7824 u40 40) u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4817,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1867 u104 104),Z5978,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2668 u60 60),(R (R Z7222 u82 82) u108 108),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1242,(R (R Z5230 u20 20) u84 84),Z1242,Z1242⟩,⟨(R Z2133 u106 106),Z6411,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2900 88),(R (R Z7605 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4163 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u124 (R u76 Z1436 76) 124),Z5526,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨Z2355,(R (R Z6632 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3127 63),Z7740,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4554,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1750,Z5751,Z1750,Z1750⟩,⟨(R u113 Z2528 113),(R Z6921 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5058 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z6022,Z1911,Z1911⟩,⟨(R u49 Z2713 49),(R Z7255 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3582⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3814,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1283,(R (R Z5255 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2189,(R Z6498 u94 94),Z2189,Z2189⟩,⟨(R u113 Z2955 113),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4211 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1497 u94 94),Z5551,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2372,(R (R Z6652 u40 40) u104 104),Z2372,Z2372⟩,⟨Z3184,(R Z7759 u108 108),Z3184,Z3184⟩⟩,⟨⟨Z695,(R Z4656 u106 106),Z695,Z695⟩,⟨Z1796,(R Z5796 u106 106),Z1796,Z1796⟩,⟨(R u49 Z2545 49),Z6995,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3324⟩,⟨⟨(R Z964 u84 84),Z5106,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1944,(R Z6172 u82 82),Z1944,Z1944⟩,⟨Z2764,(R Z7290 u82 82),Z2764,Z2764⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,Z5156,Z1075,Z1075⟩,⟨Z1977,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1977,Z1977⟩,⟨Z2806,(R (R (R Z7437 u40 40) u94 94) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z5279 u20 20) u84 84),Z1341,Z1341⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z6543 u40 40) u104 104),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z3016 u106 106),(R Z7694 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R Z4396 u106 106),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5637 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6813 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3225 u94 94),(R (R Z7801 u40 40) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4765,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1832,(R Z5846 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2610 49),Z7025,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1165 88),(R (R Z5213 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2087,Z6272,Z2087,Z2087⟩,⟨Z2859,(R Z7584 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u86 Z283 86),Z4034,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1393,(R (R Z5302 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2342,Z6588,Z2342,Z2342⟩,⟨(R u124 Z3108 124),(R Z7722 u94 94),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4494,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5716,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),(R (R Z6865 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R Z7828 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4848,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5991,Z1871,Z1871⟩,⟨(R (R Z2672 u20 20) u60 60),(R (R (R Z7231 u40 40) u82 82) u104 104),(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1257,(R (R Z5236 u20 20) u84 84),Z1257,Z1257⟩,⟨Z2138,(R (R Z6422 u40 40) u104 104),Z2138,Z2138⟩,⟨(R u49 Z2914 49),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4174,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1456,Z5533,Z1456,Z1456⟩,⟨Z2359,(R (R Z6638 u40 40) u104 104),Z2359,Z2359⟩,⟨(R u127 Z3151 127),Z7744,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4572,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1761,Z5758,Z1761,Z1761⟩,⟨(R u113 Z2532 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z5063 u20 20) u84 84),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1922,Z6052,Z1922,Z1922⟩,⟨(R u113 Z2731 113),(R Z7262 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3826,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1288,(R (R Z5260 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2212,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2212,Z2212⟩,⟨Z2965,(R (R Z7645 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4222 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1504,Z5555,Z1504,Z1504⟩,⟨Z2382,(R Z6684 u108 108),Z2382,Z2382⟩,⟨Z3192,Z7765,Z3192,Z3192⟩⟩,⟨⟨(R u74 Z708 74),(R Z4672 u106 106),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1800,(R Z5801 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2549 49),Z7000,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3328⟩,⟨⟨Z969,(R Z5120 u106 106),Z969,Z969⟩,⟨Z1955,(R Z6183 u82 82),Z1955,Z1955⟩,⟨(R Z2777 u22 22),Z7330,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),Z5135,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1960,(R (R Z6192 u82 82) u94 94),Z1960,Z1960⟩,⟨Z2787,(R Z7351 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),Z3842,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1295,(R (R Z5265 u20 20) u84 84),Z1295,Z1295⟩,⟨(R Z2236 u108 108),(R Z6518 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2986 u60 60),(R (R Z7671 u40 40) u104 104),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4238 u20 20) u84 84),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1513,(R Z5568 u106 106),Z1513,Z1513⟩,⟨Z2390,(R (R Z6724 u40 40) u104 104),Z2390,Z2390⟩,⟨Z3199,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z726 15),Z4692,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1813,Z5813,Z1813,Z1813⟩,⟨(R u113 Z2570 113),Z7010,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5165 u106 106),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2015,(R Z6218 u82 82),Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R (R Z7472 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z251,Z3885,Z251,Z251⟩,⟨Z1356,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1356,Z1356⟩,⟨Z2300,(R Z6552 u108 108),Z2300,Z2300⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7706 u94 94),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4410,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1627 u24 24),Z5660,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2467,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2467,Z2467⟩,⟨(R u63 Z3232 63),(R Z7810 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4775 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1844 u40 40),Z5863,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2632 113),Z7032,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3749,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5223 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2109,Z6311,Z2109,Z2109⟩,⟨(R (R Z2883 u24 24) u40 40),Z7591,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z290 86),Z4142,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u60 60),(R (R Z5311 u20 20) u84 84),(R (R (R Z1420 u12 12) u20 20) u60 60),(R (R (R Z1420 u12 12) u20 20) u60 60)⟩,⟨Z2348,(R (R Z6604 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u124 Z3119 124),(R Z7727 u94 94),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4518,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1712,Z5724,Z1712,Z1712⟩,⟨(R u49 Z2515 49),Z6873,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z7836 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4869 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1896,(R (R Z6002 u40 40) u104 104),Z1896,Z1896⟩,⟨(R u124 Z2687 124),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u124 Z2687 124),(R u124 Z2687 124)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1265,(R (R Z5243 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2147,Z6438,Z2147,Z2147⟩,⟨(R u49 Z2932 49),(R Z7618 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4197 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,Z5542,Z1471,Z1471⟩,⟨Z2364,(R (R Z6644 u40 40) u104 104),Z2364,Z2364⟩,⟨(R u127 Z3163 127),(R (R Z7751 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,Z4606,Z671,Z671⟩,⟨Z1773,Z5774,Z1773,Z1773⟩,⟨(R u113 Z2537 113),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z917,(R (R Z5068 u20 20) u84 84),Z917,Z917⟩,⟨Z1931,(R (R Z6076 u40 40) u104 104),Z1931,Z1931⟩,⟨(R u113 Z2743 113),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1053 86),Z5143,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1970,(R Z6199 u82 82),Z1970,Z1970⟩,⟨(R u86 Z2794 86),(R (R Z7377 u40 40) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1303,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1303,Z1303⟩,⟨Z2241,(R Z6532 u94 94),Z2241,Z2241⟩,⟨(R u124 Z2992 124),(R Z7681 u108 108),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4250 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1524 u22 22),Z5577,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2397 u106 106),(R (R (R Z6757 u40 40) u82 82) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3209,(R (R Z7781 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z742 79),Z4712,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1818,(R Z5819 u106 106),Z1818,Z1818⟩,⟨(R Z2593 u82 82),(R (R Z7016 u40 40) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),(R Z5177 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),Z6244,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2841 127),Z7568,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3978,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1375,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1375,Z1375⟩,⟨Z2319,Z6568,Z2319,Z2319⟩,⟨(R u127 Z3057 127),(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4456,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1631 u24 24),(R Z5688 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2478 u40 40),(R (R Z6841 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),(R (R Z7820 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4781 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1860,(R Z5964 u82 82),Z1860,Z1860⟩,⟨(R u113 Z2636 113),(R Z7215 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,(R (R Z5227 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2128,Z6404,Z2128,Z2128⟩,⟨(R u88 Z2889 88),(R (R Z7598 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z300,Z4158,Z300,Z300⟩,⟨(R u124 Z1427 124),Z5522,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2352,Z6618,Z2352,Z2352⟩,⟨(R u124 (R Z3123 u108 108) 124),Z7733,(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4538,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1735,(R Z5737 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2525 113),(R Z6907 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4885 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1901,(R Z6011 u108 108),Z1901,Z1901⟩,⟨(R u49 Z2705 49),(R (R Z7247 u82 82) u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3810,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1277,(R (R Z5249 u20 20) u84 84),Z1277,Z1277⟩,⟨(R Z2158 u10 10),Z6492,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2947 113),Z7629,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z364,(R (R Z4206 u20 20) u84 84),Z364,Z364⟩,⟨(R Z1494 u94 94),Z5547,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2368,(R (R Z6648 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3175,Z7755,Z3175,Z3175⟩⟩,⟨⟨(R Z692 u10 10),Z4636,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1788,Z5785,Z1788,Z1788⟩,⟨(R u49 Z2542 49),Z6992,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3317⟩,⟨⟨Z960,Z5103,Z960,Z960⟩,⟨Z1941,Z6090,Z1941,Z1941⟩,⟨Z2753,(R (R Z7284 u82 82) u108 108),Z2753,Z2753⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1063,Z5148,Z1063,Z1063⟩,⟨(R Z1974 u104 104),(R (R (R Z6205 u40 40) u82 82) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u86 Z2798 86),(R (R Z7382 u40 40) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u74 Z1324 74),(R (R Z5276 u20 20) u84 84),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2253,Z6540,Z2253,Z2253⟩,⟨(R u124 Z3004 124),(R Z7691 u94 94),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4388,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6789,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3217,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z746 79),Z4756,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1826,(R Z5839 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2597 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1159 88),Z5191,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨(R u127 Z2850 127),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,(R Z4024 u106 106),Z275,Z275⟩,⟨Z1389,(R (R Z5298 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2329,Z6580,Z2329,Z2329⟩,⟨(R u124 Z3099 124),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4482,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5706,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2503 u108 108),Z6859,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3251 127),(R (R (R Z7825 u40 40) u104 104) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4819 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1868 u108 108),Z5980,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2669 u20 20) u60 60),(R Z7223 u82 82),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1251,(R (R Z5231 u20 20) u84 84),Z1251,Z1251⟩,⟨(R Z2134 u106 106),Z6412,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2903 88),Z7606,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4164 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z5528,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨Z2356,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2356,Z2356⟩,⟨(R u63 Z3128 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4560,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1751,Z5753,Z1751,Z1751⟩,⟨(R u113 Z2529 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5059 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1918,Z6026,Z1918,Z1918⟩,⟨(R u49 Z2718 49),(R Z7256 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3816,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1285,(R (R Z5257 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2191,(R Z6500 u94 94),Z2191,Z2191⟩,⟨(R u113 Z2956 113),(R (R Z7638 u94 94) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4212 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1499,(R Z5552 u106 106),Z1499,Z1499⟩,⟨Z2376,(R Z6656 u108 108),Z2376,Z2376⟩,⟨Z3186,(R Z7761 u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u74 Z702 74),(R Z4658 u106 106),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1797,(R Z5797 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2546 49),(R Z6996 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3325⟩,⟨⟨(R Z965 u84 84),(R Z5108 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1945 u40 40),(R Z6175 u82 82),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2767,Z7322,Z2767,Z2767⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5158 u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1998 u40 40),(R Z6210 u82 82),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2808 63),(R (R Z7446 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R (R Z5280 u20 20) u84 84),Z1343,Z1343⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6544 u40 40) u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u63 Z3031 63),(R Z7696 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4400,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5653,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6814,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3226 u94 94),(R (R Z7802 u40 40) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4767,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1833,(R Z5847 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2621 113),Z7026,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3739,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1181,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1181,Z1181⟩,⟨Z2104,(R Z6276 u108 108),Z2104,Z2104⟩,⟨Z2860,(R Z7586 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u86 Z285 86),Z4036,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1394,(R (R Z5303 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2343,Z6590,Z2343,Z2343⟩,⟨(R u124 Z3110 124),(R (R Z7723 u94 94) u108 108),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4498,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5718 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),(R (R Z6866 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R (R Z7829 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4852 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1873,Z5992,Z1873,Z1873⟩,⟨(R (R Z2673 u20 20) u60 60),(R (R Z7233 u82 82) u108 108),(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1259,(R (R Z5237 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2139,(R (R Z6423 u40 40) u104 104),Z2139,Z2139⟩,⟨(R u49 Z2920 49),(R (R Z7614 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4176,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1464,(R Z5535 u106 106),Z1464,Z1464⟩,⟨Z2360,(R (R Z6639 u40 40) u104 104),Z2360,Z2360⟩,⟨(R u127 Z3152 127),Z7746,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4576,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1762 u106 106),Z5760,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2533 113),(R Z6966 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R Z5064 u20 20) u84 84),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1923,Z6064,Z1923,Z1923⟩,⟨(R u113 Z2732 113),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3829,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1289,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1289,Z1289⟩,⟨Z2214,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2214,Z2214⟩,⟨Z2972,(R Z7662 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1506,Z5556,Z1506,Z1506⟩,⟨Z2383,(R Z6688 u108 108),Z2383,Z2383⟩,⟨Z3194,Z7766,Z3194,Z3194⟩⟩,⟨⟨(R u74 Z710 74),Z4676,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1801,Z5803,Z1801,Z1801⟩,⟨(R u49 Z2550 49),Z7001,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3352⟩,⟨⟨Z1023,Z5127,Z1023,Z1023⟩,⟨Z1956,(R Z6184 u82 82),Z1956,Z1956⟩,⟨(R Z2778 u22 22),(R Z7343 u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27293 ok27293)
