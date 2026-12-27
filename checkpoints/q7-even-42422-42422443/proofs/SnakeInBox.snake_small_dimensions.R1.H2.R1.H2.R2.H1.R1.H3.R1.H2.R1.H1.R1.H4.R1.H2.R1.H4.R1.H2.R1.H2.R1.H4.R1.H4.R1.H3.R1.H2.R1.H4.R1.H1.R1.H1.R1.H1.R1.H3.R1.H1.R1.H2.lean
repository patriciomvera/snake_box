import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s25269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228021) (lf 57349) (lf 57349)) (node (lf 2214830097) (lf 138546787123240) (lf 2214830097) (lf 2214830097)) (node (lf 7047012421) (lf 846753699786227720) (lf 7047012421) (lf 7047012421)) (node (lf 15772246187) (lf 891802892078989348) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 1597504) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 990893079265738760) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17181884600) (lf 846774592386596914) (lf 17181884600) (lf 17181884600))) (node (node (lf 12013756563) (lf 9664200720) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299813) (lf 107764957872136) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 738667312487628812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 945859281344397372) (lf 3162371) (lf 3162371))) (node (node (lf 10537361547) (lf 8855364980474223640600) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109979) (lf 882810541734133802) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 801722105317441556) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 127550328864848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 100067235512366) (lf 303139) (lf 303139)) (node (lf 7047094281) (lf 81369229328392) (lf 7047094281) (lf 7047094281)) (node (lf 16175194347) (lf 6936741474914936373286) (lf 16175194347) (lf 16175194347))) (node (node (lf 112709673787531) (lf 1008913530995081268) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567594819598) (lf 8265069185507607035956) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192783) (lf 945863679390810120) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846119099) (lf 990889780731052082) (lf 16846119099) (lf 16846119099))) (node (node (lf 86321931657349) (lf 8043708236831480463376) (lf 86321931657349) (lf 86321931657349)) (node (lf 846776247694688404) (lf 882810539720867852) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 51133398229021) (lf 846753703007846412) (lf 51133398229021) (lf 51133398229021)) (node (lf 3522833) (lf 7748542345840383574084) (lf 3522833) (lf 3522833))) (node (node (lf 85837127537679366701088780) (lf 10469507100) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 105015977574460) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 8560199058696801173524) (lf 1990891) (lf 1990891)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 981891931351760920) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 117659958689846) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058123378647646346) (lf 90167738400776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194345) (lf 882796792335859750) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301739535) (lf 1080976071694614604) (lf 5301739535) (lf 5301739535)) (node (lf 32439284441139) (lf 1135030259721961536) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668770955282) (lf 115454224498696) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 140754468700348) (lf 882806689282687032) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 10268893319) (lf 7895909108658213191704) (lf 10268893319) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 105013293285396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 909804098328018956) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522847) (lf 1044942872938086468) (lf 3522847) (lf 3522847))) (node (node (lf 121508719763613) (lf 918820090991345692) (lf 121508719763613) (lf 121508719763613)) (node (lf 516143) (lf 111057050402890) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 747687704002871332) (lf 6778560549) (lf 6778560549)) (lf 3359067))) (node (node (node (lf 891803995751956615) (lf 1335336) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 819750800901554310) (lf 113263388508236) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625501773) (lf 1044928579017981960) (lf 59929625501773) (lf 59929625501773)) (node (lf 1675403390463279156) (lf 828755795830571050) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10035389081661512728584) (lf 7526956208386795044880) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33538930286643) (lf 8855446074954330406990) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215052822) (lf 127550597431304) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023615) (lf 7453367414664683094076) (lf 2023615) (lf 2023615))) (node (node (lf 84628054252196339615170568) (lf 123155503644696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717040857240) (lf 990896932388569124) (lf 101717040857240) (lf 101717040857240)) (node (lf 1843423) (lf 738671708655091732) (lf 1843423) (lf 1843423)) (node (lf 3408175) (lf 1044943972986585158) (lf 3408175) (lf 3408175))) (node (node (lf 86441664369572614215221262) (lf 13825065000) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 127556167467096) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 6936804524210208047140) (lf 16577781927) (lf 16577781927)) (lf 3539297)))) (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 4362346521) (lf 1008918473160097832) (lf 4362346521) (lf 4362346521)) (node (lf 5436399625) (lf 76971182751752) (lf 5436399625) (lf 5436399625)) (node (lf 110016824881924623630630988) (lf 945846087204864036) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476885643) (lf 14362894422) (lf 11476885643) (lf 11476885643)) (node (lf 10994736881380117200906) (lf 9297969756748374245422) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 891816085010481160) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056315) (lf 7748515314347014651954) (lf 2056315) (lf 2056315))) (node (node (lf 29139004497941) (lf 131951059927056) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 6375997448) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003542139083) (lf 747674511742386188) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293443) (lf 103361341423676) (lf 3293443) (lf 3293443))) (node (node (lf 12550627467) (lf 8855446045267516456984) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 860290894866645042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 828743703081713684) (lf 942187) (lf 942187)) (node (lf 3473729) (lf 120953527566416) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 1008895936393117712) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 123156980039726) (lf 1351843) (lf 1351843)) (node (lf 50033081294923) (lf 81371108376584) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 7231925408891845099558) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479126669) (lf 963877534855512118) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745419407) (lf 918834384642506806) (lf 11745419407) (lf 11745419407)) (node (lf 7583965261) (lf 107759387836424) (lf 7583965261) (lf 7583965261)) (node (lf 68727329366077) (lf 1044932977064869938) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268876933) (lf 8043744265628499492880) (lf 10268876933) (lf 10268876933)) (node (lf 30239992635415) (lf 105012756414476) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 7748515293456293724172) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293461) (lf 945863679390908484) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736230924) (lf 119857237147676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021045) (lf 909834889686761540) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990819) (lf 1044916484390387732) (lf 1990819) (lf 1990819)) (lf 3359055))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 12482773050) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140427) (lf 882796790993436680) (lf 51132727140427) (lf 51132727140427)) (node (lf 7852679251) (lf 891803991053746214) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 1008919579315667022) (lf 9731956871) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 8043744298613848326220) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16309248211) (lf 7248412680) (lf 16309248211) (lf 16309248211)) (node (lf 974959) (lf 909828285704781880) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 10200875032) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558569) (lf 105013293514772) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218701) (lf 1044912086343876620) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260709) (lf 909835983628353606) (lf 3260709) (lf 3260709))) (node (node (lf 121508719730829) (lf 8265069172313467502620) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806208975238779568160) (lf 12818514000) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 127558718357668) (lf 6567806592340562624548) (lf 127558718357668) (lf 127558718357668)) (lf 3178845))) (node (node (node (lf 1140924421) (lf 113260637044776) (lf 1140924421) (lf 1140924421)) (node (lf 8486322024707295297670) (lf 131955086458956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 882803388063301640) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986667575) (lf 8560172049193664806954) (lf 7986667575) (lf 7986667575))) (node (node (lf 87970662170764) (lf 7600761199080276983824) (lf 87970662170764) (lf 87970662170764)) (node (lf 33538661834773) (lf 9298140915524447191126) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951430) (lf 6567707499954620760076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658067569) (lf 8117450201319434911804) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715631349909) (lf 7527082313574408159256) (lf 101715631349909) (lf 101715631349909)) (node (lf 32439015923739) (lf 860285396503117862) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 6567806583544469602324) (lf 1843297) (lf 1843297)) (node (lf 3277107) (lf 111058459689034) (lf 3277107) (lf 3277107))) (node (node (lf 1564833) (lf 16107044904) (lf 1564833) (lf 1564833)) (node (lf 15369543813) (lf 7248535640) (lf 15369543813) (lf 15369543813)) (node (lf 7584161833) (lf 828752499174735908) (lf 7584161833) (lf 7584161833)) (lf 3342691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 1080977167783411752) (lf 6510092321) (lf 6510092321)) (node (lf 5973352517) (lf 1044912086343319560) (lf 5973352517) (lf 5973352517)) (node (lf 13429788191944845590604) (lf 90167201890340) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155085) (lf 16107462768) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422562) (lf 837768491032854580) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998018190) (lf 103359999082504) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980599027) (lf 882803391284674610) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931262867980292) (lf 927820693310537744) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 14965997576) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675162) (lf 828739302619283468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 103361878360124) (lf 3178765) (lf 3178765))) (node (node (lf 33537051025429) (lf 85766202261532) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026805) (lf 105015306551346) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 846758101591228436) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 7785513040) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 13087473688) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 99740291233316286277107722) (lf 846766893925957640) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 828753596270444582) (lf 16040714415) (lf 16040714415))) (node (node (lf 918813498284261508) (lf 963877535123947578) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174669969) (lf 927853678659469376) (lf 16174669969) (lf 16174669969)) (node (lf 62127843418129) (lf 108857557303304) (lf 62127843418129) (lf 62127843418129)) (node (lf 114852675792889672121417788) (lf 7305757431078695960632) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12147990677) (lf 8265123208911926280208) (lf 12147990677) (lf 12147990677)) (node (lf 101717107957911) (lf 860278798225293332) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441746460) (lf 882782500026875916) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3473689) (lf 107759387934788) (lf 3473689) (lf 3473689))) (node (node (lf 103914386186381) (lf 6715425576528734748700) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150198964) (lf 107764958036036) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852597349) (lf 81371108933652) (lf 7852597349) (lf 7852597349)) (lf 3490127))) (node (node (node (lf 1105927) (lf 89620667170844) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 138550948364346) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710789) (lf 990883183660941320) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880243) (lf 1044926379995037734) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 1080981571400237142) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 8265123241897275113548) (lf 102816619585683) (lf 102816619585683)) (node (lf 14161584277) (lf 115456506216456) (lf 14161584277) (lf 14161584277)) (node (lf 2105583) (lf 101162318168120) (lf 2105583) (lf 2105583))) (node (node (lf 1253401) (lf 1134990677302902808) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 860288694903832612) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353181) (lf 76973062422540) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 1044943972181082182) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939724) (lf 8855446047466539712540) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705568800) (lf 127550328922192) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 6789203550022498926628) (lf 6912794663) (lf 6912794663)) (lf 3342685))) (node (node (node (lf 2751668233) (lf 11678277678) (lf 2751668233) (lf 2751668233)) (node (lf 31338833174537) (lf 138552290541646) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793849541) (lf 1044932977064558600) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023607) (lf 1044928579018293290) (lf 2023607) (lf 2023607))) (node (node (lf 3422740499) (lf 810727101253877776) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412501) (lf 9298240000213807661152) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288983) (lf 666609717912698892) (lf 6510288983) (lf 6510288983)) (node (lf 8657969217) (lf 7453376421863937851452) (lf 8657969217) (lf 8657969217))) (node (node (lf 101165338640532) (lf 837753097870065688) (lf 101165338640532) (lf 101165338640532)) (node (lf 103916399648939) (lf 909832139229970470) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095471648) (lf 7748398204264028389396) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424567) (lf 8560280153176907939914) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 1135006070465789992) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 120959097798748) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 846766895805202468) (lf 1925227) (lf 1925227)) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 10805780625) (lf 1080987063388209192) (lf 10805780625) (lf 10805780625)) (node (lf 5973254153) (lf 801722100888010760) (lf 5973254153) (lf 5973254153)) (node (lf 7584211047) (lf 8560280132286187012132) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797112474236461066) (lf 878304193998700596) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1433647) (lf 1008905279020466228) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 103361878130696) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315739) (lf 8560181060790966075442) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876947) (lf 8043699229632225706000) (lf 10268876947) (lf 10268876947)) (node (lf 103915996881045) (lf 860268902083624972) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332555817037) (lf 7453331359479384997900) (lf 53332555817037) (lf 53332555817037)) (node (lf 3375377) (lf 891820484265033796) (lf 3375377) (lf 3375377))) (node (node (lf 51129237020685) (lf 95667980976156) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860085) (lf 105015709204536) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 8560172037099036901396) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 7785513048) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 918841536568459288) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 138550545711156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 113813212455051) (lf 90165859352584) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577312605488510992464) (lf 8117414160427787976742) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 981896879892283468) (lf 1171471) (lf 1171471)) (node (lf 16107552912) (lf 1008919572671742016) (lf 16107552912) (lf 16107552912)) (node (lf 62128917192721) (lf 108859436351496) (lf 62128917192721) (lf 62128917192721)) (node (lf 140754468946108) (lf 7305793459875714990136) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 3691192343) (lf 85772107743256) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 882810540257738772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853197) (lf 891789699281633292) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 107759388000324) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638229) (lf 9297969746852769595420) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 107764958265412) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 6272640672762163413028) (lf 7315693637) (lf 7315693637)) (lf 3293523))) (node (node (node (lf 13355835527) (lf 1008913529384468508) (lf 13355835527) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 14630469696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710733) (lf 909820588183601160) (lf 59928551710733) (lf 59928551710733)) (node (lf 1126035163082014898) (lf 91267250454566) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1187857) (lf 1135026965952036954) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 8265105228598277226574) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14094467220) (lf 7785349128) (lf 14094467220) (lf 14094467220)) (node (lf 2056431) (lf 101162318233656) (lf 2056431) (lf 2056431))) (node (node (lf 48932092846101) (lf 10201071640) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107974297) (lf 105014366961700) (lf 101717107974297) (lf 101717107974297)) (node (lf 794719) (lf 6567779561946705330196) (lf 794719) (lf 794719)) (node (lf 3195179) (lf 1044943972181147718) (lf 3195179) (lf 3195179))) (node (node (lf 270359) (lf 12214255656) (lf 270359) (lf 270359)) (node (lf 680003) (lf 115461539430482) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 801730898994544676) (lf 15638257831) (lf 15638257831)) (lf 3440993))) (node (node (node (lf 5033271307) (lf 12215148598) (lf 5033271307) (lf 5033271307)) (node (lf 57727112224777) (lf 123159932829786) (lf 57727112224777) (lf 57727112224777)) (node (lf 120960038027460) (lf 882806686598234120) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577798329) (lf 828760193877082162) (lf 16577798329) (lf 16577798329))) (node (node (lf 12013707411) (lf 1080943082922639376) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 105014366601224) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 6936714439023520940044) (lf 1794139) (lf 1794139)) (node (lf 17249050849) (lf 909830484191166524) (lf 17249050849) (lf 17249050849))) (node (node (lf 3959660571) (lf 1134990677303099416) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 990896932522786854) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564941984) (lf 7231925398996240449556) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359035) (lf 990907372917112912) (lf 3359035) (lf 3359035))) (node (node (lf 1564815) (lf 112155286831144) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 738667307118723080) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 882795692824231972) (lf 16040943819) (lf 16040943819)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 4362346525) (lf 927853678659469352) (lf 4362346525) (lf 4362346525)) (node (lf 4765294601) (lf 882782497342062600) (lf 4765294601) (lf 4765294601)) (node (lf 1126030764498567338) (lf 8560181053094384680996) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10403029131) (lf 13691543628) (lf 10403029131) (lf 10403029131)) (node (lf 58827831894059) (lf 138554572243056) (lf 58827831894059) (lf 58827831894059)) (node (lf 100949364644900102929465358) (lf 101162317971464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16510681272) (lf 846774594265645106) (lf 16510681272) (lf 16510681272))) (node (node (lf 14161240211) (lf 112159850332176) (lf 14161240211) (lf 14161240211)) (node (lf 64325524299797) (lf 107758515421192) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 6567788564747913576460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 103359999246396) (lf 3187075) (lf 3187075))) (node (node (lf 12550643867) (lf 9298122867041077215256) (lf 12550643867) (lf 12550643867)) (node (lf 138001260044443) (lf 93464864358442) (lf 138001260044443) (lf 138001260044443)) (node (lf 827459) (lf 6936804515414115024916) (lf 827459) (lf 827459)) (node (lf 3375425) (lf 7248478288) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 927831143100301328) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 102266258800686) (lf 319523) (lf 319523)) (node (lf 7047159817) (lf 81369766199304) (lf 7047159817) (lf 7047159817)) (node (lf 16175194343) (lf 765703201487142950) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479093899) (lf 1135006070465912884) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452199) (lf 8855364995867386429492) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412305) (lf 107758045659144) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298289549712696230074) (lf 1044932977064804402) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339658901) (lf 8265069165716397735952) (lf 99516339658901) (lf 99516339658901)) (node (lf 846777897163456660) (lf 105012756348940) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 68725718605853) (lf 7305793435686459179020) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178773) (lf 8560199085085080240196) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280084) (lf 112160655638556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 103360469008444) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 909808495837659156) (lf 1925315) (lf 1925315)) (lf 3260747))) (node (node (node (lf 4630814725) (lf 1008895936929988632) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682161262724) (lf 123157516910646) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058124478159274122) (lf 765703198936973320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 8560172046994641551398) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154239499) (lf 1135019269370642508) (lf 3154239499) (lf 3154239499)) (node (lf 32439284424723) (lf 8043708269816829296716) (lf 32439284424723) (lf 32439284424723)) (node (lf 14698602707) (lf 5906235400) (lf 14698602707) (lf 14698602707)) (node (lf 1056887) (lf 891813886658396216) (lf 1056887) (lf 1056887))) (node (node (lf 12282175639) (lf 8043483061248158040088) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 81370236518420) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 945832893065330700) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 1044942873474957380) (lf 3178789) (lf 3178789))) (node (node (lf 103914386137229) (lf 1008892084880932892) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564859) (lf 111063492919370) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 8117315080136474017828) (lf 15638241477) (lf 15638241477)) (lf 3391835))) (node (node (node (lf 22541666164743) (lf 548904) (lf 22541666164743) (lf 22541666164743)) (node (lf 1035927981531652258) (lf 117661435084876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132727140365) (lf 93465736462344) (lf 51132727140365) (lf 51132727140365)) (node (lf 13724936101522781798452) (lf 7453367404769078444074) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035389081661512712200) (lf 85771570872336) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339638579237) (lf 9298167932724164952142) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 127551134302216) (lf 135804116164807) (lf 135804116164807)) (node (lf 1958111) (lf 882808886426894396) (lf 1958111) (lf 1958111))) (node (node (lf 84628054252200188107210760) (lf 131951596797976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 105014367191076) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 738671710534139924) (lf 1827035) (lf 1827035)) (node (lf 3506479) (lf 111056580640842) (lf 3506479) (lf 3506479))) (node (node (lf 1319067) (lf 14362001448) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 127550328922200) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 7231952429390097743908) (lf 15503777959) (lf 15503777959)) (lf 3162467)))) (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 6509830169) (lf 1080976068271767592) (lf 6509830169) (lf 6509830169)) (node (lf 7047159879) (lf 945832893064773640) (lf 7047159879) (lf 7047159879)) (node (lf 13429788193594314408036) (lf 90165859713060) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 14631067738) (lf 13624369291) (lf 13624369291)) (node (lf 102816082649227) (lf 6863008549512073887796) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998051014) (lf 909830483788398600) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615707) (lf 882803389405626418) (lf 8389615707) (lf 8389615707))) (node (node (lf 83417800140907063963435012) (lf 138548129792016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 14965932040) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 765688907835981836) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 103361878294588) (lf 3318163) (lf 3318163))) (node (node (lf 14698373275) (lf 9298167903037351002136) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 882810542271004722) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876611) (lf 7231970434992514236436) (lf 876611) (lf 876611)) (node (lf 3506497) (lf 120954064437328) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 878287699444989976) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 100067638165556) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855918146) (lf 81371645247496) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943791) (lf 801731998506172454) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093893) (lf 981891933365026870) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 8265060179407863906358) (lf 16040452263) (lf 16040452263)) (node (lf 5436448785) (lf 107759924707336) (lf 5436448785) (lf 5436448785)) (node (lf 68727329235005) (lf 97863783350322) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12147957909) (lf 8265105194513416765456) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 105012756578316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718491165) (lf 882782498684698636) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326229) (lf 107758045757508) (lf 3326229) (lf 3326229))) (node (node (lf 86322065875085) (lf 123155772080156) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 107757508788287) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 81371108868116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408207))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (node (lf 25841275035655) (lf 112162668904506) (lf 25841275035655) (lf 25841275035655)) (node (lf 59928820162635) (lf 891803990382395400) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852679219) (lf 909818389563260966) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 981902379597906006) (lf 11745239183) (lf 11745239183)) (node (lf 102816619602099) (lf 8265105227498765598796) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 7785283592) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 115457138689183988937637950) (lf 101160975990840) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 810731499300388888) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 860278799299035172) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218653) (lf 76973062357004) (lf 139103322218653) (lf 139103322218653)) (node (lf 3309861) (lf 945864778902536262) (lf 3309861) (lf 3309861))) (node (node (lf 6936696433977169445004) (lf 8855364982673246896156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601592) (lf 6376063056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 765702101975515172) (lf 1892455) (lf 1892455)) (lf 3244381))) (node (node (node (lf 22541666230281) (lf 117658683621416) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 138552156323916) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 891810587452260360) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023667) (lf 882798992701292586) (lf 2023667) (lf 2023667))) (node (node (lf 1204243) (lf 7895909104260166680592) (lf 1204243) (lf 1204243)) (node (lf 64325524299827) (lf 8855446079352376918102) (lf 64325524299827) (lf 64325524299827)) (node (lf 999917328870719638) (lf 7231790286609372577804) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658067553) (lf 8560172059089269456956) (lf 8658067553) (lf 8658067553))) (node (node (lf 828750302635278484) (lf 8264952076524132401176) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 67623924949035) (lf 860288695038050342) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555800657) (lf 7231889370199221420052) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309875) (lf 8560235117180634153034) (lf 3309875) (lf 3309875))) (node (node (lf 1269911) (lf 16912449576) (lf 1269911) (lf 1269911)) (node (lf 1026932878448541828) (lf 12818743384) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145191) (lf 7231970443788607258660) (lf 16175145191) (lf 16175145191)) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 10805813401) (lf 1135024762163740712) (lf 10805813401) (lf 10805813401)) (node (lf 7047094341) (lf 76973061799944) (lf 7047094341) (lf 7047094341)) (node (lf 13429788193594314358860) (lf 90167738761252) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 42333143965709) (lf 16912769148) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053937981793255562) (lf 8264979113515059462196) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 990895278289027080) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599019) (lf 7453376416366379712562) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836931263069331460) (lf 1008885487811166224) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916265447589) (lf 127550328922120) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029609626) (lf 828739303156154380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 1044938474891575356) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477269) (lf 981870486713860124) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026781) (lf 105015306715186) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 7453367392674450538516) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 115456506265682) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 878297595049787416) (lf 1409359877) (lf 1409359877)) (node (lf 10773132748219717271556) (lf 113261777895476) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99740291233317385788735498) (lf 882795691481792520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 828753596807315494) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379338) (lf 1135009371618508858) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1425552) (lf 1008918473160097856) (lf 1425552) (lf 1425552)) (node (lf 7584096337) (lf 990900775847247880) (lf 7584096337) (lf 7584096337)) (node (lf 139105067049149) (lf 846777890384609336) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12147925125) (lf 8855419019271705673744) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669491) (lf 860280997248581652) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 882782500563746828) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 107759924805700) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230797) (lf 6862999529118679597084) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135011022429913244) (lf 107758515585092) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047258181) (lf 81371645804564) (lf 7047258181) (lf 7047258181)) (lf 3162451))) (node (node (node (lf 2617319431) (lf 918841536836894748) (lf 2617319431) (lf 2617319431)) (node (lf 56628003266567) (lf 13690830912) (lf 56628003266567) (lf 56628003266567)) (node (lf 42336231399437) (lf 91266713174024) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315731) (lf 91266713518118) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 1135024766928781398) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 8855419052257054507084) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832672917) (lf 120952453791752) (lf 14832672917) (lf 14832672917)) (node (lf 2105567) (lf 101162855039032) (lf 2105567) (lf 2105567))) (node (node (lf 31337759301641) (lf 98966247473176) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638497305) (lf 860290893927120932) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053652125) (lf 990868891083964428) (lf 139103053652125) (lf 139103053652125)) (node (lf 3424553) (lf 108858899562566) (lf 3424553) (lf 3424553))) (node (node (lf 8117414155484147122316) (lf 9298167905236374257692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 7248535632) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 6936777502612443775012) (lf 16040927463) (lf 16040927463)) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 11677491246) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 123159664394326) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 97863783038984) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880279) (lf 6936804531906789441586) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 918813493921382416) (lf 5570453523) (lf 5570453523)) (node (lf 33538930286629) (lf 107764958093380) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348761) (lf 6125057699778824273932) (lf 53332287348761) (lf 53332287348761)) (node (lf 8657838145) (lf 891816085681651772) (lf 8657838145) (lf 8657838145))) (node (node (lf 101165808427158) (lf 9297996766251510611992) (lf 101165808427158) (lf 101165808427158)) (node (lf 103916399648923) (lf 105014501179430) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471083827036192) (lf 8117333085738890510356) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3506487) (lf 1044946172009840714) (lf 3506487) (lf 3506487))) (node (node (lf 1237135) (lf 918834384642424872) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 127556167565416) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 8560136017098110894116) (lf 7315742795) (lf 7315742795)) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 15100813465) (lf 1135030259721961512) (lf 15100813465) (lf 15100813465)) (node (lf 7046995977) (lf 846758097832804360) (lf 7046995977) (lf 7046995977)) (node (lf 7584211023) (lf 1044925280752042020) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797112474035109892) (lf 927840490224205876) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 25841409253391) (lf 1135006070465888308) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223439) (lf 891820483057057800) (lf 6510223439) (lf 6510223439)) (node (lf 16846315707) (lf 891810590539431986) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626131) (lf 8265060158517142978576) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163571364) (lf 860277698176778252) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725987057755) (lf 846753701128798220) (lf 68725987057755) (lf 68725987057755)) (node (lf 3408145) (lf 8560181070686570725444) (lf 3408145) (lf 3408145))) (node (node (lf 51131384569877) (lf 98966515908636) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 122607895248952) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 882786898073387028) (lf 1990887) (lf 1990887)) (node (lf 3424585) (lf 127551134335080) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483134469) (lf 927848735823216664) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 102266795671606) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314784459) (lf 990882084149297160) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242064) (lf 8560136018197622521894) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1140973579) (lf 981896882039767116) (lf 1140973579) (lf 1140973579)) (node (lf 16107552912) (lf 1080977167783411776) (lf 16107552912) (lf 16107552912)) (node (lf 1728595) (lf 111056043720712) (lf 1728595) (lf 1728595)) (node (lf 1153060609606779068) (lf 882806687403638840) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5838675991) (lf 6862891440528599253016) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 105013293219860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353243) (lf 909804095912099852) (lf 16980353243) (lf 16980353243)) (node (lf 3522845) (lf 107759924871236) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682645) (lf 837755296893321244) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 122608834707526) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 6936723459416915230756) (lf 7315693605) (lf 7315693605)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 1134996726765027356) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 15033172032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140421) (lf 93463857414152) (lf 51132727140421) (lf 51132727140421)) (node (lf 1675407238955417700) (lf 8560280133385698639910) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 44531361882121) (lf 1080987066810892384) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061900174174208146) (lf 8855401038958056620110) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120960373522580) (lf 1044956066809085960) (lf 120960373522580) (lf 120960373522580)) (node (lf 2056383) (lf 101162855104568) (lf 2056383) (lf 2056383))) (node (node (lf 31338296188937) (lf 112160387203096) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416639157) (lf 90166329475108) (lf 12416639157) (lf 12416639157)) (node (lf 778331) (lf 6789140490831622602772) (lf 778331) (lf 778331)) (node (lf 3244331) (lf 108858899628102) (lf 3244331) (lf 3244331))) (node (node (lf 270351) (lf 12482723880) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 115455096979538) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 7748434241857140441124) (lf 16040911047) (lf 16040911047)) (lf 3473761))) (node (node (node (lf 2885804043) (lf 12214362166) (lf 2885804043) (lf 2885804043)) (node (lf 57728185999369) (lf 131956025983066) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713499443340) (lf 891813885987192840) (lf 112713499443340) (lf 112713499443340)) (node (lf 17248886969) (lf 828760195756130354) (lf 17248886969) (lf 17248886969))) (node (node (lf 14161191059) (lf 1134986279256391696) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 105014500835336) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 7231862344203410636812) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105585) (lf 7748542341442337062972) (lf 2105585) (lf 2105585))) (node (node (lf 6107144219) (lf 8265060162915189489688) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393243) (lf 1044940128051331110) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564941984) (lf 7453286327881157722132) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391803) (lf 1044950569250865232) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627507527822) (lf 113254932676648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 747674506507681800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 882795694166409252) (lf 16040943787) (lf 16040943787)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 155653) (lf 155653)) (node (lf 6509830173) (lf 963882476215304232) (lf 6509830173) (lf 6509830173)) (node (lf 5973352519) (lf 891789696731021320) (lf 5973352519) (lf 5973352519)) (node (lf 62129722712141) (lf 909817290051633188) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476770955) (lf 13825761358) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380318601250) (lf 6862999539014284247086) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100949364644900102929432590) (lf 101162854842376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753999036600) (lf 7305793456577180106802) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14161436819) (lf 113259361976336) (lf 14161436819) (lf 14161436819)) (node (lf 64324987297813) (lf 108858027065352) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 747674509326467084) (lf 121510733439179) (lf 121510733439179)) (node (lf 3252619) (lf 990895278289190972) (lf 3252619) (lf 3252619))) (node (node (lf 14698127515) (lf 8265123213309972791320) (lf 14698127515) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 105014769680426) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 828743700665794580) (lf 876647) (lf 876647)) (node (lf 3408193) (lf 7785349200) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 963877532305375248) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 11677466670) (lf 352291) (lf 352291)) (node (lf 12101532535098593296392) (lf 990873288056143880) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16175194319) (lf 8560054953404329705510) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720901) (lf 1135014320561684532) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452175) (lf 8855446060660679245876) (lf 11745452175) (lf 11745452175)) (node (lf 62127843434513) (lf 990899676335603720) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072701) (lf 97864320155698) (lf 2072701) (lf 2072701))) (node (node (lf 10537345173) (lf 8855364976076177129488) (lf 10537345173) (lf 10537345173)) (node (lf 1499191) (lf 76972189941772) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 7453367388276404027404) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227925) (lf 909834884116725828) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663781805736280076) (lf 113260167282716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658900734477227950108) (lf 105015977639996) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925283) (lf 81369766690836) (lf 1925283) (lf 1925283)) (lf 3293515))) (node (node (node (lf 10000375941) (lf 1080971123154092056) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682161262724) (lf 131953610063926) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 828753594659684360) (lf 1679437) (lf 1679437)) (node (lf 140753663541480) (lf 882796793678037030) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301985295) (lf 963883583041880142) (lf 5301985295) (lf 5301985295)) (node (lf 63225878470707) (lf 8265069198701746569292) (lf 63225878470707) (lf 63225878470707)) (node (lf 16309215443) (lf 120952453726216) (lf 16309215443) (lf 16309215443)) (node (lf 1056879) (lf 891813887195267128) (lf 1056879) (lf 1056879))) (node (node (lf 14429659287) (lf 8264843990133075312664) (lf 14429659287) (lf 14429659287)) (node (lf 35737953558581) (lf 1044940126843371540) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 76971720179724) (lf 16980386013) (lf 16980386013)) (node (lf 3195173) (lf 107759925035076) (lf 3195173) (lf 3195173))) (node (node (lf 121506572181645) (lf 1134992876326354972) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 111057050468426) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 747687705345048612) (lf 15638241445) (lf 15638241445)) (lf 3490139))) (node (node (node (lf 1677795335) (lf 100066497314856) (lf 1677795335) (lf 1677795335)) (node (lf 1035923583015338118) (lf 119860458373196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 93466273333256) (lf 59928820162573) (lf 59928820162573)) (node (lf 1675407238955302964) (lf 882798990822244394) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 9731956877) (lf 6862891436130552741904) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864371) (lf 9298239990318203011150) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 7785512968) (lf 118211661586583) (lf 118211661586583)) (node (lf 1958079) (lf 7748515319844572790844) (lf 1958079) (lf 1958079))) (node (node (lf 84628054252200188107194376) (lf 138548666662936) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064487979) (lf 105014367256612) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 6272640663966070390804) (lf 1827031) (lf 1827031)) (node (lf 3162419) (lf 1044946171204337738) (lf 3162419) (lf 3162419))) (node (node (lf 1319063) (lf 14630469672) (lf 1319063) (lf 1319063)) (node (lf 11953940561512599404548) (lf 127558314950744) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 828752496758816804) (lf 1908841) (lf 1908841)) (lf 3228003)))) (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 4362346513) (lf 1135019264605519912) (lf 4362346513) (lf 4362346513)) (node (lf 5973270537) (lf 76971719622664) (lf 5973270537) (lf 5973270537)) (node (lf 13429734148749317144652) (lf 990882084149657636) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624500363) (lf 15033720928) (lf 13624500363) (lf 13624500363)) (node (lf 129205167055019) (lf 819754092523339828) (lf 129205167055019) (lf 129205167055019)) (node (lf 999912930287337614) (lf 103359462211592) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615675) (lf 8560172053591711318066) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836931263069331474) (lf 837748699823554576) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 103915996995749) (lf 12818513928) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956933029675210) (lf 7305712370893166362636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 1044938474623008828) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 10469310492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 105015306485810) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 846758099175309332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 127550597431376) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 89620398538776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 102266661453876) (lf 1400995) (lf 1400995)) (node (lf 99739700883462732043010058) (lf 765702099425329160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 6936804525309719674918) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 1008906383028650038) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452239) (lf 1008908577555349562) (lf 16040452239) (lf 16040452239)) (node (lf 62128917192781) (lf 108857020432392) (lf 62128917192781) (lf 62128917192781)) (node (lf 68726792364093) (lf 97864320221234) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99516339626117) (lf 8855401004873196158992) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 105012756643852) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861196) (lf 8117450174931155845132) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3375385) (lf 990899676335702084) (lf 3375385) (lf 3375385))) (node (node (lf 103914386186389) (lf 131951865233436) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905971869) (lf 107758515519556) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876069) (lf 81371645739028) (lf 1876069) (lf 1876069)) (lf 3440975))) (node (node (node (lf 13221666949) (lf 878301993364799516) (lf 13221666949) (lf 13221666949)) (node (lf 30239321546759) (lf 123157785346106) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535388921869) (lf 91264834125832) (lf 44535388921869) (lf 44535388921869)) (node (lf 7718199347) (lf 945847186716491814) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 1008923975214694486) (lf 13892722831) (lf 13892722831)) (node (lf 100617462112403) (lf 8855401037858544992332) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832787653) (lf 1044950569250865160) (lf 14832787653) (lf 14832787653)) (node (lf 2105595) (lf 990893079265935416) (lf 2105595) (lf 2105595))) (node (node (lf 14429642887) (lf 918817891967893528) (lf 14429642887) (lf 14429642887)) (node (lf 31339772715033) (lf 860280998322323492) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353229) (lf 76973599227916) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 108857557385286) (lf 3326245) (lf 3326245))) (node (node (lf 8117288054694580748428) (lf 8043744272225569259548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 14965997648) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 8560054952304818077732) (lf 7047274567) (lf 7047274567)) (lf 3277149))) (node (node (node (lf 1677860873) (lf 117660831105064) (lf 1677860873) (lf 1677860873)) (node (lf 22542605918217) (lf 123159127523406) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625468941) (lf 97861903990792) (lf 59929625468941) (lf 59929625468941)) (node (lf 2023655) (lf 882798993238163498) (lf 2023655) (lf 2023655))) (node (node (lf 3422724115) (lf 9297861653864642740240) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 9298167937122211463254) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 7453151215494289850380) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658067521) (lf 882808888305942588) (lf 8658067521) (lf 8658067521))) (node (node (lf 87971199107220) (lf 9297969744653746339864) (lf 87971199107220) (lf 87971199107220)) (node (lf 94905178124558541550665754) (lf 860290894061338662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106389051217826615441096736) (lf 7453250299084138692628) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326259) (lf 945866979670638666) (lf 3326259) (lf 3326259))) (node (node (lf 1269903) (lf 98960341893160) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 7785406552) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 7453331372673524531236) (lf 16175145189) (lf 16175145189)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 1008926169741606952) (lf 10805813393) (lf 10805813393)) (node (lf 5436383241) (lf 76973598670856) (lf 5436383241) (lf 5436383241)) (node (lf 1957999) (lf 1044925280483475492) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 16912449603) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1053944578863022218) (lf 9297996781644673400884) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465229) (lf 1044938474622779400) (lf 5436465229) (lf 5436465229)) (node (lf 16980599003) (lf 7748524321546269409330) (lf 16980599003) (lf 16980599003))) (node (node (lf 86321931657363) (lf 1134986279256588304) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 12818743304) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956382669815962) (lf 828739304498331660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 7453376426261984362564) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521685) (lf 1008892084880736284) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311931) (lf 105015306780722) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 882786896194338836) (lf 1876163) (lf 1876163)) (node (lf 3260741) (lf 120954064437336) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 878300893584719896) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927599102173218) (lf 123157382692916) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 120410416455883) (lf 891802890870751240) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722695761) (lf 846767994779959334) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918820095354028164) (lf 138549404860480) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1966254) (lf 1080976068271767616) (lf 1966254) (lf 1966254)) (node (lf 6510223377) (lf 1044943972181000200) (lf 6510223377) (lf 6510223377)) (node (lf 141304224522429) (lf 846777890921480248) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6641530511650192507012) (lf 8855446040869469945872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 860285395295158292) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977997) (lf 7453376395475658784780) (lf 123709890977997) (lf 123709890977997)) (node (lf 3375389) (lf 945863681135755332) (lf 3375389) (lf 3375389))) (node (node (lf 121508719730843) (lf 810733699129049116) (lf 121508719730843) (lf 121508719730843)) (node (lf 138551150198940) (lf 1044942878508122180) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258149) (lf 8560280123490093989908) (lf 7047258149) (lf 7047258149)) (lf 3227987))) (node (node (node (lf 4764803079) (lf 963877533110681628) (lf 4764803079) (lf 4764803079)) (node (lf 56628540137479) (lf 13825065024) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625469003) (lf 882798990016725000) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315699) (lf 91267250389030) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 1008926174237950042) (lf 13892706439) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 8855446073854818779212) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14765670596) (lf 127550328864776) (lf 14765670596) (lf 14765670596)) (node (lf 2105535) (lf 990893079266000952) (lf 2105535) (lf 2105535))) (node (node (lf 31337759285257) (lf 100065759117336) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 882810541331480612) (lf 35737953443865) (lf 35737953443865)) (node (lf 9298167940976811278492) (lf 76973599457292) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3506473) (lf 108859436433478) (lf 3506473) (lf 3506473))) (node (node (lf 8117414157133615890572) (lf 11677319208) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 12818743376) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 7231925407792333471780) (lf 16577798375) (lf 16577798375)) (lf 3375457))) (node (node (node (lf 1138699) (lf 12080930868) (lf 1138699) (lf 1138699)) (node (lf 31338833158153) (lf 131955757547606) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793849485) (lf 97864319909896) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781975) (lf 7305739413381651562546) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 927820693310341136) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 12818743391) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401625) (lf 6567779557548658819084) (lf 5973401625) (lf 5973401625)) (node (lf 2105597) (lf 891816086218522684) (lf 2105597) (lf 2105597))) (node (node (lf 101165808427156) (lf 918817891968090136) (lf 101165808427156) (lf 101165808427156)) (node (lf 138001394393267) (lf 945860936248999974) (lf 138001394393267) (lf 138001394393267)) (node (lf 140752589668572) (lf 8560054943508725055508) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522871) (lf 111058459918410) (lf 3522871) (lf 3522871))) (node (node (lf 1564823) (lf 102258876825640) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 12818743404) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742763) (lf 846766897684250660) (lf 7315742763) (lf 7315742763)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 15100813457) (lf 1135039055815114792) (lf 15100813457) (lf 15100813457)) (node (lf 7047159889) (lf 882786895388639240) (lf 7047159889) (lf 7047159889)) (node (lf 7584210991) (lf 90167738990628) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797112474236461060) (lf 963877534721294388) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 61026049810471) (lf 8265060178308352278580) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965263) (lf 909834881834975240) (lf 7583965263) (lf 7583965263)) (node (lf 16846250203) (lf 945853783786258482) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312403) (lf 8855355968876922372112) (lf 10537312403) (lf 10537312403)) (node (lf 846777897163571348) (lf 860278797688422412) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332555816989) (lf 7748479264659274694668) (lf 53332555816989) (lf 53332555816989)) (node (lf 3457297) (lf 891820485607211076) (lf 3457297) (lf 3457297))) (node (node (lf 51131384569869) (lf 100066027552796) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977629) (lf 101162318291000) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892547) (lf 909808493958610964) (lf 1892547) (lf 1892547)) (lf 3457353))) (node (node (node (lf 4630618117) (lf 963859940656201752) (lf 4630618117) (lf 4630618117)) (node (lf 98967120789636) (lf 12214337590) (lf 98967120789636) (lf 98967120789636)) (node (lf 129207314800843) (lf 1044925280483049480) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323209296) (lf 7453367402570055188518) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1140973575) (lf 1008918477656555596) (lf 1140973575) (lf 1140973575)) (node (lf 1966224) (lf 981902372551442496) (lf 1966224) (lf 1966224)) (node (lf 12470512453668972421186) (lf 111057922768904) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153060609606779068) (lf 882806687940509752) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5838921751) (lf 702645109048705048) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 81370236452884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 7748542315054057996300) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 8560280149878373056580) (lf 3359007) (lf 3359007))) (node (node (lf 103914654638221) (lf 8264979100320919928860) (lf 103914654638221) (lf 103914654638221)) (node (lf 516155) (lf 108858027212870) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 7231871364596804927524) (lf 7852564549) (lf 7852564549)) (lf 3424599))) (node (node (node (lf 13355901063) (lf 1135014318951071772) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 16107044928) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162629) (lf 93464394285064) (lf 59928820162629) (lf 59928820162629)) (node (lf 13724936101522781798452) (lf 1044926380263669798) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035389073414974177288) (lf 83572547584016) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929061901273685835922) (lf 8265123242996786741326) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14765555860) (lf 120953527566344) (lf 14765555860) (lf 14765555860)) (node (lf 2023663) (lf 990893080339775544) (lf 2023663) (lf 2023663))) (node (node (lf 48932092846089) (lf 117657945423896) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416639129) (lf 945860936114782244) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 6936714443421567451156) (lf 778327) (lf 778327)) (node (lf 3309867) (lf 108859436499014) (lf 3309867) (lf 3309867))) (node (node (lf 221199) (lf 524328) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 1044950575089516626) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 801730899531415588) (lf 16040911015) (lf 16040911015)) (lf 3490145))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (node (lf 10920940896786378440712) (lf 138553095848026) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120960038027404) (lf 101160438923272) (lf 120960038027404) (lf 120960038027404)) (node (lf 17181884648) (lf 7231970451485188653106) (lf 17181884648) (lf 17181884648))) (node (node (lf 12013723795) (lf 98965710602256) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 105015708942344) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961290) (lf 738667310071709708) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105569) (lf 8117477222917199183932) (lf 2105569) (lf 2105569))) (node (node (lf 6107389979) (lf 9298077831044803428376) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 105014501408806) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668512) (lf 801722102901522452) (lf 140752589668512) (lf 140752589668512)) (node (lf 3506491) (lf 115456506216528) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 123151745286184) (lf 1318945) (lf 1318945)) (node (lf 5436399685) (lf 765688905285599240) (lf 5436399685) (lf 5436399685)) (node (lf 16846250187) (lf 882795694703280164) (lf 16846250187) (lf 16846250187)) (lf 3539313))))) (node (node (node (node (node (lf 286725) (lf 3342709) (lf 286725) (lf 286725)) (node (lf 2214797329) (lf 981896874993221672) (lf 2214797329) (lf 2214797329)) (node (lf 7047094343) (lf 909804095508938760) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930637) (lf 8560199067492894195748) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624254603) (lf 14362632278) (lf 13624254603) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 810743594733699118) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 882808885621522440) (lf 131405532717255) (lf 131405532717255)) (node (lf 17181769912) (lf 882803388868755506) (lf 17181769912) (lf 17181769912))) (node (node (lf 1220629) (lf 123154966773776) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 122608834625544) (lf 103916265447603) (lf 103916265447603)) (node (lf 138003542139091) (lf 8560036924712169029644) (lf 138003542139091) (lf 138003542139091)) (node (lf 3285391) (lf 1044938474622943292) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 9298140881439586730008) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 105014769909802) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 828743701202665492) (lf 942183) (lf 942183)) (node (lf 3440961) (lf 1044956066809086032) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 981874338628845584) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 117659421818926) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 1044916484389896200) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 6936777503711955402790) (lf 16175194287) (lf 16175194287))) (node (node (lf 112709673787525) (lf 878304194132918326) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 9298167918430513791028) (lf 16040452267) (lf 16040452267)) (node (lf 6510223437) (lf 1044942872669356040) (lf 6510223437) (lf 6510223437)) (node (lf 68727329366109) (lf 945853786067976242) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99516071190661) (lf 9298086833846011674640) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 945860934504169484) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555702301) (lf 882782498147827724) (lf 53332555702301) (lf 53332555702301)) (node (lf 3277077) (lf 909834884653596740) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663780156267462668) (lf 117658213859356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399665309) (lf 105015977869372) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990851) (lf 990873288056635412) (lf 1990851) (lf 1990851)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 1135014318682636312) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 846767993437601800) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990771) (lf 882796794214907942) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 1008919577168183374) (lf 9731956875) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 8855365009061525962828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 127550328799240) (lf 14430134419) (lf 14430134419)) (node (lf 1007727) (lf 909828285167910968) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 9297861658262689251352) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 105013293449236) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 990868890010124300) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 8560199086184591867974) (lf 3227941) (lf 3227941))) (node (node (lf 121508719730837) (lf 9298077833243826683932) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 115455096930384) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 747687705881919524) (lf 15369543845) (lf 15369543845)) (lf 3539291))) (node (node (node (lf 13745036271621) (lf 10939269160) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035927981061849222) (lf 123158993305676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625468997) (lf 846774590507466760) (lf 59929625468997) (lf 59929625468997)) (node (lf 2023543) (lf 882798991359115306) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 702640711002193936) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834789) (lf 8265123247394833252438) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116066455) (lf 6051198665889813790732) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445859000902036996286) (lf 882808886963765308) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 101715094462613) (lf 810731500105793560) (lf 101715094462613) (lf 101715094462613)) (node (lf 33539064422427) (lf 860280998456541222) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827023) (lf 747678907372978196) (lf 1827023) (lf 1827023)) (node (lf 3227955) (lf 111057922818122) (lf 3227955) (lf 3227955))) (node (node (lf 1319055) (lf 15033172008) (lf 1319055) (lf 1319055)) (node (lf 13758931077) (lf 12818677848) (lf 13758931077) (lf 13758931077)) (node (lf 62129454243881) (lf 828752497295687716) (lf 62129454243881) (lf 62129454243881)) (lf 3260771)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 6509830161) (lf 1008919572671741992) (lf 6509830161) (lf 6509830161)) (node (lf 7047012361) (lf 990868890009567240) (lf 7047012361) (lf 7047012361)) (node (lf 13429788193594314408012) (lf 1044925280483409956) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7453250302387237781643) (lf 15033983072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837765199679471754) (lf 9297978767246163886132) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998050958) (lf 945859281344233480) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255135803) (lf 882803390747803698) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836929063844724740) (lf 9297996761853464100880) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995733) (lf 6376062984) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191345281055680184474) (lf 7231952416195958210572) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293449) (lf 103361341489212) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 837755296490520604) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 97862910869554) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 846758099712180244) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 127551134302288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 10939990040) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 12080119860) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 828752495148040200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 7231952430489609371686) (lf 16040911023) (lf 16040911023))) (node (node (lf 7526974222789667537028) (lf 102265520652346) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959233624260750) (lf 9298167921729048674362) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 945864778902454280) (lf 53331750395921) (lf 53331750395921)) (node (lf 114852675792889672658288700) (lf 7231970454783723536440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537312389) (lf 9298122862643030704144) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 860277698713649172) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839366271999406604316) (lf 8560172032700990390284) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3424537) (lf 1044942872669454404) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230805) (lf 138548935098396) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916332548252) (lf 945863686705791044) (lf 103916332548252) (lf 103916332548252)) (node (lf 7315726437) (lf 990873288056700948) (lf 7315726437) (lf 7315726437)) (lf 3457359))) (node (node (node (lf 13221798021) (lf 837759151358033948) (lf 13221798021) (lf 13221798021)) (node (lf 30239724199943) (lf 131953878499386) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688581) (lf 91265370996744) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880275) (lf 91265371340838) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 1008923977362178134) (lf 11745222795) (lf 11745222795)) (node (lf 133603213615283) (lf 9298122895628379537484) (lf 133603213615283) (lf 133603213615283)) (node (lf 14832787605) (lf 115455969345544) (lf 14832787605) (lf 14832787605)) (node (lf 2105591) (lf 1044936275599687736) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 1008889885857480728) (lf 14429905047) (lf 14429905047)) (node (lf 35737953542185) (lf 860285396368900132) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832738461) (lf 945832894810177548) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 990900775847329862) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939732) (lf 8265105201110486532124) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 120952655151184) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 765702104391434276) (lf 7047274535) (lf 7047274535)) (lf 3293533))) (node (node (node (lf 2751602697) (lf 123156241842216) (lf 2751602697) (lf 2751602697)) (node (lf 57727112241189) (lf 131955220676686) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 97862440861704) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023639) (lf 93464394596394) (lf 2023639) (lf 2023639))) (node (node (lf 5570207763) (lf 9664004112) (lf 5570207763) (lf 5570207763)) (node (lf 64324987412517) (lf 9298239994716249522262) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553853078) (lf 666609716033650700) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8657969249) (lf 882808888842813500) (lf 8657969249) (lf 8657969249))) (node (node (lf 828750302635278484) (lf 7527091320773662916632) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 94905178124558541550600218) (lf 882810541465698342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095537184) (lf 765693305882492948) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3359031) (lf 111058459754570) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 1008905279020367912) (lf 1564827) (lf 1564827)) (node (lf 5839118407) (lf 120953527591004) (lf 5839118407) (lf 5839118407)) (node (lf 131957033582820) (lf 846766895268331556) (lf 131957033582820) (lf 131957033582820)) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 1135026961187029032) (lf 15100813469) (lf 15100813469)) (node (lf 7047159877) (lf 738671705165299720) (lf 7047159877) (lf 7047159877)) (node (lf 7584211051) (lf 90167738826788) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887797105876965343236) (lf 963877534318641198) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8633913991695749628042) (lf 918833285130879028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412365) (lf 103361341259784) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980598971) (lf 891810588660383794) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516071190675) (lf 7896125277042280857616) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 7785406472) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 7305757406889440149516) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 891820483728162884) (lf 3326221) (lf 3326221))) (node (node (lf 33537050976269) (lf 1134992876326158364) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 882810542673657912) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 8117450179329202356244) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 127551134302296) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 918823944382414872) (lf 4630585349) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 131953475846196) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129206509478091) (lf 90165322481672) (lf 129206509478091) (lf 129206509478091)) (node (lf 13577380161132323242088) (lf 846767995316830246) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 918820095555379332) (lf 963882483530252364) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16107552912) (lf 1135019264605519936) (lf 16107552912) (lf 16107552912)) (node (lf 7583965201) (lf 108858899480584) (lf 7583965201) (lf 7583965201)) (node (lf 140754468946140) (lf 846777892800528440) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1237015) (lf 9298167898639304491024) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 860290892853379092) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218715) (lf 891789697402585100) (lf 139103322218715) (lf 139103322218715)) (node (lf 3391773) (lf 1044942872669519940) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 7527082315773431414812) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551150149788) (lf 107764958199876) (lf 138551150149788) (lf 138551150149788)) (node (lf 7852630117) (lf 990873289130475540) (lf 7852630117) (lf 7852630117)) (lf 3277139))) (node (node (node (lf 11208351879) (lf 981891931620196380) (lf 11208351879) (lf 11208351879)) (node (lf 88858040197222780681601030) (lf 14362001472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688525) (lf 891806189405683720) (lf 51132458688525) (lf 51132458688525)) (node (lf 16309182643) (lf 1044926379995103270) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 1008926176385433690) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 9298239989218691383372) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14765670548) (lf 7248478216) (lf 14765670548) (lf 14765670548)) (node (lf 2056439) (lf 1044936275599753272) (lf 2056439) (lf 2056439))) (node (node (lf 48929945329673) (lf 102264782405656) (lf 48929945329673) (lf 48929945329673)) (node (lf 11511025036863824265240) (lf 909832139095752740) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 6272631656766815633428) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 8560235114981610897478) (lf 3162411) (lf 3162411))) (node (node (lf 270363) (lf 12080021544) (lf 270363) (lf 270363)) (node (lf 614467) (lf 7785406544) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 7305712384087305895972) (lf 15638257863) (lf 15638257863)) (lf 3408225))) (node (node (node (lf 2885787659) (lf 12080144436) (lf 2885787659) (lf 2885787659)) (node (lf 57728185999397) (lf 138552827412566) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793800333) (lf 846777889042399240) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577650871) (lf 7748461271151486107698) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 1008885487810969616) (lf 10403094675) (lf 10403094675)) (node (lf 64325524332597) (lf 81370235961352) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510288921) (lf 6789140486433576091660) (lf 6510288921) (lf 6510288921)) (node (lf 17249050865) (lf 8560181066288524214332) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 1008889885857677336) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 105014501244966) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709958095008) (lf 6936777493816350752788) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277113) (lf 115454627168336) (lf 3277113) (lf 3277113))) (node (node (lf 1826967) (lf 1135009369000722472) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 666609712007053320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 882795692287361060) (lf 7181262891) (lf 7181262891)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 878285499884830736) (lf 1204359) (lf 1204359)) (node (lf 1008894837687255184) (lf 98967723868206) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5973352457) (lf 891794094777597960) (lf 5973352457) (lf 5973352457)) (node (lf 7449731119) (lf 6567806593440074252326) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 1008905283517022260) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594852366) (lf 9298077846437966217268) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436465169) (lf 107757508788232) (lf 5436465169) (lf 5436465169)) (node (lf 16846250171) (lf 97862441107506) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147925139) (lf 7896134284241535614992) (lf 12147925139) (lf 12147925139)) (node (lf 828761849185206420) (lf 860290892316508172) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725718605901) (lf 846753701665669132) (lf 68725718605901) (lf 68725718605901)) (node (lf 3490065) (lf 909834882237677636) (lf 3490065) (lf 3490065))) (node (node (lf 85835946946058649289785356) (lf 102265050841116) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311925) (lf 882810542942093372) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892515) (lf 8117477200926966628372) (lf 1892515) (lf 1892515)) (lf 3162443))) (node (node (node (lf 2483200005) (lf 963877532842246168) (lf 2483200005) (lf 2483200005)) (node (lf 125356406513826) (lf 112162400469046) (lf 125356406513826) (lf 125356406513826)) (node (lf 8634004080183119200394) (lf 90167201529864) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132188991568) (lf 882796791798988838) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3154255887) (lf 1008918479804039244) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 1080987063388209216) (lf 1466419) (lf 1466419)) (node (lf 12470404365078690807826) (lf 111058459639816) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104999932092) (lf 8117450199120411656248) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10268893331) (lf 7526974227183351070744) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 945860935041040404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733389981) (lf 909804097791148044) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490079) (lf 990899677409542212) (lf 3490079) (lf 3490079))) (node (node (lf 121506840682637) (lf 9297996768450533867548) (lf 121506840682637) (lf 121506840682637)) (node (lf 516151) (lf 122608834773062) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 747687703466000420) (lf 7852564517) (lf 7852564517)) (lf 3473751))) (node (node (node (lf 13356032135) (lf 327715) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 16912449600) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 990885382684229640) (lf 44535388872717) (lf 44535388872717)) (node (lf 1675407238955417652) (lf 91267250618406) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 10035389081661512728588) (lf 6641512492847125954576) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1482805) (lf 8855419053356566134862) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 120954064437256) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023647) (lf 7305793462074738245692) (lf 2023647) (lf 2023647))) (node (node (lf 84628054252200188107210772) (lf 119856968712216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 105014367027236) (lf 12416622745) (lf 12416622745)) (node (lf 778319) (lf 738671708118220820) (lf 778319) (lf 778319)) (node (lf 3359023) (lf 1044943972449714246) (lf 3359023) (lf 3359023))) (node (node (lf 778267) (lf 13690830888) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 120959097602136) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 801730901410463780) (lf 16577781959) (lf 16577781959)) (lf 3514795))) (node (node (node (lf 5033517067) (lf 1335360) (lf 5033517067) (lf 5033517067)) (node (lf 10920940896786378424328) (lf 131956428636256) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 120960037978252) (lf 101160975794184) (lf 120960037978252) (lf 120960037978252)) (node (lf 140753999036600) (lf 846774591849726002) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14161207443) (lf 102264245534736) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 105015977410568) (lf 33538661720085) (lf 33538661720085)) (node (lf 104575551798932480008470554) (lf 8560027917512914272268) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17248952545) (lf 909830486070214716) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361555) (lf 8265069170114444247064) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 105014501474342) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 8560090972305744085012) (lf 876645) (lf 876645)) (node (lf 3178813) (lf 120952453791824) (lf 3178813) (lf 3178813))) (node (node (lf 2214830105) (lf 131948912050216) (lf 2214830105) (lf 2214830105)) (node (lf 5973270597) (lf 801717702841434120) (lf 5973270597) (lf 5973270597)) (node (lf 16846250155) (lf 891802891542118436) (lf 16846250155) (lf 16846250155)) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p25269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x420610287e103461cee3c7873aa0e30844838507f843205aa83ec697070d41ee14683868ae715642b946238c4618842d54c25878a050c19c4c0fa0f6303c0cd819d17ed303e6128197181d41ee60d8c010332324a83cc2ab0c820ad26a0c45108d63502821c5c7208541de36786d70d6d41d61f083db09b141ce37b880f20d616aa838c5590de615bc7ef83cea0df01147e3438987860e22836c21b0af141ae2f085dd0dcd0b1e11382c6a0d3084c0b550678d2e0e22407c6f7101d1c3e3e9870ea0cb08640b95063845617641315061817e0a8282ec2150756154c82e438b87860e2a82fc3c30d2e0e2a82ec18303a1416e300808d05294166317862b0b55415e1128077051115f637f857c8e233ed438850558dae1b343425053828a13b2828c03d07c9413e0f181eb02d94136112807f05110f962dc83e48f2f1f4c3cb504b83c607ac0b942438b8e013c12150499f9e043a394c7d30e51411e32186410dcd08f6023823ca08b1e64395c7810e55410e02782409ecf178c7b350418dda0f3281fc5590dde12e42b8503d8b6e00d47f84ffb80ee3fea81dc5b70d52184281cc5bb0bea089403b8ff5050e40de7da8742a06b192c076810f058e40ce3b28722a06302dc37a86e6a05f19e433d86e6a05b055c087502b80fe0a1a360c64b01da198c36082c88ecb20343b2502994ce181c540502784520c5c02582429c5f08646f1c0cd01d136f66f1827504e236f26f1ce2f04da378a6fdcdfb0b7e16ec7a24dfb9bf616dc6fe417582ea3cc42de8f9082eb16dc2dc8f3282e305c40f28174a04b0414265432b877e0caa73cc3bb1cf10996115805f05560992811c32f1ecd408679584671efd407e795846b1a8940762b28fa9005a05fc0fd501b8f061d7e40d875ea03307a40fc80e8834315642b881a10fae1cde4098736a02f05140b940b78d261a442d540b38166005405b5015845609927d1c087087d3d9e1158fa29a7734ec798900f1e3d34ee69d845308a2352a69dcf6708d634ea809c26d1c2107760ee80dea02305ec281500f88b21144693448f8ace035c247500d810e1102805c69909921442804cc9f199211ac60450038bfa16aa7fccff91e6211a46a54ff988ce11b46934fed9a8e3e242358f2c9fc315641088e790ae23f7e3c587dd8fbe1f727edc5c51d93011c1204e7984220f42730c04501ea00b26c3c68f02fa0db2554c3c30d3e203e31086e68fdb15842a385788eaf158c1e186a10dcd1d1602683ea8e1b012c26e41d58cae041416c41d383a6078c0ea470b8b1a3fe4308470585e203b4088470386aa0d3455445c98e8a203c38645ad8b26165c2d690031dae17142e18de71db23af476d822100861724689870b1fe23ad47ed8fd504763fb46c382df05de3f8402281c31cf21e443c982db0e061c141b183710eae1fb473085f50512184403a807f0d4e3b2476a847501693f6e8018ed71db2170c7ef8ebc8e17400c76b85c31d7a3b647ef90031dae1d2c38587970b863af42e283d31bce010c7ed4fe1a0063b5c2e18ebd0b8a3b641e98de700863f82343c6970dcd1a0e34386cf0d05401e0e480b4a00b1bdc35b50039d96108463f50019fca1d1a7ffc279046d3ff6353846d0c213fee018846501b6025a7fcc7eb101a1f8a7fbc6a70cc508d611082349feb088401d823a9fe717cc3064fed844208ec7ea82ef1fda361a7f8c2211fdf0c0411d4fed81f239e27f5c3d307c93fa605681ab036e07ea7f3c7931fcb20243f64fe38d52198a7f0c5ad07ca3f7e22e8eca8e0f1c1c40186628b93379c01d8edb044216b42cb859307a60f8c23585c91fc23f7c7ea823b1cf2361c16f830101f20b6c75a836306e2398403b85f505121d5c381879107c93f8623583d30b5a1d2c385879707c93f7e11385ad0b8a379c76d82ef04753f7633b814f06793f6e2d683e49fb316f402083e49faf03bc0884fd58b7e0c1411d4fd38cee053c2764fd187b2192407784c09f9f1d24393c7f50e4d1e7e3cf880d0e213f3602483ea9f971a542884fc98b8a08fa7e3c08501593efe2b0857c8c270f7c7df460f8bb20cd402d82668aff184c2bf860e9f8b3f0c0b481349f8703d40fd816702693f062f984550c213efe300808d087d3ef634f83869f7704d401280f501ce02b207ac0f701ea07ea360c765101a1ffa247c631091d1afe35f86cd0d813ee602e802c9f6f159c2474cf799ee1d5a7d8c80d0f3d001e003800505d63ec27dac80d0ead3ece0a281fa9cc717d42f98e628f6f1c1c3db4fb186ca192c16447698e0e1da27d7c229062e08f27d6c5c504811d663ac875c99f318443cf8cf7901a1faa3d2c22904791d6638587a48ea31d444078758848308a4120474f901a1d3a673c7ed0e0a2004331476799ce33e418a8cf68eb71d9c404875a848b08a41224fab8fb61c763fc871c9f5305240a6802c9f4f052c0a3802c9f4b050409f802c9f47017c1334fa18ac610d424743cf87760f3a73dc30b01f20b62739c467198937460f281eb03a108de110823685c30b847398e7b1bea0b8c74142e19ba20bdc17082f31bbd3e7e36a86cd03060e2273dc2e505f6374a739ce731ba339ec17583011ba139ee6f482e71cf539ce6f08e7305de3ada562c4b3093a2b1260bcf9f182e00c401a8ce6982f3e7c60b803b17ed3e7e0198039007e2fe27cec2110799) (q (ReplayFast.packedGroup 6 0x1c5c3f9510b8dda0e5486d51098852187c24146518ca21b9a14fc61f053d441e0258244a20b1e2c3ee8572a207130c28886d709d914de34a85370d7944063a1823aa1ff1be42b0463b817e187431d50fd82f20e4c0d250cd8742433287dc79b084943e637585709f6715947d946b1879e1ac487bc7e90f091e763ce87daa1eb048408a802ca1e71ef4270507b8df241ea878c06d01c1428e10890a2a1df08441c790a2a12715cc8498162815702ac09781cc8a931be42a49096a1db1d343cc50eb9f5615ca874c68f0852140a873c0c5090943963508514a1c713c41f78669027a1382870c4b92145437e0608485081e18f286ec045015d436e1e790a701bd205630386e90a5605ec34584290d62205428148178e76205a86cc17d0a050b461688338a1af079c0f9816ca1ab050c19f50d3886a11e20eec1dd0349424637f9090a1a3189c32250cf8bb24052866c6ed079d432e0c28512a19301bc07050c78bc60fe2862c2170aed430e0f680e8a18305ec29190bf8d16140a85ec279199142ee28b8576a173085c2a38576902b1e0440a50b79fea400430850b5842604940e650b3886a123a858c21d215f150c2bd463f83161a8428946398c7e1b1431c50ad840642ae37883cea15308747df50a78e3e1e2a83dc54b20f5429637983cea1471bcc1e790a19fbe15c284fc0cd1f414226377861b211218f284ec7f50c7941ce3799072a137021c05a50998f1a1ff284bc21d0af5424610e8560a11341842b9507b842e15ea399c7330f1541ce1aa878ea0c31f743fd50518f521c62820c61f054140d63db8794a05b18cc15e502b83e605ca808c21b1f7d1c8605481cc8c77037c31d87210ff9403e31284909ffb084c8484ff98c4a19127fbc68b0ff13fc606080e09fdb053c33b8fd3098a0d0408282da9fd3041432b82da9fc308ac8394fbb808a3eea7eac0451fd11b0611386c09f3b089c81a41a1840a068240ec22b2111206e019902c903316dc7fb48138b6e3ff21ddc3bb1fc115e67fc8fec8ac315842bc4811878e41ea407c46b20a12036349880e90170f048304809877641021f2c3d307c9200e2fb902a8ff3156c80847f7807e3f523efc5bf1fe11f4e225900e8e0b010438247c58dea1aea119c22104650f461dd83d0853f0f0414f4285844a0a12144c22505110a1e112828688670f5c21945718ab215c2196c3bf0659096e111825a84b3088c12c42578446095a150c3c1054110be1eb842e8473088411c423b844208ea164c22705911e3e1dd8f9c879b0eec1e643cb87760f2a1e4c3bb079112f61ec84bc897f0f6425f44ff8ab613fa281c55b0a05120e2af848289fb156c27e473d8f1e1cf23c6c78f0f191dd63c787748e431e3c39041e18fbe078239cc7df0e711ec63ef87b08f031f7c3e2471f8fbe1c7a399c7df0e651d363c0874c8e2f1e0438b476d8f021db2008c7d300211f3e3e987ce8e2b1f4c38a47b98fa61ee23fac7f90fed1ebe3fc87ae8f3b1fe43ce47bd90161ef23cdc80b0f351fa640988108f87204c3e147a790261e9a3bdc8130ef51f9640d87e48e13206c38447c190361f023ddc81b0f751ea640d87a88ef3206c3bc476f90361dba3f3c7f510051f363fa87cc8eef1fd43bb47cb90121f2a3d0c8090f411c4e40487128e8320343a04701901a1c023d9c80d0f651b2e40e86ca8fcb2064365458d8fce16323f1c7e50b191d063f1858c8e7f1fa42c641e18e7e078239ec74103c11c2639e81e080231c2400847018e020042842c47f08813fbe11085b71fdd0db61de836c86df0ef41b745018ab61402270c55d09c112062af8480890b157c2424ac589522b12216c3d7085910c61eb843088570f5c21544c187b213022b7c5590add15b62ac856ca0fb08448424fcb878641f22b1c5631f9515f62b0857ca0db158483650538aca414a833c3c320cd4176054905ca047178c811423d845208f281fc20f207d39e63798e78a09b17dc82650258cae4092806c3df20193f661e98fd89feb16ec7fa5095842e1fb26c3c3bd1b0d3f261148fc89f470f7c7d1474587b61d127e6c3db1f99402e2b1900a9f7b0f0c7de4faf80963eba157c3c7055d08fe114823e8927159c249428f845a0a3a149c22d05250a46116829087d70f6c1f5450d8ac61432221c3df088539ee1178e7a891b159c246448b8ace122a248c56709210cee1e2833a867f0f1419f4341878a0d021c6c3c307190e1e1e18386870b0f0c1c242678456099a131c22b04c509a61158268852b08b414a42d5845e0b5216cc22f05b1132e1f084ca84c308ac13043f987ba0fe2277c56509dd13b62b284ec86730f1419c433d878a0cf216ec22f05b90b5e11782d685b708bc16d4297845a0a5a1fdc3dd07f50fde1ee83f687eb0f741fa443f87be10fa220c3df088113a62b284e889d715942754fa18c4a3e8228ac5630a2914462b185108a1f158c28745138ac6144a2bbc5610aed15d62b085748af715842bd508786ba421a82dc22d20b5090e11482429fa715947e941d5845e07527eec3c51fb9183e115860ea1271f64397c80b0e5d4246092816c84cb178c132475390161d4a3b8c80b0ee1423e330908d8f2e2012845c7291009422602b901501a7034c067802c8483006c2ca8240a10f0f143388143067942162ac86f30add15e62a28578a107080c1c981790345) (ReplayFast.packedGroup 6 0x46de1e283c3227a0c2c16f80432372201c3a691b704712de61e183c716f146e61e283c3227a0b7c5bd86470cc22fac2088bd4a36f259c135826d15f9204e2fa8812a2e708d4800d0010c19259e37286d512ce45ca8c6c365231946d62e38ec8a3671ab47e05191838602d25a7c0ed01de2d3c8d48b5c99f319243304b7f80ee01e45c08b7517512df6079870096f70f0c1e280f905b92de6042829696ef01dc04b4b7587860f1c5b9c601011a0a5a56bc5f50e81259e56b896696e3004c1f54b6f8e5204425b5c7010e8608e25b3c0ed05e22d9c5b4d08b10352d9e2d882f123012d2e3798519077517262e482369663157c06281e0963b00443a54ad7878a0f1c8314967a3222de45b9896708c22df24b3cb6916622ddc5b789670e8a2ddc5b7896716e6464436d86e50daa170c5bd864516fa1adc31a8b7f15ad259e5b58b4b088a2df42dd8b6716fe33e45bb8b6f16d62d2c4b3803b163a2df45b3919108e62dc4001844516f22da45ba8b3092cf259c5be4b75886213ec2688b7492cf2ddc5b7919116f22dac5a5896705be46cc58e847316e22dfc7e0c5bb047640047e04b7fa3222de43538b7ea3672d9c5b58b4b23222de44b382df1fea1d1c7f2881316fd46465b48b3116ee46428d8c7430e961d1c7d887151fca10bc04b84a50c192dde5b9841116ed46be88c81a2a35701fc2fb8430a30701e404d4b69a3561d243f3918316d22dfa8c1cb6b23062d2a8d6c1c9076946ae5b58b4b007e460c5b58b4b12ce0b7c11d51a5831e46928b9c3c722e5468e1cd8a4896d346ac32591a316d146ae4b382df0cc146a61e183c5234f041432b82dca34b1a941da51a387860f14323864905ba04145ba51a1862a45e28c7c7070e912d9e2fa918f16cd467e7f2860aa33b45c404b518d80060014144875b05912dae5b58fdb233e1b54370867e96db0f0c1e3828e96d72c744b38b6d06322cc401c830d16d22dfc8cf8b6b05be46848c6919d13b946865bf85bd23452db658e8b6d233e2dac0f481ef078a468459881cb032e26744d08349131946868cf86d50dc2012c7d6867ea33f259c1898309062e2db45bf8b691662467c58e91a12347410c5b751a1832e0f4c38287270f2a203c5be519f8dca1b541e38fdb22e5463632580ed231a0d2c8cd519d8c9603b48c6834d2337043c8ccd08b0cc1465e0e183aea32b0e4c54a519387860eba8c8c4d316dd463e1e183c70be217cc14b808d16e1461e1b290578bea415a8b8c7130e8d26ce4da89b3072a26e2147c085051d3f3e01f810f1f9e08e257dc5d707f1259e57d8b6922e2259a8c2c66122eb1f9c3a44afb95f62d2c1e183c712ce0bb41738b3116da0ebc0e190190565259e1e2896714552bee8c58b69230a259c5bf917516622bec8c3864b231b0b1c3b287ff0cc1462e1e183c523130b5c16a8593002e09128c3d17105e22da28c2cb7f0b7e16f45a5824316dd460e2df8b7ea303192c33051738c8a0ad257dc3c3078a03ac07682d516d1259e1e2917906c2259c5a5917303ea0f0c0f48afb02da00d489e8b6916fe45fe2df864b22fb19848bdc8070e9a08ea8bcc6d50dc21a024b3d17512ce0f141b0917783ea07a40b64967a2e645d459881f503d22dac57d816b02aa252c1a48966a2eb012c12285c50daa1b8433e51738daa1b848b88b6922ea2d2c5bf82f105ca2cc45b59173204d45d68b88b6905de2dfa8b8c3c3078a45c28b9c5c50cf945c616b82d5227a164c00b8b31048a2dfc1828b4a82df0d7c095816e8fcb0e7c40443bd877a1a343f250db841a436a328c6550ca136166c28ed3060a37920d2c0930402069284bc6ff212d45be0f58514a2bf05140b647bf815208540e847af81821efc3dd87af0faa1214362915e9f7307ec07f8fb8a2db062c3508510a2d71bd434051698dfa1a028b3c0c7019200b28b2d0a707a10db60bc868d06d9458e375851b0ae1458637e8fbea22f083c2519116a2bf083c25a8572a2bb19a409e832c859b3e9c01682cd06793986042822d1cc140a68148a7e939712cc24d89ca94fb456c53e851d135d456e28d85291351424e1059092a2b3146c4a341038416058a07fc10301fe07ea4bec5e9084924fe4be85250a5224fa4bec97d0a4e251a8abc131039545560c183a70395454e104839f0dda0d441e651518786060c0fd40ab8a9e02ac0bf802ca29f18c406b8490865704f4195505f8756417a852c2112149436634790d8a29b060c833463b84021ba4049863a83bb080438f873903b93eae7d580dea2970464094802ca293130c276425b80a6096a8a3c06d02c545162ff8294a2871ebc3ed417f82fe04740e651418276078289fc2c11b0d44f607c82d4a277053c2774775828a13ba365c7750d9544e60c181ce865719a41955137803e04d2879d0f30f59414682880e0a26b07b47db4817902e0692899c045015944c60f68512a25f130c7e947178e2e1e62896c0110eb944ae397878707a144a610e857ca24f1bfc2ba5125886a15dc2ba81e30d9a144a891c14302dd43fe10e90fea24308742bb47bd8f7a1f6288fccc7186e09bc626511d84ea38323f6c7c30fad085e10b86ff0fd9446e1e781a522331ce43c551178182037a88ac54d08fd18ee303863aa03b029480e511382fe060401647ab8f861eaa82fc18320bd44460bf811d039d443e04d8611221b))) (q (q (ReplayFast.packedGroup 6 0x121259bc043166d474e0428294a3a31b4436c86b6a39f1bd433e51cd842a02a46f151cb840a068a87ec20321f947263f0878d1cf1471632582c6a387009400b80aca37708843fb9037100546c653f91ad893629ba8d2c1c32265462e1978e7a965f1d941138741059217c45975189899613628acc32f05b2007c39e511ba2ea08e2885cfe50c11441e0428292a1ef070c81f50eb8be61d0256bc2250b5e2b5a863c3130f49196e353865aa1870f4c4098fe7101d091616f8244a13b009409a506181f204d22f3c5e70e8141262e7805304e609627ffc5b51ffd161e2c38660a07f0c541db503384221bcc1e88fdf20f9409625180c1041e43ac0704fd789f62c8a5fac1c90d712fce383879497e3114c7f54b379fd643b459b4be5811a18042214bdd803a02b25dac6df0da619f25d3c4691fd5261e0878985a116198a4a1c943174e26142948986974f1474291898a972b25844af851b12c90a7e062829e97272de41e84b898dde12e481f8b87a0c218f238bc71713692de684e878896df0844379868b0a360e7c3f28b6ba1ee1aba5b2cbe5162210845e64b63865e0d825b0c3e120492d76182823896af0c648834a6594d6299c28d8a64969f1a840c5838a92e30e841cd89708d631bb434586b0969b017c8634b498752419a4a1c94322b22512343c6f70d0d2d1e81982c8968b078c8614b35843a4582597c36305292cae2f78625205d2c9e151901496030b243ad905695eb01e42f991b09533175c1fb4a938df62a4633e86dd0c892a1e1b88294950b180422049b580f2116404b442f80f217cc21747b9860646dc0cb88050e523f5a39ec32f04cd096e2e7825a885f11642174329865e0b6212bd0491fe9064e36b86cf0d71064601d80351805030e12b80eb16022cbc2e0804306422cac0618b9504761d2c3a487290fce06445c48193073619920c9cb89166a07a40f78113032626d40e78547153213dc5c84193872a19920c8c3c31459030e2e0804307a6259c1e183b9078e2d145a48ba715ea03b411d87430e961d34394879702223fac0c7819b032606443dc8bf106522a1c5488a8507422c9c54a80c30a8a1cf454987e1094e1bcc2b84a87831e1ee41b28a87170d2d1632585c1008645f259fc5c1166f010c11d4b2f84ae2c0407585c100862cac5978b47237608ea597cb2b0b82010c59b8b2f17ea08ec3a587971fd611745ea4b2f81da17040218b2e966f1704021896704462e4c5ca87f70e961e5c7f5845d17192cae5958b35060a2e52580c25701d62ce458091c3177200fc0758b8b01da0bb4597c23b0c962cba580cb8b12ce2ce45808327172e0bb401f8b37238608ea59bcb8b167203b4176803f0e961ca40878151078a0c841b04b0192ce2cdc1368b00966f03b4176803f177216fc3258239058e1d943a14b338406446a597c3c3165b1d2c3a487290fce04448d2866296570bbc1768b48964f170402183d3044609241278b6a964703cc32684c0963f11442f9861084a3259c11183c3078e0942543c96704460f0c1e382c507262a1c128c251049e1cfc38085f100ea0a5a58dca2d145e0e4c4cd4b19801e0b2258ac395145d2a363f387ee8edb0b243b6873e95170e84528425784ae2d524d8c18f075d1ee61e183c515162a341c989b0861b0834885425796b210445af40eb84ae0c345b28257061a2d8c12b91a9061a2d7432491c516362c5416f8b550f722dec59783c3078a0b7400b80eb004a2c6433186a5236e20645954b1980822014394879702223f640c7844501691ee65b185a116f22d342fa87b9000a2d3c597830f16a61aa4593879716463faa3dcc5a116f22d342fa91a916ba192416f8b1f165e0c3c5a986a90cc62c9c40087b91fca130481d84f9088a2c6258fc5a123522d7432482df163e201433186a516592c7e3248b1e965b0f0c35486a716572d4c8d68b60962b46a41e183c505aa44f40758b1507860ebc0e484da963f1e5c58f84451fb12c9e3f88611164711745ac4b1f8f721e5c2608fd909f22c66228900d16ad2c565b28b5d16aa2cbc5a98b19162a2d8a58cc6db0daa1ae2186c3c3078a0c348c44b1580820f0c18186a9236e2a5454d880507262dba186cb1506120c3416f8b2b062247148d4896704462c645908baf173e2db41ec8649236e2e043ff85f50e82173c7ed8bb496330b7c4b3822307a62c7c59f8b19166e19245b686a91666198c2fa87ff0e823f6c2e78b44963f1b5416f86e1165a2c9c8e48b1f236e20143cb8fd908ba2c8a593cbdd1fb62c9a596c6d50dc2179433f4b1597722cb47ed8bf308362c52595c6d50dc22cac8c591c99fb619fa8c5c3092315471e3a7825886230f0c1e283112279471612b91c50b6216f45da8b551fb62c828e2c257177216cc5b28b2d1fb62fca12bc2570b82470e2dd8bb6a383007405851bfa2ea3fba8ddd1bb08ba2cea8ddc74b0f2e3faa8dcc017004a02d212bc257235213628dbc6491fc5095e8d4896707860f145bd913d0c8e168416f830b061e46dc5908baf17722e5c5cf8b7907b209ac5c082350e861d2c3a487470e1e1f9c7f28b01006a095c5cf8bb9078e0ae431991b9176d095e4b380530e9e0f0c1e280d900e6095c8dd834b147646f61ca865ca377259c11183c3078a28f4524828384a20a0c3a0425792ce0f1c12b834b144946e635485f50c15) (ReplayFast.packedGroup 6 0x4ae455c849915654ae625084ad156105ae101839d02d644640cf52b7810602040fd52b5809202b247ac8f7093623d2959c10106e60b52958c05907ed4abe2fd8292822f3e9408b802ca55b06ac05a52ab85962d240f5833ca553004c00e80b4a54f49dc26c52a5829e49dc1a052a38a721432950c547212d152e2a59096a017062c805529f8bf60a42805c539201547f61d382cf23f94a7682f89daa53709248ae52998722276a8a1c49b07de450c2b952978ba617ba8a1d14321cd4a5625a8ffea1e700841fb43cd818a126c879416b84060e741e64117822e05aa807c497201d4a4e949899b072628b27f0c6e50db21b8c36e86231fc208b4117928ea5270e741c8899ea5230cf419d814b202922d636c86d111694a3e9478340898b1314276456383d6158a947c1eb07194a360228134a5170b2c1c452898a9e074a943c22b045e0cea942c6d90da21ae2941c6d90da20eb435c46298c5a18a2940c9ad07422a0a93fc3a313413af676c8ebd08d6344a93ec6d90dba131432c527b89da13a40a683f6a4f30f841ee84e8a4ef08bc1f086570b5520c641788310b55223e446888f0b5549d60d980b4a4e7050c1ae9064a4e30c0c70b526f80ba0d02936cfa909dd49ae2629052a4d3086c2be5267815206140e64fff893624123d5cfff0f56403a666c139199943ce09e83ef0cd243ca530ca6114da12545334a61894e126c5305265874226aa1dfc68d077d428637982090a4a42848a945418a82432a931c3710521498624f84ab14c1497e1658fdca4bb39c420d8e64a4b7053c1a052598da21b7433e5081a10215c2365cf511c26357c1788dd8877f0efc33486cb22b9495e61e82ef18e148fe09c923ea4ab078c28850f3a1e61212929c529074241f2928c5430ae9493e24e8a6ca12704e4849524d85962d22925c1eb0681492637990a10f1d491e3778572865b1dc41964a47933a0e84523524580863faa921c49d157148663799218a48312742598a6ca47f1bbc2599218a47b11441f2523b829e0cfa91cc4b3120d471e0218238a33f471c3a14f5399923e342078f5294cb11545325171a33e1d1a761cebb18fa100c76149fb84060e8440447c38f861e120ecd171046d06a625089fa834f0dc418f4165834e075c0d4416182ca07640b05237899e13b291ac305166d44fe89f89e4a46703b440d523191f223d4917c4a111ed48b61d380b4a457016c133521b8106486a914cfe90681489e9139229083e104461952299bee106461b52279872382c20a8df895772ad455f8497157548960c5838ca447017c80a52219576126c55f521780b6485a902c6d90da2481290fc4c309a9481e10484f70936481a5eec01317b948761a889dca43706c4056521989ee424a90bc33504cd48561ff8dfea427084490350fb810606c405a47ada1f61eb2908d21113c11e763ce8572a4230fbc4f1520f9472181c518520d839202ca905c0f5026948262a68551016541f683e8fdf0f1d481e37991050f1d48162a286b681ff03fc265520382560c8a04ec9e7129213cc4f14099813a000c04c4717807a1c5c407520189ee25228ffc4f712b147f60c1838894a347f41cf839114a147f6524839914bd47ee4ee89eb072a276a7bac085016135567a28f7508a635528fcc215039547de82d847aa3eb192c07682c8a3e70444007809aa36f03b48e2517393d62634884c3a113b943a600e82928b9300d42e450df896e437a870c5bb22e5095e01d825695eb112c57a45538aa61afa666c4f71999196e2db865a9f3b0c0c8db47b98b6e1ee23d7c49f0f5d18ee258863a8d830bc43604f1b85e23e72200cf1b080120fe102883ea19b00ec11b4bf1807a2fc2343c3c30d0d2e9e01e8ba6963f16e458f4b3187822cc2807c0c522113ffe0be90e8916b153435b48b3841e438244fc0351ffd096e139825a8323010c0c8436d87360db244dc2032199204634f8810901f0f4c4074803844a200a3fbc2210fed1e3e379878e90b7033480748519136126c44f484f90a2213c459839310b5213e1ca83a1109d214645788b5073621428f8c885093622328f7c04908e6426a59bc5c1166d47b603b85f5050d47ae2828440a27719dc89d45d58ba617543734b278bb22c9a8f4c5c31f993d5e29e8f56a3cf15c48a184849eaf130c0c285109e333c6425a849f15b93c66498849b12413336038834d020532be6668421080e32ba666cf570812333249ac935082a102478c493599620ff4651492583d607940e64923924a248c24f84b715c1248e4928923093a24d2492c4b50966126c49251e58bb60fda48ec05903f5246e48d84b50966129c48e491ba3ca24d4254891aa3cb12dc2558ad4a3c7127c55c51e1842a03240fd4cb5a3c2478c78d840f1969478e8f08401193e101c65351e1a3c63c6c8f08cb4a3c7100464d51e19e36108478b51df86b6098a8eece0f0812380a65accb51e5d3c6e20a8f1aa3b7316c6048cc9207230da7a8cf5105da0c147524f519b5a0bbc6be4f1b8836100c7a84cb58842102478d4401996a331c2008cac996b104c1fe8cb48b9309b42e48072a3b3194416d483f8a3a15ba41ec83d107e16aa8ebc7cb0f694496892846708a23bf2892cee908aa3b8286fc61b01821e2c3c4871f0f621fd486f80e08c5318a42d545358a6a44921ddc6f30775475606084a50c36)) (q (ReplayFast.packedGroup 6 0x37a6e2cd570915370e2cf90f29acb04940e74d5787f201647db4b15945a2c5451c477b873e1bb45b591528ec31b64366864486df053c89d8fd31a0648a210dc5ed0bd602da0ebc7610ebe1dec3c1836f03ae42aa089c21b22c10436089800502192c762eb85ee93eb2c7411949c39f2e103c7ae498f872a263a1cdc99114020e6c4fa49bd937a270a69fc5b71f391ee601c87b8898b19cc26245618436158269dc61f21cd34962dd90cc9a2b1a6c8fe45418d2a1502687c67324d5342633b923a9a07178c9114d018756453267ac3dd1f711db6113876c9657159c5954caf8c62189415a4c5386aa294a628d2df248d30ee09584dc8ea734ec226c44d08ba1d4a570cae1187611742328d0e987734442358eba95c33b44760845f1a29174e2e985c30bdd2b562d58831111e13cc44347d388ea426a3a9c7d308ca349213ec27d0ea61e1a563ca5325b6268a226cac7089a117c7924ac79a62111c69f4ac5a54a3f4a537ca6f158a1f2c24d8ac694df2b143e58ad4941708d48ba86648f972b14253849515c1058e0b18733079114460f585108f2714b43e5879293ff31444f449fd843205b20d4c6dd035219048e74977995e1d9e7bd8f4b081e3302388cc3b1b8609e41368e5a8bbb177413147079c6e32441368df0835306a450590990ba61b8e2e285ee83534ba490286e312ee1b6436886b9062a305c183838f0352474428b83430d4a0b7c36e8dcd056a29bc14c862f0c62473c2f785c3244e1c1c969871123b51c1e60b82df14c227f422287110e0e1d9a4fed22120e2493c53f49778686474428b86d121520ad431889e918a227f20d4c6e31b9a0ad431880cb01d207f410e8219035227fc2f2897683531b6436886b9071e1b748e785e503512ae64a689f9069627ca537c2a7056909be66a8c4f04de30e2505c6d90da20c4c35c49ff9b9a30fa383c5bb20723fd485b8c650e9216243834767982a2fdc5fc8bff14161fda388c2df0ece29bc4ff91ed0e221d746af8df31bb129be13690391aca387c0ab80ed04ad1d9e16f876704da16ec11d8d091a06282e3a4864b0fce197a4ffcdc91aae27fc6e747678ece34044ff8cf492ef1b6436886b9071e4a0c4bb8615116a282c527ce5320263322505cab91dfa29fc537849714d127fe076864b149d27f64ee83bb13cd06a68e88517068618540d489ff1422286445a92bd141506a677e81a913f91c467fd871123d930fe61f8e5d1c3609b46704c3f9b8a30fc1378c529b8b09e46e24e199dd2296a683c21901d133fe038816299b7277490989e698a312742598a0e949f206c845865e8c6f293c52e41a98dde18dc3fd87fd0fba1e342b892d5035130ee6288c3b04de336a608ccff04da341a5fdcbfb04de3042679ccff04e633ca6e1ce1904e6370a896cfa520fd37166e282731c35447e23b86b69c7703bc8964e338bba40526f9c729246531863258662988731841378c4296f3192433149d393a63254618826f188d274e4e98df304e636ea4e9c26d04f238ea2e4c0530b911b8e45a86e291b731fc6f3826d1c651b8e4e986d90dba1b943719047239d230666182791c1522f645e84a70966230245ec8bd0952236a4e9d2050db21b4430a86dd056a18c4340835f25061ae435b91cf06864aa41c785170bca47a48f292bb223e4bb45bc84f713a52de65bc8a5aa40348044f352ed94ba0eec53f52d39986382c1368e4ea23f107c208840519352de65bc89aa9c6336fc7184e2593ce41c44ee4dbf9b7e389461b4dbf84e209d46df4e319c6237941368c7c9ca3394488f4e2584d631326e6c2ab056936e66e6827304f236e26e6cdcd04da3892728ce5104e609e46df4e519c1e09b4728525da4ba3154630841318b5497692e842125a54bae9758c95190e104c64652eba5d6108420d8ee2a5d73bac20a8f06a5d31b4436e8680a5cf3e940b952e5807e3072971c5bb04714b862dc8dfa9c9301540298e4893a7428c4ac497793a625da96fc6ef170d2afe55f84a909662aca5bccac50de22de485652dd8ebe0a7a95ec497214525de95e8976a5b70e4c52552d98da242a2527ca4f13594b5e00c80270169490e0bd851d2395488691084b324854b5637883d0a20b441473c52d3882a39a255fcab5094e2afa7efc2110de615cc7ef90a49dd33ba44d552d182ae360a84cc6d10dba19fa77ec6f10c6e42648554a4f8726293a774c39314992abe0f281f301d11126557845b08923b82557cefd088e3ba24e9d2bd0412080c4a249bd93a60e541d089bc93a72abc1c989d2a59f041426c52cd8d1605ec2918500922b45242aa490d91ca2452473c53b0d6d239647288e7073624321ccc39707322712472c39507422392965c2ff1b594b261088572a0d3048c83452c787e601828f1c49b124d244e8f18912a4db30e42048e0081f703ec26a4ac1998649b47654aad89a20c824bfc37d06351e76259849d12fd10963ce84249387270c556839b15814b1675282e71c254b0e6f78e7f05de3c2a960c4531b350efe2ae83bea57f03342464f59898e13b2658d2bf1eb210842038cb09eb333542048f58a57f330c7a6840f1f014af61088205041624f295dc93519863cac2018f4ca573330c795841b1f0149b60aa8da48bb7176c1fa414b8192052c0304abba4f249b24dfc391073a0e7c4df497792ee07fc4e14ab99576) (ReplayFast.packedGroup 6 0x1b9637281f90daa07a41e382b50c8a3f6c07482b2813700e40cb809a91d716ec8008d2491ab0f0c82d8b6d1752116459048cd87860f1418582d491930f8c2bc845f08b6354a45ec5f50c21205e0258fac8f930b7c12145678aca159c286469d8bb217ba316c4b9141d15de2df911b16f1155e256914c8a6b19242604515a33e08da287c66f09d114362eb83f489cf0514264c21302d910d640b86ae83bf062c35083888033077c00c8435099200640ef86cf0a6645240f28576899300640ef855f0aba132429985750aee1bfc10e8adb096e247a264c01903be157429a8533123215d486285770dfe08742648917096e2b32264c4ab0aba24bc49688eb0c0e14ac5f744358a6615d21f8c35f02e1006600c83f1080a107c58243f1977a102458740198ab2157c00c855d15b213241f884350ce649ea264d26b0bae1f2221ac5590abe006446488c70aba2b640ef928307ee1a642d5801307e247f41f5843b25450fc626181de8033077c00c84c307e110b6312929687e347f40ef83f1086a139c935928309922f8c2eb842c89cf15742ac91308993077c1f884350032107c26484cd0a1d13260ef83f1086a49ac94184c9085b0fe402c842c8993175c58943f18aba1564466801907c24af456584c9095216642cd862d25be2baa00cc1df0aba156400c88cf119a0fc421a843d257a2b2c24384a915d613242cd92de89934a0c1fc801307d647f21f8c01903be4a0c1f8851503da10b62648fb687e3077c286855d0ab2006436c8fb7019a24ac255869c8033077c21680190dba1b64243916f09d9006621683f107ba077c941882703e63edc21a84e70a121a6400c83eb09a9139e93587c9085a209c27381df03e63edc21a83f107ba3f4c94181450aae07d437388bd1f9a2abc321891a917b22f494185570ab240c437d867b157e2354555897b20520d2c5ce48d597d2481245ec6fb1179209e33784ec885b13ac27481f30dba12421f3c2151bc5077e2ac81df0ab615745738827250619bc27683e7020e135c26c842d08e22732216c5590ab62b447e684ab155e24c21f3c8270ab615642ae81df15ce19bc27688d50abe2b7446b928307ce107c21689cd15ee1d1402684391f5127362ad85590aba077c573855f15ba209c33784e907e213b40f992831f6e1b4431285ef1dd110b62088b0287cf077c2ad8559104e1574573866f09da23542af8add11ae4a0c58b8bdb168612f43da87a107ce2ecc20a8b0e87cf157c2ad874507ce11147d48075087210b45e241df8ab6157448c89cd15d21bf40ef49cd904e24ce33784ed125307948b0480d901a16aa0efc55d0ab62af42ba90a9212a145c49489cd0742077c39b87851135077e2ad855d03be06949288ac892331be477e482794f2209c45cc5431be5209e53c86fd14f22b7c1f092830ab6155c2ae90a91f7e24640f489330c4a193c7db8491104e12ac56488b91585209e2ab864f07c2156c2ae882712522b0e27183f120061b9a499c55f0ab62b0c255892092332b4c49984a912312b4e25584b715a52b7e0f385771f7e1bfc2a18adf0abe156c25484b71586033448c4adf8abe156c56f8ad3019a12ac4994a798ab6156453c4be988222fa2898c48b257e189449584b715d5143e245848d0db244c2286c50d0a1e1b6489a50e583164392264c55d0ab223342af8ad90ab62b9c46786d90c4a18a457584c90952143434ec53915951a6634c869d0b554bbe3128fb6a5db16fc355830116f14b7e37d90f30c892e9e2de8ba6a5b7033424852bd8abe15742ac8acb15b212a42558aeb10b624aa952c2a31a0510ce23983ea815b011c056407f8abe156c03f85f708654a0e8fe85c324d61f265f1841f162510ae21587c9244549ae20e8421161d49262c28608a4771bec32252338df63ba2244c489256148a604380b0897b19242ad855d0979475e2ad855d0c92488c8eb84bca447156c2ac852ca3fb47f4902cbb31607107c58151fd882a104458750358ab61574324903507c914b6353852ca06b40d425e4be988ba2fa28f2c081010e3eda215c55f0ab617cc215517d8b9617ba297c1990a5d459621687c99f621f22829c66f20a52fb637f8ff8962f2c5c20f8bec8c9b193416344318be610c23ded2470f7a13828a6c6ef0ae1451e1089248a28b0f1433886e6950b023454250cd80be4332879c5ed0bd616aa873c019004e02c286ac8f100da252a866c5e307ed40de81b823a91bf01c403788de8ceb19d427750c986f24512855c65105ad36de2df917c889f36dc6cd844f1b45193e329864f0dcd426e2ec8266a0831a5c1c65013841a127c8644b9b818a41025cccb9b173207ea7fdc7370f0a0f227dcc6f1042212cc8824f9d8cda19ac2d5410386aa040a7cbc3ed09c1038610680e09e970d7486a4efd8a8a15d2774c66f0cf926d628b83ba8f3f26d43cf842e8e67083403580e1a2ca0382081c06b02061ccc73c4e5d840e451a72dc6c307a12fd63778bf49ca71bd435b4bf5841e12e42b940998afe443404c480d804e110235ec0cd0c4a3edc37b821501d247340528bf50d7a3eb432246bd8ace189440686f70c8a1bdc8f486bc97eb1b5c37b8bf50d6d203637b880d0dce1a5480646bd81221b6c06181c503861af270fc66f09dd386e2de87050c9626126f9c6fd0ae9373e11582ae9b9b08341e74dc9a2ca)))) (q (q (ReplayFast.packedGroup 6 0x3d2a0fcd0a701b903ae1c990ac812b184467b904c800f001c5d2809503f20f0c1d886db0daa1ada04ac0951652001c5d281c904a102561e38399170a01dc1228b5f00762f9c18882550e961c5404a80d9078607e40038ba5052216ec3a38fe5057218cc075860a84ab09145af8be704aa2faa1cccbe7048a2d7c01d85bb05220c440038ba503f20f0c1e38b7317860ec403c84590d4a443a188c007174a07e41e189b084ab09547fa429187860f1c2fa85f3170a2dcc5e1425583f20f0c1e2883884a307e41e18007075e2e92111c9b3137e0e644dd400784a22d040fc83c3078a0f1c5f58303048a2d7c01f85bf000e08ec3a187490e9a1f9c5f386a91a7e2a544518a8f15122f648d48b9101da192c1b28222800f09145af825116822fac181838f000e03c436d86d50d4a1aec12a84cd17b1094600380f109a60f0c0fc83c5227a2e445f582eb071e1b6c36a81e903de2f7c35d86ab152a2a6c1b28393170a26e45b681d0844709445c241f992ce07d40fc81e903de0b7c1118b9123522f641488bdf0dc22e943808b4106220c2c5af8b9917d609ac97685bf100e1d3411a47018522088c5c891a9020e135a370c223172246a4148830f09ad0a461118b910daa1b841488ba5060e1a02148cbeb04462e448d48bd905be001c07886d50dc22f9c35484d3168209545af83090d01095632485bf007e094e8bd86628447088c5af8245800e410c078422384462e9416f83c3078e09145c28b7305222db45f38bc30be22ca42dd8459216e1aa45f5424584462e944b383c3078a0f1c1b28a23123e28ea111d1a1168203b41118b5f007e0b7c1e18beb0c961fdc2df8b2c84471b5437083130d01001e5f3800717d503ce8c382e71f6a1d0c7fa40eb8d4a0ec2003c5b907a60f0c1e283c7000e2e145b98bc30be62db4594803d101e01e43c887990f2a1f9c0758b4101e60b7c178830317222e9416b85a124c503ce2f9896701e62e448d48cf917b103ce3b282230c9603b43a0870104aa4712075c74d12ce088c0758b5f00960c445c8864b0e82173c5f086610b8a0912075c3c3078a3fd416f82ef106d001e075800717b2094c07940eb8b722d04075846b101e21cc3b48b5f10ee2e42075cb410b720f8c0758b910ed2094c7ec476985e21b96325908e84a711745e44007800e119c3724007a3522e4432585f50b720f4c4b38223078621cc5af887b1652094c5f085cf15ae16343c887691fd6001c5d28319232d21ee86186e5899e2f7a129c8731fb62d7a079c87316be21dc5c8864b01e61b94129880f1d922ca2129c5f50b720f4c4b382230f223ed43a085cf17c23f6c594807723da094c01e870090ef17d42dc83e307a6259c1118311235203ac5a08bd9007a01dc40780ef0c921e443808fb50e82094c8f6487387860f1459b82df10730c141778b41106f44f45c846e587860f142c986e517c217145af8b3705be0bbc16b8b908dcb106c586464d8ca20b722e3c64901de466a0edc2a92029038e2f9844b0c21037606e81db01c5118e376817b0a462cca224c20d018241448ea442f8ae21fb428143b989ee15ca1b4c839106e00b20b0c161041244aa19ec449224a3c22163c46308c234c2162c0f30c990b0e22e88c8850729ac1ca8a4a849f16e42d985bd1f35093680f846508ba34aa125c22d1b9d08ce89d8d031a11075e338833c809f013c2e383ea81e31b945aa83c5122e03c40eb8b7f0076093459c823317162ee4182892b145508ce4b383c505da08cc1258a2a849b1b945aa81d700762dfc078891712ce0f0c1e2913d171608cc1258a2b05de2ee2125c22305860b04124824f10ee27d2119c3c5078e287c1608a2083af03c448b86e507862c8407580c316da2e2c5c08365232e2e7a078c2df122e1b945aa8af312ce0ee41e283c704662e2c1268a21147a075c59080c316da041c5c0836506d20a6c5cf831503862e5c5dc899d04d616fc3258203046a067c3a187350eca1c2407882c683af0b7c3728b5503ae3fd45db41d796fe0f141268a3d078e28841198b8b05be245c3728b5507861d0c3a38fb11fca092c0768b3905062e0482d829117522edc2f888d50b7610bc85b84310c1a0a7c1ca868b03ad0a0e1e2824d04662e2c48b86e516aa259c1b28b9f062a2e5c13589d884971d0c3728b5500762dfc1e2824d10f60f1c510896704461c0412589d8849b08cc5c582df122e1b945aa8967078e0b0c1938b9705062e7c18a8b3901862ee401f8b7f0fee1d0c12688730492218a126c96704460f1c380824f049a2752141c917058a0b0c3728b5507860f1c1b28b8120b62db41488ba9176e2c842f883d711aa16ec7fa803b216e1d0c3a6839504a22892119c2df122e1b945aa896704460f0c1e283c7234e03ac5d7803b07b224b459c830b061e2dec5cb8b9f0c8e16845dc826b052216fc1198b810e861d243f3892f237a0a0c512492f85be0f148de8a3c925b0b7c49583c50786469c5d780ef01d61b945aa81f50dc20f1c15982b5176244a42768a43125a2902495c3c50786469c5d780ef01d61b945aa896703ea1b841e3892b04920acc15a8bb1225213b45148a27125b2edc279825692570f141e191a7175e0f643728b5512ce03ac01d8b7f01de088c1e382330e861c0412789d4922f245c4b383c3078e288c48fc24913b5245e1e183c51475) (q (ReplayFast.packedGroup 6 0x233c2a386fd151214cc42a88b7119621740bd88c5085220547fb88d10f8e44a439d81a510490c6e19582c105c60e3c28b85a70b2a168c1ed859d07c2220418d888f09b22154083812b0ac220f439b878520e621b218dc8810422234c1c782bf0a2e0f6c1f0889d1596232c18d82e505e213643f281c70f16215439c92428637232c469877b16de421c1a288a885c70e3c28b83db07be0f842a885450a76153426c8855119e232c45b8107040a05ec22690810de62202160c2e310aa0cac28b83dd07be220416088d30a8a14ec2a688cf119622dc21786f3118a22243b98825073a033444e81a909250b0615f85a70b2a168c2ce83a10636227416088a9210e20f4084915322321582160c6ed07420f7c1f082c1068a22c44fd90e50f161e1446587390fd21a2c46c82f10d5d0c6e1d083db07c2136418d81070686158488c89fa85c70cac28b85510a8e153c29e88d3119e22dc465888f113a22041ef839f0ee6231424b8429228e0b8c6f6432b94421b1c19588550a9e22dc2a388cf0aa2234c28b85a70b2a168c1ed859d07c2223c44e84d9024a20f4440839f0ee6428424b88c486571b1c3b7832b090200ac01180290036140c2a788bf09e60da2281ca2710b1120624084f110b11206092907486571b1c3b7850309e6214c19586c70902212c4478897106a22940928213039622040c183951131225e44785a70056225c16c8881073e211c09282131361225e564830115a1223e098907490a71b1c2a8884a909b0f741ef83e110991dbe2a185470edd21367b684df1e911dbe42983db07be1d4a240c4810ede114c42648898a76232c0bd8517012612bc0d0810720e91b1e510832b07be1e3c36386fd0a86151429988b711a6232c555885d118a10a440a8d1911a2024c894882490bb27d48548255112e209431d88d08d8f21743c7832b0a8a220427a86c690bb1e3c19584810ede213422985330a8a150c440818f1175215e79084df1e290a4601d8290909b0f6c1ee83e11dca137c76f478f8a06288427888888ee70f741ef8773257e20923b9c8b304aa23423b7c3dd07c2345c26f8d1c8d8f0e841ce8847114a04ac1af83228a07169c2ca85a30b3a223a240c3dd07be0f8477884df1df510be0bd82050ede10bc24084f1116d12064408497085208140bd86f30ae21f543e085030f521202281c6f3040a063c1ed83e109b2041c0959081073a230a240c50309fe1b1c26f8480885f169c01580230b2a00a42d1859d003620f41b48429092e22043798571085e1f5436387a90f82120426f84fe8edf13cc444432b91420b7c1958a2315850cae45082df0056006c46a9075038e04d41ae82df0036071c01581351102041c1a1838f0a2e0cac42a82031ff615861ef83e12106236445890e511950cae440838f0a2e0f7c1f085610656213410183c90f161ce484188d9114e4394455456191020e3c28b87730ede1ce43c1878f0ac2215c46c885d0dda0f2a2b0c38f0a2e1ad42b0853b10b2235c46cc20302f6068a42bc38f11022b2c46588d911560cac3b787830f1e27ec46b854710ad2b2e1ef83e121ca14f41d9477b8b4e16542d1859d107a232c469868b0ef5235645082df0b4e00ac5668acb05b223541db4acb91420f741f0888915922b4417d8aca95a30f741f08ea709be3a6a566c1c720e92b2e73a84df1ced2b261ee83e11bb6137c6eb4ac3a0ea00ac00d8ac2914341d40e388a111860c3c1ed8ac907fe10147434ac987ba0f6c742841918d5230e015801b026a288c44e48a18b4e00ac00d88c3061e418416c84f111420d7433891689187230c1ee83df07c20ffc7498dd71d2a343474d85c10c92423c5f848c387b60f741f08e8909be3a1245dc51707b60f8442988bb11861364101817b1136041c8d74ac583e21b9a561c1c702692af62e091c68eb719c419d42c986ca0b243ad904c92fb0c0417f8db28447088c4be4aab874222022e8c5d10a292a961ed83dd25752a6e1ed83df08f52a5636b86cd0d011eae28c87aa951f083c7d585709513150c51d425587ba0f7c4df425184aa094253cc33704cd29066798279182128ee1ed83e109a9289e279882a94470f741f0814509d528863379278943f1be42b049f58c6227d23d7c3ef21c613c43d749f587ba0f7c06b8492939b07ac0f281ce937f189424549bb8426048c0e749b98a360eea0ebc2cb03ad26ce1808ddc93630d7489141a7834e0c8a111c3a1044525f611189bf232924c659b8eba925f3b4c70982f31e1524b6496830104a124b64968d6305d63562496c2e90606377a495c4f712a51eb63d68d3a923f022c22144db8a16136a48bc49b1549237633b8ac491ab19c48b548c99422128c50c48a38cde3d6243dc1c3251921de22e844b1e4521ce03c809690730334063843e906f192c16447d986ca2c64144479b819a4bba3c8cdef04ea32323b4c4b3248e1f643cd84b312f91c060a1922a8dc31b84477807111b91b86037806d12911b5633b925a8d771714813425788d6119412b8e86873317f42848440862317b47ce42b9811a1804149425788ca11b412b8ea109a635f2148c6491b6d095e232846d04ae13347504257852211942228e9d01de3a9474f815704ae013c6ec429188ca31b212bc30504ad09561778301060a35da128c25105da0bfc74142519b220b9c6c042458ce2) (ReplayFast.packedGroup 6 0x4294379861f018a1e2c14d87dd049221e40bc91f10ae505e600d822f04561b542d485970b4a167c1228ad4804f0a740bc8733004e1af41b64027853a05e42d2836b004e10fc2a083c10496220c442888b048241ec44643c1845e08b414e8fcb10f90dae0bc8553053907860668fb682f321240bc829d03c2424439941e1904208bc116829d1f9621f429b887f06d605e40bd855b0496080405f829d07821be438481e10d8e1e0c3b1877d10f237341e48d870d8a0c9c40546f9845e08ac39d88790daa221c09d86f88e7704e437cca1f105d14de0bc829d0a6e222a363c24b017e0f04117822b0e121e0c1e483430eb514de37c853686d70dac1c9887e86d708bc116829d1f961dbc457433b80322e3a150c5170d7d0a6e852901b054105e60bc822f045a0a747e5877282f322344248205045e08b414e8fcb10fa05e419d822b06da0a6c713836b10920a74125822b10fe42943c587830f021d7c5cd8885019a1ccc3cd84270d5e222c7d088830a4e14ec71c46af8a3a1fe214dc87f10c2429414d878a8ccf00ec2aec2ef22fd0cee117822d053a3f2c1258299045621fc446886105660ad43b786f31c421574124878310f21d7c36a829f0676216c442446380322e8a1b6c24b05320aca14ec29d06da092c14c88490566092c14c92a105690a761b6846304960a642d4822f0b2e1694115859f10fe224c430884910fa22343768395042242943c387830e5e1d7c39982b3042a0a744b38b9b110a216c0668e3506761b5443c8ccd094e20c44418fb3077b02a45a2433b8042167c1fc429d8ebe092c11780210456167c12488790daa0a7414f888507f2216a14ec01b045e08ac125824910f21b5444685590b52165c2d2859f053a0ef43338341067604dc0a18343105e2b5467f468d842635922aec22f04560f3c1e590a504120d0c43786c710850db6231818f109e224c357822f045221fc43e888d0dda226c34681790a521e2c3c187850e721de43f491cb0aba0db2357c89308c6063c427824b053208bc114887f10fa1bb444d868d0f161e0c3c287390ef21fa41b687330566425c28b90830abb1abc08382f1064221d214dc24b078208bc1158249053621e436a8245110e20bc2ae91408e67092c14c82b489271bfc9284463912608bc11683850306212423183a110fd118e125849308c6092443044938e6621e2231c22b045236ec1178e27045a38841c28183070e1a24217836310fe218444588490692148c101846309261ac401d82ef0b7e40dc82b4733845e08ac1168387070a1b5c92546c786923094456449984e23702125c24b10c10c360e681310761092e24c888d0fca1ec41158871049608a443f830d1b7e0eea186c22b045a189c15780b90d8e0c3439d90a50f16221438f9012861b145c115822d0c4e0abc05c86f30e6607b440a85170b52165c2d2859f1062224c28d888b085e42d443e80910619205605c873303da16a411785970b4a167c116904110fa20c440a90db012242d240ac38f072226ec43a47e590e2092c15888208f6321c412582b109321b1c3d888290936208a3d8c87109321b1c25a849f118d1eae82083ae8f1f1bdc32240e181820382125c24b057915f609881cc849721c4065824b0b2e167c2f79258893321c424c857d0196092c36890b08ef717a41f743e1841a1bc41f0473b871e1cec3b9c87f0edf21241c9887c8e6b08bc11681e303ce1cd41c6457d90e212642be82bc8e7708bc1168385070e07b439ac6d9049515f6115822d0c4e1bfc15781e7215d1266438822b045a220c2be84988c0f29045fd8bf889331cd4363849889630e546e64499a1ce42e448c88910c0e12646a588210126212224cc4990962208a303c60711251cd606592d9049515f631382af03ce15f2399c3550e651b1e06b8631049510be0c5842e8cff087485d463b8c560aba090c01b0432048487a9167013e03a22d3c01b0436411a2d1c389070a17fc88344a18422128430d83ee8b3b09cc13c8dc08b2b0a8c15a4503810e4372249c6ed16d60f2a1ffd2bb0a06124c20883ff195915be37980e08ac30e7c4e3454780361a6c34f90f28a8b1514206841f1e9d151666284051965140e2498c9b080a327a249c40d083e106478b448188ea1352226cd1b1e0a06646c6442f845e08b4350838c8853035c06682b287df1bc45c943e1a1be4b521efc71d07bd0f3630f83cc87bf1e241e441a58de606921eec7b1201d0f6e37a867e86d319c419f432b8e121cd40cf431b8dd615ba171cd551a823c9c22c8d328583082496a4241892e1eaa0d2d1c9259102be30f914280530e9c89c401b80362a92011c3472535006e51d878f0a8e150c011802900362cd4057402b8742118a011c241034a00ac011425587de34ea011ca9b0046069427888be80570f6c1ee83e100560954160845905c634a2015c3dd07c200ac42684531a9e137c69c4023834a044c01142e389be348a160c3db07ba0f7c1f0885684ab11ac22882c080570f6c1ee83e11e6a137c78e402387ba0f7c01582552252151c2a18533004613d441588411076207c1f78429012634d2015c6fd0a8e15142a18533004613d4422882b108e2104303884d085220ec4fa90a9106618ec40f40238056008c014801b09ea0da2160c3dd07be0f8469a84df1a79069651082c105c6234c1c785170636))) (q (q (ReplayFast.packedGroup 6 0x32c0fd425184a220946ae48c5882a36f2461c8c30966127447b92db141d230e50c88f909364b6c508435986b241a245fc3711fd122ee06982ae864f0a8c15c42e585ca0c9a02dc05b00ae07ea45bc1050cae0ca21bec37d03f522ce17891b6916307ec3e588ac906316ec11a45678ace20c22d3c5670b4d22be2b390aa915b159c905464d8ace1932455c56723b122a62b392b68c9f159c32748a78ace4512452c56723c117562b385d49143159c82346518ace194244ec56719e922662b391508d1f159c34748978ace3f52449c567205d16962b385a4911f159c554488d8ace3f12443c5671f8503d62b380f490eb159c7dd46e78ace1b9a0fdc56703f503fe2b3864f01fd21b63d886808c27159c41883f6812f003c00280968317159c82d82b90c020234116804908e640348f78f750c2620e48b6818b042a33d48a746df9fea00ec8ce46d38b36164c2f745678da62d942b38875177d1b4e44386d30dbe19f42b3886d160d171e0ab85c6911711dc8f4488988ee3f32443c40d083e2ed42b38bba910b0c2411e4883862608f2440c025052921fe009913690fb004c80a4327864e0b1243cc5d707f521d643a886d881a21b243acbcd080a10245884871807636da436c405161514d6218800f0a6921862df82ef18c1217618082350e921d1c3f38fe50cc6162481d485985e2386a42bcabd0b8243b49224855941a146c503485380264702427c54d20ed142629283ba89b7142426d45578a32155a426c97112760e5449e43f182560fc2425c8dd1a0644ea262c4c50bb5211e32585b70d5221162fa88438cc61ffc7da87650fb10f962de84670d4e2fcc1f2400d801a0524275484188ea483241ec18b0d422d3c1c482b903aa439241dc6ef0c7920d637e8fb703ce3efa419c02310c11c862a4816c8a7f14fc0c287209063017448e482f8dea1dca415c6cd0db2151c3224721842a1c82414d06b0bb22ed2412cdf505e2374a411c0d5005920862a686be903f084c0f581cb103b027c05285488d1b14f40c2868c8ac7130c8a4853b0ac519ce681848f21991296252922e8867170c0248432801b13a489d867305b10006000800d021d205666b8f39082a3e0a406c5ed0a8e1a640c6437b86f60eca405c08325590c66299857b03ca4522090c11502410c4618c82428037006c18847f98036203234cc01b0d311f9600d901c8f97006c889421b8036086a3d8c01b1f391e7e00d90f28ee3006c973475b803644b208bc01b022d18a600d86288e67006c8b342cd80360b32357c01b229502ae00d80aa8d1f006c7304623803641622d5c01b103916a600d86228b4b006c81840b7803602da2b2c01b1f4d152600d8fa4885f006c7d4402d803600b219cc01b0b5507de3298507099507c64098a8d0cb5068e01f855c8047092c14c82b303ee008c1a4887e818b19bc34040238f62008c06c81a310fa07dc4b38027071e092c14c82b510fe03143fc88490dee06a410183c90f0e1e2c3c187710f021d7c8ae8b9b110e22142b2879b03e21a5419c41f18036109c2d485970b4a167c445880d0d1e1524357888c8347009c1c7824b074e0ea421788491126222c43f82031136148c01586b102f61e2c3c187390f021d7c0d190c1173600e43cf402383ee1ec44b38027071e092c14c822f045a21d41a382b5056621fc06283af076e212437b86972082080c0f883c90f0e1e0c3b8875f00462e6c4438885195e0ce633786e683ef1ec4117822b10f21d6c43a81f70672309441783530e661f2c3f288208eb71d6c43c47e580d631123d8c7b10fc91fe601380c507691fa68ee8c3c8eb708bc115835b0eb51f961258249045e08ac43c81f70eb51f2e06283af004d07de1ae81f68f6308ac117824b049221e43ad824b04920d6c43c476d81da192c3b6433984960a64117822b0b3e08b419c41f784960a64159824b053207dc06282b48d0f36e46218c2c83ef006c1258299004e0ad42d4822f0b2e08ac1b083af076e19c47f0834103ee1a1a0b1c20902c50ce619c929103d61b5c1c641ef83de2b123c2caaf1ff905e62c9817889631bb4258477d871e24b2224c4a508910ee610583b88ee71a54473476f8182404a3b1c4450f950f3627883cc83af0d6c0eb473b8de64b22384c03b0fbd1be60a090648d8f021486446c581f2233200cc019167919a600c8bac8ae70064584455380322f422a0c019179d14de00c8b82878300645ad436b80322c92196c01917a50c3600c8bc0853b00645e3429b80322f5a120c0191795034e00d82990496034a0bcc59b254d02be27880ae827b388c1368c5a818b08540628027071e04f444981790482220c054887f2146145c28d888b085e06141864241818a04f40bc8893004e0e3c29290a310fd04f609e8179842e223209ec215018a009c1c7813d112605e4852887e82f3092c117822b0daa21e412489670b52165c2d2859f0f0e1e2c3c1872f0f021d7c5cd8885019a1e6c21384a7199a220c418909f1f66222c0bb851b217d04f60bc8027071e092c4438879049204f4334887f214a0d24196878682f30314013838f048221fc10890a50f161f742b4889310fa05e418d842f0a36222a120c87f06c615a40628179004e0e3c8388517042a009c44983b10a36149444588830262499a062c027071e092c1b6854b0d7a21fc44688850422) (ReplayFast.packedGroup 6 0x27ac4a489df13b214ac1a5907c9053259c414451381d22de423f40c7818e032435743bf9066144c1df835f075e187c54943bf8a2623341df492d9a06175c93783f8919b44a437b8833119a0d840d4831506260c1c3c785ed0cf2086c5908e53125a29b42a68a6094db07a43cd8de3012247bc0614925946a06945174513877e0eb441988cd06c220cc28981c3035a04840b39019114923361e286710b4e473a40ec1b10d15144e10c816d119a2074492450b90663ff440e8aae877f0efc28542b98572144a1dfc3bf106602aa1dfc3bf0a1720cc53644ef92b201c44ee43bf842a142c1a1883305622a4c2f686790bd6187c8f4874522520ec45a28aaf20320f9c0e68a6106b6184c277851716b20efc8a384f114ad142e419850b14d92d661a1835b074e0efc9098a57147a28941e68a548a17142c87b81c909b9142e4198b45155e4064452850b152529b637d83b51522187e37d86410cf21f8a26dc6e70c9e136c5ac43bf945229b430f8a8114b628a44f38a73148629343768249077d2e4e4ad8a6309e6299a169c2cf05a60d825c8c40f186d087610e80e8932714642938992971f0b2c1c243fba3ca0fea295c5250a552e36557816c8aab44a42aa475b8eb62abc83f40ab8152085480c8aaf168a03a445280aa96072d1458141638272058a5c5c3f900262e2c2b3453f8a7e0ed24cad01500262e2c02d452b8a5626525c5d0fb1689202e4058b44970b1ec43f14b83878607ea5c0c59907f52dfe1da83b705960e325bdc4731f452de60268732830f061c1da487d847e1e942c7887c96e7108461a4b6f880e102461e4b259ea62c947af8421196d2c96203840919c11dc6592877096ab2d546ff8e0b081a30da078c41501e12dae5b58415083e399a5b5cc55082231725b2cc89080a32425afcc4f080a312a58ccb1906712d761fc83f5255211d43cd4b5b8026142e2f685eb0c8619041ff8a9907f21e6c33788270dce2ba42d386530a162d662fe86a296af006c3404b0f961e3d6c20f8cb6961f10145874b55a4da107c2028c3493fb1d14269847c909748546fb4677955e27f21b7c6771096223c1b74b138c96384a301ccc904ea38421b8c6fb008a0c540e18a950d024b5c05a860300350a3e88385ff051e2c4c02283709687286c7ef8a0086e30f0c1b88893063d2d067768c9708363c4a1bec3c5029e0df47ee41f783ee13624a3c84d128d1ae637b86b8944719441904a0d9446283417d8dac967b19443cf4b3b8fc60ec259cc8d9076d2cce0f3902a965b17145ab81709653004c54c4b09876e2c241da45d58baa17ba592c04502e12c862f587e30b4a0ed23adc0a701421d6a34fc5bd0b824b8470e4127871a1a6c34f4117824e045a58cc64f09b1202e022880a962f0b2c1da4603810e180a589c085245a0a3a055c0c701552ba61e186e7111e2ba2588c11f00592c3e2048cd6902b20545878ca908223322587c419083e3cc2586c69b07192c2e20c841f1d752c26183838c8fcb027c3f246a18d424892583c8a9016914fe29f86a2960b159c1fc4b03842a073257bc6d706ea0d0256dc6b315b52b2614c824b036202945644af38dea229a550c7a5047e004c5504aed8c4e0a6412583c70df61ec43734aeb9052099a0eac3370dcd00360ea800c95d31a6c19c4adf808e3dd234fc69f06712b762828be495b71ad43734ad9a582368a56bcceb19e21144676437786ee06c41da4ad58532092c1e3828b06ee15240fd4ad38bfa1b9a568c59123a52b2e14c824b078e0a542178aca959b194473d4acb86ee07ea201c6550d450ff62018acb19120ff46434acb8812105476f4ac9878e152441240b7804e02dc51d4ac58c56188c68a8294958731dc75784191d692af610981ca930b26140884aab9556325455e8c8c95572aac77b84091e0d2aae5558abd880e10846444aab881e3bca554ca3b0dae0f6a552c69714752a8e0c1928a9543163c1334a798bc229e254dcc7725a23ad2544c08324e929062668c8e94771bd435c4a3384ce1f2c2b281fa944f244c24d8910837f06fc0d981fa944728346af4a2184263eca50fceb7060a360a4b8c9711e15100e7798c8d08063b8a50cc7b10b49284644c92a885fb0bf46fa468b81ce03940fd443582f61a2c21a49f58dea02dc35b443b90da168421d49c993ea2722507c0390e521c548f94a0d85f20bf470949fb8d5a1aac7c849f5a52a127c53649c99ffe241a439c5bf007e2d720ecc03b03b221ca491c8b9124521ce01d8872938f028401649bb8cde49ea475c5f311d526c67058f8505de3a7a4b8c3051b1924f61828f10927728d424d8a32926f194416c492d97aa2e345ac81a3167515f61d8857d0769203600f8021003a17ac406491d893a126c5784917893a272247cc8f9093a245a47ccaa309662a82333cf111a3e37c43338e8091ef13d4576443b89ae10ec26548f58c824a5a473c5fd088502562fa809491b3213c2d248d784921bb41a4827d84fa0f421c1c38315c6127c49b4383896a478a14bc383052d1f8e1e185470dcd14d62db85f307ae13ec32487e30b1a1e843db8534830f06240c3802c91ab23d424f84b5141d056675d81591b29234e45292a88e7712cc39d48d189ee12d40d248cf8e6603a2466c21502da207c0e48aae91970f140a181fa918f085444c4769841601c43b448258432)) (q (ReplayFast.packedGroup 6 0xd24203895312aa151c551426b9526190c32085e5003620cc15885c9041209ac5148a8100e20e5446b8a4d1486151c453426b8b9217ac3218641003620cc27b826b034a216c25386670cde1f8c8e682828ccf033410a83f9239a017444c82828b93190c320801b1066258420385c90fc619bc0af461386aa06921b7c15f09ea29ca124c20b093602bc1dc8a570faa09241b7426b871e40cc0d2851704d629822e4c38f12c2101c81981830a2e1efc2ce4249848e09246848a3c8b3b2594292895a880f25941ca895687fb499454043f7934e0e8453b4029842a02ac0988029050509be137859d1cae09b470a43bf880e32e21dec965074224e21b7c75f173509ae1de87be82df0e7c1ce89ae82bf13c427b895c8037006c0b786fb2252279c0af816f13ba42943798fdf0f16129c24d87dd13be278406691cd1f42263441f89e4803709ac0b789dd003620cc33c861f2252276c4f390a50f061de41b7851309e225244f1835f06ba05148a489d7227e27621b7c8331c4a3c440038f0f0d4e169c4f5426b82de44a44f386fb0036061c2788ee913c5061e6488f0d08423c0a0b7c01b0562061c821816f04d6340c26d426b84d609d41388dba82df05bc00d82b11d66378463b826d1c5a340c2048eb0830f061c0b7801b10660ac41b78fdb1f5a40645578b5a86df2b0c1fe8d031c622314135cc3104d6311a19ec6fb0d01061e536816f867a0d7c00d883306de05bc32085c909b6224c2f58219030e0fd41fb92b10c26457c1df80e88b93259c57f826d16a50efe0d5880c830f1e6c717843301e238bc3cd84330bd617b444985fd030e1e7c23a865309a905be00d82b102de274a1b7c219047a3ebc5c6433d8df6006c1588a930bda19e42f5833d06c20dbc1df855587ea136e26d848196ca107c2048ef4877f1bec32088a7078a20cc158879b10b617f459e892c867b2a4c00d83bf067a410c7d68b2907f90cf61588a9306b60efc2f591df1066187c00d80d9067a12045aa84db161e2d942dd841f00e2172471b44db991a3c0c2068ef289030fd44dd91a715590cf61ad88330c3e190400d80f107fa224c41985ed0bd61a6489486410df6006c54c83f5003a007c02e89bb11ce19341908131099e203419e84790d16299c4ad84f70ccd0efe54985eb0bda006c05b88330c3e19e432086fb0f36216c1df90431fb61aec7d69019155e004c1fc84db09d90efe4198a9310b61e6c2f585ed003602dc16f91290c820efc219901911261a642fe81870f3e11c432386550cce120420f8071172a3c12240cc01193221c461843bf9066216c3cd85eb0bda006c16f864101e2224c2fe81870f3e111432386530902489c0c88db7166e3bba078caff01e22e820c3c6990bfa1fe4220900d0ca60074557882707f105be6818aaa826f28bc51c925313350456338867c803704dc00d816f13ae27741df86fb2252279c85287830ebe10f412289d9068a29b40af81a5000e129c08a89de82bf13c406289e2826f05bc4ee801b13ae25241a8820907921e0c3af843d077e061c4ef855502be04dc09c836913b11556289894882bf275c1a8820907921e1c397883302be0424055898c887b0ac42aa89d4830f27744a4835104120f243c3872f0562144c21e815f027204ec0c389d88a2713dc24bd12913cd10f64ee83510212263489489e71c4a069424b852513c21af44f5443b8f560eda0b7c01b077e0ac45908fc90bd610ec21e8219022a26540b78e30822b17ac2f6864110661d6c59c82190152071c08a851282df44a42f585ed0c8220cc0b78a610b4a216c71786bd0cde2d7483b443b92ce10ec138826b15f110f659086410df6006c419843d0ce2169c59d443d964217ac00d8fc90bda19041df88330562418c718843d11b2006c5908fc9077e38c421e883301560eda21ec5eb0bda1904419816f143216942d0866f2252298442d843d0d7a0fe4009801f10fe0fac8c4416f8bd6190437d8833076e0ec410a81830fc619bc8948b0502dd15561238d031736216c4f0443b92ce2bf41368b508573379c76b827918fd061e11989e2822f1f2c0c3401b877e1bec590864100362a54453401b964220cc08b821b1ca6153408b8b21077e20cc10d8e53075a0ea435285eb0bda190437d82df22d645e400d866f087617c415c443ba0860fac3a28b78857318cc1ff881507f22d740098fad244e4b840c891710475045e894811682df216c5304117877e20cc0b7843b05721be410c906502e22abc050811688771bec06242b982de0ac459090630bd617b432086fb077e20cc15c83b5170a0dc41fa8b5920862d5421d8555051e1a864ee8949069627622aacec511b6484221dcb55013a38c420f840516be09ac63d43a7874e24c442543a78822101475c4371886e1e6a15cc16f164217b437d83bf10660854054854f02fe04c421d847c851f09d41358c4e82df0efc59082b9051e0864557816e851f2cb432082b1051e0dc40b842b98df60efc06282b11642418c2f585ed0c821bec1df88330d022a5400d866b074e0ae482183eb00260fe442d8a611c62027446642b9876a0ac42aa84dd09aa202c187811f09960ae435045558aaa10f45acc3f507fd10f621e879a874f45e41d3813116b2410c1f58b79863e005c3264b59a2f208545c583fe96430efc536c6fb21321912466c9e713ba) (ReplayFast.packedGroup 6 0x2324277835107fa41c46d7815504d523266068cd308da335a386d0430e1a1e92463c2b3057a189c54a86fb114e1b8409088b0918b1b84458cc2f18ee31fc642830102bd1df626c850509b90f1e1e382b38efa0aca451d05b091d21c634b8af28213126c084862c90df0664507486b9cfe0bb46c6457986024b2a163c9711bdd0b0e2bc82c3058e3cfc2328d2c90d32c4c6ec48679e660bbc74343cd879a0af21d1c3a3152e26dc1d08a9e8efb006c15a437386620dcc0fd45618ac20c041738e908ac337f41758dd484a31df412843a38ac22adc1d189c08ac30e742b044ff950a123a1e6d0d1056507060bd84fe836b07040da81fa836306f40d881fa81fb03f41e6486584560cd4458411586c21bf408a485b95ae2b6422c846b1b250b5e517895306aa275a080c10101fa2e0c16b435386a60d3c4ac45f98bf217f4449479d8bf22b4a24dc79d1302126c4c446298c524b6a425d21d1291211e17583011bb120fe5798360907b229c575482d81f24b3a414c161024120967828d47032e369a40fc1df15091a864ad8c5313bd048609086a0901b29742ccc96306aa27a204cc6ad033a02621a6c5990b2217ba090c121147a0d344ac480b86462c5c18f45138bfe432428982948ff31b640d48b088fdb256c5348a3f247e299a3f1c6d70d9a19f23e5c47b15ba11fa316c9cb122e27422e4c5c91571129691888c92462129431647ad8c52124229fc3790a7d1d66401875923551eae37d87e283172dd40c5479b85d6211a3b8c09f15911da627b87688d37009c40f41798b4205e2167c69b059d0b460a382d082930524451475f848e20a2166d28705990ff649f83fd0a4e14941aa89968eb73f7412f92768d0b0bfc1808d88849b093479c8d5108be3e0a22dc45b0d091c0e5a78b608d7b136426e853d09951aee5068d848b931c0c2e443518d760d441a7894e8d7725ac1aa89ee8c172a34305445b8d76116c2308ec08d773b4475d84671d99101e203886e8d73282490989f88d0b3b7475f845d1d990f3608081fa870f1dc480b83cd04950b3e16783868ccf1bec5ab45c992ea0d244b745a3804e1cca1cdc39b0b450f36437886510d20f34435439b87360e841c989f68b47265c4c789908b3b49f42d4454b928a13d44e7451386fe0c8224bc42f09d9114e1058974887b10f46038451182510f62358453197907de0fb84dc880f009c1c78869105a481c43343fd8a4a149c4e243f7873e27aa1eed0cd0bae34241fa43bd82de04da1cac21b11250e4651c83f7145d0dc65288b1486df0dbc4b0416f82de49fc52f436f92b225949298938805325644b083bd005104de09b8a3486cf1c0410c805b104a40521acce351bde09b4646431b87fa296a165c04523210ac657482dc853f1aa46654283813e0294016428186ea0c1c455426b877a2562124c3b7118e0ec20b0d13b0245057e4958a348247057c1b7896082430d541a48954805316744ad84a7228d006e00d838f02c22774014826b024627ac14083c5071e20cc124812113ae060c94c426b82c2277400d838f12920a0c4f5828102c20a0c4f589dd0562275400d854b0d7a279c4f0826b13ae0e441a889db1cf2417c333878284d705844ee828313d6152c4f386f3041200a41e2801b071e20cc13583d106862aa433885a684d7058414189eb13ba0824014878b0f061d7c21e826b0276278c1ad8d08850700a40b089dd0562006c1c7839f07420e544eb898d13b608540c182cb0b46455a014c161092e058400d89dd0052048c4f5838f0502058400d89dd0052048c4f589d9056227541c786bd13c20dc44eb8391068a276c73c905d107a1e2c4ef83dd13c9048e10c838f10660e7c1d0839513ae26344ed81230786060c40f85c8805305840148283212227aa141c16113ba006c1d092a1131900a60b089d9129204e44ee834b0412006c1c789e71cf21e2c3c1875f005209ac140c98d0726101c4ed426b856205844ea801b0d7a278414f8b3105020d9c94e402982c2279c4ec894913ba0d2c0b0801b13ba27ac1d0898d073e275c73c878b0fba1bcc4198513077240cc25385170051058689481608243050c452868b02422af2124c14306b1058600d838f10660584135816100360e3c18d4161850605841f88a2f00360e3c4198a5f074609244d0466785024b722e4c68b22a90dc64198370884b0e4c54543718432048c40f816c8507006c1c78833050609ac0b0801b06e205bc1f8842486e3058400d838f10660922141c01b071e0a0c18dd1cf0dae1ae2141c6fb02c2006c419828306360dc2212ca3907ef0e844cd437182de0ff41b883f1026d0dc61a183490d0a19c4523431b80360ff4278923307ed0a0e1c78249824a207c7fe4161a2522a4c00d838f10660584124826b14bd09260b08a5b0dd6256410582b1144a2a4c8ff84ef06360d0c124828314a90c6e0b084ef14b647fc4ac8a930dd6082c1588a250bca0a0c52a849b015e1eb48498a5707da44ec51e42838bda1bac32186410bca20cc3cd885b084e0fb421284a714a60dc484f8b8514b2292428d90d90fda0c6a0b0ca93003620cc1418160880f1a5c35c4283871e09aa05bc5ed0bd602da135c21b0d71058600d826b07fa0ef403884f70de60d540b09033034a066c24d84a7135e268c4d2909f22b509ae549801b071e20cc1358355069e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ccc10c80e902be001c37c9065028a21e410c927300520e1c05091e907fd057e03382bc826707a40fa817280cf001c1e3864100ce0914099825d0565019e003817100522ccc0af86410036088c0338f670922279c4ec89e311de1ebc4f042238bd60df4033415f8c82006c1b685ed0df6199c0af85ff0c02231c4fe80c5114e1d4c7db8a0513e623cc50487af1405057e1168045010a2db42a4889680531a0c0038171102e0acc01183c7209600a42ec907906ce1c0415e81730df617b41098133003e017c12e815f07fe1d140958b3882bf05c41ff84db0e8a04ac43688d9126e0b844088223145d04ce37d8a95107900a6003817100ce0494014406780ce006c97488b080cf0acc15e8b3300cd00a60038171078e00a440b82b3054a341c15982a700460af437d85ed1c6227242478601170a416a014c2b3008a04cc00d86f90432032c974802882670acc15e8b331f8e019e32082ae80cb175c58240298d1e22c2003c68302660b3400380292086170c2f785d90bae057c3ad8067129100a609982cd0052001c2f282df07ce3b2c6618f831e561b842dc80370eb60fb42eb85ef0b8a3e147058275167e279c4a489e90e8e01941058ac102a6491c7f287db0fea20ec36486190c2e18743de851513c6393c22d84ef099e3f7c810903a87cf001c09982cd07ce1d6c2eb85ef0b5a12942be8355101a12cc52d457d93ce12cc4f444a592c212cc4b143e7800e04cc166802905be1b8415b8cd71946453c22e85d70bde171459b8c38800f04cc41982cd000e00a416f86330036190c32086e119ae330c1f390430b8630e433385f10b4215f40af84a50f5a453c02b90ce8afb279c25390e0894b017c41e85fd0ce50f9e00d86e1198618cc41982df194616e422e86670be218343f887f30f2e1d3459f8c391fb6203c60642cd8bca129406c801b0afa0b3482185c30ba617bc2ec85d702be230c4f389e907ce2782166c57d094a006c2e88ecb07fe4334166850c8ba327fc49a8071219a14341668c7e8afb129400d894909363b2c661827504e2382c7279043219a0ffa252c6e11392330a1f3c20b21110f7627d875880cf0adc47784a50532330c7058f831e9a393c72480670b7617421d3d14f0565069e24880d5219d058605389c6826700a441981332086170c09188f50cde45ac34086fb069a17bc2ec85d70cea22c428781eb03ca053432f84d1099a0c8c0d3857c8267236c0998fdb0b8a048c2f785d710ea19d2099c029024619bc15988db057a45ac1a68161059a20a4090825d0ce643340a7912f02661a8480682c307ce24520b0c029024619bc15988db057a2a548b5834d074e23342ec837d04ba05841ee925f225e19cc0998441201a022c57083e716fe2b1c561413391ae10e4099880a874f00a409182b3057a032c9748833078e0b7c68482af0fda111449883a68fdb048c49f8ae116161fb249fc65f01ce474c0a68a10926324c4557847f08f6209c82d84cf034d24c6065865f01ce02148e980a70ace2b2c4bf42cd9a120482099c1330599197e04291d30cbe069a46dc643018a048a252c2b7229e12920afc15f11b524b60e180b281af18c406b492ba57224ac66a8413194524ae21084151e6d245e61c840f1c01035e06b82ae91cf136426e84e31229235e2a7813109b9233615182b29193123c15948c793fa11ea0c6c01d031a016a462cb27054643a2458c2b3057a032c1574875955e0af2425c5c30d391f1604280b48ccb021c23c465f808a2c422c0c6650b02197a3add2e925b51c360998b108bc33b3c63e82791bc913ae1808eb28933039443a428f854e4aba0afc28f02bd0df67b3922b1c3d0ae606582b2805300a415c89e705ae252427b89d70a2e16b411f8de71db60c0483e89dc85730df415c801b0dc20b5c63f42b986fa0b5c2d6823f05721a7446d437d824619bc19e81230cde45ac014851706fa1a0c16b8fc909d6258424c895889d713dc03888b119060edc2a7902889d3116c5a6449989660eea22dcfd31ece13a427585e124550ff614c82b286fb258c27b8a7e80530b5c0148edb18fe3b543418fc9152a394c76c86a706fa006c370437d8b5a17bc2ec88db143a286c7dc8a0080530b5c54a8e5300521b846428c8119061a9c4f5837d12c90ef609b86808053006c54a8e5305ae00a49008123076e3d5c1be895912c2258c4b2895f096626e21bec4f700e22a046428c810d4e320a1a9c5c3163908ce27b8aa682bf126461c402980521a0c7e488c6826f1bec15e402980522a543418fc90f8a0b5c11980a701520d4c0af813686a70b840b7906106a3287c6f0423385ae1a0c7e48029116208cc4a9807113ad08ce00d8683069a1b4c7e482e106a2048c0a482d9046634247e9875b0b8611fa1a8cde71d6a0c0476d409981fa0b6a014c029047a0b5c462868300360b5c8f4823d08b6294c5348a6701323ee216bc2d706a6212a04cc09912d213dc54e40998d06006c1a686d323d245e417080e701ca03f422d82d905b62e4c684913b06fa19cc5a7900c80531c3446380d900361a0c35f83510132170c3a281d300522a6c1de816f02bd026634186bf0da60ff46898de71d6a3b5476d8ed91d7a0c04907809887fb057c09182e102920b640b083ed15c229a44ad89df0ed2299a1a8c01b0d42048416185c30e8a17bc0e985d702c2) (q (ReplayFast.packedGroup 6 0x102c380840d0d0d05ce41e81730cee38520b9c8db05de31bc2078e9682d70f1c58340c782e6134c4088027018e024409481190e664484095824309a2041c10c801b23de19d434086c5110e05dc0cf86bf02de414c159816b091e37bc7808f051df23c2c78482210a6a172c2aa419f8d7e44841a1801b02de0acc781848f0c5a48841018ffb033d19d60b98811004e031c8f784d3224204ac00d86bf0566123c47c86748d0305cc4088027018e47bc26986bf012204a408c8733224204ac12184d1020e086400d868f0d020f1c443817702d70d0c82982b3091e05ac91086f10dda211a408c17309a604ac2ea416ba44205ac3164675868619d451a83bb145d1c8622d84e48e03495c67146879c063d841778e988817102c21188db18d60bbc65c467785de3aa22ead03f075e1a5c72942cf859e0ce22a4c21905730ae407441738a92009c10c867700921c8405091e90a9219dc2ea90430432009c0248721010a02840b690d7209e232c8bb801b07d6163c2c9870102e609441c289d7146e28c451689d30d0e17a425483651d4517568218219004e01243908085014205b486b904f064208644658fcd027e006c2c785930e020b7446c838a8a93006c2ea821902da413c472867700921fe447380a110221522473c01b1f9a163c38088b091cb086411686770092021439048db922e108c2058c348a63066429845d5843205b40a090d7209e232c8bb801b076e0ebc37a869715d6236c2e185d491b70acc14c824b24b2473c4588ad5051a0fa43d84811845622c2173c2e71bb220446f748d98db222c2469cae90c191d5e3ab833303bd146e4f289e70a3627aa463c45d1825229e3cd8c54912f33942338cde8bc3119c2288d9e8ac332a464e84591805131e01284c7092d003689d800c870315841c0452b99fa35341828cee89ab135449b4135835a04d21eac3d307aa3c5213dc52b132e149c50d42778bc209ec6638277186d09ee13d82751c1d22467a78cc5081e3e1a42ec22d10b9214e46988528a6b115429a48258d522092140c6cd05010b0e28b82c291030db400d889090f308ac519487595960a4a42ecac5255d10d62918434904b16dc42e476d85e21db2140c6d90501058e1a581628d0b302413c8d488ceb28e44cd8529146913fe00a909c825f0a3c373411d825e047401644eba3864a320cec19d10490d464ac81a512c10bf604989de85ef19d437342f589fe035a16ac35105aa0bd417e8d5c85eb0bdc17a8d6286a30d443428de90606356a179c2f3125e0bdc17d8dee852338347c58d4705223de217cd08b0b010bce49784eb1bc90b5617c82f305f63642069c0d3057503f607e82d4909b21344be92711ac10e4e48688e5121e0e4c476486b830e107420f8c9490cf0604047484d9b1e24f46f840d5891e340c06a444d889a00e401f8cfc889b357c01d8cee833b0674226484795de13c4578483d9386336241dc3290b361cf2414c33306ea1b9a411d1e50731205e4338df689ab0f0c16a437b87660f0c1bd44cba31e08d21bdc1fb06f61b9a07dc4d501f6132a3dec7bd102e104c20a8ce287f706dc1fd448d8a9e37420cec19b033a33ba17fcc690aba32aa07dc0fb09b90b9e43582ff05ce35f220bc4171b1a3c2c1788e7e81ab123424580d51c65105e20b8d7d06063a9220bc2e905d636b20ddc92b0376208c20b8423193d208e0dd8f2f0832331a04cc331066602640f781fa902f32ac2108f4290230ba46af480d966e1a822a5c54b09ee13c44a0480b8d5615da068c0d110451fb6665826d1ca91ef67c78f330836332a063caaf043203a4063816c8e071c0c7f4468f8d1e4b0a0ddc41f0822107465341af837606bc0fd47af98d238a41368dd48f5b37dc71f826d193d094e2df82528eb70f4c1ec8f28870337ac73e82ef1ddd02660fd838101311d662b283408e8b09e4646439b85c201c41cd46f986162d8a364c697115d1a8e6fe8cab04da391a350cca31c8209b46fc42d99cf60b6409f816c8d1f211c96246818d021a3c17589b28d1f3ab41738e168d033c4474082ef1be1040608082d88af3453c7b380d6858f0b1c2bc8e130606357a33ac5ff06fe2204326466788ba112c770465f8dee2a4230ec4a70956241a30cd10b0e8d185e45491328c1b03e445543f793ae0fdc4ee45fd92720d2c4ce424586fe09122e8c9e7034a2772251c9ab11c6128c4d245ad8df6006c1b687ab115513960a684e48b3b3b8c77c84511e1115f600d836d0b39139606a92c6894b24040d2890687f704740d5856700590f9e26c84e511cd0e1e2dd900104750df6646845d190d01661fc850d00b210dc7db43679aae1432170c84d128e25e41c98972800f001c341425f9ece097c0a783fb0ac9063600f818c800f001c41983670b860b843a283eb02e2004c1be834d0f6245a21bec007003617ac89386e1099a45a4499867107f2048463f8c7d080a31ea1b3c0070dfa0d9c17080070dfa20cc1e3801b24d242e4059837d02421a8433887530f3a199a1bec6e118fe31f42088c7886cf42a415e42e19172001a166cb3505790a9656a83b0848b17fc3514223856607d6065821c82e703f416c415f842e0af2099c2bd0566019e37f90d0800f001c34140298c4a006c8f29132800f001c0338029057a41940a2821902662ccc82592e900ca1242014c15f000e) (ReplayFast.packedGroup 6 0x139c86b835f0306084c041836d01721bec3f1867d071a0e24336866b0d7a0acc14b828d07d20ce207bc0f702691276187849c89ab0f1c32744b98b7a198a167c2cf1b3506760ce80ae8133194404c44b1803627a20afc08302bd128e36b86cf0ebe165a199c6cf0666135224fce5f04da387224ec0f9045e020c46781b920c112660128015051622ea242c309065e2a82241c197015d114e0cd810c889f16fc01a82fb04ea08e221ecc75087a3a92224c49909d50f6e33883da887b107c756406d80da23ca207c44f0bc2365c22a8d9283a335ec2288d78830301c44a9411d83a2060408e43ef98e6319c3548c74873b23f403789d6839b0e740574101839a0c540e84099813204021f0c5930b1e456202cc01b06da190c2e185d70c9e0ce43ce84e307f201645b8434f80360db433c83950f560ec2105c6bf2192394a070c4f70e7502e604182bc815f05f449c8083057a02e4057898c817305f449c926907c102be1a789a1041605f449c808311c602bc42483ef13561bcc2b783bb01c202e428b89a5081e268c7d08a7d0f1e086c802440f93420fbc4d583bb0a2e103c4d48509135e1a54802434f934205f449c834f07e2266a207c9a107de2d2c4d543ef82fa49a449c420b82fa24e4041820b11c50f8622989aa82fb05f44d583e108a6263430989a087c305f427b89aa84ab192c076898482fb0acc59a88e3134208240be89a7027626341aa84f51cba1cb4398872f0f761c743c3876f07a226943618f97229d07a609d84f519fd05f612a817d135a19bc37e8151015e01b48b085751266079c0f489a10a2e12ec37383e10d12141c4d289a91f6e109c27e87c70f1a175416043e188920f841f6913b0bf905f642480af0036238c33786fd22c215d449981e91342145c25d86e70d12141c4d483ef133e05f432285010b4e1f1c4d7878d09610fbe3d5867c841701bc4c640af815e114c4d5820b134a18944d684b704ab2cd4471420b893e12742d140af815e26ac08980af13561b4485492e9068649642f28939041626b430a88e3040e0fba105c0af1356185400d86250c4e238c4d289990182044c49c806d040e3fc438c87a904aa12144d383ed1252387a057c8490ad2082c49c808311c6083c2078517087a26b431286210c4e26944cc91d1135e1bac0579259134e343c3cf443da5d215a410589390106238c1078615068626843bd898c881f15a410589390106238c30a840f135a2e242f4898c881f103c37989a0881f15a410589390106238c31289a50182189c4cc820f0c2a1b7405791e7134e0fb43ba420b935610f44d6840f11c613dc105443d9356006c312843d11c62694060820f0c2a13dc03690251fe21bac38c871d135e1ea43ed88b5090615b44d180b308ae302221ec01b0c4a128a207c98d003626b43778615087a0ee42f48b8687df0fbc4d0420b8dde185425c8bf50faa1f6c3d4871d0fea18f410589990c622694812840f23a9082e25c820b017e43c2229c43d096a114a2eac343000d168e4d684538036238a096c12d0dcd04be864812e84230844559820912f508461088452899716fc26542358b7e08d42bdc7490fce19848c086491d390c6629984c3063215ec36b92548b3f0bc48fa4597866e098a0a0c1411e8a3c946cd8e8f1cd60f5c2fb83650ed912660418498887f164421f4293896638620d7c04d0ac10476013811c825b17fc149411b842a074408d812d035d162e20684231e8d160e16f88568ac3170c1f545558dea4a143648a3a8a9336a47c783051c1d0426041801b021110f625989ac839708540e5443b887a10ea0e5cb450395142e0618e8689cb3d042108f30877f139421083be89cb3d842048ce28953332c7c7840f1ea910f625384a914fd10ee53384b314d10fd69408a5c819303240668b8110710e5e94983971635091632882450dcd0e468d18a5e868f1df454242cf832e34c2165c58b0b061842152cbff04ae31ca14bc2a5056506be0e385a3035d02261fa85db0bbe02220f7c43d0ac1022604481ef0bfe0a5a127c077060a1b7a10cc59f0b2e17ba0fbc8a30af1075634f8dfa82ef08ac02f802c82df0d3c1a38a3c82db0aac0ea40838a16020a0b5cf070e8a37ba041d2730105050e127814182823d0c2db8f40828316bc2d88f4482533ef416740fb8b6e18447f38fd88107020c00340c782de0e42041c1410106009c0b382190a920f1c45486af01ca04a4095888702d6031c00d82b302ce06ec1ff86d3069a19e47b380fb20a613948a484cf123e11e207dc50d091e42cc23a80fa8283031c10c915f02da050407fc1bb15f60ffa041c083000d030e0618c71082631a2061c421082a3a32041c54901ca152410c80ff002a020c061812b2326221a061c54901fe220c0428083004a0244063821922be030c0a18c3b03ee05dc26c41438a9203fc04180c7043202140a1843a81ff152407f82cb025643dc2a685d481ff0d7c10c904f018e1524048915f1106030c0a183b708761bd426c828f0ee603fa0bcc01b02f10e5e52483971341102e42791ce85b316f45f941799bc629ba0a1c16d028605e416c417796121fe435a853b01fd045e5a2843a80c3018408b40c7818e001a0b9c17702e507ee1e381fa818f031c2058125043205b434d8771056506c61e381b088171e14063419f8b6a16c42d78e1c82ef))) (q (q (ReplayFast.packedGroup 6 0xb7c12b858501e1095e170839b0d52025c0cd82270c961184272831307aa108412b43d5812e0e6c0cd8089028611141ea847508423cb21eac58d0afa0f5c1ea86731c7916362f98e63119a38f22bec2270e1513960448143088a329464f8ca9194e300c62484750c6a1aa43398c9d19360f542f985cd09c911863258227012e066c0448143088a11846528c9f1952329c60184750c6a1aa42e78c9d07ae17cc272c7410fd61822230c08909ca025c0cd80890286111418986a908c23cf469784751e46025473480851d92164414a83630d811186354864b044e066c22285cf0842095c79684751e3e0f5c2f9870a87873f942bf439b81120e2618992ea85c3022404b8313032e4baa094c22710b2095432580090066198c6548c9d194e1f9c3cd85f318aa16342e788cd189103c633188011fca40ea044c0f1062611842e2839b0bae02dc33c86fb06be006c18482292086235c24982e1078620ac1c487ab0252223c5768b2b0afa0222078d04301e116f67b382b3055e15e495840f19fb60c4c1cd85c50bae118433c86fb062e08a4320847b01e21e7458c44618736175c371444b992233643548cd68737410c1ff42e185c20e6c4de84eb09ee330a1c4c5470711103e79c86a91e750b2e2db85bd1dd9095e69381971dc503ee05a858901f504460cb803901da192c1b28b47022107463258fe281b7133435f40ad95a23b2204bc317012e36c4614841f1b55025e18b84e705be18f43548257012e02b405ac5b70cc6423440740ad812e02b418b8cef082a2fda04bc317012e02b48218cea812f0c5c04b90431839025e12b81d1062e139c31e86a90b6e0c2416f840f2086365406d8465016a023433184650ffe201440087151fca025c16586110b0a2cba0efca8503be416a207c3170612410c6bc4257815a0c5c273863d0d5216dc18482df0b12192c67482570c221fbc1d2c7e70b010746056831709ce18f435485b70612410c42d81d10b12192c3088ce91af635e43f8803d0f2e48f20e8c317015a410c42d84e70c7a1aa42db82df0cc6201440087971fca18442f98ced101e364a05acd790c4235aa056d1b51fb61184023831709ce18f435485b706120b7c056840f08960744113864b0ca2021456f8ec9016a006c2c8818f23a60d8c68083a513d62254541877f0c0a179a328c64b0d5216dc16f86511ad6398c42146618ffe1972328c4510f3635b2207c0ad081e118418b84e70c7a1aa418482df0cd6198431086508cc335a46b686611ad519ae02383091d922a2453585911692474a056c313104202b2330c64b0d5216dc6738b1e8ca30c5c18486611afd188635485b70bea22f43f5860b9f6a1d94305409586ca0252056c44508c20c5c273863d0d520c4c18480ad0ca236a46cc84150c41194618b84e70c7a1aa418482df0ca2192c33046518b6e339c30840ad8be217cc2fa8da11b3a35b431a8085220e474c541801b21a23e7c056460b8c961f62207c40f08c246d423c440f8626118418b863d236a1afc27386a9081e29aa230c087062e139c31e86a90b6e0c2416f8461088a11d423986510cc2192c3cd86630ffe20047f2857f0596184431a85851ade369c3058d948cc335e42098d7c8ca30c5c1848651062e139c31e86a90b6e0b7c325879b0cc61ffc4008fe5059618442c28fdb1b6a35d46cc860b87ca001459744618c7a0c5c27383130612193c230860b0f3619467ed8d7e8c173f6c6ba446186120c4c327863d062e139c23086351afa1e6c6b7446186120c4c327863d062e139c16f8461236a35f46bc84151831118635485b70c961e6c331860b0ffe20042f887b31fca40342bf84f9164635c42828d7308c235ba305c5b70c16198a327c601103e474a31ec313062e306c821863d1b1519168be87408c7b10546c64621862e309a280c5011abe00cc61b46179f9219f230ac66f024517f604f81ab0aca1a2a2edc4772419115622a87f68b67001411d44558b76168a225c5b308a2112c79785b3089611547c785db0b76134c2668da91ef6168c3fb45f7810a401a134c32504d111562d9844b08aa3e1a2f0c0ed0c96261a2edc5b3089611442ed8f2e85930c0c076864b0591176e2d9844b0bb6383a2efc0ef06062da469f45db888a013a2d9cf6510ee11847b885b309a636822d9c44b10ee11142d9804f1c0d16ce01f844b10ee11847b88f73060a16dc11d85a3099a3daa2d1c7490fce0c1467c44c78d8a2b321f4c3d907d1005e00b84c686671b7419941db80ae076a140c6db05010f561eb83d488930f1c224425f8456097a1e2c3c510c90fee02283fa8b2f08543f24593878e185a1b3c5d706cd12a64a4808311dd0bf605782fd11dd0efe1df84a88adf1fa42b78b6f16e515be5c88dfe8adb020c1b0451fa48246c228cc519249e006c53f4519803612cc8d64109821223e2283c91d15ca12cc5714501806a00fc61044fd89fa383c2d98df689fb16d42e08f2e89d70e4c25a89bc89cf30ac6d9841f1b59138e44980068993299c25a890287d3089c5be42af857a0acc31382ae871b37cc1ad835d129627b41a188f111a227ba14bc19b02e3010408890451fd504d609a812501060db40b8861f017104de2f582bc826b1a0c09290d706be084c1e1808324b204d409b8098827f04fc50d851f141104fe28c8854826b340409284c9027e) (ReplayFast.packedGroup 6 0x2282184c3c711390bae1e3889285d30f1c2d242e3878e223207ac3c701e90b861e386e685b3452426185108597289c25a8912859342540574135826a0ec2152c67106ba020c1de4297815e10941c8425783762c741ff424d85d20bac273422d878e138a0f7c3c7062a08b433c867b11260d3c09783790d8e0af400a8025075e06e4467412d878e03e418583330cf6093409682f7112618340f7833115ed093615382b283df0f1c33d830b1126183434b83c7061603e419984c70c1a1d5c12241df8c362ac20e8c63114dd069e33791488337002412141978642002418e41718c4a453c0d3414388e648a20a0cc1b02823632096c3c7164e0a8c00e84a30259050620f8d8e825348e44844111809a418207dc62506ce26fa078c04d008a11fa061c009047902d61098360815b170402182370e961e5c407409b8cae462a006c00d0e05025e37d90d0809f00247e4404780de01c447040098012013c40a81410b8a030c05a864b044e025c2db80470c66026c3ff88050f2e410c07d83d31fb21814322409b85be030c05680b50b6e0742023c2df012e030c02380b50b6e02b4354809b0282410c0788fdb049903ee16f80970186011c05a85b7015a1aa404d81411fb616dc69586a901f5022622c8088821732bc0f040b5816a042c8218f3a8217044405a80ad012e011c01980c300120c4c18482df02ae108c0278f431fb603b4699819702161c8c3928fb50e26461c73681df1e4e0b8c8c14111816a410c7a240b5808e106420a8f84815b0c4c05690431dde011c20c8f10815b0b7c18980c30222410c1658129015a02d47714129a086011c1898eed082a3c22088c313022234848da831302222d0418981111fb63482088c313012e011c088812902ae3f6c68f412985be025c06180ed008e16dc019810f0e5220148c04111a0860e2205ac04700120c4c20f804f1dcd02b6372880e808f00240278313008e321c64c809705be030c165825702220c4c0238009009e0df2023c1110012013c04b80c3015a04a4655839b0626025c00480c3022202b409482df009e32ac0768309008e16e40b8404782520b7c0cb8c15031e31941b280ed009e02d4655804705c104a602782df0c9616dc35488a700820f9442c879b01f612e40c78c5f17fa20140238797247a1f4c62c40ad822200240278097018603b4189831705be02b405a86a90286216409481d3015d050e0c782d9181d02d66558cdf112e16e414b40ad822200240278097018603b416f80ad195616e405a8c15032e050a05ac009009e3f6c3de40ad8222030c16f864b0b6e1aa433081110012013c061809705be1d943d9859f06c602b405a8c030f720f0c65040b58d52192c25c80b510023f9458f8c07150a0a9427c8fd118150446004804f0186025c1898ce5192e32a40888c6307aa216438286ab0e461c9c66e87650f661e542cf8fd906c602b40f78a85054a13e47e88cce8223339404b8009009e32a40618313192e0b7c1b281110b3e304c3b580470e521c140c7819b19ba0b243e98cbc87ab063c0cb82d918250f0e15281ef01123272094c6a90b6e030c004809706260c2416f879b18aa3f6c32781288737117466542e195121f4c1c28cbf08a2292a16cc0470f89050e235817081f700e40cb825481870c2416c831318ce050c061843d0012025c16f804f18d23f6c07d42d980120c2402782d9082a107c74542d9861200240278e9f08323a1a152c5051509050e1848eab0612050c8218e8e82870c2420c8c7281f71aa45ff82a501f5030e18480c32086142a0a0c009009e06ea061c3e301863a8c1f1841b018631b204dc1570066178204acc9308e2322a044c5f300f240ec886809a801305040048089208632aa044c00902820254189831701123ccc8da9289015d02262108089028200248218f428013410c1cd8097001200cc16c81430b62050404a830905be1aa417082551d0d0b8600484210285002616c81430282022404b83130612410c6438c9f18d21aa431a82e10fd61d942cf836306ca49748fb8141028616c416c90430626321c3548c9f0c6a0b7c18480970112025400482e10fd6145c634864b044e024423a84e5193a173c1eb90ea85c311142bf400998d2192c07686a9088a11fc23c8ca5010e206412a879b0ffe2004004925d1fca492459742d9a086050c0a08f31084232a20a1c1410112050c8218f408287050404481432086329a0a1c097006616dc04a808906260c2416f81431e0e3a8c35482548287025c01985b702820254044831306120b7c0a182550d52410c7754143883e3aa20a0c309012e050404a84451fb21e643958705028631cc20c8eaa8287050c04b8141088a3f643ca87e705be0b3e35485808287025c0a08095088a3f643cc872b0e0a0c4c1848c6708323a020a0c08907c61ef204ac08920861ef40a082df0612025c0449043012a050c222825718e2105475142578dca3f620a0c2df06120c4c04b9043012a11140a08413191a332c6368cc90d523f6432582d88283410c20d809481e31aa432586630786200204ac0890f7a0224184850b012e0b841cd819b01120c2418b8461012a3cfc7a082cf1c8a11d43398f1d0b9a23340a0409585c20e6c2308097033602240a184450d5203c479e8d2f1c8611d47918095119a39a2078c39b0d52192c0448143088a)) (q (ReplayFast.packedGroup 6 0x3692001c00f002e170c7e6800301a2006c45c88d48007222c7ed801700060b7c0aa8f051e1237bc64686a7006a4b8c1d2874882ab222c35f80170b863f340aa83f1057a02a4135817d221227aa0aac88b0d7e005c013822d105647ea068c3531172248c06c88c281471a9c782405b8292034200bcfdb000e005c0ca80490b86095c90d805b11ea0acc1338257002e170c0ca80492436016c15e831506da3f34051821706b619e42f5835f02aa16f40c6405b84aa016c0de8bdc84cf470c7e388ba84af005c0ca80030866222c16f86bf04ae04c4280819704ce170c2ec884b23be0cbc39e867b0cf2189c00f84130561099e52783590d52242c0378cc519763f0461b4257832a012495a8bdd1f8e0204157825586b6426a0cac5c31f9a012400d80831d9202844258219069a0d4c3d888b9031b2aec09192d2802f170c7e684331172005c00d85d303c2147a00bc5c31f9a005c45c8131226623d48f289c8802f170c7e69043000e005c00d80a11096174c17585131161005e00385c31f9a10cc0c685c31f9a22e433c84330092003c00b89c8831b23244914155810a144c7e3885d05d5003e2e188f48007001c001800f0812107c0aa85c31f9a10cc02488b90cf23d741a9801b0632005c46a41559fb6000c0078433083e102470b8f5d04da19cc72c410d885a122a001cfdb000633942198cbf0be6222c66f84e70b863f3422282df188200fc7e083870d5a18cc64c869d0ba622c4042828f0d8e3f6c0868307000d0436175831e80071344219815519a2339465f888b19be170c7e6844500063f6c620400389f633642dd810d0006001421887a31f621edc3f584bf1fe6137c3198353197104362dd82df1f8208ec3568743021a32620aac43309a2003c4458049031a00d40aa841f05be3e4c7cc8f6f0b763f0411d86ad0e863c44086c7b3021906367d6841f1c2d055620f8f94801f10cc4458fdb1ed23e447c58e13001e13447be8ccb006a16ec16f823b1f821d0c35687b31e1604367eb830f0879003e7ed8e131f2216ec2198f690be6222c7c585c31f9a111404882df09ce095401f818d071e08ec1c38fc11da61d0c3a586e91f621ca466585bb04ea05547e7810d001e065421a8430831b384c01f8f910b760b7c1838ccb087a08ec07687430e961ecc3948fd7021e06347be42559f223f6c70984e7007e0b7c785888b08663e2c8d98f68831b134427381571f0905de0c68266819316ec03c403d8b8a066c12b4037807a00dc0218bf88163011407a817680bf11cc024808700be178c11591ef0162095407380c90785081e106820712b110867c486a91f150f9637091da877b06cc052809f0aca0ef20a3c3e5028e0a0a08ec2152222009c141811d03a5103606084a287830c042df864925da13ec3ff88070f661d342d984c086d731447ef8ab48693149450a43458d32063219dc1f3242e18ea158c01b06da16a4158432d865a30242028c04865b107c2068d368633006c1b685a90c4a2a6402e84c4802f006c1b68fb701f6005c068430da4f613b40f992ee85b33dfc7c18e0b1f0a16ec43986a70c310b5e01a92e4853b332c3538cc88487384c1218f328537007c1bc419983320ada12ac0e50841090609289cd1ff9066614c824b0c45054e153929e803300640a94129825212d425b8a7e82df0b5c0cc82a502de27741a289d88333275c51782d706920a945154099920e020c4b0408d8132094203fc5d71376143203cc03504da08da01cc3190d9e1b3416c401980f200e41b5832d05360234334804908ee066414e84bd0f6a1ecc3d087ff09a6006469f84630bee072429b807f23de0c320ccc079011a1334334408d8ae61064120407985360cb42db854100f219a423392230f9a1e547f580370ae501e62a0832d053600e41b580791f9a170c2a98241084615ca03cc44508e610ac186403985360cb422b829d09c6150435384690cd2138425d83c10d4e11a433487c900f20c34353846d0ab214c43e687ef102614dc04686010f9e20140cc80390b6e206412a8589067640ec54384628977115c14e84e50fa21f343e7874d0fde20147fa8709102612ec16f84630a6e22fc19d44e385360cb412084e30cd210642b944e388ae133414e445788ae19a4271854109a6006422a90430781138e23691d688af00f4235903480f301e42af855b08ae459427144e588da488a271c55b0ab2115c29744698ab615645d384690f2513862688018898f16fc2d144c385560baa25dc6a710c112e63b0900487331b641cc8fb6894708346e44479870a0dc2104c4bb259907a6104813b03d213d4396872f0f761e1c72d84e086571afc1d786970d6d08060578203040224020a9c15302aa0caa1e3c3c70bf901661e38058869f0f1c1a7412f878e04ba08dc3c7023511d61e3855481330f1c04c4373878e0dca122c3c7048905b61e3816c81fb0f1c07e4461878e20a2228c3c711a50bde1e382f687f70f1c1fd4425878e16b20dfc3c7037d01961e38064831b0f1c0c641b5878e06d2210c3c70b2d106e1e385f8872b0f1c1ca4413878e288a1f2c3c710390f5e1e38ada87ab0f1c510405b878e016a1e9c3c710a50f0e1e38878877b0f1c345439b878e159a1c8c3c70b4d0e261e388ae86fb0f1c4564379878e1932190c3c711550c761e388a8862f0f1c4524313878e) (ReplayFast.packedGroup 6 0xaba067c00700360db432083948127129c284408f803a009441d8a790686024c04780cf0565024e041847d0a2e024c34782bd145e0eec9348a34812700741db810d04f5023e041801d004a20ec047818910ce024a13dc2bb219e38cc3c74093875e0e5c3478d1b012628c20c3c86b030d05f60be84f711ed089e11082271bb1099e7058c370846383a130cf2f1c7e412464f4167816e059c22442578b1632ea104ce0504f23d92102c8c11f0107fe910862d0742141a0ebc3970d2e031a0dbc2bd06da15440db41cf853a33120e6c38b052d061e6468f070846061a02bc26100ae095a0e0cf911a9a384c4758f68834b0b9c4eb41a1816e41ba0c7c6410a8e08b20b8cd0302e106160b4821e82ff006c1b686790f55053e14b8b8f018d04ee7738415192104a68ba8d248207300c463900881730b3405c818f020629a453f8527029d02e652e80b90b3202bc094813b150504a605781030172258c0948a7520f629fc2798267034904ee09d90b914fd04ee0818a690a4a0612081ca5d025229d405c8963117229fc279817f027622040558909020627a20bfc8b914fe02bc0a785290a3a2a0c4178a7a829f29740948a750172258c279907102fe0612094c1a1029e070453f84f70252297453f85d5034a147c8e6843a8253070453f84f7025227a43098a5c838342e40a7c0af03fe07045418a5d07ea053c522834b03ae29fc0e681ce83af14a40c241cd91361e2c3c0802b0a461ac48608091030a109c22c8a7f067629a20a7c1c1150602bc52e889b0f161e040a781a70399073e01c8a7a839b3f4c1048a7a838302bc52e86f5038229fc18f80c514f60d0c28e8184838343fc15e41a18172258a0c2d0330ad213dc4b1808302520eea0bfca5d039a28dc31b83f514ba05fc0f580b912c60d2c0eb8a4482ff29749268a4506960fc44b1417b85560d3c15e41459c2233f46e58e0d1c2647b467b881282434acc0c8410d85560f5a06fc59d0cce3bfc2238eec817f02fc06f810d0242001c1d683ab05660854041801b0532092c28b83610ce21bd40c2834902f605140a3817e830b085404f82b882f71bd433882b3042a006c14c824b0a2e0d240a2828305710516159825d23a222c2090c2a101bd043606f8517057a03ae1598299049606da06fc0df01d6043206fc0df057a085c05f410d817e42e406f80bf088a145c08688fb143612bc50081210baa05144a884f71435051610786f32209048650d868d071e2d0c0a284f11425037e05f84450a2e006c33f810d030a048450d8a1d095a286c041895109ee037c5a141218cfe03ae29289e681bf08541c781cf02620fda05fc0bf04f6145c6f940bf817e24644f340bf8a2e264c34a8e52817b226c3e190c0817714e4869406993ce01a405e80bb095e12b425888ee817b01a44f3851713ba428c29d9172817714e44ef4069815e279c102851713ca0e6c03488ef0036020c4f4854d13be12b42ab87e10f1a27741dd80eb068605bc09089db0ce24aaa034c0d9073602bc4f3854d05fa02cc03486f313b901a64f3854d13be12bc4f2817b040a217c4318517034215c43ea87d70fb61f043d3871d01be037488b80bd017e02ec03489e113aa0bd42478327084e342c0e0846f21b217d471d8284873702bc4f589e70dd6145c1e288ef0952006c4f484b307360ee21e2c9e70dd6081425a857107371f843c6889b13b9059e041816902ce164a12fc417110a0b1a0dbd005043612e20d5c30b01f20ccc12f40b7810202dc54982bc823b0efc5aa8b25104a2aaa05bc1c3038a04c401381ab024a01143df811d013e0f4c2b2836081030204098812506c201140e18027078e009c15e80b70c3e0dc426d4081824a04c41b081c3004e06ac0db804507f60e6c04f8081010a0f14157442b88563e1470583011e0510ae9698e0b1e06330c7bf8f851eee00d44054145830a0512126c24d05e2050207ec89901f9102603283fe880f189c45d43c3847a002400342b180920ac216bc04305ad0e96027800684bf08bc228405d80ba097a019c0330b8d046e08d91f8870f3b4c75d92351bc9099e25384b3096a099a1bac01b0875024e04988fc86930a9c14a869305c10cee2a1847c863f19bc2b142d385a62c320e9ca6125b6246a0cec1d303390c662df85bb1f210be62678fd301fd07ee2fd85ff05d506460b3816903f500de2698df2806300dc0c88c33006233ea16cc32b076d021e00d8841002e021c8d284dc85ab28244bd835515650ac623b85f68527297400d890084cf29a400d890284af340c2ee849084ab16fc17d9185089d00860098021003e4aa446741bd83a6303c0574093812602ba0dcc0d7256106b6012849905b506561498636831b183c003406d835a06e40fd40398a6600e2023c04700da25320a2c145220505f64c184f11315055646f90d48287006c1a9413f88a61aac17c4137813e15940d8410d827e281c1a48a1681a30b841ba8320811b0b7c04682d480b713e480640178092050a001c003001f10cc02485c3085a04340f08fb706ce0db402d4003801e000c54a822c8007170c7e688b9001e005c00180d100362352001c5c31f9a22e41af8343002e101c001800f05d61b1c7ed8445111604dc00d884b116104de17586c7062a04dc26b82eb0ca60d7c1ad85ef067218cc2f882b30b7a0cec70f809d05b2)))) (q (q (ReplayFast.packedGroup 6 0x466e582251c22357c67e91ed00ee1d740318e0907b203bc00880551bfe408c365406385be22dc36540019ca20a8c6e58225055638446af8501053204140398cfd23da01dc3ae80011c1213340a240018e5230dc1ec80ef0022018c00040739b96384470785af00e611142398e0510063ed43f5902d1fe501ce102813d1bde30dc6af81571c22384c039813f011104f670885db057a02cc00b8e0d218a1d843c790cb14ca3812082c01b1c1e01f62f480b880eb14041598299001601f472882a302b2035c2dd85f5020a04f4041815d04f2063411d90390e861a147da8803050e01d4104418d85be0bb41b0832f1d4505760ae82df05da0d841978c6c82bb0a8c14c823b23b61d0c7da8803050e32ec03ac07508e6017c8a7843f1f9904f60828e5105460a640e4850101ae39441518159053209e42a485bb047640e43a186851f6a005c4018208820b308413c8da881af42f47c6407d80160acc0c6807d0a0219ec33c92d301ae0a9c175813d04da332c3fb84c70aba33040828c6c827b0c646268e55060a00cc726855d1c56041617b810506fe0d6c19040d7949e0a6406b813d02ba09b472a8221060a46ec06590391c9618ec5bd8d0482bb035c14c8ccb060a05748dd91db019632ec31d8b7a8443395418291bb2072392c00b8d04831b170c0c6869c83870cbc14d873c831b06342ec82ab0546170c14c824b003619e40c782e903861b8461081c982ba332a0e1cffd06ba0d7c1b883b51ece136a0bdc01b000605ea0aec30518b6476c8dd80171975056e192832f1e3637620acce7104f2316a099c6410c860342096c32f20c6177491d82b480fb01f461040f388c20eca044c4cd1c1901f66af826d1acd01ee3c88eb280f3180c76840739abe38242ef8e0a80a7384c66582751da500662fa801880a31fb412140158c3e1a72005c2b3002a37dc0288f2f193e09e401a84fd0016399414c82a31c7e173c029851480a3001c798800b1cca07ec02880151bee3ccc2df88c51c7e327c3d6803500a64b8c3a187490e9e1f9c15982990b0e0962028cf330016399400a8df7060a205c0968d9480173cc40058c9e8033192c8c6860b2201002e04480510bea00546fb85bb175600d403c8d2702663aec13a82370e861d2c7da870f0512002c03a807b00fa03cc77181c3234a02bc06c801900e503ce0998ebb002a37dc01a85bb04ea08dc3a487e701e63cca099c0791a4e00546fb8035011217d42dd81071dc604cc16f830b04763a1c799860b0e8504ce799808900f2349c0838ee3016e011400a8df7006a01442fa87df06021d0c3a38fb50c163f941448e87207601d4830844501064372083c31502cd01e600a8df7006a022402885bb20ae3ed43a1889f00f208dc7fa8f2f1c7e09d42ec8ebb1e66205c3ef80f9065e3b8c14084c304c5032600d80b88113365402885f5002a37dc79987f70e863ed41fe828480a300546fb83630112014475d80c902b23ca48d38133064a00546fb8f331b2a1fdc3a487771d760bec083835682b300546fb8f331b2a131c3fb40c99e6600546fb80511d760bec044836301f2032489e82dd061e191c77186a9099600540998df68193014475d80151bee0324099c275193d032619280c881e71aa475d8f33002a37dc17d8580819300546fb8f3300a23aec17d88310e921ddc64f8f2b02ba0d5a028c08900a2349c064830b02cd03266ca8f3301120d8c0648f291fd20d6c8d340c9802a11546fb4089802a37dc74380891b2a00fc2dd82ed04761d243f380511a4e0d9477183631e66192c40c8f2d03920ed43528252811300546fb8089006a327a044c0511a4e0d9477181c306c600546fb83b5075e1a9416f8f330c96094a028cf3306c600546fb80891b2a014474380f901e60c2c19982db227a1954192832f1c7e327c06487430e9e096c79783130da503ce0288e870112365400a8df700760d8c2dd8ebb05f608ec3a487e701e60b3c77140f39d7603e400a8df7061e0b6c3238255193d01460448d9500ee00546fb803b06c617d42dd822105de03cc325823b20723b8c3a187470e9a0a643b28fe510263cb40ac8ebb02661d6c794873f07d20b9416285cb00a209a471f4159838e00546fb85bb04761d243f3831507661a9432e4133802a37dc17780891b2a00ec2dd823b0e8e3f9440984cf1e59041e0ac8f2a811300546fb830507fa40e200ac00700123ebc798823d0f4a08fc6ca8f331a4e00542c881071dc6067404487b909063c7c794854f23d5041e00487a5002a08f46938f331f5e365479881330566041c15e80cb1cca020c557824921920a3c41f4133800e3ccc64f8faf1b2a013c797815b1c7e108c13980090686006c4eb83030266336a0adc007001208fc2c787a500263ebc6ca8f33193e013c7978f3106860f0c69388cd0e7a21f47328e8700ce041c1268b67124900660ad8018820f041c159804f053209843a891ec820f041c04884851d0e0bc4076864b16020d8c00482b3009e2a841d883af05560cdc3c783d716060af2099c04f02650b9e1878110805f00bc7d68c16859b46041f7858085772cdc17f429583f60a52150c0b725190a0e15382f682ab073c347815483db009c02684d1092e13b424684fe80c307ac0f6806084f739cc66441b984561a741f588b507290626043848e821b175c00d82b30372) (q (ReplayFast.packedGroup 6 0x410b82fc80cf019c051c01b06da0acc313818f045a086c003801b01460a941ad837107621b8464640a38df6189c05182df06be002c00d86e1201200da051c01b07120dc41d88c8d0d1e0e7201bcb37186d00d60da83b4802b302400a84191a8900566a5801519de353400080a319fa21cc29587490fce131c6a18d270b021a9c2668d46802b35346939043002a346c01b80011a9616dc01a8cfc8147410c693409d87c6000200fc01f02920fe202bd14f00ad026e10983d500c9023e041831710fd022e3a9808f102a2cd404583430106256c06c800b0136302438b8cba8137106403886b8811f06ec00d80830ea6256c04d8175013a31f476180710bae1b8c047409d8ea606ec04d8223155e1794041821112b6006c16a85c909ee0dac1b48fdf01aa077c55a409b84460dd2047c0d91bca34440ec8ec68117042c5304075875e1acc03a837302da4a3a044c3731fd102061c781d7147501fe063818306e101d6145812e80e7006c10c406d8a9605f44a185290a4613d4573405b875220fa01bc037002a0136026806301463c2a026c0631e1100de269800a8033005400580010032001a01ac3011415006601b819b00320134036856109a2134c410803508563c2c7848f050d4e016a036c03703361f8c51d84d309a2061c01ac03500b6018e4fd842080b7286c27b84f112a2414c50940359f0a382c7c180351efd014645c85608033134c6f9904309a2116c5a684d30032212c44880bf023900d605f88248033001c82184d30d7e13440138a930df617ac2e188f50cf20b840d586990a3600d200ac00b0002005400384d100a23ddc7c2864909a62334083801880a3014426984d11be6116c04e4051800e134c0928315009a0edc83b91cf0b8606e201acf8b00c6383200ac001001600d4188801500a2108c61b401580a2016c211801480c73a841778234802b134400a8107181233046648d250c921d243f384d30cb6331200ac0150d05016e02884231995014618880151f1a3e3c70784d10d063dec08386491a9234943a487e709a6196c7c340359f0a002c000804d000e431c01a822709a200547c08e4f1d3e382c7c189b10b62173c2698f7707b2192c7bf86a70a6a21842bb8f630ffe00ec3d987411a8a2c8c2f8847300b500d670580f9002a013401a8083024a2a4c0698050806b0c542688f770c923e0c269887b1efe3514094865a802b005418a8006804b16fc2bd823880333e147bf8f831a8a07c47374015800e19e4083804d002a127403b4015809a3eb426885c306da018c0368025038e049486283610daa0e3404e89b08003002c00080070032170c00a831509a200d401181070cf2018c039807700da009618a80750cf201340f782b7117600943ac811906c101de2b68aaf068101d633c861f07220eca039c007003200d40318679020e0c5426885c3024a0d841a081f3155e01b40f782ae80db1b6432086590331018e33c867b020e0c5402680f9093a04cc06882b7055a0144036812506620d82028c0f9062a013417382e306ba4aca01ac019000e183c2ec822b062a170c33d867903b62334039806d006a05a41ae906309a60aac4fa837a806b013407b84d3024e27d41d940158002002c00c85c3000e014401a812502d20d7483185d9004e0aac17580150d3205da01ac019004e001c01a85d90b86212c26981310cf20d6c6f9801b0c3e0c4c84d821f068900d600c80070c1e17640cd804d09a201dc22d8063006a212c2698df3003605540be403583361a3c7058e9f1f0a330c7818f83006a192c354825280c703e419790610b5602d407e40518002002c00c800703360134527835925a6018c02886a900ea01dc03f81110d1e25b42b088b9046501fe03b804d010242e42b0817d0cde07b203ac07500ef134c35f407580c6001c0cd8359024a031a031c12b000e066c00c800305be4b4c1ac80270b86013433c803709a6134414886bf13f615844fe817d0a1e125c21c807e80330acc003819b1ca200640b58073020e0c544668023009a0aa4031833504ba01b408b807506fa045410f4075833601340b4819101ea00b4045808e80c7001c0cd8e51053200640b588cd020e13447b3876709a6018c0a288910c92035c0ac81f10d0901ce18a812d065e1be415481208033001c0cd8e51009a006407c830b0136408c19783e1065220ec89e8063040a166c2d0801d07d6098c269900b229e110c2b789770a8a0f0412b4019800e066c031838f0d1e01cc61b8cc7199231b42da80750032316a03ac8cd1ca101ce0cd8063071e1a3c72880731c1e3e34751903d0e8601d4466815880eb17d430540738336018c1c7868f1ca209e40cf8e111bb221a435488cd108a372a031ce131f1e09e4665405599920a7c64640018016410c00040338b7608ea000c0070566002c03a8001006638240318073186e357c14c824b1c16055c709850100aa0d4c15e856d099a19ec0ad82d90296051c5814073806638240318e111c2637bc35482c701b628e2031c0331c1200046af800300c613340ce406385be384470985b7186e0c1c6ec886901da382c8cc881a8067384c61b8d5f00c638442db80331c15018e00082df058e004402ac627069d00461a98b54800330dc28082991ca20a8c6e580010022018c70482df0d960f847e6844508ee11cc70683dd1c09) (ReplayFast.packedGroup 6 0x845578b45023600041118043187e181c232804313a6012c18d840b14cd012e000801b096602e2021c01b017201ac000402180423d9c1ad800680430acc0fa82b3229e006628c8000802b298400040118612135a005c00100360422000c0010016489c000800b04ce000400d80108017001c04180c30012013c8218aaf05660d8402580cb0ce2473c1244001802a002c118800700320004728840106b63d9a00cc019000e0d0c0648083129213bc160878b0fba03840374019800e0054064800b198e0d6c2f48343010625244ec89dd027248640374015800e15b40038021065e00540218019001608c4025809d0349010e072822b000e020c159836100c60aac1db8871075d008600a80190462001c04180e501ce008412f86cb06c208bc02e4021801608c472889d68033059c0034015802a000411180070686020c90085d0802b0f8c0dd800b800e002c00a822307c600040a185e506860324159914f13ce277425089e0802b002c2e18889000e002c001816707c600041598299049601ec03c86bf0031002e0058043102a119c03f8007008600540738445010200841ff86790cf60acc54c8631091e208c170408180862054419800b08ce005407380e5013e029403f81b3037e10bc204407f84f610647bf4015888a002c00385e50686032400a82c30ea611ac20d863910721fec3fe821d01d21f743c681fd229a4b5452d407b800e0394041836100c6001c07380e501060acc1b083b70ce201d637a8075065501e600380e701ca020c16f825f1ea20d8402ec37300c60eba021c00b000e01e4021805d0b06059a02ec043000e01e407382b30196002c041885705be097c7a884d901120d82021c079102a0ffc0058043063208c403d807119963fac3cc874d1fde01743fb8c2080f7001c03c8b350686020c4ad80a900f50176003810700ba0d6203dc0af12b225841a883bb0a3a048c28b921f12bd01e60038679166a2054005834301060054056807912b625644b089b508fd01e655783ff07da002c064808300e21da46658cc314ce48d4091847f246e308202ecd030196099407380450162017418e406f966a279a035c4b313cd012e975804b003601bc03c832f00d6165403f847880f3012c13b82f313ad01be72883f700d7009c03386bf042a0ef415c404ba5d601bc035823d004e2abc19f819306e2031c16882150396012c467406fa5d601ac82a83db00fe0dc4466838a80d7030c7d781cb00cf02040634063814a04da02acdf11862107c6f74053816e140a026c86b1e0d00de00d81b7026900a620382b2804b11f4266847a803b298400b4019809a27c200bc025002e00640148053003a024403180370a2e015400d834307762402031c0370a2e00a402a820f21f21f6c38e801700de0372029c07b00a61aa403c4029803200dc28b806300aa009400d890b003a024452f86f307762a3c1a1816f01820c8c53881c50051006601b851700aa0e3c8518063004a006c31982b314be0a4c00c86eb01222104547848f0182295201bc063006e019c00b801b00de242a01bc067006e0d0c03586bf15260074048801b1216037438e878914be083473c83c9017e2a02035c03706860074048806700360e3c031890b14be037410683de806f009400b8001003a019c1f1801b012601ac01b86bb016609ec53583ad1461024e012801700ce1afc1798a3914be480c4b2835518f900de012801700020f8c03586bb088a00da035c01b234a19944964067839e019c2b480170002009400d806b068602d2035c05300f21a9c88e8ecc80cf2a4c00b86430036019c14e805480cf1b840a8906d00de026200bc06b002e449c4f3401780ce002c00d8a9311de009415989dd00321bcc04880170006123c0b7840d13c101ae033800b1526009428b80550566277400c83bb000605ba033c01b1526009415989dd0032024406789eb0dda175447789dd041a0f443c5871f01ba1b8420c81130ba1018e067865e80ab006c02a86f7019e0f3202ac2b30baa025c012801900aa296c033821714be018c00d85430165019e4ee80010c660a4c321802500320244049801b042e02cc057844503ba1d5403380dd04fe1c6c39b8165246a332a033c06b2022256202ac097004a0064048801b00aa028c4f38a8100021bb405a80668147009400c809100360db4051800107c6085c05980af040211141e4878b0e7207740b290fd070e187c47f40a38c86009400c8091003623bc4f5820d0dda0f3c3c581dd0591015602a89e7042e45ca02ac38f012e028c02a80bf80360db410b818f052d015602a8a808147025c321801b00de241c48583a10591024e2f28a9280cf296c48381f9079500961e1801d856600641d280968033189c14c801b06da025c2f586fb0bda028c1f1818f045a000400c821b0d3247ec05f8343003a23bc4ee89db13d6279410688090f161e0c3ee877922c6361c4f382bf20221b2c049401d817e025c05183e3003211342f6801b06da17ac31386fb045a1a6410d86d70002063c033863303f6416c12282950f3e123c0e086cb003a135454c802516a902fe04b8627045a1b5c19e40b580de1064252409380360f92033c09700ce111400d801501460f8c0d78001017e0bf405a8551000e0d0c4ee89e7012627aa05ac19d13ba43bc4f34067888a0054033801b07c6))) (q (q (ReplayFast.packedGroup 6 0x3fe4248904f013500de1af8037048101a62a784d680c706c401e405380a6040c2328ca880a7040c22f9008808f011c03140018002014a033c0010341018e00084c880c300041c1405f8002061202dc83310d9015e00082ca80ab0004275404d80020aba024c8330eb1011e000861c808700042c940418002235201fc001008d00f60008bdc806700041c940319066187a017c001139100b600086e0804f20cc34c402390661e7a010c0011e31007e41982e88037000415e40198002249a00ac001120900460008920801700044884009800223a2002c9030003001485c8005042a001c000800902f2298405b809f019a002c0dd867b0cf21374657839905c1002e002809f00363f342c882b3195e123c8a7805f088222c429e818a8013001410a8007000202a48e6854f01562d140808229045e01cc4288dc302e5001600480070106039c07282b3000a0d84338800b00ea0eda005c00500ce01ec0038009000a059c03381410076002459a80010016107c20a800f1dcd001602180070012030c000835b000a004400183ff1ece107c20a86a08023001c0088015154a001402180090186020c026807104d50056002800706b60acc0218b3503ee0082002c01b002200ec0008b35032a001c1ad82df0086008c00480c3000a000c1ff92271ece10ec28f8079088a2032002c36300760b7c00380c300320c2c00a8ce319c231c461e85b7059a1aa432587ff04a61d940028836803300ec16f8007018600546718ce1184e30f4354803f237e160200ac01b00f90046003835b00122cd400c80111ece015c00a8cb5003e1bd43f1911e80430004041801b00e2126a00fc019000e0d6c0088f6700ae002465a8b35002a11dc000801b0a0e2c3c1df8cb10d4e1512008c04300460024003801b003e0124008802111621b640d4806116110086003800901860064021801f056647bc2478b35002a11dc38880a100920394073808304160ed4137863f051a21d403640118012007c0248007062a010c01180e501ce008404282b104160ddc00840218032006c92c88b0803f06ec00cc00706b6002400183ff1ece001c18a80090006010c06181d5060e0b7c0008019087a018c27386a308ba01040768feb0f321cac3a6810f167e01aa00cc007008600240618003060e00643d78001082210546374019800e0c5400480030186489c16b855c8013010c0038019166a0d0c00080830012107c038836e8013002401783ff0bae001c40a801b007a0d340118019168a2abc041805b0042009c2b684ff011e007c07f802d05f2069c07890850746022a013c007062a009a010c02f000e205402d83ff001219e433d8b35010600c401980550042256a018c02f00ee001c004801b007a205402d8031244e0ffc0348f6720460d6c08b8251057501de0008c1d0822308a034c00116d6205402d922701b201a42088cab049e300a034ccd9246a1a8202ac0070012006c017834307fe0fb433c867b166a00040198055004207a455f405b8002119408140558036000459a8007001219ec33c83ff0066008455f8019068e02bc1f3808b07422b3a010c007254a006423d80bb0872121c122812f004201da019c3ff155e00042868a610f96209a017c0070012006c01e834d0da6008c00c8b350002020c0a185c31096174c31482eb03a607fc24d92210ec61204038805505be0c1c18a802f00b614fc5aa8001161e00cc3a1874b0eca1c540348cd918de058c459406980020364202832d16ee315a02dc0011846101460f4055800e002433c867b003201dc079856c8013001c02a8009004e0c541838019168a00043f18b09119a010c137841f083a338c6388c3d0346309a021cb350085015602a8019018e01ea02ac019076d013601d804d04f2015200cc6f5003200840c9861700324a1435f802100fe020402d8b350002020c00d8069011207841cb803b0876060420a84710701022600d8b350a3e0002040c007065e11d203fc0190042016c03f801b250a22c203fcaaf000e020c00d8153056616541b0883f0dae1b343488341035a0d22010c021000d006600382b300b60ebc59a835b03ee006202dcb45166a001c000808300361a5c15982b90e6a28ec02d86dd054e18bc31582d30672473c2e1911503a101ee43580008043002401040798142029c04181230c2a052455d83f302c101be07a82a080d731046e382711bd20c5427381571c2d018e24f8ce4807701ac01d83a5186100ee01d8c8d190e1044648403b992e326401d806b00de06bc64c8141037a1154520403b80de300464684650b7600ec03c81410fee0c143a58af500c6025203ccc91191a20842698c930d4e15ac45c8a8080df325c6468c9900de47a4035406f8b76111423b84731926322c35380e30fe21fcc3e7874d0fee05042688c91191e15ac27d852c80d721ac646406390de300202ec0eb00364822027c54f0039012e101802b017a0e8422c86b0804f001c010c35b0002006c0258021004e088c28f4027856619e433d82830af10086010804b06b62d1400080830036065c1598223004e07dc28f4027804e0e14145851f0876453c1a9813b08fe1c3426787210245008600d80b9155e2d1408d800100420c2c111819520ce12cc18d402180962abc5a2811b06b600840cb801b0cf219ec159828311621b640d481cc8097) (ReplayFast.packedGroup 4 0x1c54980010c1e005c7ed805d0c4e00440068019032e094449d800f002a28e2008c001002e2a4c02e86ff224e3efc84a888b03c600f44668011029e426a00cc0071526176432180310385003605b805f008500060008a93001a006400183ff0bae143454c92b1029a018a00cca93000e0174320817f076100360c482b28003005c0038a931fb60174000800d006e006402a803b0022107c00787070081006600380311525005640a80110d52005420a841108950056207841f1955004601d841f082a3b9a006c007152600c40038a930cf217ac2f686fb0002005c02e86410626009c0088361002a07ec20d8fed001a011405b90610091003600b8a931fb601740488dc506ce008400e806100ae24ec015884d04a2152c0068068802b009c7ed840311ba0d040f581e503e601940378491011a24ea008ca93000e190437d8fdb0022008c209804500ce047c0144011800e2a4c0fd8003021a0ffa000c00715261bfc7df81e5224e222c84a92690c8200c4008835b0926005c003805d006646e401d8379007e065c00080de8023190433c8361068220b4212400ba4c2001424a8014801312ac24a800900220064025800a80672b1c2558032809313fc024404b8a42012a02cc35503d1013e3208058806f006c01b815f009e1bec09284290c4a)) (q (ReplayFast.packedGroup 3 0x1c018905b09d20432003c6fb00063fe42f680c500b610dc07d40058dfe4944001c6fb1522002c00b86430c82001c00185eb0bda19e4175817f003e42e40898835004e15d47df8009158e00fc0f281e7006a00ea001c007000600145f6800a800b005c02392690006002c00b85e50686000401682b3229e0fb4006805313be0014529895b019e01641038a6b14c61bb413e824700720bd2006c561009e004c4998afa8017011c00b40038016005a000c00100060acc007800d07fd003e003817b152500360018001010e19ca001c001002e2a4c02e800d219e05c4681801307fe136c028800300c2015c1cf893a801b) (ReplayFast.packedGroup 2 0x360004002802f002d000637d8ff900120e9c00084e9000d00060018001009e0092003c3a7000e1bec7fc80310cf217ac312800b20b61224026400b861a0d9a004c625001210a424840098c4a1bec0018ff9000211ec21b802309aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25269 : (runProg 6 (evenMask 217) (s25269,get4 s25269 0) p25269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h84 h86 h88 h96 h104 h106 h108 h118 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3845,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R Z5267 u84 84) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1821 36),(R Z6720 u68 68),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2745 113),(R Z7260 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,(R (R Z5414 u22 22) u86 86),Z1023,Z1023⟩,⟨Z1998,(R Z6825 u68 68),Z1998,Z1998⟩,⟨(R u124 (R (R Z3120 u108 108) u122 122) 124),(R Z7583 u108 108),(R u124 (R (R Z3120 u108 108) u122 122) 124),(R u124 (R (R Z3120 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1306,(R Z5990 u68 68),Z1306,Z1306⟩,⟨Z2318,(R Z6916 u122 122),Z2318,Z2318⟩,⟨Z3317,(R Z7712 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z646 79),Z5033,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1492,Z6310,Z1492,Z1492⟩,⟨(R u49 Z2511 49),(R Z7106 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3613,(R (R Z7824 u104 104) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3986 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5314 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1837 36),(R (R Z6741 u68 68) u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2834 127),Z7296,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z277,Z4408,Z277,Z277⟩,⟨(R Z1154 u24 24),Z5562,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2038,(R Z6842 u68 68),Z2038,Z2038⟩,⟨(R u127 Z3166 127),(R Z7614 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z496,Z4878,Z496,Z496⟩,⟨(R Z1339 u122 122),Z6062,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2357,(R Z6990 u118 118),Z2357,Z2357⟩,⟨Z3399,Z7742,Z3399,Z3399⟩⟩,⟨⟨Z693,(R (R (R Z5077 u22 22) u86 86) u96 96),Z693,Z693⟩,⟨Z1516,(R Z6506 u104 104),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z7149,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4104,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5346 u22 22) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1922,(R (R Z6763 u68 68) u122 122),Z1922,Z1922⟩,⟨(R u88 Z2892 88),(R Z7357 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4610,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1236,(R Z5749 u96 96),Z1236,Z1236⟩,⟨(R Z2108 u42 42),(R (R Z6863 u68 68) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7650 u118 118),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z543 79),Z4915,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1393,(R Z6150 u108 108),Z1393,Z1393⟩,⟨Z2384,(R Z7015 u122 122),Z2384,Z2384⟩,⟨Z3467,(R Z7766 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z713,(R Z5139 u96 96),Z713,Z713⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6603 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z7183 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3733⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z964 u84 84),(R (R Z5382 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1938,(R Z6790 u68 68),Z1938,Z1938⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z7429 u108 108),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R Z378 u24 24),Z4742,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1289,Z5832,Z1289,Z1289⟩,⟨Z2214,(R (R Z6881 u68 68) u118 118),Z2214,Z2214⟩,⟨(R u127 Z3259 127),Z7689,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z589,(R (R Z4948 u22 22) u86 86),Z589,Z589⟩,⟨(R (R Z1441 u84 84) u96 96),Z6218,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7048 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3538,(R Z7795 u122 122),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6678 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z7227,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z764 15),(R Z5281 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1825 36),(R (R Z6724 u68 68) u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2774,(R Z7272 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4292 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1048 u22 22),Z5430,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2016,(R Z6830 u68 68),Z2016,Z2016⟩,⟨Z3124,Z7591,Z3124,Z3124⟩⟩,⟨⟨Z471,(R (R Z4796 u22 22) u86 86),Z471,Z471⟩,⟨Z1316,(R (R Z6003 u68 68) u104 104),Z1316,Z1316⟩,⟨Z2329,(R Z6931 u122 122),Z2329,Z2329⟩,⟨Z3325,(R (R Z7716 u104 104) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z658 79),Z5051,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,Z6406,Z1496,Z1496⟩,⟨(R u49 Z2518 49),(R Z7117 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3617,(R (R Z7828 u104 104) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4034,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5323 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1873,(R (R Z6746 u68 68) u118 118),Z1873,Z1873⟩,⟨(R u127 Z2846 127),Z7322,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z288,Z4448,Z288,Z288⟩,⟨(R u88 Z1161 88),(R Z5599 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u36 Z2042 36),(R (R Z6846 u68 68) u118 118),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3195,(R Z7624 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u106 Z500 106),Z4889,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1355,(R Z6082 u108 108),Z1355,Z1355⟩,⟨Z2364,Z6995,Z2364,Z2364⟩,⟨Z3418,(R Z7748 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z697,(R (R Z5083 u22 22) u86 86),Z697,Z697⟩,⟨Z1533,Z6538,Z1533,Z1533⟩,⟨(R u113 Z2538 113),(R Z7155 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4126 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,(R (R (R Z5352 u22 22) u86 86) u96 96),Z922,Z922⟩,⟨Z1926,(R Z6769 u68 68),Z1926,Z1926⟩,⟨(R u49 Z2920 49),(R Z7363 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4636,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1260,Z5802,Z1260,Z1260⟩,⟨(R u106 Z2115 106),(R (R (R Z6867 u68 68) u104 104) u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3241 63),(R Z7662 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1399,(R Z6166 u122 122),Z1399,Z1399⟩,⟨Z2388,(R Z7019 u104 104),Z2388,Z2388⟩,⟨Z3493,(R Z7774 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z717,Z5168,Z717,Z717⟩,⟨(R Z1627 u24 24),(R (R Z6634 u104 104) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2593 u118 118) u122 122),Z7189,(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,Z3742⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4222 u84 84),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z969,(R (R Z5387 u22 22) u86 86),Z969,Z969⟩,⟨Z1942,(R Z6808 u68 68),Z1942,Z1942⟩,⟨(R u63 Z3037 63),Z7450,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4760,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1294,Z5856,Z1294,Z1294⟩,⟨(R Z2236 u108 108),Z6888,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3266 63),Z7693,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z603,Z4970,Z603,Z603⟩,⟨Z1464,Z6242,Z1464,Z1464⟩,⟨Z2454,Z7069,Z2454,Z2454⟩,⟨Z3559,(R (R Z7802 u104 104) u122 122),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z1758 106),(R (R Z6683 u108 108) u118 118),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u36 Z2666 36),(R Z7237 u122 122),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R Z5289 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1829 36),(R Z6728 u68 68),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2778 u22 22),(R (R Z7276 u104 104) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z247,(R (R Z4302 u22 22) u86 86),Z247,Z247⟩,⟨(R Z1071 u86 86),(R Z5521 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2028 u104 104),(R (R Z6834 u68 68) u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3151 127),(R Z7596 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4851 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1322,(R (R Z6012 u68 68) u108 108),Z1322,Z1322⟩,⟨Z2344,(R Z6975 u104 104),Z2344,Z2344⟩,⟨Z3372,(R (R Z7726 u108 108) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z677,(R (R Z5062 u84 84) u96 96),Z677,Z677⟩,⟨Z1501,(R Z6430 u108 108),Z1501,Z1501⟩,⟨(R u113 Z2526 113),(R Z7127 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3632,(R (R (R Z7832 u104 104) u118 118) u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4060 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R (R Z5331 u22 22) u86 86),Z864,Z864⟩,⟨Z1896,(R Z6753 u68 68),Z1896,Z1896⟩,⟨(R u127 Z2852 127),(R Z7336 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4492,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u88 Z1218 88),(R Z5717 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2046,(R (R Z6851 u68 68) u108 108),Z2046,Z2046⟩,⟨Z3201,Z7634,Z3201,Z3201⟩⟩,⟨⟨(R u106 Z504 106),Z4894,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1370,Z6106,Z1370,Z1370⟩,⟨(R Z2374 u42 42),(R Z6999 u118 118),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3436,(R (R Z7752 u104 104) u118 118),Z3436,Z3436⟩⟩,⟨⟨Z705,Z5102,Z705,Z705⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6550 u108 108),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2543 49),(R (R Z7165 u108 108) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3686⟩⟩,⟨⟨⟨Z88,(R Z4146 u96 96),Z88,Z88⟩,⟨Z935,(R (R Z5362 u22 22) u86 86),Z935,Z935⟩,⟨Z1930,(R Z6775 u68 68),Z1930,Z1930⟩,⟨(R u113 Z2953 113),(R Z7380 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4684,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,Z5807,Z1273,Z1273⟩,⟨(R u106 Z2171 106),(R (R Z6873 u68 68) u122 122),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3250 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z565,(R Z4936 u84 84),Z565,Z565⟩,⟨Z1406,Z6186,Z1406,Z1406⟩,⟨(R u106 Z2393 106),(R (R Z7029 u108 108) u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3500,(R Z7779 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z721,Z5187,Z721,Z721⟩,⟨(R Z1631 u24 24),(R Z6643 u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),Z7215,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3749⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4254 u22 22) u86 86),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z978,(R (R Z5396 u22 22) u86 86),Z978,Z978⟩,⟨Z1955,(R Z6815 u68 68),Z1955,Z1955⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7471 u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4770 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1298,Z5870,Z1298,Z1298⟩,⟨(R u36 Z2247 36),(R Z6899 u118 118),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3273 63),Z7697,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4991 u96 96),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1478,Z6262,Z1478,Z1478⟩,⟨Z2478,Z7076,Z2478,Z2478⟩,⟨Z3575,Z7812,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z750 79),(R Z5234 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z6698 u122 122),Z1808,Z1808⟩,⟨Z2700,(R Z7243 u108 108),Z2700,Z2700⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z789 79),(R Z5307 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u36 Z1833 36),(R Z6735 u68 68),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2811 63),Z7287,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z271 u22 22),Z4376,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1129,(R Z5538 u96 96),Z1129,Z1129⟩,⟨Z2033,(R (R Z6838 u68 68) u122 122),Z2033,Z2033⟩,⟨(R u127 Z3162 127),Z7602,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4871,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1331,Z6030,Z1331,Z1331⟩,⟨Z2350,Z6984,Z2350,Z2350⟩,⟨Z3392,(R Z7736 u108 108),Z3392,Z3392⟩⟩,⟨⟨Z689,(R (R Z5073 u22 22) u86 86),Z689,Z689⟩,⟨Z1507,(R Z6474 u108 108),Z1507,Z1507⟩,⟨(R u113 Z2530 113),Z7134,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3641,(R (R (R Z7848 u108 108) u118 118) u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4088,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z888,(R (R Z5339 u22 22) u86 86),Z888,Z888⟩,⟨Z1901,(R (R Z6759 u68 68) u108 108),Z1901,Z1901⟩,⟨(R Z2882 u24 24),Z7349,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z300,Z4602,Z300,Z300⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5728 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2050,(R (R Z6855 u68 68) u122 122),Z2050,Z2050⟩,⟨(R (R Z3225 u118 118) u122 122),Z7643,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4905 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1388,Z6130,Z1388,Z1388⟩,⟨(R u106 Z2379 106),(R Z7007 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3456,(R (R Z7761 u108 108) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z709,Z5114,Z709,Z709⟩,⟨Z1553,(R Z6566 u122 122),Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z7173,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4176,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z940,(R (R (R Z5368 u22 22) u86 86) u96 96),Z940,Z940⟩,⟨Z1934,(R Z6785 u68 68),Z1934,Z1934⟩,⟨(R Z2961 u122 122),(R (R Z7391 u108 108) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z353,Z4708,Z353,Z353⟩,⟨Z1285,Z5824,Z1285,Z1285⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R Z6877 u68 68) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u127 Z3254 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z581,(R (R (R Z4941 u22 22) u86 86) u96 96),Z581,Z581⟩,⟨Z1423,(R Z6206 u104 104),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7040,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3519,(R Z7788 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6654 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z7220 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4262 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z986,(R (R Z5408 u22 22) u86 86),Z986,Z986⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6819 u68 68),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u124 Z3106 124),(R Z7573 u108 108),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4781 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1302,(R Z5962 u68 68),Z1302,Z1302⟩,⟨Z2295,Z6906,Z2295,Z2295⟩,⟨(R u127 Z3293 127),(R Z7705 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5011 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,Z6278,Z1482,Z1482⟩,⟨(R Z2503 u108 108),Z7097,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3589,(R Z7819 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5259 u84 84) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),(R Z6714 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2738 113),(R Z7252 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R Z5277 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1822 36),(R Z6721 u68 68),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2750 u118 118),Z7262,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4278 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1038,(R (R Z5416 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2001,(R (R Z6827 u68 68) u118 118),Z2001,Z2001⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),(R Z7587 u122 122),(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4790 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,(R Z5991 u68 68),Z1307,Z1307⟩,⟨Z2319,Z6919,Z2319,Z2319⟩,⟨Z3318,(R (R Z7713 u104 104) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z647 79),Z5046,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1493,(R Z6323 u104 104),Z1493,Z1493⟩,⟨(R u49 Z2512 49),Z7107,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3614,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5315 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1838 36),(R (R Z6743 u68 68) u108 108),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2837 127),(R Z7300 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z282,Z4419,Z282,Z282⟩,⟨(R u88 Z1156 88),Z5563,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2039,(R (R Z6843 u68 68) u108 108),Z2039,Z2039⟩,⟨Z3175,(R Z7615 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z497,Z4879,Z497,Z497⟩,⟨(R Z1340 u122 122),(R Z6074 u104 104),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2358,Z6992,Z2358,Z2358⟩,⟨Z3412,Z7745,Z3412,Z3412⟩⟩,⟨⟨Z694,(R (R Z5079 u22 22) u86 86),Z694,Z694⟩,⟨Z1519,(R Z6507 u104 104),Z1519,Z1519⟩,⟨(R u113 Z2535 113),(R Z7150 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4106,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z914 u84 84),(R (R Z5348 u22 22) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1923,(R Z6764 u68 68),Z1923,Z1923⟩,⟨(R u88 Z2903 88),Z7359,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z314 15),Z4620,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1247,Z5791,Z1247,Z1247⟩,⟨(R u106 Z2110 106),(R (R (R Z6864 u68 68) u104 104) u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3233 63),(R Z7653 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4916,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1394,(R Z6151 u108 108),Z1394,Z1394⟩,⟨(R u106 Z2385 106),(R Z7016 u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3488,(R Z7767 u122 122),Z3488,Z3488⟩⟩,⟨⟨Z714,(R Z5144 u96 96),Z714,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6610 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z7184,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3735⟩⟩,⟨⟨⟨Z149,(R (R (R Z4191 u22 22) u84 84) u86 86),Z149,Z149⟩,⟨(R Z965 u84 84),(R (R Z5384 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1939,(R (R Z6791 u68 68) u118 118),Z1939,Z1939⟩,⟨(R Z2990 u42 42),Z7445,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4752 u22 22) u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1290,Z5834,Z1290,Z1290⟩,⟨Z2229,(R (R Z6882 u68 68) u122 122),Z2229,Z2229⟩,⟨(R u127 Z3260 127),(R Z7690 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z590,(R (R Z4949 u22 22) u86 86),Z590,Z590⟩,⟨Z1447,(R Z6226 u118 118),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7052 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3542,(R (R Z7798 u104 104) u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R Z6679 u108 108),Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z7228,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R Z5282 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1826 36),(R Z6725 u68 68),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2775 u22 22),(R (R Z7273 u104 104) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4294 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1063,Z5509,Z1063,Z1063⟩,⟨(R Z2024 u104 104),(R Z6831 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3127 63),(R Z7592 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z480,(R (R Z4798 u22 22) u86 86),Z480,Z480⟩,⟨Z1317,(R (R Z6004 u68 68) u104 104),Z1317,Z1317⟩,⟨Z2338,(R Z6939 u104 104),Z2338,Z2338⟩,⟨Z3326,(R (R Z7717 u104 104) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z660 79),Z5053,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,Z6410,Z1497,Z1497⟩,⟨(R u49 Z2519 49),Z7118,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3618,(R (R Z7829 u104 104) u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5327 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1892,(R (R Z6747 u68 68) u122 122),Z1892,Z1892⟩,⟨(R u127 Z2847 127),(R Z7325 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z291,Z4452,Z291,Z291⟩,⟨(R u88 Z1162 88),Z5621,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u36 Z2043 36),(R (R Z6847 u68 68) u122 122),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3196,(R (R Z7625 u108 108) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u106 Z501 106),Z4890,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1364,(R Z6094 u118 118),Z1364,Z1364⟩,⟨Z2368,(R Z6996 u108 108),Z2368,Z2368⟩,⟨Z3420,(R (R Z7749 u104 104) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z702,(R (R Z5084 u22 22) u86 86),Z702,Z702⟩,⟨Z1536,(R Z6541 u104 104),Z1536,Z1536⟩,⟨(R u113 Z2540 113),(R (R Z7156 u104 104) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4128 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,(R (R Z5354 u22 22) u86 86),Z923,Z923⟩,⟨Z1927,(R Z6770 u68 68),Z1927,Z1927⟩,⟨(R u49 Z2921 49),(R Z7370 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4676,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1262,Z5803,Z1262,Z1262⟩,⟨Z2135,(R (R (R Z6868 u68 68) u104 104) u122 122),Z2135,Z2135⟩,⟨(R u63 Z3247 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4923 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1400,Z6170,Z1400,Z1400⟩,⟨Z2390,(R (R Z7020 u104 104) u118 118),Z2390,Z2390⟩,⟨Z3495,(R Z7776 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z718,Z5169,Z718,Z718⟩,⟨(R Z1628 u24 24),(R (R Z6635 u104 104) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,(R Z7195 u104 104),Z2594,Z2594⟩,Z3745⟩⟩,⟨⟨⟨Z158,(R Z4230 u84 84),Z158,Z158⟩,⟨Z972,(R (R Z5389 u22 22) u86 86),Z972,Z972⟩,⟨Z1943,(R Z6809 u68 68),Z1943,Z1943⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7451 u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z406,Z4762,Z406,Z406⟩,⟨Z1295,Z5857,Z1295,Z1295⟩,⟨(R Z2237 u108 108),Z6891,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3267 63),Z7694,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z612 u68 68),Z4975,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1465,Z6246,Z1465,Z1465⟩,⟨Z2465,Z7072,Z2465,Z2465⟩,⟨Z3560,Z7805,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1761 u100 100),(R (R Z6686 u108 108) u122 122),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u124 Z2678 124),Z7238,(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z785 79),(R Z5302 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u36 Z1830 36),(R (R Z6729 u68 68) u118 118),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2779 u22 22),(R (R Z7277 u104 104) u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z262,(R (R Z4310 u22 22) u86 86),Z262,Z262⟩,⟨(R Z1072 u86 86),Z5528,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,(R Z6835 u68 68),Z2029,Z2029⟩,⟨(R u127 Z3152 127),Z7597,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4855 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1325,(R Z6019 u68 68),Z1325,Z1325⟩,⟨Z2345,(R Z6977 u108 108),Z2345,Z2345⟩,⟨Z3375,(R Z7730 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z683,(R Z5068 u84 84),Z683,Z683⟩,⟨Z1503,(R Z6442 u118 118),Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z7129,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3635,(R (R Z7836 u108 108) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u22 22),(R (R Z5332 u22 22) u86 86),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1897,(R Z6754 u68 68),Z1897,Z1897⟩,⟨Z2859,(R Z7338 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z297 u86 86),Z4510,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5721 u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u36 Z2047 36),(R Z6852 u68 68),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3213,(R Z7636 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u106 Z505 106),Z4895,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1371,Z6110,Z1371,Z1371⟩,⟨(R u106 Z2375 106),(R Z7000 u122 122),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3437,(R (R Z7753 u104 104) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z706,Z5103,Z706,Z706⟩,⟨(R Z1549 u96 96),(R Z6551 u108 108),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2544 49),(R (R Z7166 u108 108) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R (R (R Z5364 u22 22) u86 86) u96 96),Z936,Z936⟩,⟨Z1931,(R (R Z6777 u68 68) u118 118),Z1931,Z1931⟩,⟨(R u113 Z2955 113),(R (R Z7381 u104 104) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4692,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,Z5808,Z1274,Z1274⟩,⟨(R u106 Z2180 106),(R (R Z6874 u68 68) u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3251 127),(R (R Z7672 u104 104) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z573,(R (R Z4938 u22 22) u86 86),Z573,Z573⟩,⟨Z1408,Z6190,Z1408,Z1408⟩,⟨Z2394,(R Z7032 u118 118),Z2394,Z2394⟩,⟨Z3510,(R (R Z7780 u104 104) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z722,Z5189,Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6647 u104 104) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z7216,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3756⟩⟩,⟨⟨⟨Z162,(R (R Z4255 u22 22) u86 86),Z162,Z162⟩,⟨Z980,(R (R Z5404 u22 22) u86 86),Z980,Z980⟩,⟨Z1957,(R (R Z6816 u68 68) u118 118),Z1957,Z1957⟩,⟨(R u127 Z3056 127),Z7567,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4775 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1299,Z5915,Z1299,Z1299⟩,⟨Z2249,Z6901,Z2249,Z2249⟩,⟨(R u63 Z3274 63),(R Z7698 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z5001,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1479,(R Z6266 u104 104),Z1479,Z1479⟩,⟨Z2479,Z7078,Z2479,Z2479⟩,⟨Z3578,(R Z7816 u122 122),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z751 79),(R Z5238 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,(R Z6706 u122 122),Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z7245,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z791 79),(R Z5309 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u36 Z1834 36),(R Z6737 u68 68),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2814 63),(R Z7290 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z272 u22 22),Z4390,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1141,(R Z5541 u96 96),Z1141,Z1141⟩,⟨(R u36 Z2035 36),(R Z6839 u68 68),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z3163 127),(R Z7604 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z491,Z4872,Z491,Z491⟩,⟨(R Z1336 u122 122),Z6034,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2351,(R Z6985 u104 104),Z2351,Z2351⟩,⟨Z3393,Z7738,Z3393,Z3393⟩⟩,⟨⟨Z690,(R (R Z5074 u22 22) u86 86),Z690,Z690⟩,⟨Z1510,(R Z6476 u108 108),Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z7135 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3654,(R (R Z7852 u118 118) u122 122),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z889 u22 22),(R (R Z5340 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1905,(R Z6760 u68 68),Z1905,Z1905⟩,⟨(R Z2883 u24 24),Z7350,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z4604,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5729 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2083,(R (R Z6856 u68 68) u104 104),Z2083,Z2083⟩,⟨(R Z3226 u122 122),(R Z7645 u104 104),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z519 15),Z4909,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1389,(R Z6142 u104 104),Z1389,Z1389⟩,⟨(R u106 Z2380 106),(R Z7009 u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3458,(R (R Z7762 u108 108) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z710,(R Z5127 u96 96),Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6576 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),Z7177,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4186,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z941,(R (R (R Z5369 u22 22) u86 86) u96 96),Z941,Z941⟩,⟨Z1935,(R (R Z6786 u68 68) u104 104),Z1935,Z1935⟩,⟨(R (R Z2986 u42 42) u60 60),Z7392,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨Z366,Z4710,Z366,Z366⟩,⟨Z1286,Z5825,Z1286,Z1286⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6878 u68 68),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u127 Z3256 127),(R (R Z7681 u108 108) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z582,(R (R Z4943 u22 22) u86 86),Z582,Z582⟩,⟨(R u124 Z1424 124),(R Z6207 u104 104),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7041,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3521,(R (R Z7789 u108 108) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6655 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z7221,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4263 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z990,(R (R Z5409 u22 22) u86 86),Z990,Z990⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6820 u68 68),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u124 Z3115 124),(R Z7577 u122 122),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4783 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1303,(R Z5966 u68 68),Z1303,Z1303⟩,⟨Z2300,Z6907,Z2300,Z2300⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7706,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5025,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1483,Z6282,Z1483,Z1483⟩,⟨(R Z2504 u104 104),Z7099,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3591,(R Z7820 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5260 u84 84) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R Z6715 u68 68),Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R Z7255 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R Z5279 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1823 36),(R Z6722 u68 68),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2756,(R Z7265 u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4282 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1045 u22 22),Z5419,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2002,(R (R Z6828 u68 68) u122 122),Z2002,Z2002⟩,⟨(R u124 (R Z3122 u108 108) 124),Z7588,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4791 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1308,(R Z5995 u68 68),Z1308,Z1308⟩,⟨Z2326,(R Z6925 u104 104),Z2326,Z2326⟩,⟨Z3322,(R Z7714 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z648 79),Z5047,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1494,(R Z6330 u108 108),Z1494,Z1494⟩,⟨(R u49 Z2514 49),(R Z7111 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3615,(R (R (R Z7826 u104 104) u108 108) u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4028,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1843 36),(R Z6744 u68 68),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u127 Z2840 127),Z7304,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z284,Z4420,Z284,Z284⟩,⟨(R u88 Z1158 88),Z5581,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2040,(R Z6844 u68 68),Z2040,Z2040⟩,⟨Z3177,(R (R Z7617 u104 104) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z498 106),Z4880,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1341,(R Z6075 u104 104),Z1341,Z1341⟩,⟨Z2362,Z6993,Z2362,Z2362⟩,⟨Z3415,(R Z7746 u118 118),Z3415,Z3415⟩⟩,⟨⟨Z695,(R (R Z5080 u22 22) u86 86),Z695,Z695⟩,⟨(R Z1525 u22 22),(R Z6514 u108 108),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2536 113),(R (R Z7153 u104 104) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4112,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z915 u86 86),(R (R Z5349 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1924,(R Z6767 u68 68),Z1924,Z1924⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7360 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z4628,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1248,Z5792,Z1248,Z1248⟩,⟨(R u106 Z2112 106),(R (R Z6865 u68 68) u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3234 63),(R Z7655 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4917,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1395,Z6158,Z1395,Z1395⟩,⟨(R u106 Z2386 106),(R (R Z7017 u104 104) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3489,(R (R Z7768 u118 118) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z715,(R Z5147 u96 96),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6611 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2571 113),(R Z7186 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4202 u84 84),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z966 u84 84),(R (R Z5385 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1940,(R (R Z6792 u68 68) u122 122),Z1940,Z1940⟩,⟨(R (R Z2991 u42 42) u60 60),(R Z7446 u104 104),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u88 Z382 88),Z4756,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1292,Z5836,Z1292,Z1292⟩,⟨Z2230,(R (R (R Z6883 u68 68) u118 118) u122 122),Z2230,Z2230⟩,⟨(R u127 Z3261 127),Z7691,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z591,(R (R Z4951 u22 22) u86 86),Z591,Z591⟩,⟨Z1452,(R Z6230 u122 122),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7053,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3553,(R Z7800 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u42 42),(R Z6680 u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2647,(R Z7231 u104 104),Z2647,Z2647⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R Z5284 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1827 36),(R (R Z6726 u68 68) u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2776 u22 22),(R Z7274 u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4298 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1064,(R Z5510 u96 96),Z1064,Z1064⟩,⟨(R Z2025 u104 104),(R (R Z6832 u68 68) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3128 63),Z7594,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4838 u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1319,(R (R Z6010 u68 68) u108 108),Z1319,Z1319⟩,⟨Z2342,Z6962,Z2342,Z2342⟩,⟨Z3352,(R Z7724 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z669,(R (R (R Z5057 u22 22) u84 84) u86 86),Z669,Z669⟩,⟨Z1499,(R Z6422 u104 104),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z7121 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R (R Z7830 u104 104) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4054 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5328 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1893,(R Z6749 u68 68),Z1893,Z1893⟩,⟨(R u127 Z2849 127),Z7332,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4454,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1165 88),(R Z5659 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2044,(R (R Z6849 u68 68) u104 104),Z2044,Z2044⟩,⟨Z3197,(R (R Z7626 u108 108) u122 122),Z3197,Z3197⟩⟩,⟨⟨Z502,Z4891,Z502,Z502⟩,⟨Z1366,(R Z6098 u122 122),Z1366,Z1366⟩,⟨(R Z2369 u42 42),Z6997,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3432,(R Z7750 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z703,(R (R Z5085 u22 22) u86 86),Z703,Z703⟩,⟨Z1545,(R Z6543 u104 104),Z1545,Z1545⟩,⟨Z2541,(R (R Z7157 u104 104) u122 122),Z2541,Z2541⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4140,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z925,(R (R Z5359 u22 22) u86 86),Z925,Z925⟩,⟨Z1928,(R (R Z6772 u68 68) u104 104),Z1928,Z1928⟩,⟨(R u49 Z2932 49),(R Z7377 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4678,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1264,Z5804,Z1264,Z1264⟩,⟨(R u106 Z2167 106),(R Z6871 u68 68),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3248 127),(R Z7669 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4928 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1402,Z6174,Z1402,Z1402⟩,⟨(R u106 Z2391 106),(R (R Z7021 u104 104) u122 122),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3496,(R (R Z7777 u104 104) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z719,Z5178,Z719,Z719⟩,⟨Z1629,(R (R Z6636 u104 104) u108 108),Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z7199,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3746⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4232 u84 84),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z973,(R (R Z5393 u22 22) u86 86),Z973,Z973⟩,⟨Z1944,(R (R Z6811 u68 68) u104 104),Z1944,Z1944⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7452 u122 122),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4767,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,Z5859,Z1296,Z1296⟩,⟨(R Z2238 u108 108),Z6893,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3268 63),(R Z7695 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4978,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1470,Z6250,Z1470,Z1470⟩,⟨Z2476,Z7074,Z2476,Z2476⟩,⟨Z3561,(R Z7806 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5224 u84 84) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R (R Z6687 u108 108) u122 122),Z1765,Z1765⟩,⟨(R u124 Z2684 124),Z7240,(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z5303 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1831 36),(R (R Z6730 u68 68) u122 122),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2806,(R Z7284 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4311 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1074 u86 86),Z5531,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2031 36),(R Z6836 u68 68),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z3153 127),Z7599,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z486,(R Z4858 u96 96),Z486,Z486⟩,⟨Z1326,(R (R Z6026 u68 68) u122 122),Z1326,Z1326⟩,⟨Z2347,(R Z6980 u118 118),Z2347,Z2347⟩,⟨Z3378,Z7733,Z3378,Z3378⟩⟩,⟨⟨Z684,(R Z5069 u84 84),Z684,Z684⟩,⟨Z1504,(R Z6446 u122 122),Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R Z7130 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3637,(R (R Z7845 u108 108) u122 122),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z886 u22 22),(R (R Z5336 u22 22) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1899,(R Z6755 u68 68),Z1899,Z1899⟩,⟨Z2871,(R Z7346 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z298 u86 86),(R Z4550 u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5722 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u36 Z2048 36),(R Z6853 u68 68),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3219,(R Z7638 u108 108),Z3219,Z3219⟩⟩,⟨⟨Z506,Z4898,Z506,Z506⟩,⟨Z1375,Z6118,Z1375,Z1375⟩,⟨Z2376,Z7001,Z2376,Z2376⟩,⟨Z3451,(R Z7757 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z707,(R Z5104 u96 96),Z707,Z707⟩,⟨(R (R Z1550 u86 86) u96 96),Z6558,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2545 49),Z7167,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4168,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z937,(R (R (R Z5365 u22 22) u86 86) u96 96),Z937,Z937⟩,⟨Z1932,(R Z6783 u68 68),Z1932,Z1932⟩,⟨(R u113 Z2956 113),(R (R Z7382 u104 104) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4694,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1282,Z5811,Z1282,Z1282⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R Z6875 u68 68) u108 108),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u127 Z3252 127),(R Z7678 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z579,(R (R Z4939 u22 22) u86 86),Z579,Z579⟩,⟨Z1411,Z6194,Z1411,Z1411⟩,⟨Z2398,(R (R Z7036 u118 118) u122 122),Z2398,Z2398⟩,⟨Z3514,(R (R Z7781 u104 104) u122 122),Z3514,Z3514⟩⟩,⟨⟨Z723,(R (R (R Z5193 u22 22) u84 84) u86 86),Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6650 u104 104) u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z7217,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3758⟩⟩,⟨⟨⟨Z194,(R (R Z4258 u22 22) u86 86),Z194,Z194⟩,⟨Z984,(R (R Z5405 u22 22) u86 86),Z984,Z984⟩,⟨Z1959,(R (R Z6817 u68 68) u122 122),Z1959,Z1959⟩,⟨(R u127 Z3061 127),Z7569,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4776 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1300,(R Z5951 u122 122),Z1300,Z1300⟩,⟨(R u36 Z2251 36),Z6904,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7700 u108 108),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z5003 u96 96),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1480,Z6270,Z1480,Z1480⟩,⟨(R (R Z2501 u104 104) u108 108),Z7079,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3579,(R (R Z7817 u118 118) u122 122),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5247 u84 84) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R (R Z6710 u118 118) u122 122),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2707 49),(R Z7247 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R Z5311 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1835 36),(R Z6738 u68 68),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u63 Z2815 63),(R (R Z7292 u118 118) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z273 u22 22),Z4400,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1142,Z5555,Z1142,Z1142⟩,⟨(R u36 Z2036 36),(R Z6840 u68 68),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3164 127),(R Z7612 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4873,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1337 u122 122),Z6038,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2352,Z6986,Z2352,Z2352⟩,⟨Z3395,(R Z7739 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z691,(R (R Z5075 u22 22) u86 86),Z691,Z691⟩,⟨Z1512,(R Z6487 u118 118),Z1512,Z1512⟩,⟨(R u113 Z2532 113),(R Z7145 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4098,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z5341 u22 22) u86 86) u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1911,(R Z6761 u68 68),Z1911,Z1911⟩,⟨(R Z2884 u24 24),Z7354,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z305 15),Z4606,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5738 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2104 u42 42),(R (R Z6861 u68 68) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3227 u118 118),(R Z7647 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4910 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,(R Z6143 u104 104),Z1390,Z1390⟩,⟨(R u106 Z2381 106),Z7010,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3460,Z7763,Z3460,Z3460⟩⟩,⟨⟨Z711,Z5134,Z711,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6583 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z7178,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4188,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z960,(R (R (R Z5370 u22 22) u86 86) u96 96),Z960,Z960⟩,⟨Z1936,(R (R Z6788 u68 68) u108 108),Z1936,Z1936⟩,⟨(R Z2987 u60 60),(R Z7395 u118 118),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4735 u22 22) u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1287,Z5828,Z1287,Z1287⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R Z6879 u68 68) u118 118),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u127 Z3257 127),(R Z7683 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z585,(R (R Z4946 u22 22) u86 86),Z585,Z585⟩,⟨(R u124 Z1430 124),Z6210,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7042,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3524,(R (R Z7790 u108 108) u122 122),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6662,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7222 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4266 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z995 u24 24),(R (R Z5411 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6822 u68 68) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u124 (R (R Z3118 u108 108) u122 122) 124),Z7578,(R u124 (R (R Z3118 u108 108) u122 122) 124),(R u124 (R (R Z3118 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4785 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,(R Z5982 u68 68),Z1304,Z1304⟩,⟨Z2316,(R Z6910 u104 104),Z2316,Z2316⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7708,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5028,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R Z6286 u118 118),Z1490,Z1490⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7100 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3595,(R (R Z7822 u104 104) u122 122),Z3595,Z3595⟩⟩,⟨⟨Z758,(R (R Z5264 u84 84) u96 96),Z758,Z758⟩,⟨(R u36 Z1819 36),(R Z6716 u68 68),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2743 113),(R Z7256 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3849,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R Z5280 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1824 36),(R Z6723 u68 68),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2767,Z7269,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4290 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),(R Z5420 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2015,(R Z6829 u68 68),Z2015,Z2015⟩,⟨(R u124 (R (R Z3123 u108 108) u122 122) 124),(R Z7590 u104 104),(R u124 (R (R Z3123 u108 108) u122 122) 124),(R u124 (R (R Z3123 u108 108) u122 122) 124)⟩⟩,⟨⟨Z459,(R (R Z4795 u22 22) u86 86),Z459,Z459⟩,⟨Z1315,(R Z5996 u68 68),Z1315,Z1315⟩,⟨Z2327,Z6929,Z2327,Z2327⟩,⟨Z3324,(R Z7715 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),Z5050,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1495,(R Z6346 u122 122),Z1495,Z1495⟩,⟨(R u49 Z2515 49),(R Z7113 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3616,(R Z7827 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4030,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5321 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R Z6745 u68 68),Z1871,Z1871⟩,⟨(R u127 Z2841 127),Z7321,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z286,Z4424,Z286,Z286⟩,⟨(R u88 Z1159 88),Z5583,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u36 Z2041 36),(R Z6845 u68 68),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3194,(R Z7622 u122 122),Z3194,Z3194⟩⟩,⟨⟨Z499,Z4882,Z499,Z499⟩,⟨Z1343,Z6078,Z1343,Z1343⟩,⟨Z2363,(R Z6994 u104 104),Z2363,Z2363⟩,⟨Z3417,(R Z7747 u122 122),Z3417,Z3417⟩⟩,⟨⟨Z696,(R (R Z5082 u22 22) u86 86),Z696,Z696⟩,⟨Z1532,(R Z6530 u122 122),Z1532,Z1532⟩,⟨(R u113 Z2537 113),(R Z7154 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R (R Z5351 u22 22) u86 86),Z917,Z917⟩,⟨Z1925,(R Z6768 u68 68),Z1925,Z1925⟩,⟨Z2912,(R Z7361 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z4634,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1259,Z5793,Z1259,Z1259⟩,⟨(R u106 Z2113 106),(R (R Z6866 u68 68) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3238 63),(R Z7660 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4920,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1396,(R Z6162 u118 118),Z1396,Z1396⟩,⟨(R u106 Z2387 106),(R Z7018 u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3491,Z7773,Z3491,Z3491⟩⟩,⟨⟨Z716,Z5164,Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6631 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2577 113),(R Z7187 u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3741⟩⟩,⟨⟨⟨Z152,(R (R Z4210 u84 84) u96 96),Z152,Z152⟩,⟨(R Z967 u84 84),(R (R Z5386 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1941,(R Z6807 u68 68),Z1941,Z1941⟩,⟨Z3018,(R Z7448 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z393 88),(R Z4757 u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1293,Z5853,Z1293,Z1293⟩,⟨Z2235,Z6884,Z2235,Z2235⟩,⟨(R u127 Z3263 127),(R Z7692 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z594,(R Z4968 u96 96),Z594,Z594⟩,⟨Z1455,Z6234,Z1455,Z1455⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7061 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3557,(R (R Z7801 u104 104) u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1756 106),(R (R Z6682 u108 108) u118 118),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2654,(R Z7233 u108 108),Z2654,Z2654⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R Z5288 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1828 36),(R Z6727 u68 68),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2777 u22 22),(R Z7275 u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z244,(R (R Z4300 u22 22) u86 86),Z244,Z244⟩,⟨(R Z1070 u86 86),Z5520,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u104 104),(R Z6833 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3140 63),(R Z7595 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4848,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1320,(R (R Z6011 u68 68) u108 108),Z1320,Z1320⟩,⟨Z2343,Z6972,Z2343,Z2343⟩,⟨Z3357,(R (R Z7725 u108 108) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z671,(R Z5061 u84 84),Z671,Z671⟩,⟨Z1500,(R Z6423 u104 104),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z7123 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3620,(R (R Z7831 u104 104) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4058 u22 22) u86 86),Z35,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5329 u22 22) u86 86) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,(R Z6752 u68 68),Z1894,Z1894⟩,⟨(R u127 Z2850 127),Z7333,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z295,(R Z4470 u96 96),Z295,Z295⟩,⟨Z1181,Z5704,Z1181,Z1181⟩,⟨Z2045,(R Z6850 u68 68),Z2045,Z2045⟩,⟨Z3200,Z7633,Z3200,Z3200⟩⟩,⟨⟨(R u106 Z503 106),Z4893,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1369,Z6102,Z1369,Z1369⟩,⟨(R Z2370 u42 42),Z6998,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3434,(R Z7751 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z704,(R (R Z5087 u22 22) u86 86),Z704,Z704⟩,⟨(R (R Z1547 u86 86) u96 96),Z6546,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),(R Z7163 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,(R (R Z5360 u22 22) u86 86),Z934,Z934⟩,⟨Z1929,(R (R Z6774 u68 68) u108 108),Z1929,Z1929⟩,⟨(R u113 Z2952 113),(R (R Z7378 u104 104) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4680,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1268,Z5806,Z1268,Z1268⟩,⟨(R u106 Z2169 106),(R (R Z6872 u68 68) u118 118),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3249 127),(R Z7670 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4933 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1405,Z6182,Z1405,Z1405⟩,⟨(R u106 Z2392 106),(R Z7025 u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3498,(R Z7778 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z720,Z5179,Z720,Z720⟩,⟨(R Z1630 u24 24),(R Z6639 u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),(R Z7201 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3747⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4238 u84 84),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z974,(R (R Z5394 u22 22) u86 86),Z974,Z974⟩,⟨Z1948,(R (R Z6813 u68 68) u108 108),Z1948,Z1948⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7469 u104 104) u108 108),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1297,Z5861,Z1297,Z1297⟩,⟨(R Z2240 u108 108),(R Z6894 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3272 63),(R Z7696 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4982,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1471,Z6254,Z1471,Z1471⟩,⟨Z2477,(R Z7075 u104 104),Z2477,Z2477⟩,⟨Z3572,(R (R Z7811 u108 108) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),(R Z5231 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1770 36),(R Z6695 u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7241 u104 104),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R Z5306 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1832 36),(R Z6731 u68 68),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u63 Z2808 63),(R (R Z7286 u108 108) u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4348,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1075,(R Z5533 u96 96),Z1075,Z1075⟩,⟨Z2032,(R (R Z6837 u68 68) u118 118),Z2032,Z2032⟩,⟨(R u127 Z3154 127),(R Z7600 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z488,Z4870,Z488,Z488⟩,⟨Z1328,(R (R Z6027 u68 68) u122 122),Z1328,Z1328⟩,⟨Z2348,Z6983,Z2348,Z2348⟩,⟨Z3380,(R Z7734 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z688,(R Z5072 u84 84),Z688,Z688⟩,⟨Z1506,Z6454,Z1506,Z1506⟩,⟨(R u113 Z2529 113),Z7133,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3639,(R (R Z7847 u108 108) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4086,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u22 22),(R (R Z5337 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1900,(R (R Z6757 u68 68) u104 104),Z1900,Z1900⟩,⟨(R Z2881 u24 24),(R Z7348 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z299 u86 86),Z4600,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5724 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u36 Z2049 36),(R (R Z6854 u68 68) u118 118),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7642 u122 122),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z512,Z4900,Z512,Z512⟩,⟨Z1376,Z6126,Z1376,Z1376⟩,⟨Z2377,(R Z7002 u104 104),Z2377,Z2377⟩,⟨Z3452,(R Z7760 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z708,Z5106,Z708,Z708⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6562 u118 118),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2546 49),(R Z7168 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4172,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z938,(R (R (R Z5367 u22 22) u86 86) u96 96),Z938,Z938⟩,⟨Z1933,(R Z6784 u68 68),Z1933,Z1933⟩,⟨(R u113 Z2958 113),(R Z7389 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4696,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1283,Z5815,Z1283,Z1283⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R Z6876 u68 68) u108 108) u118 118),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u127 Z3253 127),(R Z7679 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z580,(R (R Z4940 u22 22) u86 86),Z580,Z580⟩,⟨(R Z1418 u60 60),Z6202,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2401,Z7038,Z2401,Z2401⟩,⟨Z3517,Z7784,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6651 u104 104) u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z7218,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4259 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z985,(R (R Z5407 u22 22) u86 86),Z985,Z985⟩,⟨Z1968,(R Z6818 u68 68),Z1968,Z1968⟩,⟨(R u127 Z3063 127),Z7572,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4780 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1301,(R Z5959 u68 68),Z1301,Z1301⟩,⟨(R u36 Z2260 36),Z6905,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3292 127),Z7702,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z618,(R Z5008 u96 96),Z618,Z618⟩,⟨Z1481,(R Z6274 u108 108),Z1481,Z1481⟩,⟨(R (R Z2502 u104 104) u108 108),Z7096,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3585,(R (R Z7818 u104 104) u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z753 79),(R Z5257 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),(R Z6713 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),(R Z7250 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z810 u96 96),(R (R Z5313 u22 22) u86 86),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1836 36),(R Z6739 u68 68),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u63 Z2826 63),Z7294,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z275,Z4406,Z275,Z275⟩,⟨(R Z1153 u24 24),Z5558,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z2037 36),(R (R Z6841 u68 68) u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3165 127),(R (R Z7613 u104 104) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4877,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1338 u122 122),Z6058,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2356,(R Z6987 u108 108),Z2356,Z2356⟩,⟨Z3397,(R Z7741 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z692,(R (R Z5076 u22 22) u86 86),Z692,Z692⟩,⟨Z1513,Z6494,Z1513,Z1513⟩,⟨(R u113 Z2533 113),Z7148,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4100,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5343 u22 22) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1920,(R (R Z6762 u68 68) u118 118),Z1920,Z1920⟩,⟨(R Z2885 u24 24),(R Z7355 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z4608,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R Z5747 u96 96),Z1235,Z1235⟩,⟨(R Z2105 u42 42),(R (R Z6862 u68 68) u122 122),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3228 u118 118) u122 122),Z7648,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z539 79),Z4912,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1392,Z6146,Z1392,Z1392⟩,⟨Z2383,(R Z7014 u118 118),Z2383,Z2383⟩,⟨Z3465,(R Z7764 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z712,Z5137,Z712,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6584 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z7181 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z961,(R (R (R Z5372 u22 22) u86 86) u96 96),Z961,Z961⟩,⟨Z1937,(R Z6789 u68 68),Z1937,Z1937⟩,⟨(R (R Z2988 u42 42) u60 60),(R (R Z7397 u118 118) u122 122),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R Z377 u24 24),Z4737,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1288,Z5829,Z1288,Z1288⟩,⟨Z2191,(R (R Z6880 u68 68) u122 122),Z2191,Z2191⟩,⟨(R u127 Z3258 127),Z7688,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z588,(R (R Z4947 u22 22) u86 86),Z588,Z588⟩,⟨(R u124 Z1436 124),(R Z6214 u108 108),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7046 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3536,(R Z7794 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6674 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7226 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z996 u24 24),(R (R Z5412 u22 22) u86 86),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6824 u68 68) u108 108),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u124 (R Z3119 u122 122) 124),(R Z7581 u104 104),(R u124 (R Z3119 u122 122) 124),(R u124 (R Z3119 u122 122) 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4787 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1305,(R Z5986 u68 68),Z1305,Z1305⟩,⟨Z2317,Z6914,Z2317,Z2317⟩,⟨(R u127 Z3298 127),(R Z7710 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5032,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R Z6290 u122 122),Z1491,Z1491⟩,⟨(R u49 Z2510 49),Z7104,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3598,(R (R Z7823 u104 104) u108 108),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5265 u84 84) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1820 36),(R Z6718 u68 68),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2744 113),(R Z7258 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25269 ok25269)
