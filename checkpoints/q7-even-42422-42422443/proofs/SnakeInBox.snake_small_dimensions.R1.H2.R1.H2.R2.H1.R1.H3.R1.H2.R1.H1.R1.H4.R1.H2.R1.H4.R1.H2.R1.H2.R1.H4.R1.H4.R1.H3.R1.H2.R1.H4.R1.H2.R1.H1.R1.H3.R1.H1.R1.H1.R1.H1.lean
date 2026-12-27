import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28674 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 127555698212902) (lf 90117)) (node (lf 6936696433977169445004) (lf 1008885487811166224) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 9298140900131284402234) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 1062960569982378058) (lf 1957999) (lf 1957999))) (node (node (lf 40133852274697) (lf 3539297) (lf 129754720993372) (lf 40133852274697)) (node (lf 1368103) (lf 9298167903037351002136) (lf 1368103) (lf 1368103)) (node (lf 15101190289) (lf 860268901815189512) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028021) (lf 828760197098258440) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600842263877932630150) (lf 107212584845336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 14362001448) (lf 1482805) (lf 1482805)) (node (lf 53332555816989) (lf 882810540257738772) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558109) (lf 891813890684928012) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14429659287) (lf 1135014320695902262) (lf 14429659287) (lf 14429659287)) (node (lf 1116994424628740248) (lf 131953878499386) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16443613413) (lf 860290894866645042) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 7453367392674450538516) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1044943976610185258) (lf 1597579)) (node (lf 1319055) (lf 85772107743256) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 123151745384520) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 202317723713644) (lf 129757943160940) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 5033271307) (lf 3482023) (lf 127555966042172) (lf 5033271307)) (node (lf 22542605918217) (lf 113260167282716) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929206034056095482002) (lf 945830694914506760) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 1044938476770263048) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805715081) (lf 107212853313564) (lf 10805715081) (lf 10805715081)) (node (lf 103915996995733) (lf 117653516058664) (lf 103915996995733) (lf 103915996995733)) (node (lf 778327) (lf 747687704472633380) (lf 778327) (lf 778327)) (node (lf 141304224653501) (lf 8707745985290935238668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101715094462613) (lf 123156241842252) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260109995) (lf 16107044936) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 115461540216914) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 8707610890496253411364) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 9002893911361545863218) (lf 10000343173)) (node (lf 4362346521) (lf 102264782405656) (lf 4362346521) (lf 4362346521)) (node (lf 99740291179273090748661770) (lf 1135043453861691464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974505) (lf 6272559592575707807752) (lf 1974505) (lf 1974505))) (node (node (lf 42333143932939) (lf 3187075) (lf 127556637130822) (lf 42333143932939)) (node (lf 1433647) (lf 981870486714056732) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 860278797688422412) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554745) (lf 8707773004689676255240) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 1335360) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 1080981565829988392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 942181) (lf 127554355453988) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 7453223277486374420500) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378251) (lf 1117024662070427760) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311925) (lf 138552827412566) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449976939) (lf 127555965804604) (lf 7449976939) (lf 7449976939)) (node (lf 3440925) (lf 1062950678135930916) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 107764488306756) (lf 2617434119)) (node (lf 1351843) (lf 83567984574488) (lf 1351843) (lf 1351843)) (node (lf 51132458639373) (lf 9298122896727891165262) (lf 51132458639373) (lf 51132458639373)) (node (lf 16309182643) (lf 6936714436824497684488) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973575) (lf 10939924496) (lf 1140973575) (lf 1140973575)) (node (lf 16107552912) (lf 8043708243428550230044) (lf 16107552912) (lf 16107552912)) (node (lf 67626206978123) (lf 127556167761932) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 7453151215494289850380) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516071190661) (lf 16912769148) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 117659824472116) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925315) (lf 127554489671718) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 9002812830075578630164) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069845) (lf 9664004112) (lf 51129237069845) (lf 51129237069845)) (node (lf 516151) (lf 981883680853655604) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 1062957277017636932) (lf 1941613) (lf 1941613)) (node (lf 3424553) (lf 1044946175230820388) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 1044943976341749798) (lf 286739)) (node (lf 846763051944411276) (lf 1116971880478736400) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505183301) (lf 123151745351744) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449731119) (lf 122609640112210) (lf 7449731119) (lf 7449731119))) (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 1099008063799459948) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 85766202261532) (lf 56628540203047) (lf 56628540203047)) (node (lf 15034073232) (lf 860277697908342792) (lf 15034073232) (lf 15034073232)) (node (lf 16980549861) (lf 9002812823478508863496) (lf 16980549861) (lf 16980549861))) (node (node (lf 1224996691971784716) (lf 963859940656201752) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 29140480991253) (lf 16643981352) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057741) (lf 909808494965243924) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 127555697999884) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 1080971125435793466) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 622656) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547813) (lf 97862910967858) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 891794096254402580) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3162439) (lf 846777896961278002) (lf 1089541)) (node (lf 1269903) (lf 8043483061248158040088) (lf 1269903) (lf 1269903)) (node (lf 963883583311200390) (lf 963883575726948424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507192107241) (lf 1099008064269221996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5033517067) (lf 3228021) (lf 9003074060844199149628) (lf 5033517067)) (node (lf 10994520702000933650442) (lf 136349911810076) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16443400389) (lf 127556167729160) (lf 16443400389) (lf 16443400389)) (node (lf 16577880279) (lf 7453367386077380771848) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 136347495432232) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827031) (lf 860290893927120932) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975676) (lf 8707773006888699510796) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416393367) (lf 981897981551394894) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 14362001484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781927) (lf 15571083448) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 6936777502612443775012) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3490127) (lf 945853784457363506) (lf 11074117765)) (node (lf 6510092321) (lf 113259898847256) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173398212802) (lf 981902372551442508) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 7231790284410349322248) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 9002956974950468698186) (lf 9887797105876965343236)) (node (lf 11142328850567594819598) (lf 927827290380369948) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843415) (lf 860290892316508172) (lf 1843415) (lf 1843415)) (node (lf 17249018101) (lf 127552476381192) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182836931263069331474) (lf 13825761358) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9002857885867424645268) (lf 1135030259721961512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 942187) (lf 1098983323445657636) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 9002749779680795328532) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 684626310882066448) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021045) (lf 138553498501216) (lf 139100906021045) (lf 139100906021045)) (node (lf 8255266891) (lf 891820484734795844) (lf 8255266891) (lf 8255266891)) (node (lf 3408159) (lf 846766896073637924) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3178845) (lf 108863999934534) (lf 10134560903)) (node (lf 1351717) (lf 1008889885857742872) (lf 1351717) (lf 1351717)) (node (lf 61028197556295) (lf 9150593986731289870426) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 738665111853760520) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154239495) (lf 107212048007184) (lf 3154239495) (lf 3154239495)) (node (lf 63225878454323) (lf 8265123215508996046876) (lf 63225878454323) (lf 63225878454323)) (node (lf 104576584825608357357961242) (lf 1062926485121916940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 6936714439023520940044) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 1116999921649516590) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 138550545711156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929278100447367282850) (lf 105015709876266) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 909828289731313684) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 963849490866176016) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 1135006070465986612) (lf 1564847) (lf 1564847)) (node (lf 13429734148749317144652) (lf 945864779774967878) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326251) (lf 1044950573277397028) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 882806693443436586) (lf 1204357)) (node (lf 778273) (lf 1008885487811264528) (lf 778273) (lf 778273)) (node (lf 11953940561512599404548) (lf 119852807848000) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194287) (lf 15570034780) (lf 16175194287) (lf 16175194287))) (node (node (lf 684626317392527492) (lf 3260781) (lf 8707746011679214305340) (lf 684626317392527492)) (node (lf 88859811120682653817520134) (lf 1080949679992406044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 101164197077000) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513076) (lf 945857085945036808) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731956877) (lf 1116999920173121560) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299813) (lf 1008905279020367912) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492374438441861196) (lf 122605479362580) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672658419772) (lf 7305757406889440149516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13745439023113) (lf 117660831105096) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 15033172032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449927751) (lf 1062954527366152242) (lf 7449927751) (lf 7449927751)) (node (lf 3408135) (lf 8707773011286746021908) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 7231970451485188653106) (lf 4630585349)) (node (lf 1564823) (lf 83567984312344) (lf 1564823) (lf 1564823)) (node (lf 40136939708425) (lf 1008923970718318664) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194345) (lf 828739306377019400) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624254603) (lf 3252619) (lf 127556502913092) (lf 13624254603)) (node (lf 102816082649227) (lf 810733699665920028) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443285653) (lf 1098953083654234120) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 9002893888271801679880) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 5570453523) (lf 5570453523)) (node (lf 101716973625493) (lf 123151745351720) (lf 101716973625493) (lf 101716973625493)) (node (lf 1585320401457348640) (lf 891802892548751396) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056887) (lf 1062926485121892364) (lf 1056887) (lf 1056887))) (node (node (lf 10268876937) (lf 1008923977362178134) (lf 10268876937) (lf 10268876937)) (node (lf 1548349) (lf 16643981388) (lf 1548349) (lf 1548349)) (node (lf 136905372803301) (lf 134152767570015) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293461) (lf 9002812838871671652388) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3227987) (lf 1062977067354521650) (lf 13221798021)) (node (lf 10805780625) (lf 131951596797976) (lf 10805780625) (lf 10805780625)) (node (lf 8634058124478159274122) (lf 1008926169741606988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 666607517815701512) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 3383707) (lf 1099005865984163914) (lf 86321394720907)) (node (lf 11745419407) (lf 1116978477548503068) (lf 11745419407) (lf 11745419407)) (node (lf 15101255833) (lf 1004410478438940684) (lf 15101255833) (lf 15101255833)) (node (lf 16712114361) (lf 1099005861554978824) (lf 16712114361) (lf 16712114361))) (node (node (lf 86321931657363) (lf 14631067738) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512784544503578646) (lf 11677532206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990885) (lf 860290894061338662) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 7231889370199221420052) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 684626313297985552) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198964) (lf 1135002771931004974) (lf 138551150198964) (lf 138551150198964)) (node (lf 15906726091) (lf 945863686705791044) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 7453367401470543560740) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 111063023190090) (lf 13355835527)) (node (lf 10773348921001831055364) (lf 963853888912982040) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893198023) (lf 105012756471820) (lf 13893198023) (lf 13893198023)) (node (lf 13724936103172250566708) (lf 9002758780282980319240) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 9731956871) (lf 9731956871)) (node (lf 102816619602099) (lf 9298275991627431346204) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407790235) (lf 738671709124853780) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 8707601870102859120652) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 927848737702264884) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693605) (lf 93464864456746) (lf 7315693605) (lf 7315693605)) (node (lf 8657838145) (lf 1098979474081218580) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280076) (lf 9664200720) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 963870381587365942) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104396091627) (lf 127556637155398) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522863) (lf 1098968476817260580) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1044938479051964458) (lf 1204359)) (node (lf 778255) (lf 9298122862643030704144) (lf 778255) (lf 778255)) (node (lf 47834058006599) (lf 1080987063388209216) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911023) (lf 134153237332060) (lf 16040911023) (lf 16040911023))) (node (node (lf 83572548509828) (lf 3375473) (lf 1044946176841433148) (lf 83572548509828)) (node (lf 1035927981531652258) (lf 102265050841116) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12470404365078690807826) (lf 882780300131205128) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 1098979473275912200) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 878300893853155356) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 1135009369000722472) (lf 101716973740197) (lf 101716973740197)) (node (lf 12839492374438441746460) (lf 1062954525352886292) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 139105067245757) (lf 9002857861673805905932) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1261021641035644936) (lf 138551552344136) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103916399583387) (lf 622664) (lf 103916399583387) (lf 103916399583387)) (node (lf 6912794663) (lf 107764488331332) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 1062930883168403476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 7748515314347014651954) (lf 2483200005)) (node (lf 2214830097) (lf 1134990677302902808) (lf 2214830097) (lf 2214830097)) (node (lf 58829979623499) (lf 1117012562409111624) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248952557) (lf 1044912088490803208) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624369291) (lf 3449251) (lf 9003074065242245660740) (lf 13624369291)) (node (lf 1053944579064422562) (lf 837755297430192156) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 47834326425623) (lf 860268902083624972) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693423836756623476) (lf 9002902895471056437256) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12013723795) (lf 13087703092) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 123151745384488) (lf 134702859460773) (lf 134702859460773)) (node (lf 2105569) (lf 105014367060004) (lf 2105569) (lf 2105569)) (node (lf 1007727) (lf 9003074034455920082956) (lf 1007727) (lf 1007727))) (node (node (lf 12416458905) (lf 1117012567442522202) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504349) (lf 138552290541646) (lf 33539064504349) (lf 33539064504349)) (node (lf 136355080093924) (lf 945860937725395004) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473689) (lf 909828290805055524) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 1062952878501363772) (lf 2617319431)) (node (lf 303139) (lf 8264952076524132401176) (lf 303139) (lf 303139)) (node (lf 59929625469003) (lf 1135030259721961548) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880275) (lf 6125057697579801018376) (lf 16577880275) (lf 16577880275))) (node (node (lf 79174300680324) (lf 3506559) (lf 129757942218844) (lf 79174300680324)) (node (lf 1425552) (lf 981870486714155036) (lf 1425552) (lf 1425552)) (node (lf 16711950489) (lf 945832893937762316) (lf 16711950489) (lf 16711950489)) (node (lf 16712016057) (lf 6567707499954620760076) (lf 16712016057) (lf 16712016057))) (node (node (lf 12147925139) (lf 16107462768) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669491) (lf 12080119860) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990887) (lf 945847187588923430) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 7453286327881157722132) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 702640711539064848) (lf 14698373275) (lf 14698373275)) (node (lf 138551150149788) (lf 837768491569725492) (lf 138551150149788) (lf 138551150149788)) (node (lf 16846250187) (lf 122608700588100) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 9002893903664964468772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 115461069701202) (lf 7305658333200028598407)) (node (lf 125356406513826) (lf 1134990677303197720) (lf 125356406513826) (lf 125356406513826)) (node (lf 13893165199) (lf 15571083327) (lf 13893165199) (lf 13893165199)) (node (lf 16980549875) (lf 765686709618032648) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706443) (lf 13087473688) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 524328) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1126021967331803290) (lf 860285395295158292) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2072701) (lf 7231925394598193938444) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 1080971125033140276) (lf 5838921751) (lf 5838921751)) (node (lf 136901614280857) (lf 12482838586) (lf 136901614280857) (lf 136901614280857)) (node (lf 15906709733) (lf 127558315491370) (lf 15906709733) (lf 15906709733)) (node (lf 17249018097) (lf 846758099980615700) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223348365) (lf 123154966773776) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 102259413745722) (lf 581699) (lf 581699)) (node (lf 131957302051044) (lf 111057050501194) (lf 131957302051044) (lf 131957302051044)) (node (lf 3309875) (lf 6936741474914936373286) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 1098979475289178150) (lf 155653)) (node (lf 720662262378037388) (lf 79169938063376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663171) (lf 9298167921729048674362) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 1062972121162809418) (lf 7584211023) (lf 7584211023))) (node (node (lf 40134926016521) (lf 3162467) (lf 134152767570012) (lf 40134926016521)) (node (lf 30239724216359) (lf 10469310492) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174932113) (lf 666607518017028104) (lf 16174932113) (lf 16174932113)) (node (lf 16712114405) (lf 7453286321284087955464) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187857) (lf 89620398833688) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 14630469672) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605901) (lf 882786897200971796) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926889558077) (lf 909828289194442764) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12282159251) (lf 102265520652346) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475160) (lf 136351925076026) (lf 136351858475160) (lf 136351858475160)) (node (lf 15906676933) (lf 882810542271004722) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 882786896999645204) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3260741) (lf 8707755008982864412714) (lf 1335443)) (node (lf 1564833) (lf 702645109048705048) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 131948912148552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657395039200723052) (lf 134155989409908) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885804043) (lf 3506545) (lf 1062952873400959036) (lf 2885804043)) (node (lf 162730472685576) (lf 117658213859356) (lf 162730472685576) (lf 162730472685576)) (node (lf 1728709) (lf 74772965220360) (lf 1728709) (lf 1728709)) (node (lf 16712130791) (lf 8707709954294892953608) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 927848736091652124) (lf 1187977) (lf 1187977)) (node (lf 134702859460787) (lf 119852807749672) (lf 134702859460787) (lf 134702859460787)) (node (lf 778319) (lf 860280998322323492) (lf 778319) (lf 778319)) (node (lf 139104664527037) (lf 1044943974596919308) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893333) (lf 136352529055820) (lf 10268893333) (lf 10268893333)) (node (lf 138001260109979) (lf 16643981384) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 12819300444) (lf 16040911047) (lf 16040911047)) (node (lf 3440913) (lf 7748398213060121411620) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 891810588928819250) (lf 11074084997)) (node (lf 6509830169) (lf 10201071640) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233316286277107722) (lf 963883575726948428) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2105585) (lf 6567707497755597504520) (lf 2105585) (lf 2105585))) (node (node (lf 42333143965709) (lf 3219847) (lf 1062977068696698950) (lf 42333143965709)) (node (lf 25841409253391) (lf 1008892084880932892) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430036119) (lf 765688908842614796) (lf 14430036119) (lf 14430036119)) (node (lf 16712130793) (lf 9002920909869565952008) (lf 16712130793) (lf 16712130793))) (node (node (lf 1220629) (lf 1597504) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1080983764853276712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 827459) (lf 127558315442212) (lf 827459) (lf 827459)) (node (lf 2105595) (lf 738671708923527188) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 1135039060579942512) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 123159932829786) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742795) (lf 127558315638844) (lf 7315742795) (lf 7315742795)) (node (lf 3473693) (lf 1098979475154960420) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 127556503666756) (lf 4765048839)) (node (lf 1368227) (lf 927825091357114392) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 8265123242996786741326) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 7231862342004387381256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 878300893047848976) (lf 3154255887) (lf 3154255887)) (node (lf 1966224) (lf 8043744272225569259548) (lf 1966224) (lf 1966224)) (node (lf 51133398212635) (lf 127552744841228) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 1044916486805815308) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876933) (lf 16913031292) (lf 10268876933) (lf 10268876933)) (node (lf 135801968418983) (lf 119858847760436) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925283) (lf 1062954526560845862) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 846777894948012052) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143888187405) (lf 79169132494864) (lf 18143888187405) (lf 18143888187405)) (node (lf 516143) (lf 1008905279020531764) (lf 516143) (lf 516143)) (node (lf 68727060930637) (lf 1062957271447494724) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162411) (lf 8707773020082839044132) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 127554489647142) (lf 77978150488493595035746308)) (node (lf 846764701413179532) (lf 1134986279256653840) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11953940561512800755778) (lf 136347495497792) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16175194347) (lf 127557442461778) (lf 16175194347) (lf 16175194347))) (node (node (lf 84122371432583) (lf 3342691) (lf 7453367414664683094076) (lf 84122371432583)) (node (lf 56628003266567) (lf 85766739132444) (lf 56628003266567) (lf 56628003266567)) (node (lf 16107815056) (lf 738665112055087112) (lf 16107815056) (lf 16107815056)) (node (lf 139104664461493) (lf 846777894142705672) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224996691971784712) (lf 963877532842246168) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64324987412517) (lf 16912449576) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555702301) (lf 81370034987028) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329235005) (lf 1062950676525318156) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 1116999922454822970) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 13825065024) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369543845) (lf 122607492628530) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 1044943975133790228) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3211591) (lf 882806693980307506) (lf 872488965)) (node (lf 1564827) (lf 8264843990133075312664) (lf 1564827) (lf 1564827)) (node (lf 1035941177349128326) (lf 981897974504865864) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194349) (lf 5460866824533992112136) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 3277173) (lf 909834883042984004) (lf 9597722763)) (node (lf 10994736881380318601250) (lf 138548935098396) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 2007237) (lf 127552476405768) (lf 2007237) (lf 2007237)) (node (lf 16577880247) (lf 882780299929878536) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447589) (lf 138546787123240) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827023) (lf 882810541331480612) (lf 1827023) (lf 1827023)) (node (lf 1153060609606910140) (lf 1044950571666784268) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88520954912905) (lf 1117005970372755534) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150620029082) (lf 14630469708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15503777959) (lf 129755191378028) (lf 15503777959) (lf 15503777959)) (node (lf 3178773) (lf 7231925407792333471780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 1044950574216921138) (lf 13221601413)) (node (lf 10805813401) (lf 117657945423896) (lf 10805813401) (lf 10805813401)) (node (lf 981897982089117834) (lf 1008923970718318668) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986896979) (lf 7305577260705321746440) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887797112474236461066) (lf 3441021) (lf 127556905566282) (lf 9887797112474236461066)) (node (lf 11745452199) (lf 963856087936204828) (lf 11745452199) (lf 11745452199)) (node (lf 2040023) (lf 846753702135431180) (lf 2040023) (lf 2040023)) (node (lf 141303956283577) (lf 1062924286098636808) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182836929063844724740) (lf 13826023502) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 1117024657037197352) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 860280998456541222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 828753600833699860) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 83572547584016) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 136355548954736) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181262891) (lf 909834889686761540) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 1044938478649311268) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3244381) (lf 127556637884486) (lf 11208302727)) (node (lf 55528894308389) (lf 1116976278525247512) (lf 55528894308389) (lf 55528894308389)) (node (lf 43435743043599) (lf 9298167939321234718810) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681396) (lf 1044925282630533128) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5301723143) (lf 927848735286345744) (lf 5301723143) (lf 5301723143)) (node (lf 63225878470707) (lf 9298140883638609985564) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357895706) (lf 1062972117002059788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 7231862344203410636812) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147990677) (lf 1135014320159031342) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925158) (lf 12214337590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 882810541734133802) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 101165002620948) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569877) (lf 95667175669776) (lf 51131384569877) (lf 51131384569877)) (node (lf 1441187619047702560) (lf 8265123228703135580212) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13429788193594314408012) (lf 108858027245638) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359023) (lf 9002956954059747770404) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 909828291207708714) (lf 1335429)) (node (lf 221199) (lf 1134986279256686608) (lf 221199) (lf 221199)) (node (lf 15369543813) (lf 123151745384512) (lf 15369543813) (lf 15369543813)) (node (lf 16040943823) (lf 15571083356) (lf 16040943823) (lf 16040943823))) (node (node (lf 79174032212100) (lf 3309933) (lf 9002893916859104002108) (lf 79174032212100)) (node (lf 100617059360903) (lf 1116978477548240924) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026216531) (lf 105015709597704) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 101164197314568) (lf 2023543) (lf 2023543))) (node (node (lf 9731956873) (lf 1135014318682636312) (lf 9731956873) (lf 9731956873)) (node (lf 64325524299797) (lf 100059853537320) (lf 64325524299797) (lf 64325524299797)) (node (lf 12839366271999406604316) (lf 127556167827476) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 114852675792889672658288700) (lf 846753701934104588) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330320810210796666888) (lf 119859854393416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399648939) (lf 16107044928) (lf 103916399648939) (lf 103916399648939)) (node (lf 7449927719) (lf 1098983324385181746) (lf 7449927719) (lf 7449927719)) (node (lf 3457287) (lf 945837291782946836) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1044938479588835378) (lf 1409392645)) (node (lf 1564815) (lf 963853888912687128) (lf 1564815) (lf 1564815)) (node (lf 1477220814650114056) (lf 1080981565829988424) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1974511) (lf 6936606350433440595976) (lf 1974511) (lf 1974511))) (node (node (lf 11476787339) (lf 3375481) (lf 1062957271447470148) (lf 11476787339)) (node (lf 129205167055019) (lf 810733699934355484) (lf 129205167055019) (lf 129205167055019)) (node (lf 134154513055892) (lf 1098983321566609416) (lf 134154513055892) (lf 134154513055892)) (node (lf 9150697582724241866934) (lf 7453376393276635529224) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 1335336) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 138546787188776) (lf 134702591025317) (lf 134702591025317)) (node (lf 12987084341976450695200) (lf 909832139095752740) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 1098955282677727244) (lf 1056879) (lf 1056879))) (node (node (lf 12416393365) (lf 1117010368419266646) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026805) (lf 16912449612) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117024664621465828) (lf 882810542942093372) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326229) (lf 846777896021753892) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7231862348606289805445) (lf 3277139) (lf 1099005864373551154) (lf 7231862348606289805445)) (node (lf 15100813465) (lf 138548666662936) (lf 15100813465) (lf 15100813465)) (node (lf 51132458688581) (lf 1135026961187029068) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 1044916486537379848) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720901) (lf 3408255) (lf 127557442437202) (lf 86321394720901)) (node (lf 16040452263) (lf 1134992876326420508) (lf 16040452263) (lf 16040452263)) (node (lf 2040033) (lf 909804096918732812) (lf 2040033) (lf 2040033)) (node (lf 17249018089) (lf 9003074032256896827400) (lf 17249018089) (lf 17249018089))) (node (node (lf 99516071190675) (lf 14631329882) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503480342) (lf 123156980039726) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1876163) (lf 882810541465698342) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 828760197903564820) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 8264825971336519286800) (lf 14698111123) (lf 14698111123)) (node (lf 1135011022429913244) (lf 6863008549512073887796) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906726059) (lf 945863680263340100) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 882795693092667428) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 127556906319946) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 981868287690899480) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040714443) (lf 105013293342740) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028083) (lf 828755799051681800) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745239183) (lf 1135014318145765392) (lf 11745239183) (lf 11745239183)) (node (lf 102816485367955) (lf 12080021544) (lf 102816485367955) (lf 102816485367955)) (node (lf 1126021967331868874) (lf 860278798225293332) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846250171) (lf 1044926382410612748) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 963877534721294388) (lf 3691192343) (lf 3691192343)) (node (lf 101717107974297) (lf 123157516910646) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852564549) (lf 122606955757610) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 7305757411287486660628) (lf 17249050873) (lf 17249050873))) (node (node (lf 86322065875085) (lf 9664266256) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441222253865320480) (lf 1008906378532192310) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 139104396091621) (lf 127558315720774) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162419) (lf 1062977066414997540) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 9002857878166480322602) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 8265123208911926280208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687899719) (lf 113254932774984) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040714415) (lf 134155384815708) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 3408241) (lf 8707773033276978577468) (lf 1138699)) (node (lf 1035923583015338118) (lf 10469507100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12470512451469747699730) (lf 891787499385962504) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 7231970428395444469768) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 878301993364799516) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 4832362536) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826911) (lf 1062930883168428052) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 7453367388276404027404) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1261025489527685128) (lf 113262784528460) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 138001394393259) (lf 13825065032) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040927463) (lf 108864470450246) (lf 16040927463) (lf 16040927463)) (node (lf 3260685) (lf 1062977065341255700) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 882803389674061874) (lf 4630683653)) (node (lf 4362346525) (lf 95667712540696) (lf 4362346525) (lf 4362346525)) (node (lf 50032947060747) (lf 1135026961187029064) (lf 50032947060747) (lf 50032947060747)) (node (lf 1974509) (lf 8707493781512778776584) (lf 1974509) (lf 1974509))) (node (node (lf 13624500363) (lf 3473785) (lf 909835982554611782) (lf 13624500363)) (node (lf 1053937981793255562) (lf 9297996768450533867548) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672278) (lf 666609717040283660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756623476) (lf 7748542312855034740744) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14161207443) (lf 12215148598) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 131948912148520) (lf 134702859460757) (lf 134702859460757)) (node (lf 1843361) (lf 90166329573412) (lf 1843361) (lf 1843361)) (node (lf 974959) (lf 6567779561946705330196) (lf 974959) (lf 974959))) (node (node (lf 12416393353) (lf 1135026965952036954) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 119861129461846) (lf 68723570860085) (lf 68723570860085)) (node (lf 136355549880550) (lf 105015977672764) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490073) (lf 945857087824085028) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 1098981675520393276) (lf 4764803079)) (node (lf 319523) (lf 819738699897421848) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 1135043453861691468) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880243) (lf 6272631650169745866760) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771571798154) (lf 3539327) (lf 134155988795484) (lf 85771571798154)) (node (lf 1966254) (lf 1008892084881031196) (lf 1966254) (lf 1966254)) (node (lf 136354475983000) (lf 105012756447244) (lf 136354475983000) (lf 136354475983000)) (node (lf 9445854497302812360888) (lf 828743704692031500) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86321931657349) (lf 16107724912) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 12080185396) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892547) (lf 105014501277734) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 7748434233061047418900) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 702640711807500304) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 98960878862388) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 127556503724100) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 1044943976207532068) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3473761) (lf 127557443190866) (lf 1122313)) (node (lf 125355399856260) (lf 7896134288639582126104) (lf 125355399856260) (lf 125355399856260)) (node (lf 131405532717255) (lf 134153237332063) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662517) (lf 1044928581165465608) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222791) (lf 878300893584719896) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 589864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956382669815962) (lf 105015709696020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 1044932979480477708) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893331) (lf 963877534855512118) (lf 10268893331) (lf 10268893331)) (node (lf 101717040857240) (lf 12482871354) (lf 101717040857240) (lf 101717040857240)) (node (lf 16443580645) (lf 1062942977796333610) (lf 16443580645) (lf 16443580645)) (node (lf 17248952545) (lf 1044938477575569428) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638229) (lf 136349106503696) (lf 103914654638229) (lf 103914654638229)) (node (lf 614467) (lf 102259682181178) (lf 614467) (lf 614467)) (node (lf 138554573168874) (lf 122609103241290) (lf 138554573168874) (lf 138554573168874)) (node (lf 3326259) (lf 1044928583178731558) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 1044938478783528998) (lf 90119)) (node (lf 846764701413228692) (lf 963849490866438160) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1728707) (lf 5100863552) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 115461539463250) (lf 7584210991) (lf 7584210991))) (node (node (lf 40134926082057) (lf 3228003) (lf 129757942841452) (lf 40134926082057)) (node (lf 56627600613383) (lf 819740897712603164) (lf 56627600613383) (lf 56627600613383)) (node (lf 16175079569) (lf 1004384089891045384) (lf 16175079569) (lf 16175079569)) (node (lf 136905641205941) (lf 801715506637062152) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10035172900632860393480) (lf 107212584878104) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538661834773) (lf 15033172008) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398229021) (lf 891794096455729172) (lf 51133398229021) (lf 51133398229021)) (node (lf 70926889492573) (lf 945857086213472268) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642899) (lf 963877535123947578) (lf 14429642899) (lf 14429642899)) (node (lf 136351858458776) (lf 138550948364346) (lf 136351858458776) (lf 136351858458776)) (node (lf 15906676901) (lf 945860937054306354) (lf 15906676901) (lf 15906676901)) (node (lf 3227907) (lf 1044942875622146068) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3293509) (lf 1044946175633473578) (lf 1597587)) (node (lf 1826977) (lf 702645109585575960) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 136347495530568) (lf 118211393151111) (lf 118211393151111)) (node (lf 202318730371182) (lf 134155988795487) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 5033287691) (lf 3539313) (lf 1062977068025610300) (lf 5033287691)) (node (lf 162730472669192) (lf 123155772080156) (lf 162730472669192) (lf 162730472669192)) (node (lf 2007251) (lf 74773166784520) (lf 2007251) (lf 2007251)) (node (lf 16712130775) (lf 9002857859474782650376) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319057) (lf 963877533110681628) (lf 1319057) (lf 1319057)) (node (lf 99517816152213) (lf 123151745286184) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843423) (lf 860285396368900132) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975724) (lf 909804096717406220) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 101715094462601) (lf 138551552344140) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260044443) (lf 16912449608) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 14966784092) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 1044928583044513828) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 1044943977147056178) (lf 13221568645)) (node (lf 4362346513) (lf 10201137176) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 1008919572671742028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 828743704423596040) (lf 1990771) (lf 1990771))) (node (node (lf 9887580933094851559428) (lf 3375485) (lf 1099005865715728454) (lf 9887580933094851559428)) (node (lf 61026049810471) (lf 1134992876326354972) (lf 61026049810471) (lf 61026049810471)) (node (lf 16577650839) (lf 860285394758287372) (lf 16577650839) (lf 16577650839)) (node (lf 136905775456441) (lf 945830694713180168) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29139004497941) (lf 1335372) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 1080987063388209192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 942183) (lf 1062954526426628132) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 1044925283435839508) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 1135043458626453624) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 131956428636256) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315742763) (lf 1062952873400983612) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 7231970443788607258660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79187223900077411688054791) (lf 3490139) (lf 1062957276547874884) (lf 79187223900077411688054791)) (node (lf 1400995) (lf 963853888912949272) (lf 1400995) (lf 1400995)) (node (lf 59929625468941) (lf 8265123247394833252438) (lf 59929625468941) (lf 59929625468941)) (node (lf 2007157) (lf 7305649318299359805448) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 79169669324816) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 8855401011470265925660) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 127558315245580) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599027) (lf 8707529812508821061644) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147957909) (lf 878300895061114926) (lf 12147957909) (lf 12147957909)) (node (lf 135801968418967) (lf 123157382692916) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990851) (lf 1062940778773078054) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 882806691967041556) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537319477261) (lf 79169937801232) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564859) (lf 1135006070465953844) (lf 1564859) (lf 1564859)) (node (lf 110016824881924623630630988) (lf 1062972120760156228) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3244331) (lf 9002920925262728740900) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1062977066549215270) (lf 1106053)) (node (lf 270359) (lf 927820693310636048) (lf 270359) (lf 270359)) (node (lf 97926681079912863791333380) (lf 138546787188800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194343) (lf 127558315819090) (lf 16175194343) (lf 16175194343))) (node (node (lf 84122371432581) (lf 3178861) (lf 882808887232200764) (lf 84122371432581)) (node (lf 56628540137479) (lf 963856087935942684) (lf 56628540137479) (lf 56628540137479)) (node (lf 131956429406352) (lf 1004392885984198664) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980549813) (lf 882806691161735176) (lf 16980549813) (lf 16980549813))) (node (node (lf 1224996691971768328) (lf 981891931351760920) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64324987412501) (lf 837768490630152232) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 105013293318164) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 1098979473544347660) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7896026202252887867526) (lf 13086851144) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665770) (lf 14362001472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003074085041038983332) (lf 127556168073266) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 909808494763917332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 127555698311218) (lf 1409359877)) (node (lf 1826971) (lf 10200875032) (lf 1826971) (lf 1826971)) (node (lf 1035945575395639430) (lf 1117005965339246664) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194349) (lf 6051162634893771505672) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403029131) (lf 3309941) (lf 1044946177378304068) (lf 10403029131)) (node (lf 10994736874783047434250) (lf 6715425576528734748700) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1613973) (lf 127558315212808) (lf 1613973) (lf 1613973)) (node (lf 16577781975) (lf 1044942874816839688) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570224147) (lf 1080971123422527516) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447573) (lf 5100863528) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843297) (lf 882795693293994020) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 8707809035685718540300) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 101715631349909) (lf 1135020368882270286) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227824150619963546) (lf 15033172044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870068535266164902) (lf 129754720993375) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227925) (lf 801730899799851044) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 127555294953522) (lf 11074183301)) (node (lf 10805813393) (lf 119856968712216) (lf 10805813393) (lf 10805813393)) (node (lf 1053955576127045770) (lf 1080981565829988428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896947) (lf 7453151213295266594824) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887797112474035109892) (lf 3506557) (lf 1062960569982353482) (lf 9887797112474035109892)) (node (lf 11745452175) (lf 981870486714122268) (lf 11745452175) (lf 11745452175)) (node (lf 1761433) (lf 882810539720867852) (lf 1761433) (lf 1761433)) (node (lf 16712114409) (lf 1098953083654471688) (lf 16712114409) (lf 16712114409))) (node (node (lf 10182836931262867980292) (lf 14362632278) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633258023) (lf 1135039055815114792) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 860285396503117862) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 1044926382947483668) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 684626312492679184) (lf 12550643867) (lf 12550643867)) (node (lf 139100905971869) (lf 138555109113976) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040960235) (lf 909834883244310596) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 8707709969688055742500) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3277149) (lf 1062958376059502662) (lf 13355786375)) (node (lf 10773132748219717271556) (lf 1134990677303164952) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12322920488879339945998) (lf 9298276029010826690656) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087124272316468) (lf 8707601867903835865096) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 9150593952646429409308) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855819) (lf 1098983321835044876) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 738667310877016076) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925125) (lf 107214463893556) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 12214403126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852630117) (lf 882798991828877354) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 127555698065428) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 98965710602256) (lf 51131384569869) (lf 51131384569869)) (node (lf 1441222253865320508) (lf 837769591349788726) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13429788191944845590604) (lf 122608834805830) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3440943) (lf 127554355429412) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 945857088226738218) (lf 1597573)) (node (lf 188431) (lf 7896134284241535614992) (lf 188431) (lf 188431)) (node (lf 125357547602052) (lf 131948912148544) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943791) (lf 129749620613212) (lf 16040943791) (lf 16040943791))) (node (node (lf 83572078723204) (lf 3342701) (lf 1044943977818144828) (lf 83572078723204)) (node (lf 127005875364007) (lf 1134992876326158364) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618214931) (lf 101164197339144) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147507) (lf 127555697967112) (lf 8121147507) (lf 8121147507))) (node (node (lf 1187983) (lf 10940022812) (lf 1187983) (lf 1187983)) (node (lf 64324987297813) (lf 963870381587218472) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492374438441861148) (lf 127553281712148) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672121417788) (lf 1044938477038698508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330320810210796666888) (lf 131954482479176) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399648923) (lf 16643981376) (lf 103916399648923) (lf 103916399648923)) (node (lf 7986798663) (lf 105015978426428) (lf 7986798663) (lf 7986798663)) (node (lf 3211529) (lf 1044950572203655188) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 8707709977384637136946) (lf 2483134469)) (node (lf 8191210140627507527822) (lf 981868287690604568) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 1135024762163740744) (lf 1663051) (lf 1663051)) (node (lf 16175177961) (lf 7231754255613330292744) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624270987) (lf 3408249) (lf 1062977068562481220) (lf 13624270987)) (node (lf 129204361715851) (lf 8264952078723155656732) (lf 129204361715851) (lf 129204361715851)) (node (lf 1761367) (lf 1098953083654496264) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 891787499184635912) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 11678277678) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 113254932774952) (lf 134702591025301) (lf 134702591025301)) (node (lf 12987084341976450695200) (lf 945860936114782244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056863) (lf 1062977064804384780) (lf 1056863) (lf 1056863))) (node (node (lf 101715631349897) (lf 1135024766928781398) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026781) (lf 123159127523406) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117024664621465828) (lf 882808887433527356) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375385) (lf 882806693040783396) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3293523) (lf 103366441795644) (lf 1105927)) (node (lf 15100813457) (lf 810731500911099928) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710789) (lf 1080987063388209228) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 8707529810309797806088) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 3441023) (lf 1062977069502005330) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 927827290380402716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843353) (lf 1004413776973873164) (lf 1843353) (lf 1843353)) (node (lf 141303956185273) (lf 6051198665889813790732) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 99516339626131) (lf 15033720928) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 138550143057966) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876131) (lf 882796792805621798) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 6936777493816350752788) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 85771570872336) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198940) (lf 819754092523339828) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943819) (lf 107764958068804) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 1044942876695887908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 1062960575082758218) (lf 13355901063)) (node (lf 10773348927598900822020) (lf 1008889885857775640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893197967) (lf 105014367084580) (lf 13893197967) (lf 13893197967)) (node (lf 16712114419) (lf 7231889363602151653384) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892722831) (lf 878287699444989976) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 12214255656) (lf 102816619585683) (lf 102816619585683)) (node (lf 999919527894007962) (lf 747678908379611156) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846119099) (lf 1044928581433901068) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 981891933230809140) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297269) (lf 138550679928886) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852564517) (lf 127556168007722) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 7453331363877431509012) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914386186389) (lf 9664299024) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 1135039063399416036) (lf 1062958370959122502) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227955) (lf 1099005863434027044) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1044942877098541098) (lf 1204363)) (node (lf 1319067) (lf 9298167898639304491024) (lf 1319067) (lf 1319067)) (node (lf 47833655336967) (lf 117653516157000) (lf 47833655336967) (lf 47833655336967)) (node (lf 1974385) (lf 129757942898796) (lf 1974385) (lf 1974385))) (node (node (lf 1006739467) (lf 3441009) (lf 1044950574888009788) (lf 1006739467)) (node (lf 1035927981061849222) (lf 10469572636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668770955282) (lf 909801897895477256) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986798679) (lf 7453331357280361742344) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 878304192388087836) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025331) (lf 5100797992) (lf 134702591025331) (lf 134702591025331)) (node (lf 794719) (lf 1098983322371915796) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 882782498953134092) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1261025489527668744) (lf 117660831105100) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 138001394393243) (lf 14630469704) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577798375) (lf 108863999959110) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 1099005862360285204) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 1044942877635412018) (lf 4630814725)) (node (lf 6509830173) (lf 98966247473176) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385855918146) (lf 1117015860944044104) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 17248952553) (lf 6051198663690790535176) (lf 17248952553) (lf 17248952553))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 1044946177512521798) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 85766739329052) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248573974) (lf 860277698176778252) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 206716776947830) (lf 909801897694150664) (lf 206716776947830) (lf 206716776947830))) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 136347495530536) (lf 134702322458773) (lf 134702322458773)) (node (lf 843877) (lf 122606553104420) (lf 843877) (lf 843877)) (node (lf 974943) (lf 828752501322055700) (lf 974943) (lf 974943))) (node (node (lf 6789122479188201341064) (lf 1117015865977405536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860061) (lf 123159664394326) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355549880548) (lf 103360469106748) (lf 136355549880548) (lf 136355549880548)) (node (lf 3375389) (lf 101166076362788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 909834889216999492) (lf 2617368583)) (node (lf 352291) (lf 83567984508952) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 8265105228598277226574) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315731) (lf 6567779555349635563528) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771370446980) (lf 113262784528419) (lf 1099008067020685420) (lf 85771370446980)) (node (lf 16107552912) (lf 1116978477548535836) (lf 16107552912) (lf 16107552912)) (node (lf 1794139) (lf 76972190040076) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 6936642381429482881036) (lf 2056315) (lf 2056315))) (node (node (lf 99516339658901) (lf 16644333688) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 12080218164) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892515) (lf 91265841201190) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 801722103706828820) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 98961147297844) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 127556502937668) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 7748542328248197529636) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852209159) (lf 3490145) (lf 1098993770148298834) (lf 40133852209159)) (node (lf 1026919682161262724) (lf 8265123213309972791320) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8781650092016033906830) (lf 630578720997998600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 8707628889501600137224) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 878301993096364056) (lf 13892706439) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 622632) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555817037) (lf 846758098034458644) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732019261) (lf 846777894411141132) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10268893319) (lf 981891933365026870) (lf 10268893319) (lf 10268893319)) (node (lf 136351858475188) (lf 113262180548666) (lf 136351858475188) (lf 136351858475188)) (node (lf 15638241477) (lf 1098983323848310826) (lf 15638241477) (lf 15638241477)) (node (lf 1157563659344281824) (lf 8707709960891962720276) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 103914654638221) (lf 810727102596153360) (lf 103914654638221) (lf 103914654638221)) (node (lf 680003) (lf 102259682246714) (lf 680003) (lf 680003)) (node (lf 138554371817700) (lf 127556905590858) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359031) (lf 8707628905994274553894) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155659) (lf 3440955) (lf 1044942876830105638) (lf 155659)) (node (lf 846764701413228684) (lf 1008885487811231760) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1613893) (lf 119852807815232) (lf 1613893) (lf 1613893)) (node (lf 7449927727) (lf 115455097012306) (lf 7449927727) (lf 7449927727))) (node (node (lf 79791760533807327459983364) (lf 3260771) (lf 134155989352564) (lf 79791760533807327459983364)) (node (lf 30239724199943) (lf 837755296490520604) (lf 30239724199943) (lf 30239724199943)) (node (lf 16107962574) (lf 738665109907603464) (lf 16107962574) (lf 16107962574)) (node (lf 16712114357) (lf 1044932979212042248) (lf 16712114357) (lf 16712114357))) (node (node (lf 1224988445433233416) (lf 927848735823216664) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325524299827) (lf 16107044904) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 909832138022010900) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 101164465750028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 981891933633462330) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 589888) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 105015306584114) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 8707745989688981749780) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1062977066817650730) (lf 7158066364012550996100)) (node (lf 1269911) (lf 702645109854011416) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442498) (lf 138546787221576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 202318730371180) (lf 134155989672052) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 2885902347) (lf 3178869) (lf 1099005865044639804) (lf 2885902347)) (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (node (lf 1728661) (lf 122604674056200) (lf 1728661) (lf 1728661)) (node (lf 16712130743) (lf 7305793433487435923464) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 981870486713819164) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 131948912050216) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827035) (lf 105015709827108) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131196) (lf 1044946173620207628) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893321) (lf 963883583041880142) (lf 10268893321) (lf 10268893321)) (node (lf 7010609527555859234970) (lf 13825065036) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781959) (lf 15570821304) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 828760198977306660) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 909824987438334002) (lf 10000375941)) (node (lf 6509830161) (lf 10201169944) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 1117005965339246668) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 6936642379230459625480) (lf 7852679251) (lf 7852679251))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 1044950575827533898) (lf 81000833945388945089052676)) (node (lf 11142328850567594852366) (lf 85767007830044) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 105015709630476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 1044950571398348808) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182728842672787832836) (lf 1597516) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857884217955877012) (lf 1117015860944044072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 843811) (lf 1062939679261450276) (lf 843811) (lf 843811)) (node (lf 2105583) (lf 8707601874500905631764) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 5756068777307456864272) (lf 6107389979) (lf 6107389979)) (node (lf 103916399665309) (lf 136354475212896) (lf 103916399665309) (lf 103916399665309)) (node (lf 7449960523) (lf 1098983325056270396) (lf 7449960523) (lf 7449960523)) (node (lf 3359007) (lf 7453331372673524531236) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 1098986073566904388) (lf 9597689991)) (node (lf 1466531) (lf 981868287690866712) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 8855446081551400173658) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 7453223270889304653832) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301723147) (lf 107212047974416) (lf 5301723147) (lf 5301723147)) (node (lf 63225610018867) (lf 9298122869240100470812) (lf 63225610018867) (lf 63225610018867)) (node (lf 50033349713947) (lf 1062954524816015372) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599019) (lf 828752500785184780) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626117) (lf 107214061273134) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 136351522422836) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990819) (lf 1098983323579875366) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 891813891221798932) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537050976269) (lf 927820693310341136) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 1008905279020564532) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 1098986074036666436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 945846087875969060) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 828760199379959850) (lf 1138821)) (node (lf 270351) (lf 963849490866470928) (lf 270351) (lf 270351)) (node (lf 11953940559313576148996) (lf 117653516156992) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194319) (lf 1062964968028889170) (lf 16175194319) (lf 16175194319))) (node (node (lf 684626317392527492) (lf 3244397) (lf 1044942878306500668) (lf 684626317392527492)) (node (lf 88859811084653856798556166) (lf 1008892084880736284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16107962512) (lf 747672311309844488) (lf 16107962512) (lf 16107962512)) (node (lf 16443547829) (lf 909828288926007304) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956877) (lf 1080971123154092056) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 98960341893160) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718491165) (lf 81370236551188) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658419804) (lf 7231970430594467725324) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1253401) (lf 113262784528456) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 14630469696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 127558315556914) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 1044946174157078548) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 1098979476094484530) (lf 2483101701)) (node (lf 1237135) (lf 83567179005976) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 1135020364117164104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194345) (lf 6272523563778688778248) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476770955) (lf 3342709) (lf 8707773037675025088580) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 810733699129049116) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 2007189) (lf 1062924286098661384) (lf 2007189) (lf 2007189)) (node (lf 16577781943) (lf 8707745983091911983112) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 1116999920441557020) (lf 5570256915) (lf 5570256915)) (node (lf 134702859493557) (lf 113254932742184) (lf 134702859493557) (lf 134702859493557)) (node (lf 1585337444088922204) (lf 891817740586237988) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1153060609204256956) (lf 127552744816652) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10805780629) (lf 981902379597906006) (lf 10805780629) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 16107044940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136905372803303) (lf 134153237889140) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 1044932981091090468) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 1098976173398655026) (lf 13221666949)) (node (lf 15100813469) (lf 123155503644696) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173196812426) (lf 1135024762163740748) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 7748299118475156291592) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887797112474236461060) (lf 3359103) (lf 1062977068965134410) (lf 9887797112474236461060)) (node (lf 16040452267) (lf 1008892084880998428) (lf 16040452267) (lf 16040452267)) (node (lf 16711950551) (lf 882782499154460684) (lf 16711950551) (lf 16711950551)) (node (lf 136905641238713) (lf 1062977064535949320) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182836931263069331460) (lf 14362894422) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11437512784544503578662) (lf 11677466670) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1925349) (lf 105015709843494) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 828755799856988180) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 684626313029550096) (lf 14698127515) (lf 14698127515)) (node (lf 103916332548252) (lf 6862999539014284247086) (lf 103916332548252) (lf 103916332548252)) (node (lf 16846266603) (lf 1004413780731969604) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 9002857874867945439268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 1098987173078532166) (lf 11208351879)) (node (lf 10773348927599102173218) (lf 927825091357147160) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12322920488879339913230) (lf 105012488036360) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936101522781798452) (lf 9002749773083725561864) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956875) (lf 981891930814890000) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 9298167905236374257692) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410684874907) (lf 860277698713649172) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 1044925282898968588) (lf 16846315707) (lf 16846315707))) (node (node (lf 6641530511650192507012) (lf 107214463926324) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 12214435894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693637) (lf 105014769713194) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 1062950677062189076) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 100065222246416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 100060658991158) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314358860) (lf 127556637941830) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3506479) (lf 1062939679261425700) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 127555698245674) (lf 1138823)) (node (lf 778263) (lf 8855401004873196158992) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 138546787221568) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 129757338239068) (lf 16040911055) (lf 16040911055))) (node (node (lf 83572548509830) (lf 3285391) (lf 909830484996472892) (lf 83572548509830)) (node (lf 819750800901554310) (lf 98966515908636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470512453668972421186) (lf 882810539452432392) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147495) (lf 1062950676256882696) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 13087506460) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447603) (lf 102258876825640) (lf 103916265447603) (lf 103916265447603)) (node (lf 12839492372788972978204) (lf 127558315311124) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 139105067245805) (lf 8707709956493916209164) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1261025489527685140) (lf 136352529055816) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 138001394393267) (lf 16912449600) (lf 138001394393267) (lf 138001394393267)) (node (lf 7986798631) (lf 107764958822468) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 127553281687572) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 9002857882564526833714) (lf 4630618117)) (node (lf 2214830105) (lf 1080947480969150488) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 1008926169741606984) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177961) (lf 630578720796672008) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476885643) (lf 3424633) (lf 1099005865581510724) (lf 11476885643)) (node (lf 837765199679471754) (lf 9297969746852769595420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 65426781003847) (lf 1099000913752653832) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693423836756623476) (lf 8707754990291166740488) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 117653516156968) (lf 103915996881045) (lf 103915996881045)) (node (lf 1585337444088922144) (lf 945846088077295652) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007735) (lf 1099005861823414284) (lf 1007735) (lf 1007735))) (node (node (lf 10805780617) (lf 1008926176385433690) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311931) (lf 136353267253326) (lf 68723839311931) (lf 68723839311931)) (node (lf 131957033582820) (lf 891816086688284732) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424537) (lf 891813892295540772) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3342675) (lf 127555966795836) (lf 1006706695)) (node (lf 1008894837687255184) (lf 8043591147639215128600) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 42336231399437) (lf 1117015860944044108) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662515) (lf 9002677715489687502856) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 3473791) (lf 1099005866521034834) (lf 702640716170477700)) (node (lf 16174669969) (lf 963856087936237596) (lf 16174669969) (lf 16174669969)) (node (lf 2039961) (lf 945860934504169484) (lf 2039961) (lf 2039961)) (node (lf 17249018041) (lf 6272559594774731063308) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537312403) (lf 15033983072) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957911) (lf 102266661453876) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925351) (lf 945860936248999974) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 7231925398996240449556) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 702640711002193936) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429913244) (lf 8264961099116549947444) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040943787) (lf 107758515617860) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 8707745998485074772004) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 1098989372101787722) (lf 13356032135)) (node (lf 98967120789636) (lf 1116976278525280280) (lf 98967120789636) (lf 98967120789636)) (node (lf 16040714439) (lf 107764958093380) (lf 16040714439) (lf 16040714439)) (node (lf 136905641320629) (lf 7453250292487068925960) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222795) (lf 10939990040) (lf 11745222795) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 12482723880) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126021967331868826) (lf 860280997248581652) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9298289549712696230074) (lf 6936777489418304241676) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838659591) (lf 1008913530995081268) (lf 5838659591) (lf 5838659591)) (node (lf 136901614297241) (lf 12482773050) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778560549) (lf 127554758107178) (lf 6778560549) (lf 6778560549)) (node (lf 17249050849) (lf 7748479269057321205780) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386186381) (lf 113259361976336) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 8265123229802647207990) (lf 565315) (lf 565315)) (node (lf 1135039063399416036) (lf 945866978798223434) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277107) (lf 9003074047650059616292) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 8707746001783609655338) (lf 1335435)) (node (lf 1319063) (lf 702645107438092312) (lf 1319063) (lf 1319063)) (node (lf 56630687883271) (lf 119852807848008) (lf 56630687883271) (lf 56630687883271)) (node (lf 1657395039200723052) (lf 129757942218847) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885787659) (lf 3457393) (lf 9002956967253887303740) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 10469605404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698602707) (lf 945860934235734024) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 846751502910849032) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187981) (lf 107212853280796) (lf 1187981) (lf 1187981)) (node (lf 103915996995749) (lf 113254932676648) (lf 103915996995749) (lf 103915996995749)) (node (lf 778331) (lf 860278799299035172) (lf 778331) (lf 778331)) (node (lf 141304224719037) (lf 1044942875085275148) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 84122774184073) (lf 119859854393420) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816351084699) (lf 15033172040) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 111063493705802) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 6936723459416915230756) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 8707746006181656166450) (lf 9463472261)) (node (lf 2214797329) (lf 100065759117336) (lf 2214797329) (lf 2214797329)) (node (lf 99739700883462732043010058) (lf 1135030259721961544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248952553) (lf 6124985639985762959368) (lf 17248952553) (lf 17248952553))) (node (node (lf 1155085) (lf 3539321) (lf 1044950575559098438) (lf 1155085)) (node (lf 8633913991695749628042) (lf 85767007764508) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134471) (lf 738667311078342668) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 1044946173351772168) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161240211) (lf 12483584058) (lf 14161240211) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 963883575726948392) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 876645) (lf 127556167958564) (lf 876645) (lf 876645)) (node (lf 909407) (lf 6936714443421567451156) (lf 909407) (lf 909407))) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 131955757547606) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925227) (lf 122608163717180) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 127555698196516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 945863686236028996) (lf 4764852231)) (node (lf 417827) (lf 1008889885857677336) (lf 417827) (lf 417827)) (node (lf 59929625468997) (lf 8855401038958056620110) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315699) (lf 828752500516749320) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771571798148) (lf 878287698908119056) (lf 85771571798148) (lf 85771571798148)) (node (lf 16107552912) (lf 1134992876326453276) (lf 16107552912) (lf 16107552912)) (node (lf 51133398278219) (lf 122604942491660) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 7231790286609372577804) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537345173) (lf 16644595832) (lf 10537345173) (lf 10537345173)) (node (lf 135802102669463) (lf 113261777895476) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990891) (lf 122606687322150) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 1044932980017348628) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 9297861653864642740240) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 1008905279020466228) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 127558315704388) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 909817290856939556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 15570763868) (lf 22541666230281)) (node (lf 1026919682161262724) (lf 9298140881439586730008) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16175079631) (lf 666607515869544456) (lf 16175079631) (lf 16175079631)) (node (lf 16980582645) (lf 9002776794681489833992) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892968591) (lf 878304192119652376) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 13825065000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 860290892853379092) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 882806691430170636) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282175639) (lf 1008913531129298998) (lf 12282175639) (lf 12282175639)) (node (lf 1116994424628740248) (lf 123157785346106) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15638241445) (lf 105015709941810) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 9002857866071852417044) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 837748700360425488) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 1116994970222919738) (lf 1614019) (lf 1614019)) (node (lf 138554573168868) (lf 127558315753546) (lf 138554573168868) (lf 138554573168868)) (node (lf 3424567) (lf 6936777503711955402790) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p28674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1004214444d88061132227c403089d13ee29384fa89ef149c27b44f58a4e13d227cc52709f1439e20190e6a3d310048f452018b0a45aa794c2651e5142e62c490b884fb098413e420b84ce082a89fc3e7227d47fe025882a8bdf098c2f751fd82520bb48cb814ca3f721e43dbc8b90f6d0a6e2d5829a8f931f2410d51f98076103a8fbc14d2356103a3f9c7f31182229c33647e191721f8242ec87f10b91ffe45c87fea3eb19b420791f3904a22b28e5c129239547c63d888aca3df16a42d086daa3db17c42f98568a3d7075c88d51e980ee16ac21751e781f603dc013440f87ee103a8f2c51d0ee214ca8f1c6e90e5147862a6827aa3bf15e42dc51dd8492471a8edc2510379476637583a88a6f147429b51d78b4216e28eac60d0c1615a28e9c3e702fe0da271bc879116f22e445b4e339d4238e40f38e529c5738cc71b81eb03da38aa71bce5103ce38da719ce471c6607a474f51d180d6010404751a98b1646a28e7d18d103947363a2874d0e49472e1fb803b029646ac2074b8397062aa28e4ca6b00fe28228e3c51d0ee214cc8b783f097072e541da8b8287570f941d5421d843a089c0de47e9901a1fa28e2d1bf0496089c10251c38032023a8e0c5a90b4a1d72176c25f05d946fe12581bca37b1bac1d551638eea458a8ddc58504f5025602081b1012946e613185a105310eb61f283ac9e6307341034f298bba02ec15e4f25a3723c72154c25d013e0aa2790c6190c2a15a278ec25d013e0aba78dcf1b1e423c7422a8f309e433c6c79284531e413c9622c8f1b9e523c9422f8f1aa373441c3cb51b78ec21c4a859c45b08ae42ca8dac037082146ce12e80a9055d09fe130827e882315bc208478188c615bc2e283f704ba027c01b8780904b21cc412427d8b16014413e51b1825600e418a912f225344a40a547b190e61ec213bc04904ed09fe024827ea35f16043918690a35b0fdc23081e9226a1f548d5c8270f6720343d951a980a209ea8d3c45f08c238ea8d2c5570ab21bda877c5ab21dd468e2bc85a122fd46863a9874f0e9a0a541b8822f05a9226e46388c911350fbe3b283eea173098419e90b8a33f15b4017914ca33b15b438485eca33715c42e2825d013e453c1569199a20e1f4a8cbd18d0f5546568bf87730eb9464e200852b0a5210ba36ac6c50daa1d728c8c2d5016a03fc226518f81520ab28c6c8c10fe5462e5d685e3179142e6026827c903f207c2ba85712171207e7eb856d1fb11e560a084a086a30f841a84087806210340438795103d45a61ee9168a31300c4206429b84c601dc169829aa30f0d5487751858162112a8c1c1cf0396112a3f5c8d10fd5460646487bea2ff1b9c372856881bf14045d540db81b6003c06f517d84c60a6a8bdc0b1089943be13190eea2f315ec36785b48427084c08451778dd21caa8bac6050c4945ce058844ea2e315e42e885f8a2df205c43ec87f10f945b62bf916b809209ea8b4c24907e5459e37181c7071d45961f286f322c7182c3ae48c38a4e0f9437a875c882b013c20a420b8cc2050417d42098412087410547d5861a04a40a64089854209c404487d50f2b230c3ca51618232024a8afc11f01b14576375875ca2b71dd43925159911e1f5a8abc85911a21ed28aac70708ca17b28a9c8291039102e1fb840aa2a31c1c337514f84b200d413a5143807e450a8a6c259062209d28a5c3f70821452606a81f303f208d28a3c5ed228b2084447c8b1111d450e08b80d8a2830c4489dc7090cdd1f8e89d87e28f131e24455866e8f030abc3f18781103a104289fc6b103160db289ec1230125067e056819e906f20dc89dc8c1103944e630e848aa26f047c24541ab906e23043e9419f802e003c0558119012206ac0cf8234a26b15cc01d8410a267197c37a82fca26304ac0a6512f8aea0c5413a512d87fa191c095849ca2570534894c7d90f5f225c3d75127906e23043cb512582ea1a64891c19b22431af488fc7bb10fe22f288ec3e102e61a6c1a986bd0ffa2344459511b8dd213da88cc57f04f1026605780d4812f02640068096a22f16cc369c6c30da61d72889c403222517be2d0835b00e60a722f5c5ef0a7e17aa88ac5c308b217b2889c5dd01761132888c6f3075104d605782cb057504ce09a81330469443e2be85831fe51cbe295861b08f91cb639687430e5d43ae133832921d544360bf83730379442e3a08625119e234444c5109918220da414c7811051441e46087e28303060411a48538f12214a415c57d10791fde3c487f68f071e0c415510584c20cc413b5103907222c442851018afe09ea87fc7610c4943f632085b6a1f7098413b483d87fe10523c6c78d107909ee130827a8fbf23043ef50f98fea1f9645887e4a1ef098413f50f590f61e9645087a48bff09340698202830b06140c480268bf717fc2a785faa1e7061c0c1802682fb05f40bd8026a1e31ba40e784f6a1df01dc14e43f187ba0fc2876c31b026e0bea875c1370cae0bea874d0e920c2115c83850e988b6118482e50e78396073c22750e5a1ca41d4231905ca1cb117422b90649e273c4c78b846121453c4e231845f1e2509c612c8270a1c73bdc774830b1e3140a681490e1a1c20c1c1888fa6a1c33f0c181902ea0533ecc814830b20b5437e86f90e1005600bc76a50e1a1be38f401a8e2aa1bf00b401980391c59) (ReplayFast.packedGroup 6 0x490c08552a38102066a897c5db05792bb611e912e95bb2b74576850f18ad2b76286850915b9211e423887aa54307240ab8202a53f05d410d5191826e0bda445c53323221c4a400c80111154a7625084b2a537101420184f4a53307341025297842a042a926c01902dd1f0e926884483df042c3e181ee8a6b143429a52958fc20a8a949c0c925231e7c413528f8eca48ec1f9528d8082458c013528b8f6e4a2640983f2a50f12c439652858b1209e2941c85b10f121864308876a5030fc40f887c5102d04260728108a4ff4914207527d8afe16e292ac1c324a949ee0e481cb004d49561de9254a4f305cc0cd5277839e081a93ac23506c20b52421c86110851ea604187a8a4e707240ab8204a3f714dc8fd819ca4e31d143a6872aa4df17b43cf8894a4db135404b46a98d521d72935c43724d31824236465b8cb61d72163c609058d499e02690f6a4cb439c23e5263806e0332930c77f0fa609d292fc3c307dd49763aa82d4a4b71d8c29952598786471a92bc1c324ab1b841c852538ba60ae20c0c529030149461f88715102322ac408524f82b60544013524d90b612f2925c0810215481e9038622a493091c04092478a6e47ec0cd521d8ede48723d1c7b70f4549163ee8826a48743d429b5241845e06f291fc6e3086e13aa91ec3f1247748140cd5239a1e60dba91bc0ed08dd471e11d850d238d48d637a84faa467011c06b521da43a460645286228f9346043e4523182fe0dba917c5a122f948b60dd8096a45705d40cd52298b0a09e2913c1cf09f14896041810aa44716ac2165221a2b217b290fc24b02be080a313c1d90dea13e2310c6270e66188290ec23b24371dbc1f852198f4e205a90bc249242b1dc41f89213902e21f429b52118ee20fc2907c7a5021548362bd85b8a417227c312520981620372452c8191149481e8da8536a40b1eec40b51f5a2c6024a8dac87d114546c60918096a35b182416447a982161ea431247c38f4a1f0a8d1c853104546464558876a31f0fc440b887d0a6546263f487cca2c7019c0348234a2ab1e2c3e545b58af216d2109c21303e1454610d8886a29b042431187a98f52229206ac03f01aa023e00b808ea29315cc8fa514181ca042a897c7630a1a14ca859c89f0c45236e0a0866105f923660239148810f0fdc04348d788064642044c02f011123562b6915091a715d48a048d18ada4552467c45d2165232623191b4918f1b9c8b148c184c6468a1f7c3dd07dd22e612c91b088230fdc20848b187ee4622450c03b235921fe2e5918e90e700e489748658aea45323eac03b0fa9206e01f9160826b099409a426d84b209b21f9c3dd07e50b1e1f182c68557097415542af84ba0aba156c25d055911161fd844486a70f841a9429184b60a42147c25b051d0b261f182c888830fec220434f87c20d3a1c6c3df071909ce12c827284df0964137427584b209d2177c25f05dd0fb61ee83ec87d70f741f5440d87ee103224dc3fd093510861fc842088470fe4211449787fa125a24cc3fd093113ae28f84ea88db148c23647bf90361efa40cc81b1031202e40d880a9003206c40047f190361fc23d4c81b0f51086e43f821a8f8b21fc3e2484990fe2122406c87f10c91e9e43f87a68f7721fc3dd400b901a002a3eec80d0fb91e7e406879e8ff720343fd478b90e61e2a437c87310dd1e76439879c90ab21cc42a478f91421e3a44fc8a1113d211e4508846906b228441a485b9172216a419c8b9106522ae46488c690c32324430480591922012441c8d111051e46468879090b3234442c484191a22102401c8d110051ff646887fc912f225c455486d912e21b2435c8b110d520e645888388f3322c43cc47cf91821f3a3bfc8c10efd2136460884c8e83235c3a0488b91b61d02444c8d30e81221e46c8740910b23543a04883919e1d022a5c8870a951f46442854a8f9f220c2a547cd9116152a3e5c8890a95086e3e7821a8f8f1f3410d47bf8fa2086a3c9c7cb04351e463e3821a80cb1e44032478f8f260192005c78f00151e2e3c5800a8f0f1e1c00547858f0a002a3bfc77f001514d611e851d0a6a21dc46487bf038607bc46386e10e2621d44688803061a0e3e1ef838e87230f7c1c844e98a3e13a225dc521097512f629084bc88df148c237443f87f610fa221c3fb088510f61fd843c893b0ff424e45338a3a14ca297c51d0a5d14c628e8530a3d7149c8f551e5849247928ecc3e523b1446e293911aa37b0f948de51878b56461a13bc26104ed45a63b89168a367172c8d951838806460a8c2c40323091e563308794a2e7100c8b9513587ee44d28a7c571229d44ce1339132a2cf0f7c8b3511984c244628bdc40322f510561ff8414a407012c41e511187ca4442887c58b221d4416026910485ab0fa416a427984c209e223ec52b08f90ade13282b68577099415d42b984ca0ae2279c52709e5114620184508897100c225444988061122876c26721d90dae1f3836a86df0f9c1b7437187ce0dc21d7c3e5075d0ea61f283a8874f0f941d3429d84c60a7214cc26305310a7e131829e857b099415e42f784ce0bda17dc26705f5128620284a0852f098c14b442d880210b2263c529098d0da61f3836886db0f9c1b642ff84ce0bfa17cc26705f10bf613382fc857f099415f442f880210ba215c4010855109e20084268853)) (q (ReplayFast.packedGroup 6 0x126c24e84b509ba354c69980a90efe018c97a8d2e99af05340f58d3899530b946959335064e379a052c2e5014a15dc2ba934e814b029468f4c9f8022007406c4c93802e036263bc1dd01b531c60088c6f803a035a170d14b228a17a2052c2e1007a4d5c3308c6f023e31c466b8cb9198e029463b8cec814b0c54052827298df0a7c1508c6f1972045c6404c6f853e00f4330825b18de31c466b8cc718ee33b418a80a510e531de1f283e7192531be14f82a118ee0c546374c77822e31da649c657063a0be263bc3e7192632cc65486cf063a0df2637c29f054200f43308275022e31bc0528c9e85c34d5c33082e5053e376c63b8ccd1ba2340401c935905c24d74052827305424d6a052c64702560ff414f825b07b61f4c3ed87d9109a1ec444b849b093a44c40a5866d0cde1a640ba86df0a0e071411b875f0d7a449445e8059101a086c3bf80a509d54d76172934fa69e4cd29adc117192d4d661808315266944ee323913aa6af0f941f391910636365c1f383e523220c6c18083e9007a4d5c45787dd04e64d649888cc697db0f941f48beca6af0f9c1f2919106024cdc2a886450ab243ac9ab866d21fa388a9acc29f0542324a9abc3e707ca464418d93370aa2156435a85b91b4d4d56008801d023e035a9a9c11919654d461f283e90ba62fb29a7cde7063a365a9a6c5c511a14d2e26f8442a6930fa416f458b8b1645aa6b1c06b24fd33063868d4c853f33046b1829ea68f18d48b853458d9a16ca8f0c129025634943308d34853f33048f0829ea687207420753418b9646248d9533f81821dfa8f0c3e707d20a5c00683e707d2478414c533d8aae17f2971c00d04f50a7e971829f1bb615dc69f429fa5c6330414f83e90c760b6a99dc5570be94ce62a685570bf14cde1f283e7261b04dc17f52e1823249fe02081b10121456688f81969c3b1d2c3ab8def8d0e1b6a173c55f0d210a7e1738def06020a7c69f830b1b1937be6ed91591bde34fc70e92e1195210c49868ce108c6453c92288b09aeb00f493f827285cf0b9c6ba429f87ca0f9c1f482f905ee156400c829ea66b0f941f38de7260e360a6bac3e507ce388c6c6865705f20c746d342e7a2b20f941f383e904be376c6f78d3f1c3a0fdc9708ca908624c3467084631162207441387dd229e0b9c14b8299002e155c2c782bf0f9e17146ba4bed815e0afa174c09f01910b9e1f283e705d20b9c5f653338bba02ec15f52e399824b8c1f483e70a9a0a62998c00d10794cbe2e58440a65b1ad41bf8d7ea657155c22652e3998220f41f383e9001a0a5a89cc467020644e28dcc49d10aa1f6a8acc3e707d216ac03b829e9ac70f9c1f491b89aa717448b94d4d8ae209d48ac911499e715f420a4cc19982354c6a684ad19e5356e00b80d69a3f0fa416c4cc19ab6347c22f84611ac633046a5c3e90c76047c16f4d1f9a96347c01e857725c60c04994d14b104e1f7413a531981424bb63ed879d0199359e23891129aaf01b42164d518152172c2214d4f814203326a6cd5b1a96347c12c8d4f1ace21cc6a78d671a9a352c68f85751aae00e497183010fb61f643d888972631353e6ab8d4b1a3e00e497183011aa21f6c3d8814d03d6353a6a8cd4b1a3e00e49768d50a64f18dc2dd4d519a96347c971830104e9353e6a8832f1a9d4c962c3931ca633053433786f926314c8e08c8090a637077498d5321877a2dda98cc1dd07ca07ac1ea8d509a9b192498c8d4c9aaf04ac0948d571a9a19861f283e70283050433082fea63f17442fa531d808a20f298dc6f907a94c661f283e70c8a191c17f81411aad4c5e31b82daa62b4bf406442e187d20b82989c58904f54c4608b82d8a5ef0f941f492f6a61f153c007827a9a97353c971832b06660c641988d511ace3534679930d1982352c8d48d529a97079c324812925c60c041fb87d50f561ebc8c6882305de23241c48d632616352a986c3e9023e0b62985c3e507d2494a984c1ff079d4c1e32b82f8a60b161413f5303a20e22342f35301813e033297fc5c51e394bf63cc87d6a5f70f9c0d992f98da20dfa97bc0af056d4b1e01e92c6a5eb167c21652f3912e1f62978c3e507ce4bbe17c82f70aa2004487b52ed8aee12ac6a952eb808a20aa974c6490cd94b9e39183d085c3190417052e3a5c60f9c6a792e589ae0dea971c3e706fa353a970c3e707d201ac14b52df87be1b8444152dd8ffa203a205c03d08164b6e92282708cb7197c32d426d807209b296cc587240549a60769268a5af05d43b492d584864b4e0cb87b710f214da445c1d90dea13da046c7631115022e0e581c9011a022c0135219a4320fca0e0c0c1038207c2968c6e1071d4b3e3578370a59b091c29b52cb8d3e05e41a952c982ea1a6425d52c78aee103a962c87910f622dc44f92c38d7a1cec30f52c1a3162f1295fc1730d360d4a954c8b303860ef437092a8a57b062c26352bb8d321aea5b8c17302ea2dc295cc1732569433678d88cf2156118c866413b827e04ec11a4aeb8a12142c27e8aeaa56f081c79881cb05794ad63b492478486491a959c1cd078e08021f7c24107820fba958c3e5039a08d2957c1cd075949e60409278a55b02bc2e982baa423092490852ab8dc6071c954c80307214a9e0e691bc8f8b093c79845bb8b7615342de421384721e9c3e28212a54b10b423e5243848e) (ReplayFast.packedGroup 6 0xf414f83db19ce07c413a43db87d24c5c67040d58a8609b40528d4b01a90d363de86ba83830fa498b8d1281ab4bdc2bb803d07ee0a7c12d83db0556300c06a8cf918e633dc68c8d1d0b8a192413a87d30fb21f3c44b85970b2619bc33686fb0dfe220c0c8c8b30d7903561558c0325ee0ec42bb803d07ee0a7c12d83db18ea04a41a68d7d18f638a413a87d30fb61ec4412814d0296452c0ee818f046e117c06a805903221dfc05180a70f9207021a6c1290aee00f429f41f182521f4c3ed87d9231a1ec444b87d503e20d3263ac577007a0a7c12d8d911b2621cc3ed88252296117c6c34c03997a33e418a8d928feb15dc01e8c032296209c3ee87f518e9300e3e087f58612300a3e0cd0d08be3462155c32f07ca0f9c1e8867f06f909b62a180a507ca0f9c6c18ccd1a0200e418481291b2e09b415582750fb61ec40a6814b03ba063c3e08de7065e0f4c33f837e8f8300e40528d8302520c2429fc2750c921f02155c3e50aea15c46f38de1065e4b9a136cd83053e340464b8d9702520c2401c8db31a4609d429f85410ae237849a88d6b071209b417782830fea1f941554d239b063404094830900721f6c3d8814b031e0f9c1bd83830d0e0d1a64bc29f07d2348c1509311192d348e01c83090252348c6f384a51ba2375432882ed0ff21fdc3d888550fb2053415f827303d6137c2b88db31b962f4c6f04d238aea192413982ed231a1f4a67dc23b250133be08f80da8f830f943ed87d90f62225c0a6931b0cdd0d3632482ed05de19bc336834d24ae1bfc35e88b7100d0356659935301a907c632481290fa61f6c3ec918d0f62209444b82ed05de1f540a5914b0cde19b41a6838b046e143c3af81f10d7a22dc3e04cbd86160c2468e4bd38e462f4a15fc131057d31d62bb803d07ce09d41808cfb06fa1b3c6894c0387ce35fc1be86cf1b190afe328849c851311542e185ec850f0a7c12d83e507d20a2414387cd0efe16fc04d82be9803001c1774bd38b0217442fe4bcf876e2d623dec819117d150e0528d251a5632f43de8543180233bc6948305053e0f941f383e925ee348c2a5c389179e152c5e94c01814a34ac65e87bd0a86349c6928c751a520c1c97d8d48957730046018501157531d61f287bd1a5202946928d2b197a150c97b8d2307120f9c5e9829f07d22c365e7854b85062c322a1cd2518ea33bc2a58d27066a35242b983011a52150c1c4864905de4634453866f0e1634e263acd25044608ac0a18347040a31d23fdc2ef0ff61f32699c24107e534be3b586bb117e20641f94d1f8ed60fca63acd2925ee348c1c483e515322ddc3468bd587862e123dec0a51a4a34ac6938cbd07ca1ef45ea930919dd2f563de8c75115a347c6a48649061a2f5268fc03b02520f941f383d1079e347c0ee88270f66051c0c7837a98eb00ec1f287b1104a31d46a483d11a3f1c8c69c8d4519af117c2084c7587ca1f540ee83ce8f7b0f94180832d065e33bc6a48129007619245ea88ad0f6205340ee87bd07a92f562b9866f0df234e446a8d450bf618d469f47bd9a9219242b9803b02520c041d883f7197a31d414f87530e960f6c37c866f25ee229c45688af1a4646343d8882505da0bbc0a6814b081e452c0b9838b046e036c02e87910f7a07c422987251a66046405885d11912113421884711a5d017612d80a300ba002a556c3e507ce2f4c5ea83b51559198626f849c8a8704c42538d34864b1a341ea40a587ca0f9c0528325197a150c6a4865705fe179e008801d22bd150e0528325197a150c2a5d2f71a45150e0528661064a34d43238543197a347c1808d2b0bce4cdc67783e507ce0bfc0088127003a00ec01282670a9635a46a28d5309ba127442b87b319ad35a60528661064a34d43238543197a347c1808d2b0bce4cdc67783e507ce0bfc0088127003a35a446a8d388a9734d43238d690cda1ad415383f7053e096c3a9875b1a66172c6cf854b1b36163c2ef91df1a7d367e01d87af19ad366e1fb829f04b6208c2a591350b1e11542b48d3f0af235126b4c03b115a1ec466bc14d1953077406e4bed8efe1eaa2f3c5e71a8a157c2a88d3f0c6e17e22f3c55f17da348c2a885590cc234d4323830107ee0a7c12d85c51952000c8f08cef064234a4384866f19ae229c45488250f9e223c8a585990bce1154697861d1a66047c663c471091532a62af8bed1a4617142a885590cc234d43238301198e33bc1908d290e1219bc66b88a910aa223c24e8ca92339331e2af86611a6a191c1808cc7115a35a43374cc78c8e331a6b4c7071a71347e33083e507ce464417c86570965335e44988ad0bce19a430e86b50b6634fa663c855104a127489a8ca989ba11548b98d32864b0f941f392ef19520c942a18661053e096c180831f0632335c6cb8cfb1b42331c6ca83f70c8e04ac97b913b1ad2229c45685c5109a1f3c412849b0b1e166489a84b51b36115421384711b3d336e0f58cda99af0c646d783e507ce195c19382f89953335c6548daa99af352c6638ca986324bc2192c3e507ce0c948c84543814a150c2b98ddb1a5645b46664543814a19841f283e71952335c32b82ff05f20c9c19481271a6a150c6774cd79a9233b48b68e228a8700ec2b785410a860a7c12d83e507ce195c17f82f900320c0419183271a5234fc65e8d4526a2348c66b87ab109a))) (q (q (ReplayFast.packedGroup 6 0x3a60288045111a1f1a032c3fd109a1dfc24e849b02ee03a4145841f22ce2014032412f8e820b9400680110052013c0288045082617a42ee85d10b7e191c1fe82590aea1a7413a812b025e1f4c3ec8c8318fe395472091070f9e225c469919b1e3a19bc33686070dc21d7c34b8889100a0e3a3a0c045009e1eb434e81310256390a34ec575001a0044014804f00a2011420985e90c8e17442ee82750fb2225c336866f0ebe1f5c44782590b7e0ff43e987cf109a155c24e849b0a3e12d436f842d0fa2234473c869d04b2027c8cd877f07c6181c0bb80e90516107c3c787408fa339f475b809f083e1dfa3d6c00d002200a40278051008a104c2f485dd0ba216fc3238c8b1c7a321c7368e5b1cba04ac2b6825d013e32c41c5864b055a1eb444787c791a239a23d6c12b0c8e0ff442887ad0fa21e1424d913102ee03a4145841f03c61f1a325c5570b7e0ff43f387e510aa1e2c3e8849b096a107c3254cb185de43e497f45e98bd22316462830b061a38f2462ce43062a39722f4c3010bba17442af85570c8e0ff417e82fb070e0f942f48e3d1cda396c095825d013e4bfc72f87e706aa21543c58e590936018c25a864b885a39922f4c5d90baa155c18a8c851c8a33fc72944e588260114028804f005200440078e571cde32dc659812b09ca3b0c3258ed30ae231cc75288c50fa6453c18083091da23a2474c85e91962155c2ea85d919fd32c66598cb7089a113c30791330daa16e42ac859d05fa18fc46148c5808a00a40278e5702560144737864b1da615c46398ea509ca3b0c008800f220e2134462830106123a24658844f09ba12743228cf69963157c2ee82fd1cfe0e1c97f48c5808a00a40278e5702560144737864b1da62314676464b808a139476180511cde09640278e570256104c0148013001e0ffc1fe84910ba2113c26e8cb1109a12743228569197a39fc04f877f0c963b42658c04500a239bc0278e570256104c014801119621eac462814c9a0316748ef44e5808a013c72b802909ca33e47664cff8daa16e267cc0a1025607a422d84df029a1eac884884d088632d62a4849c89cb00440228413009e395c0288e6f09ca3b4c658ce99061e3a941848e89060232cc65b8ed10c6e17a2272c0a1008a013c72b812b00a239bc20980290ae2117463984e5019a23160f48ecc912b223c557464b8b42167c73880631d7117a62db85bd0ab2166c17e83970da9139622e85c30ae2028412c8cb1196a0ff43cb879f0f3a442444a8441088617a42f684df09ca18743b08603236e3b442db88c50b1e220c32587ca99ef0bf41c3839325fe39fa3e3c78f0f8d33b6895914e99cf44c424e8ce1909a1eaa3e0c56d06020c3472e82fd070e0e4c72d825d0f81336e2ba85b90d6a19a4454888f0bd618742db4ccd885a392a664c6470b7e172c72082bd070e0e4c721830b02620bbc662c2bf10aa1fe265ec5d311160af265cc57506224bb413a4c978dd213ca63dc5d30bf131d631d85f898e70c3c0f3912b04e9300e2e8844c97a3155c8be4b0d8bba113a557c5c308ba110455691390bd12ab6050845d01911fd60dc81a904691f261c982fc888302842e184408f8b0c5c17e838707264bfc72047c18b8a462497f4597862644ec0f388ad0f6244c22c9c4810855110622e84408a971ecc0a54543a252453a1edc46308190c9635892bc8557153c2a6847108560a1e00b844c84db0f2c3e241f1806a00bc71a40d5a346452a052c543014a09b401e857701aa0c940f88cc519723324184812904ea1f6c3d88cdb029907c62a581f106060c2467f41f18a9615dc01e828719fe09d409487d30fb621343d88825029a452c2528db903e236ea143c54b0aee00f41f382750fa61f6c42687b1104a452c14383db0b2604a40a6814b031e4be41554593853e0f941f492f719ee0e245864287807a15dc13a87db104a452c3d887d3220e1f742a5828725ee33dc1c491b31a0e1d4c11584a509ee354c3e042878d1a46341fb83e9025205340f584a51c0a194417782ed07120ef41da8d6f050e2f422a5c577007a33e46c0830f04ea1f6c3d887c90b250f6e111822b0b2d0c962bb803d068e300c1ed83251b2609d43ed87d90f62225c2a54597840a2ab22a5c5971b0233e42a587c983d6361a2a5cd8119f2088c115814f0a960814557454b831e0f9c1db854a8b2f0f945ab454ba65a19c2192c577007a0c9468e8dc7025209d43ed87b1029a07ac70c4325853e0f941f383e9064a33fc97b854b19ed0c963248577007a0f9c094832504ea1f6c3ec87b1112e052c336818f0d6a0dfc6ca4325825219242bb803d064a09d21edcc030aee00f46628cb9199233b409482750c920c963e987db0fb246343d8889703830bbc3ea83bd0cdd03561368543014a03541928c03068a15dc01e853f0fb61ec4412914b03821d4c1f2874b0f821c941e981dd029a04a46c3845f1b210706601853f0fb61ec401e83e503820f3c0ee814d025235fa192c3e5064a0c0497387f4864b15dc01e853f0fb620948a583251a1a1f042298bd31a0d0c9601e853f0fb61ec41f283db0b26077419283ce8b27053409584a51b0914fe2bb803d04e90f6e0948577007a1f4c3ed884d0f6220940a6914b055712946d08da303e3141415f40d58a8609b405280d5198a32e40f882ab19d907c618483b10aee) (ReplayFast.packedGroup 6 0x29e23e6c52714b2295c27e8a548f1b149c29591850892112c2e48ce50b7e155c00b8e21232637cc1fc856f0f1a451c46442c781da0b1a3e5c69709651f1e01e803b1a86441468b47c586560f623e0d1ab028d1eb63c5878f0f5a14a45d447ad8f5a37fc31d8e2108ba047c67247ad8a4e14ac224844b0f1a153c007883d1bbd1e3e295852509111e36293852b230a172467284631c411e2e292852b090d1c5638a83f28e8346d43124715a4162052381c8110e251b8e21484270d3b00342a6883c8d2f10143ca464f82464742325c585065609e231fc31504e5181e2c292668bd3161419b92668b93149c29585c78ba211222dec06d0851165e5d98bad09fe2eaa272c699071f1dac17bc3f305c3204c45b86bc851f1bd40ec83ac85171d9436f9250850b170c0f2c56f05c1078e32786e105dd03a603b922281c30f248de40658eea4572030c1290c920c340a5805fa32e0bba027c04500a2013c0148011001e1244272864700ca017c71e8c8d191204ac0708301118a0c4c7308e5f1cd207a407482f705fa0d5472c80611cce113422784dd093a215c3d98147031e11c423983250cb61b5c29c84da80c3096c0288045009e38f473481e90256191c01483fd0142116c26f828b10ae21443d9800b10d6051c030812f8a2e144c380924681d339a424883931116396c2278e6709be172c24e910305c903860288045009e38f409586470052003c0708e67089e137424e88570f6644c40f48e6881c30144022804f1c7a00a4074405f80ca139409780e100be0c542ba8647008a00a4007914f19da1f4c3ed87d703d24424426879d111e127426e844f155e3af202fc029025e13942ba80e118e60c5412c8647008a0ff443988b90fa61f6c3ec884d0f62225c24e849b226219bc336851f02ea078c0ef81e90ebe1b7c34c87151196233442d880d097a13ac050878b00be328c10d417780c60a3a070c12f09ca15d40328647008a01440278029001e0384462817681c3011402780e11c8905de0bb827481c3003c027804500ca04bc27284130052004c00883ff01c105de3e9884d093a13742278e4d09be3942070cc85190203842b4865f0509038663f8c830aea096432383fd0b1e0e3c2278e4d0142165c180831704ea391c3e987db0fb221343bf87cf0f3a225c24e849b0b8e1724337866d0872139c0bb87030d3232e4064888703ca038410d45978b1e15646428c8104b20bf417d838706b24d0472083a11ca6166c36a875d0c7e16f21c7c5750c8e124426e849d10ae1f7413a83010b2d04be272857500ca104c022804f00520044007800d092204c40958e43025e1f4c13a83011c8a0e3c227859791160bf42ac8e530a8f1b642dc438f8aea09d41888e4704b2191c1fe84911c9a39442f4845b09be20fc41d878d19921fa442987cb0a8e125c2c7865f096a13cc2168c1f0836392a097c04f008a019409581311c8613940089107025e0c447238e45071e39543e285590c8e104c022804f1ca21c1c2328cdb1ca50e3e095804f008a1394032812f0622391c1809109001e04c47218c8519020044248838f0e4239442f48e4d089e222c17e85970cb517a626f8cc905c9165e239844c871f104c2fe412f8c8e15d4014804f008a04ac13a87d9112e104c2ba866f0df217f472a87071ca101962728413008a01440278029002216fc0978065026204ac7218e3d1c9a0e3c3e9910905ca39422a3c30106220bf4723838707263c74720438f8aea3214640855f0aae09d4180831105fa391c7228397050b394c2dc85b70c621b52032c4e5025e157c2df8647008a01440278029002200341fe80651c7a393412c857501420e3c3e982750602231418882fd05f6391c722838707260d547208e3f1e3a09c49a087e7050a1e2a1c7c5570b7e0ff442687cf0efe126c25a841f19990196272812f008a01440148065061a0e3c0748e66871f13942ba8065061a097c323802910e622e43e987db0fb221343d88897093644c4337866d03c61d7c89240c18c7617ea032c04500a20194060838f0a8e0e3c2ba831500a2011403280c1025e16fc323802907fa215c45787cd093619b435a8597083e21cc2ab87d30efe028476091df1d7d165e0068557096a10b418a812f008a00a47598cf91d69151e3ee887287bf0b2c8be438f80a2011409785bf0c8e399c1458851107239a4172c0a108b64d2a145c04500a2127426f8e688183096412e8e6d0ba6396a032c12f0abe191c0228051005200441fe856d0b2e019412c85471cce39843e080e880cb15b42df864707fa019406087ce80cb0194014856d0b2e04bc2af804500a200443e988731cce396c72e8e6107260bf418080e999f239a2060c065005215b42cb812f0aae191c0228051001a0ff4884884d093a126c25a842d01d203043bf841f1cca3acc2b688730fb61f5c3ce8894818302847338e831d3a39dc759831519da0e4c20d80c117f903a628f910907be459c37181c710122034074877f0142399c275831503d233b2074c177083e3994759831519da11040f180eb04350196014856d0b2e16fc32383fd04ba03a403287ce81d309742df87d310e603a2032c09f04ba441c78e8065055904be2df8647008a01440278029001a0ff42e885dd0e820b940978e3d1cda396c095856d04ba027c2cb864b1e3a0ab407480650f9d)) (q (ReplayFast.packedGroup 6 0x1046ef8e2700120894116852707f6028470984a3095a383468b82030c8e137c09581e9124e2b3424e807d025f214c3c3404180821f1c6d440e7828612ca02ece370d790106713805d0c8e01042b9914b1046225c09780e70cdd04be0978e2700ba01043338e1309be1e346ff412f9c4e017432380410ae6452c41188970cd2039e70984df0e0e11ac6ff405d8082389c2b9914b1046225c40e918d104e002463c85290a36149c70684050f2a363c02e84a71a2d017632487b30ae60fdc18687d5025219bc3368237038a078c17782ed0a0e13a41de817310c6219c3ff880b0f7e4afc02e92568083389c2b9914b1046225c41387b3103a46341fb800918f214a429380411c1a10143ca8d8f04be192470984a71a2e0c343ea81290cda08dc0f082ed01ce143433740e78a4a14a428d85270a56319463181792592039c42d87928083384c0048e270ae6452c41188970c8e20744268497093a04ac68b812702ea0afc6c7886d031e11a403d80410e020c040b781dd025d1c0600485250a4e19bc33687010e16370c1908beb04864492234c573229620744268647093a04ac68b82bf1b1e125c41188970012149429384690cde19b43858dc306424b5c5f54469995a15cc8a5881d109a191c24e812b024e002424b8175104621b423487010602345c004818f0a4a14a4293852b25aa144c61b81dd086205bc6f9800d085111a643688970ae6144496b8668801311a46ff80090b8621546ef84551c26232c70684df14fe289c7138647093a001c0018443106e1042513c8cb1c1a384c2348dff09be21546ef800914fe0afc6c78a271a2e0ca453c8a551a8529fe22a85c310a2214c41c8823088600042084a79944e42e468b4a55944e345c42a8ddf1c26232c70684691bfe137c004856f08aa170c01e8411103a2084884884d111e110c15f80a91b1e35e432b813705fa0e4c6e1870d0bd9289e42a8ddf1c26232c70684691bfe137c00484550b8600ec0958411103a209c884884d0f66110c15f8147029602a46c781dd03d60c046bc8a291b85232e709800908d237fc42a8ddf08aa14a429384050f2a363c2538d17007604a420888270f66051c0a581e906020c341848ce51c4e1fa46a148b98a9e0af242ac4a31c1a12ac71384691bfe00242f087510e92149c709872508b2137c3838c528f5b170c22c84df0879192e294852b0b7900263d680090956377a004c7ad0012339471084691bfe12942578e0d1a2e384c095803b08a6137c325914b0a8215dc24e8d4310ae4c143d983010295192e3d684a51c1a11a46ff8e1309be12bc68b803b0256192c26b8e21103a209c42687b3093a052c0a38645060207ac8d78dc28f5b1eb470947898f12208a3e8c54d26791eb60048ce51c421eb46ef87af8b06480a3d6c4691bfe192c20384531172377c71385290a4e345c259803b226a10143ca88271b1e1ecc094830d0295002600487ad094a38323d6c4ab095e384c2348dff09be192c05f822d243e377c01b80a107f61eb429485270a56345c0f4812b124e2b840a38acd0f5610643bf8df300aa10a2004c0091c251e6e22b914a8013389c2348dff0142116c42a88cb1a2e07a4066879b0f3e1e743d788270fb6051c00487d09197192c45cc1b31b51215601980371172345a3e8c4691bfe116c01981e9226a053c4398ddf0602350c887805121ed11a62348e0d0a52149c295844b089200742a5c55f094112e62a5882688d3149c2958469230a3392234c7c10c9611a468b85c91c4212e470987d11af21d44292822d0a4e05940af88551b860eb438681ed15762adc1d98ac490ab057c0b285c52172389c468888d220e4bfc406c38707ad1f462348d170b9212e43a88749119512e632584691a2e17246a184b91b8638843a8874902be384c395870d03da2aaa25cc5c91c4212e43e6c4651c2512e632584691a2e057c3e084b91af11f06293852b0176177422844b988d2345c2e48e2111720ff42e2857111921e044138821070e1f74447914f0bda0c0437c83d2896f195c17e446988d211ae2e48e2088d3050c234846b1bbe12ac71385e1017e1d443a48225045a384c101872508ca1c1c56f446b806604ac1fe87c1119111a60f48e1281d712e425b846b08d24542073c0e701d61dfa325c5250a4e384c32587cd14fe1f4454047cd8f9a384a3f4c58904fd1f362928a5509fe293a325cda90ea21d243f487cd1a8620343258724901b1f346a188551a2e1fa44068e13044a08b439185891c4209fc672820303d2119451347cd94f2215468b880d1c26149471383150f9929e629485250cfe136a52cc5290a4e1a5a52bc5290a4e14ac21384290aae005c228485590aa384c2928a2114aa14045274a558a4e2932514c393079d233601e92db2295215640687510e9221546a18607119742e4392485590aa363c4068a3d061612bc71348558fd207fc67283cb101a1be4709813705fa19142a8865724ce389c6a18575006a215435a8669115a209444a88b9895a377a44ac461229521561c28da88fd31fa43a88749095e1ca23f4cdc31c261494112822d0a4e345c10281eb14561fa4514480d9b521d443a4880d10aa1a34394485586021be418b8723065a0cac6c78e271a2e350c09486490aea00e40a58811a3e219ba406c7510e921cac19787248fd313f451347d189fa) (ReplayFast.packedGroup 6 0x3ede11f8fb6a253005401080dca2430f1454d511fa23e33320c8c1911d6d365e0b982431b2d443e2028401129e0c9449e495f91ee23e42b4495d92ba257c2b4495792aa255c2b44fdb9fb610c47ea41918d3221640c851038ae209c2878c6990d79425e0e782029d7308f44eb4e1384920efc75c4d9b8d361da46cd484387961c9a0e3c1c71086351234fc0ed02f21a7a3e1c1751c251a7e20c869f0f85401e84b84da99f333e480350e582e61d8c92350c38946131a859c3c3154920063708800a12f127c1924fb781023eda845d1590d7540263b485369faf030c54e4fd385e244fa741c18b06e137863b48d6899ff33fc7418fd31fe9110e2218de09fa70c3418a8fae90030f8434f880125951f0e3e1846e9fa3093466d4fb782ea3adc8ab819a9d6f05d475b40e185e2038278ec2f101c23b0e11383709d73142c8c74eb788323a7634c84bc916b22ac45a4e898eda14da741ccff1e8939fe10a846e9cf300f48a54e7182660632734c76d240d39963b892469cc3447c0cd4e5ba1ca3c2c77f84551e05396638687092105395e7678ebf08ba38e2656c5550aa632b2725c5990845391e22a84109c8712b42518f970256434a720c18b06dd09ce01e82729c7f3b3c85a8431218538de1e5872a82ef16640bb47fd8ffa0d4a71ad0cf1e6a115c85a4e299e36233c8678e27a15a117c8654ddb827a376a711c03500024bf41384dd18db23742462c6d90b75064e0a28192888709a44628e5706123a220d5c1ab088506761c983448333067410681989c430c5465a45358ec614d270cc07305391f2619187c89c27090491e4e0d8ed20172702c1d9075d032e0658fe31fae114c7f74dff80ee45f26f9c32f0da20e126ddc0731b75379e34d91211a9537864628e6e9b671dac1208db285c30b841f84ddf80ea130c2164ddb872a0bf21a8c2430d3605cc3b4853710f21edc3ff88b706a2065c18686ba9bab1d7c33386ba9ba31b442c64dcb8ed2371e12185369ab700346ad4daf9f6a36bc72f4c6f808e31ba6e1d145082136ee1ad829c9b7302b40fb80dc811f003c0474db3a57e4b741f84daf88623eda6d5c4a3064936163b38d849b5300b47314da3916622fc3fe881906a608341f84da187320af26cfc24900b9366e11e805c9b2f05149694d95883212f26c9c13302dd364685988ba9b1f134c2464c6f83fe31bc0b74d8d8276128202ec05d0a6d033e34d86bc8197032c7e984591fa1032e22a845f1fbd000606780010195361e71b85369b0b1a6c30f86bd170b22dc44e43bb87760f041d98b8487772ddc1dd8b9695ef2be458583b715ed360e05780d89b032ecc5bd83b717112fb65f6814c9aff04e417d4d7d88e645ea6bcc64902520bba6b7c14d000e03326b5c12919111fee1fe87fa99db00d46764543806a150a6b4c24323f519a62b68668850b11541424d4b847e49e229ac3bb0a69235e1f488d699ef04f467b4d49806a09c23cdc0370f3501961f28064912b00dc44a42898ade0a226a2c0ed24d5071e0e3923e9a5715dc695490b8d62242a0f8c03d03e1350e11d925e9a7f093c93b48c987ee232243fc25d10fd21ce12c88729a73010c8804d358a4e43c2695c03d081934a60259208996b15dc65a42ad813e1714156409580da0252693c57b0d9a475a2cec59b0b3a1d721efc5a107bd0d4634d83509a4b073c27b4d238eaa1d3c33191d49a3b156c2a985b29a3301d42144d17844e087c1014d138b4610aa686c0710469341e12680f1046933fe67f9053062a3d7a67fc30b06123e7267cc431201133de116822b19cb196c17e4cdb8a5603d411a4ccd8482065a664c263080216ac8bf490b894a4af2484c909121615a24e3c23b048a09044e34cbd90d6214265cccb908be115484b4cb9a11a11648454cb78c2615a265ac03d265132ce05782bc99631d1c3a78724995b05f40de4ca38ed24aea646c81922d111a601c831508d1322632482ec8cc304ac3304c87909a126a642c6570d21320601c912b04e516262c4833904f131fe95d8859116531e62c4833304f12ff601f8bfc98e70cbc1c24bfd80d64c8a5f5c03f00d645821ebc39307ad0b9626f8cb505c92b8e3438be295c30964439919910fd2b561898ad48f1f048c3c74ad7807231ca56ac1eb0e1611a255dd2f304e52ade00b80dc95030d5417c4a7f8df217ea53cc0af22bd295e0cb920507e1295619590fa944f047c04c492780924c4a465c16b01b51fee09886510ff519a63838668910b0fdc9a691451191219e00e816e811301640444863a2964a4406641ef847207ba42ac04d066e43ea405c5d305791f3602691ba8f8f09243b883f322de47923cac0e524851e4e09b82fc8f1b013487d47019abe47a46f642bf89be0afa325c589067243da194c657026e0ca417e451b8022470a020d30125221042004c04100121494294818f09b61b446d444e98a4e14ac8c2446b8d6e22dc44244698c8e20448984041808211a40f08ce488d311a46ff845b1c2511a62e487cd1c41010602081e18a4a14ac08f8488808301046ef81e10c9637cc6728529044a08b4293852b094612b47098e0d1a2e080c0f484691bfe137c5708ae308322b32234c5270a5611242a7931c83c301046ef81e11bfe384c6728225045a12b468b820303d214a42958ad515ae295c56384191be507866728cad0056)))) (q (q (q (ReplayFast.packedGroup 6 0x117c65a465594c2280c03f8b2c8ca71954329875ca6f71bac1d75225848a48929bcc15702d2479a9bbc15502ce479a8d6c0ed23594dd6312873b0d794c8e3b79322a6e71a8c3508568a6e30fcc10a88130f6e4a8a6a5c2452516352a9b7c5d3196547b63bc91ed0d4219cc36d5219848a48629b6c3790b75449e1bb9230955b2ab48938440a6d7091403f9219a432042a74ec1751d394a8e11f92a2a40b481493b47318e620fca9b4c7730e494d9e1268202814b080c05f80a4a6cb0ce43f45363a26a361428b53618ae61f5432488108083118c020524f884e470c837c5a70eb9419e2ce85b282b7419c837415182b605441f491e7046a072c927535f8e0e2c2a9aec26305a94d6e79482d4a4bb49741b852bb80e210a25e7c605179e4aea73fd0d121b6137c86b46258ece18923f7c60924d21fbc164489d8c061d9c312889d1146216c73f5359916a1c429abc17f037939fe4248e7ea6a7361428c535185aa0b7a9a7c15f04094d2e301814ea677153499d4bcf970a18925abcb57179e2da29a0c06d01254cf62ec8448a66f173c2fb53358cfe1b6a997c67f0e594a063b39280a65b1a34396521384921dc490953298ed64c8e1249212a62f16c42d7917ea30305fc1c247ef90921fba0a7c76f23020fb20a4c14f0006052297cc59f0b6d166e2cd9344950f0edc5434b1795122cac1de8b16811709440ae808b040111a62ba84688c5718ac98b52d78aee4be28dac5e123690eb637583ac93af08fc4eb4c198ece306291bc609246d4ae637492269c831ac47204dff8b5637fa6bec5d51af94a9e1e592a681d7148c075527587d249d2948c61b0c1e0b6a689c4771a250cfe19f8723068949ae31492d6a43f166c2be85b685470a8c3f08812a2731754224500d97124a4454f406187120182805c7711651301e2808c069ff7066c7d7d20507d5139609184e49e9b452c7a2c5111b0b21ac410400783d2053400380c689cb18cc2724cf9a00a38cc77981e71e8a0a847a64b4b9d923fb4150900a8b4b169414c46238c4649da589c2f123b12a4e22b840a952315fc2db44e589ca44e2546cb870f8e2e7a542caf5160a28b495c8b08943f40347f982a11d9d13963a787471f5e4b5c67c926b1ff617841d883cd243e120465b858520022bec30084e5143e2a1411d8b29162636145934a85950a2a4c6c28a90943f18043aa8e4124622d2c50f82411511139630084e5160e2a345948d8516252a3631183ea89cb18043aa8e4124622d2c5448a9309ca2a32977c249047a2a2290fd2ef090d4316042819a99f333e43a787471f5f32dc34587289c932be490b8b049c7b10c48624cf9823e1c8c1e68ffb25ae17840818cb70b060b6c30d848709aa18041d8856b243e15542a9932309a60cac196805321be0c5c1808755257e0e0c8e1837121e6026c67c8ec91c7a38e413a87db0f3a209406288951c9133e67798cf905423ebc7f6532389a60ec43008755257e2d2c50f8a8915262a3490ec24109c92d2e90e8b4b164e2d0411d84e4a43b48745178b29163e2c840c8c7670321487e5d08b87243a2a72311c8a50c4547ae054932e9cdf47ac6014e5d95f21f1c5824e4983d2392271ece6f1cc638b471e88a11cb93fd690f8b909f5f3fd47ea8f4511423eba779ceef05423bca98dc2a120054c5e2c18cb6a62705f48ed52fba5f60e0a988c5731fe94c2629f92451a554c061a492fb86aa0d1a800ce951f7e0a8480052f98ade3fca978c5710aee42d2977c61b05b54bb602d8086a5cf19243374b8197022e4a96ec89725b7191c33750059d423f2c1509004a5af166c965c5790b6d4afe1c183171d054af658d921716613fee16982da9f4b3e941508ffaa29300ec8a4526f8b8a027c93780c8a36b15bc40f4b7996f22e1a515ca2b23692de654e83b516f1475e11d923e875b0f241d650c3a186136a8dad1d723694a461da8b7a97032e0455352818e823a2293cc57503d211a293bc76f07e5484e90991689e4710c4791521fa43e2a92935c7470eaa499e34086da97030ed45c0521f876a2dfa311c76f0c4528ae8eb8241047628aa6c3c7691b0e328a866c5d508e6112278dc1cf243d233e2878a1085233c6c86688cf08ca1184857406380c60a42730c1751cc24aea92fc16b0411275e120823713ad384e3b88e12908f211c29952578ed21a6402e50679d3210c4833525182ba46fa91fc69b05c1392e0318e4aa47b00fc0485223848e38326cfc76b1b3d482e2128078a20700d4881520788a647ee2308f2697f30ee45fc51f1a10a3c242319062a3d31dac1f851e58a0230428f0c4571f0d20062908800a3bf195c17d4c198ed21dac60c42e18ed60b82078c0f100f12fd634c869b17e9475e124823d0486288a8e8c01d05f9470e2d18426a37b03c40c38078a36f433c22990b497e305d40b98bf0a36b297c11b8ac2a35f143c2838c50a32f175422651939d92430421890b08eb31d6c3ac918f815a02ac11a518980e210aa73fc699083239fc25e44bb892212ea2ebc5d7057545be05b8234956f003455b516190ba205a8aec0490131364620c8537108e48da54cca99152e0ed45ab4a99877e0ecc54c43ef87de199c1a646b98ece199c2f18d910d714566023816ea2af17342fb513b839a0f1c17883aaa2731a34658512b84c6099c1b54cb78b9a17e230bc617196d) (ReplayFast.packedGroup 6 0x8400a848501b11cbe07f872e9faf092c0ae8204833b06741a44fcd84964ac27d8c24b212d3d262c085f89e773df47e6831521510c16182831119bd0c161828f49060e3cea182c30506263ec27d6c47118053dfe25f84b28b4f169c3588d5680bb1a6c02e4f618ee64cd27aac4ed09653a162e685cf0eb9165e57585969d0714048ee42e78a9e0b9a33ed2f125ae3f52339c6730cfa15a2738c3e901ee02e411a43818d4a1ac41c04e1b919200dc9494e1980761032077c0f501de1132600c38918020aba6bac5771ae9385e2d08dfa9c13091c8044dfb82fe38626f6cded1bf6278404289ca9bf7020c0408a2c9bdb2bec4f9807f148937663588e829b7f3f5c4f94d7388e23462248c4630922119481d4d5f88e2466215dc0bb0bba0aea69ec0b508ea112a688c5590aa216ca67dc6410b7512462488465095a3d72155c2ab08e220f4006800f265610aa248c46508ba12440078cfb1a7a20f267dc46519f612ac8274cfb88ca33ec6af857d209933ee232805b23523eb46888cfa8923128c2488465209112466b9849100b646a423284ab209e34447d6449188ca410c248854f107a0034232845d0aae10ac23890469b4b11c42154d8b90ae126a6b9c4650922153c6afd31d1d091246232849119f7128c8244491892204ac25591a919f534f682382ab2085344609583fd0066096418a887319da4cfc3e94cfb88ba11948238fad209e4124227864710e613748dc4cf3862a150a673c30b06220c547aa4cdf99be0c24187903699bf3dfc1818f6099531a9c8934c89860232d2146d18d04b6192409487cf0efe0a3464446a999521f52294c5290d51329e32d82fe97a315442fa420f849a081209ac12b15ae0c3c2a08ce6821b0b2c5e88134820f041c107810c8f7f1d9c4098815116e227c9ba43e187c205cc3df4a93844e0eaa430c765038a141c67d44eb8a6621842754905856e02cc8b74903920a240c0134a598332274e120928a92e725b45b389711d6e25ca176c13105d922ce2e8844e916339c411a47fd8aee418a3e0c56f0ae64372062c03504ea4bf4062478f8ac2154c2fa47858a9a10b2380c5570a9e16ca34fc26526b917261f4877b0c221d72274c6a706d912a63b58175223e43c2246c6cd2419102e120824513a50836304869e80bb1da414180cf00ba22cc10687fc867b17142f640c9809a4402004c0c900110cde12e809f0efd03260648d3d2232102c6ec80c91a7a12343808dfb0f8213a46b98cdf013e172470b84630ade23242e284a910423444447833d066e17b470d87091b7d1c062058dd9091a0c040648d3d0a4a14a43808cdf0142115c2548d11067a386c2b993c10f36208c44b866d0d6a059426d44a986020fdc0648d3d14b212a470d9135104e1ecc0a681e71b7e0cac6d244a994b20c040648d3d064e0ce46c58dbf04be079c0a687ab0efe12a469c8ca68e0303248b68d3c891b032469e857f0816376401b916b19bd102e06491a91a7903260f080c90f1e329a064ccdf0816386c0648dfb001212346ec857d0a4e14ac22584b1801e20f2246c7c11ae6027c2ba80351bda123425884630b92385a258d2931161123629580090a4a1232064c40b1c3615d466f80350a4a14ac05084b100120a846af85a10e0237646f684571162209c3cf848d01911c062be90fc896302841fd84a9006a096413884b10fa637643bf8a591a2233cc004448d82061232205c4a9081512c62bb8ded152512a6294852b00b2016c380440b99be102c2588dfb08ae12a2258c5c91c2e118c254c4ab1bb1102e66f87851bf61f046b9809f081637642548e0907fa12c23c2ccdf07f602842058dd909631e1452c84b08f0b00d412c85250a561e143cc80c902061234004440b8aee37b420580090542357c6d285a10c8245e2246c641091937b6294852b086200240eb8dec896312c46884abb8aea2aec96d53c38af218dc2fb4a59825604a452c53c18c92191c52ccd8b14b238229dfc583263d4ef6286823d01191a0e0e7824f040919d634186750ad14eee1f486190eb9075e2cf842683a7075c0e9539f807e4e7a9dcc5810be94ede0ec86f50755074e0e9802689f708a427d523583b248d2376c6ed0de215a29dac49f18a14ece2ba870b06224b6a891c57311291cf6042873d0422085c39a9122a7630b2c6ff53af8c5a1d722e5c5230a3e02a42e58444a75b189c6594651a73219449cd53ab895a343a6dad19f1b694e769ce87d2a75302c49d3c04701b14e9605880d8a72f148c28f9396a74733642538cba99c3338489853a18c8e147c2908496997b147c2908647273632f424b539b8a3e14749cd539d8c8e147c290939ca73f02c4013539d909a125a8d1c51f0a42191c8d18410a7371c1c28851a3a346125a9ccc5230a3e170c21e5397814210fa9cac1e9272232f4289539383d2144a9c8c51f0a4204ac24c538f887e1946884886885db194417652839d124a0c25e47ef81da1fba9c6c04300d6024a9c5c3e70d4e1d72586c0bb1619466603b91988b630f3439645af8b6216bc2b453898d4a1b6a9c3c013003e03629c2c7af270712b41014fdb9fb639aa9c0c1b319fd46662d5842aa25f466413a4f99873644ba7c3c5570a9e16e2545c65b05f12896545807f144919767cc8f8708a63e4232cc65d0cb21d72640c31519014dfe2c1883ca6fb)) (q (ReplayFast.packedGroup 6 0x3db409581491b3e495c3d58695190d06fe48b81e309d5023604681bf09d50c9e20084050d321a6c4bf41bf864e16441fa81bf1a3a13241ee892d07fe100c3c789210bc646dc86c43dd9a3a095420e856107fe101481b816b09660f7429986652772261c4ad84e708d6178c1ff90b508724362235c9a3133a181434c846a8873100c22990ce837f0c9c2c883f500360ffc00a84031a3a02440df88f5123e237c0408ec91d5a3afc2298920837f124c00d801501221324193859107ea347420e83ff0802101481b816b092a139c25983dd087219940df8595047e239c47791930a0623a22cac3ff08022404487890d232611ac2818604892713242c8832707ea10741ff8405122224bc478816b047e06fc259441d8ec21d7c4e041bfa06e107420084030b2a08a40df860108fa241c47589a7131e26ac0409124837f40dc24a83dd09ce107433281bf092610e4235449391e226ac0718968837f40dc24a8595037e0f7427384930c4a082405f84391222265c4d988f102ea02043c881058f42041221cc01b002a024468e85650aa615842ad84030d3224244768991083710e420d46258aa615841ff840303ee17dc14889a30d3226722cac24f0042005406c82028a670f1c94c44e78a42147c4d744958dba1b8436f8987227614cc4c988ef1372379c4be4493849e220c4078899092607344a183f1076e262c3128988892708144a183b107e1107600d801501223474291841d1202265c4ca899111ce264c0ba875f0d32180c072823f0dbe0f74443915110ba212496484e708d9107620e84390832124c1ff8401080a464c26f90be892723bc4868fb7137110e62b285530ac20ffc2ad8401080a242447689af01023b1c8c9441d8aca154c2b0855b0806102420c890911da106e0408ebe8813100420190bc87eb1004201847f07ea121446f88e711d640dc26488ef11d2102447643f588fe1594012801b0aa600842b0855b002a100420183f511ea240448384c9206e242448689030813106421b850321750fd6081847f00360fd41ff80150802100c20280910992165449189a711ba263c81b816b0102266c4d485031d7a3b1475a8e511d5610ec21c84950926106c20e803b081245522cac30107fe100c2028595123e40dc0b589930966263421b850321563af403f90711aea0ccc7ef459587fe100420180810b2a10647db8ea71d663ad422989a28b2b13242018925206e26bc4ce84370a063af22c8c32700360ffc00a84010806101448989c5126240dc0b589bb096619942648999136a16444e1847f090a26b44798091134a106404084371d65164634c87670d6e22f445d885d113e3adc4d6904722ea25aa193c327128d14ce201840513610c9e0ee832689d715942a985610ab6255a193c5530ac20ffc20185fd22520a42046c963011a078e92c894282630bc41a1408d91f2447c04687b710f2372a046c08d0802101409883250a5a136a098c24307fe1014259814302d6065c0b9891a811b02344e289130cca078c45e813083c721f46e541318ed2100420286bb19461a6c4c0408d811a250c92c891681d71a6434d910e811b03ac33281e3206e050c3b185650aa600842b0855b002a257c4a982430dbe14cc0468877076222ac104870f22de03644a3895b090609344a58205086e06fc27540eb81d605ac09841e3a06e078a098d0370cca0c044a9813109fe0ccc7b541e389fe14244cf41318ec615942a9856107fe156c201895f12a6090c36f84ff0a663e0c7c68f4310ee32d445584550e1d03ae332852d0602101425780eb07620c8c19389bf1f263d7409885910dbe33140f14591a77a023412188f4864f1d8c2008403080a4a6c27982270e9a1b7426393bd130903ae3b1852d0802100c20283271eea3dcc67e8f771ef2143449588f5253613cc12181bf044e08a43a686dd0e9e131c23e892501d6248a193c7630cca14b41ff840311fe26fc7c18f8d123a0e1c19388f51252090c36f853310ee22ac387845512410c9e2008f8908063e341ff8f83080a3e4c3b186650a3a08f4299887510ee22ac193870f0dbe254a193cd0b06021bf42e1856f08aa32d47a183271eba097c3fd85910b2a220a48ed08b123a0f0c4a1508b876e250a47fc7630802100c2029235253613cc113874d098e23fc1de898591ea24bc845892491ff1d8c4c588ff130a422e34c81750486422a8dcc487091e46ce07a847ca2f31d9490c49878dc21b7c4c343dd87ba250a389c6df0eca1c4a15fc22d0eb9035601e857708a6035415f50f98c760b8a139c57704e51fce2b986490fe60bb2673c6a706d50bbe1c482ef21f246ca3cdd109103a1e6a41fd2dd112111160e683a68017002c41f84449527096401a80a124c123362bb88cc92cf0bc41b583690e9a2a4a302c6050c06259c823899a92d3411c4b440638b32018a19cc339217208224c0c981064a26d20e3c4fd038d26fe49589bf1261337e6738cdea2df178c4a3512786ba0a724d8c90d246a23fa4bfc97f064a26c288fc5650aa615842ad895ca203287c5a5870d200926fe4df8501137543f62018405192d39a63018e68925724ac283850d136d24ae49584ff1251425e1ff8403052218d4793504f83fe12ca824c16b09653b1e26f8ec6a08f186c200840301fe11f2821c227043e081281dc60f08f940de0e7929aa013) (ReplayFast.packedGroup 6 0x21de0ba8e6490cb1c1c2f540878ade021a0e2c6bf0582071416d48619f4a39ea42ec2411ff51e466ec83828e1f1a1c1a242bf84560afa36ec69b24450c161d883048b931ba4392459b81ca48922b3c57b0b350bd60e882f48abb00d443245538aee4c42205c24908150fbe29285c887c70f2458943a9815e3e621c5c01505821afc8f340078066001a162c76507dd0a2e3b580ce838b0a2c242894112aa092400f83b1242902262b785e4803f25142b18555003e18742fc8089038a0a2c12682c504d50b1e81f84911df10b1608f828a803f0a2c0e2826704ca02248ec86bf003e158c49f8959090a120c4aa8949089a251495c81c712a109ae104820721ce4a1c14841c5922a0b1c13588e1058a25041c582c7038a147c35f823901c60f8c1d4826704c6157449d8dd9129a05d42a9455d82e6154e26a88f6858b0b14163808912a218ec1d343a98f22203c1f543a78eee45da162c6bf02060b121c5c38b076a25021c5c26704ca02248ec870f13050b1e163826704ca02248ec870f12810b1e4aa891512821adc4a242c585820b7a161c81707d50a2e35f82c105b102261d4808884d71afc160848505b5022614586bf058225044b08933127e25543b283b7049248444098817101e1edc3f583a705b202248d6826a8113040c3f586bf01120b1c135c4831291022613382630d7e0a0c49d8dd9129a255428e856704c215542b1855d058a4b7c349869906e20dac4ae817102fe0b0c1ba88f7071624dc0cd8fa904d60214044449584964d3a1d4c6bf05820e9c24282d885871afc1f1826704c60a0c161893b1bb232a44a688f70a424a7a1d3c6bf05820b6a145c96104ce09941d381cd122a0a2c1e1894085171afc42e828b050624ca145c26304c23e7c1338fff04ca3fe41d381cd07521b7424a83871282254448a8507047621842a9828b006a0c2c2ba912f25fd217649d826704c609941d483a70e9a3b0a3fdc68d0b611eee9bd83ce8f1f039490c471582d6080a389c24108d51c3e48a83b5127d1b7e07286248d93091493b46bf926a1b244a286bf0dbe4e1c2b1801f089a1554009883d0c760a42381cef31c711bf611782d48de7134c0af83848dbf1afc364848a8d7f158c364801f089a0b5c08f85630aaa17e400986be8d9303fc30d869e8d7f20f414846b78a16477234ac4c1085912560ec84948d23185416a46258ed64862302c24f040517d620c884110b211bc39d8d9485eb0bd41d7408b802a045c04545b9897e03a22d7c60308d5169e16582da8b2b1afc364875c833f02c49194069a5c204640cf806900ce23622c8cc3f159e141c61b45658b4e48c22b0c6a30b59156e02280928aa71d9438183ec8a5f0f0456f44eb802a1bbc37985ae89cf08f411d82391401125613382650dea0eba249c0ff01ea0b6209ac1e7026911ae3b78714887315e42fa441da11e10c4750441b8482481466644098ae6103a202c76d25a9005600a84d30aca154c2b0855b12ae484c4a14403810a3a52200c43120d50ffe31d848e87eb1dcc93343d38e9e1ca2193c6a706dd078e8748f06837f1d3439440e7a1623c7c22d90ac812332e484d909108a6428a046c24124ed00963aa84c6802b447c00a84cd01cd005604884eb080210140738325002a24f46e58879004322dc00dc769019d005604690fd012213ac200840501ce0c943b480250036008400a890d11fa240c27e852f10f2064645b80ce81cf039c4a7409181ce023487e85650036154c2b083ff0ab6005420184d5099226bc4c889090322121423f88ed0122269c040899d086e3af475484612012425a0c8c5610ab6039c04684d50aa61594264890921fa26bc68e819100360ffc00a84030122120408c899d134e10dc86591fb2159064604684d50992264468e90fd135e0ffc2018191090226744d3843708123afc21890ac8323100c20d88ec81cf064407385650aa615842ad84d512ad0646994894282df047c10440e783c6039c3db8813128603ae3b58d3281cf0234075868d02ea0ffc202894301ce3332075c0eb03220054012816f123206fc25a84da837f02341ff8403080a43f44ba84b30cca25b40df88e3090a34744b784810a0a25c421b90ca837f3edc4b8904708fe25940df8978832303ac046832711f605d40468327096a0f4c4bb896d07ea4a8c4718485090225e40c8897087eb1ed43dc87bb10b2227c45e897308fe25e43b3937487a705d41ff84050ed2090c6c392d30cca039a193c3ff080a1a3482440eb81d6078e2b285530ac2156c4af40eb82ea1a644a1876b048203ac94487b7116e065c18986ba81d709043b583ff080a0fc452b8813028622dc07586ba837f1d9c5e740eb8cca12ca046c963011a06fc4a187650aca154c2b0855b127223e44ae80eb07dd010601b8040837f02340df8943078224e20dfc943011a15942a9869109aa005487b8025080610140df9235206e0bf41e981e320520ffc20281b30965078e4bb91c7123106fe2b28553011a1a441ff8405037e26fc0af84b2837f47744de8977136e0c9c3338713116a3752046c08d09aa06fc4e2808d03c613aa1eec6091b21078e26689b50d321da435e8943191a22fa0dfc4eb037e40dc0f189b909fe1f1c4a141e3811a154c2ad85b903ba13340b2818f0602250c0f183730492367c92b869b12f5078e124840520f6))) (q (q (ReplayFast.packedGroup 6 0x3cf26bacf1f1e4638e26b7c27722ba45ac1e38c809ad71a9c1ba83f49a671dcc4a44d23a6aa456268ec93f053934363ae893f0d5e0a72377c35d0eb91ab637785688a5314a435685689a1701246c14d078486273267ec53b099222c2675c6590965339600a88ee990f155c6434cd59e163c0c22c8f0699a347847c84cc59dbe3b9422a8ee0997319cc2154ca99f0a394c2188f8a8d5f1abc3558568994f0b0435f83e905620e640be82349947074c27c4c93993e03640c6894e991b17643ae4c878abe1aca640c54f1965314e36086cb0eb9301e359875c980300740c648b1846a22c40c6813b09652ff6262875c979f0e6405b880a97830e6411a4bb98e361c843ae437f8fea0dfc5d5c6c70dae1d725bac4c10eb9054e110822f02a606f25aace311dfe10c47804b1389ca455a575ce4109b52b7e2389182902320440a64ad9a03a40842188e7a959b238436d4a8b834606bc11a441d883a42524e1c9c30e9a0fd2525c0b9180528fe76e8f0f1e323bdc6b591cf081116a62d49126938b26c42fb49c38d021dcc39349c18452088410249bf8e9a1d0c36d49bda5f60e124ddcc0715790bce17980269373012c6c149b7825632024dad05b062a3d8a4d9c583263926c64708886935f1c7432949ad8b0617e24d5c02d15a906d62618428834b06d40d2894e834f069c0db82349353253c06c411b8236043c11a49a79dde15c479a42e99e4a0ba24d2c24d039a080a4d1c773133f220c392499d947e28ec5228a49041a292a4cdc7db00661ec43ce8d6e9333321c3d54997a0f207a4782463f8aea00e431f41ab8b8606aa38ac3d10e2a0f52499c09f1265114627885d908a126561d282bc85470a8c1f9499397822e945dc8b55041a2dd241fc56d0e0e20fc43244eb87ca13ac3ae4991814224ca089c1130469263e1ce8234931b048c2ad498b8a1a13fc56649898172113a4c3c947156d2616110924082c30f9c0bf823482a7054c0b0838a93070944079823491f7337c47d8f3e8d9301fc11f923b0d9126060ec8f2889f7111c37884fb08f925fe1b9925092fb0e4c46d497b8eba002468949798aee39e24bbc38b05a925d6039806f046925ce01981e9226125c6320812305c525be2b991f892db0c346b5496b8faa46ac2044969816e08d20c9c23b032525965d08b990bc62e924b1c44d0896176427b495f846a23a44af49018af222ac99b400980122402339c0090ce51a16004868480d300240344595801216524b0c0091515257e0048d9292bb0024738495b80123a124acc0091f9922c600488b08da7002436947f580121fd2482c0091209255e0048ca692ab00249dd4953801233924a8c00920cd05460048150929f00248c7465980121962329c0090ca52536004924e929700248fa494980124e2a4a3c0091a0d1676004859c80cb0024032465b8012196a4a2c009256104ee004813a9177002445d4943801249d24a0c00922c5231e00488c6927f00248e046d580121b52443c009110d24f600491649277002488b4133801204ca3aec0090eb908d600482349273002432c8d8c926f0024480842a922b2bac48a47c98cae1f2249ac2830fdd03160f380c49267453c01a931481bf16643e7400981be0022498cb5923ba2d92495c573125524be006924c925b00348be41b183622ff2495c30d239524a6884884d05c924968c682ec9243003414e49038b4216da2a5c54b08a11d4632088c48e932d8c5b284ff16d114ae2ba830b25cd149e337854923391496186936089734b941be4273a26a00ec25c422584e615dc9228e7883c3090448140df83c214945d6822501bd08b68f28abe844b0784293852b0ea21d24112822d124207841d88923a42e2e22490c729095e081248fc03f1926024a48ecc1109fe305a48dc0170125037e06f81e1153d037e0f0852701bd24660ba92d4922b1e2c56f84ff15b11e2e280850d18a514ae5d584ff176512c62af85510bf107863c5863b0a56149c258844903c22452258c63b0961245e0068c92896312c448a89171232380c2298de49233117c22c8dce922f153c9014915922a33ac22d8e02922b119422c8cd48963153c293852b230a112c25889151bca1194668491588be1184675491386de0dc41b982fc820b08fc08249118a121f1a487c76324911a1631c93ae8cef1a1433b8568813307f404c490d8c9215b438485c50cde229c883918d18010eae2b9845f0e0e1e2420842bb83b21bd414783ab0576082c91a4909a3020dc2483c3151ea5240e0ba8a568c47178c31140a58456088c052490180ea3432109c0c3042523fe474820291fb354c22785d90e5523ee7e7830d1f5123e607e802691ef092c113820101a2034c0be48f5839e1252098c3c7026114fe2b8882710421f74447853f067a0c0437c82e691e704ac24e47f18fe222fa478c76b05161a6c6d148ef8eaa1d1c36d410581ca05d404085f5020919ce2d1906e802b00543394675802a19d2476c015273d1bb600a86ec83a700540e948eb802a4de2474c01524f5239e00a931691c700548f648e1802a4dca46fc01526ed054600a815091bb005491c48d9802a4c4a30bc0150c2d230600a8d22917b005479048bb802a4a3245ac01523a922ae00a88c0910f00548ca4883802a45fa43ec01521e505f600a817c830b00540c24027802a009a2b4c0150ad1) (ReplayFast.packedGroup 6 0x19661e083bf155518b65e483c116c90a7e1f3829f05062dca106c20d0c76121408f864106763c54852846521410fb63b583ec89d312b425593008677248c5d642b996b22da492c8a968533183433a420d841a049431981150246121431d82b905ae135c3e2935702c205940fa83d9079e3acc032420d8c82190c0928633022a047c09184850c76120c15c82d70206392410686c50f8a0f9c5758dff09b6401c89f86b103161d748618235267a3c2471f8e5b0c5a062c89f83e706023f4c18f89051fb624cc56c420d838a083435389490db6379438c858920020a641ec83d1128a24f446184490cb10a6619d83230e1e13a2106c20d1b4e40047c48d9f053226fc38c839d234a073c1ea420d8d8a46a42c486db27121a8c213820d133a056c71f8993010a2dc438386ff20cd18b632d8dda8b231eec1ec44eb89b61ac486144379e1a1194841441391c61a8c1fa42f58c16183433b88ee8573071416b861d020613ac37c8775086e120c31d84850246047c08a8633024a190436288f1079e0e1c1f286eb00ca2eac316835d06b20e1435882b902c2164417a86f503aa46f4013844b1c0a15ac2098d751c7e2b6497f85c5260523c636286f9065a0cac19783170792437c48e88f10f8a0f9c1b986b1057237640c5875d1bfe430c71f8ad90cfa35d46ca926e91e3136c1b985c911e124766b584cb041923c63189217169e2ddc5c58b8f038f071c5c4420d8d8a17243189217041921de14f893e8c5b0df462987248b2334642c8443789d61dd40e282d7049a120c24283cd079621dc1c2837d07ce18b40bf869d022a18cc320816119ee13340e791830d8a0f341c2837d02fe1644478891d176a2eb45e18bbd086e106485e491da4262e2427e8b8e91e330ec30491a909564e04498487789ae1b4436386d909d60f2c1e68485090609343ba81c505ae0dec1f38f05023e045431989490dd24cf495089530cb208d41b881f5125a33fc400cb6524262d62362cb87242e2e7a32ccd1702d24122275c2d709d6094432c83d907aa0de41b983e50352120c24281150d8a18c45e090368cb31214275825105ae06a432c8115128a0f441b987c58d8a2e445a98b0516e62f1c14188f08d8b484c5b58b9515f201745a7469d83ee046a32cc4d709d508365c6820d16d518c65d68b53160a2dcc5da8fff178517fe3398da28b2337fc967842689d713ac1c183e70b220f5424281150c66049432184db0d62062c4c7875c8b2f155c216459189d60e14639838305ae09341e388010d624afc0c58dff0c76121408f86330c86430c8038631052230ec48e8bac89d7048c0e282d70ef219648d485ff07b20f541ba84eb0d3a120c24286330d8e230c2658591132626743628597175a143c55246c596961b145828af910ee2c022c8c59115191b1635687c7149e021458246ad9486021457c46598ef2071416b863b0bfe0f643e283d5065e0dd41f284eb0b1a1b1c24181150c6604945d586ad073a06d46cf85608bff1de416b8483090a047c08a8633099617fa304d183052117fe363824d038a18241e8837b039a251446183e51756379499e904902d217fa304c375078e182490b8b8d16d62e1c106cb4f041a2e2a318c3d10e2a0cb41158659096513ae3bc86310d8a13aa400c48509b519663ae86591eaa4082304cb53176a18245e48b9116a62c145de8b7316fe1d941418800a0cf419c5c892471485419e3e3885d149d30ee5d691dd1711262e8478f7b214e24ac81945918b22262c56985011875412611380bd10f918de1d1813d05fd17ce2f985f10c7218dc4708acd0e2e1a12823c17310b9364e2828501184118b61f386390c5a17c46c9503f87ca08d200ac01f002a1c9a642c3231909021e02d8086925b09e487d854d12590bb68e782eca06f0f641ea83170de940862ec86f68f7b176c3ae401ba2d21ef400d50099636484c5984fff886e24d25a4cb49242e2caa7fdcb39242e2c720dac009036a08d27fcc9bf271225327efc01103193f3621384290a9a4b8a7d4c27921f6153c007844c9f4b0c7c37a4f9f88924c3c2254f9397ba485c5f342b985720f9c6f283991cc9380e1f3818b0d6208d41d2875c85730f9c15c89050bb6380a34ec2990d3a0a5a7c8c50b0f8d3e2e61091dd18093e268008da7127e0a627c2cb3924262c727bcc18b0d620bc41b84f758526009a48ed21712393dce25f84a09e4b1dd43934f238ca6196c1a34f218e36173c2fe4f058572231c1e84f01980a484c6104da1816e368277cc32d18dd3bde1c982f90abe32ca159c2b307263bce35783709dbf13343598ceb8ca633aa118c5df0ad1088e111823103793a9e1ec8ea707a93b7605b82bc9d8f15e42fc4ec58ece1af2761c5730aee46d47fb4ebd8af61c644a84eb5816211f2759c4af23991ab61f2875d127a1ab20acc159004d38163a68e049d57419474b843120d92f065e089049d53069c0474ea7862e0eba387c3610e1d3a1639185811cf3256c2fb4de58bb63792702c5df0d5d05060a084b28deb1bd47024c9383fa324a173c58105ce17da738c94f01b9300600b8c009ccb08d4701c35f0eb9379e00680d89bcb0e6c15c41b9837206cc1014dcf8b92113a6d1c0090859367e4ba82969b2b1ba499e829092c7258c1484d938be61c6c6c8c6af0eb936361ea84e5079d361e7e18fa7061a)) (q (ReplayFast.packedGroup 6 0x5660b68158998b07fc69145d7859e175a646c5e315f931ce1e0921698773d2c1508e44981b4c6c7e14bdd9d261c1c74b49b5936a3eca55fc13905f90f1655f8c0d078a2af216dc3e905b30b6c16c4ad3a4262e4a55fc3c1077e2b4a559c66d25d2191c81c452f8a5e2f7455983c317d10b6e02e82da91f70d5c1ca8234860723ec1888303208123ee7ec83071f550c1618288fa8a5f14bc60b83c5157d14be1df852e97cb0ac443e4bdf8e3216725ebc1fd03ee08d2482c03b23ed04e609c890497ab2a4c2fd4b7183d62dc24afc26306b6257a3a5c7570e961b6a58cc1cf26cd078e87481e31632114c7814bd19eda3efc184902c979b3314668845d08c63e025dec58112b61c5c2fb4561852a15825dac5d508912c46587921316212e365f1921317b52dfe8ef8657027b04f409c903f05f12dee2ea844e96e31c3428b45d58baa32325abc5d50bb22eaa174c5c505d12d4e4a48d1c8d9725241bd46c18d961b0258cd0e91dfd10e62db8438962f132c2504acd8ee62b32589c5b71d8d19de33b8b8695d71dcc3944ac587ce364255ad197089a112c3788c528b6f155c2a785b68fdf176c7cc87ef057916b627285ad110d24b64968a42952b1d3c2728ea69527160438e895b0bf11f0e3b587c2950f157c5e84a5989ca2ee252bca57061e0c0c7af4a57a0660c247bd4a538eca1e3a360c6c112b619d229acbb3175a2d7454f853516f529361889308818b0c3c062491382fe244a486c30712191bce0b586f282a3092c0a84a4980ba2c4a4b5c03b12d51e2e2b8833c8c27142c3c544fb8c2613ea4c1c3e9130518de32f863694830c7c1c985510a9e474415e4877850221da005c3fb001528ee1fd8a928ecf1d9c962499d8482295a09ac0390269264e5d692131711246e18783111ee108c60e282308c7b003c48d462f8c5e18f415f4991982e143455f497f8efe4d0a49fc01722f9237689588dc9247418483484311d25244622a9070920b04f411a48f783a2046a47ac7790db523c674684631d2d211622e90709067211441948e397be2f5c5b391d71569211e11d923f05c21a6458a4845962e0f0c1da8b1890672a545438a888fe31a2445a414182820d1a3f7c3a1068d08c645a82308fdb11744c847bb848629723a4cab117b60f0c5f246bb8a12142c56246599b362a6a090c3c11615044e0908112838f2e1c0e386c48a5314a43ae42b98bea0ae2318cb690f762d621ddc3bb16ad18b64718a428beb19648908b9685730ae45b244858eea1caa241c83317210f767ed8ca9061e10721dbcb9f24262e1a1a7c34507920bfa16bc0b908950aee06880d3004d0a7e5d68b891766496454f428b89b6129c1924283972e14245c4426b908a290a107c173251d0176242805d160a0174106d21315f10176242805c838f2a741df8b5a811708ec1f9405d80ba09ac107863117222e540458a9b047a133492b8b8c81170b5c5a7848301162e2c0e781cd171e071c5bb405d85ae0834107863117222e543b4805d16b22d3c5b5828305161fb4482428b8d361ffc45b834f060e1aea045c251022a058202ec20f0c622e545c882d7169e09ac02e8b6b099a2e440e2820d0762022c54d823d170e2e543b482d7169e2e341ee88f0811705fc045897e841f0834107828b242617d2145c20f04d6094410682bb242605fc5b283b316fe04544a2420f841e18c410684e50516484c7fa8aa5178e019411d876b0d260bda145c63104d6094410683b1038a0b5c241815d011644349098b53178e2dcc5da828305161fc48d6420f8c6208341078833041a4ca43f7420f84d608341d8829f02be23d410787c70c59083e1d88749041e07341dd429f84d6094410683b1038a0b5c0ae88f724262d4c5e4829f076e2dfc0e6811b25651fbe55483c317991f161da8bd48c63135c13542bb8906083416b921307622d941d98b7f057618c23ddc3c3152d1c3e3758f2484d7190416b826b090618ec2428123023e190c3e28a43169e2e1c5c58b891722021438782430f761da420c8b95171a4e2449184ab0fde10d472d47c58c86048c242863b090609ac10683b105ae1f148bb89110806211a499d213178d211e51d8a4f148e292452687710492351427e884692232e7c5cc8b9d09fa2a323e2c125023e12141068911125a02143e24911973e2e944888b988e1f090c1ee8dc7171a21d4491870e92631a9c6f7492da426293a491c281050639045b5491d8e9e1caa2facb65077e2a92209c413138509ae10683b104d60e0c1c28483090a048c08f8633024a17d4358891d12462e545218b8717222a6c0428de1028638ca491d213149e2e7c7fa808500ca1f1248ec3b124bd1f1690987c48beb0b5c2fa8b9514862d3c5c58b8717222e343b4824307b917d690985f4920b46b4478c4831715238e52983b7148120ce8598bc88f8b293c4198bc882cf05540b380268beb2f1c527921d177909ae10683b105ae1f14241863b090a047c3198125175a2e7c5c88b53149e2ed414f8241010a03b441985f517922ef43528065118e09ac7fa483387820f0c3b283b716ca2a9452c883316fd211652983c3144120ce0a192b28f8b0b5c241921317162e1c5218b4f0d5a03b412185f509962e323ddd237108a210441988750866469c29845f582ea17d2387c7eb235919de5d283c3153917d60cd85f50f69) (ReplayFast.packedGroup 6 0x3ba634d8d2e921324241be4e6f9cde171a75ac8830e513a767e290310616424a32fd19121da197c95743a3846a0e8c55f4e3d90fa0dc270ed0a11f2e370e0f38f2e9b471efc0464d738aa615d485b4d4b8eca352a6b7c4cf0851035684c9033211e03547e54d25a2c23a7268cd1331a4926568588f2f08ae432a27ac1cf09e9229606181068eaf229431045298e9a1d543ab8528931317444c4413d827a0bea45cc0e91bcd1f4633985688b2b3f2479f81e91dd10ce60af91be84ff115c23190ce82a30a4c0bf8151237d09ee2ec917a83cb0a447fd41819da238f485b417d816e26520aec011003a22e413d40898c7602240f2815f01120794125821d040607140f28089237e05ec111824b043a26140c0815d06721f44024827f02fa154405892b90942413c2ca47d183ca02244c283390c8240042ca83cb0fa2244457e47d19e52324a2cac089238a07920aec1e50112057419c83cd23890ce60f2808902be079419c80890446092c10e8985030219042f98da30fa246fc68c847f1ae6471448884d187620cea19cc08903ca057c0f28089238a0ec426a86c4811318ec32084d11c0a16546d9907f0c664214784861d15fa40048318339210e215404491cd110a170c03290171e5241ca2cac6411c0a3c2483f8db30b2926ee90b89ba95132a2406189e2950b19047028f0900ba2a12268c63b09a1339e4fc80c31549339679384551e3d13467028ce51c0a19040f2900123e2339c2688fd917323f342f94ce7a3e20a7a672cdb315f93346257872c99270b6431982d4926f11e449b4bdf97be1232129c25326ad25a654d9213154917ae6e185ea816702cc4b4415382a60b5260bc1a315eb253c9194a9f826e254a542cdbf173124f62168da3002e076a498ce3f1aea195623284632161182e1f2888b17690c9e21384290aae0a1a0f2c63b03ca134c19345f3a0c6100474a4089a0fe33440449086864f079423f86410c3a0c9c6d990851e1219b4831907f006e0ce484380891d6a170c88990728673162494283390b29022638380888b2b415c0f68a9e864f18cc0f2853b08fe190416d805d01b6327c193908505b241748008595122245ec8c18557126e248c6f6845f1d1916564f28b3d163a28c48338b34864f01740f2847f0c8241fc193908508be418a193ca030caa309460d86df18090a66346915a83cb07943208a850ef207142ca8ce7064e1a9c0c186db096e24f42f98397053225222f9c6a70ef21b6c94283270ef21a9c67386db030612dc649860b00c9165631d859500ba17cc6728db28be716542f98589150a19043bc86db210a421c8e68c170e0e41fa2cac63b0c8217cc54289310ef2182c16d859512af473436d45958e321652498c6412002017457a45f38c7617cc49881e512ad339602480d9016224424abc64104ee47c22f9ca85038a33942f98a850c82255c672c64103ca324e8008c9292632a14320893103ca48a44ab86411262079460b9285204117ce16d85f28c170714305860d19c9324e82b812195e6048457c49578cfe26fc79249318c8219b68008afc83cb19045428779126219045428e1d0c760792209c0db01b2005c64941e588260b645428641211601740e282f50ef21ad430e866d23e20792336c0db193e0f1c0ff8957068a35bc82041e58602421c84290631e1215b44648823112e19b42a481e49d6b41a478444138c76190454281c52116104c8168eb523e2305a84bcb9724262f2260bcc1724263162816c6412116408275ac05d038a0bd43bc86db0d4226fc9c48eb49cb33964844870b2101408684390850e12415a75ac0db193e4084957902d12ae01241a180d903f23ad2810cd0b2042360a7e9c3a11fa5422e3438a8495eb2bd46f68a2d160a439458541898baa45ca07ec18901f933ae2658ceb25393ad6600894e8e9302ac75a40898112104207ec0fd24150f161e287488f7b4bdc3de8cb291e323c4718504fa6ca413a837c9f1242627e2542c63b1509079601b81e4a0db00dc2e281e4950b190454291f1132541a68429063202e00dc8344def83ce2aaa542c633150a017416c8d0b1bdd41a602e861d0b8a37b40f28e8ca0cf1dac040878e950b190426d8e41200201746f68a84a09308bc8244f0b816a08d26d9cdb31e16118423190809e173c2c22f8f06a0c31bac1e74fa59f4a0f62789ca9b018627c277fcf131e1e4244232908c9223418477f845f122141960ab81f30012009a830d0652102114c83a505d9a164106024897681134514044434f869e0d2203cc22900f140fe63891588cf319e434485689dff418422c905c9b67419483084651dfd2fbe5308bef180a36cc61250399d320c54722502d86824c341a45021808e0d22745c07f1d15365600c8d94a00f178c71f4c8d960e32345854fff93ea2bf403f8a469fb3120423f82e29fa7176c37b448980ba12227d9c59f1b453eae2c18414856b0ad416a420d841a2c127c4c61b0e5e03fc9ad4f5f8b3a15a2782c1ff01b53c0e2e989ac9d6731ec65b82d49bcf186c6f34de5885a005c6f24e0580ba036a6f7c4891bcf03fc16a4de580ba379c2164de185960b626d3c07f1421367e2c28c7a9b371d7433986b29b2b005c0ed89749b232bac2fd4d458ade4212668c03100763912338c13905fd0e7e1cf81da8cd70b8c16c811505a9150633885410cd5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x387454d414189661f2c27781408373017432c413f827e06e205bc54b094a017412884d5118a06a426b84cd02a6014c25c82d901e6260c24381d5016e16041738ac11d6502de16c81c71bce0e5405b8637069d071e07481c6872b379c48480b70c6e49c430982b9214107561e7839903a207541ca8f7524b9152e02e825109aa06a416d854b09aa01740a98053090e1adc2fd84b105b606a425c82d925221c5426684b3037e04fc25084ef0c4e074c14989128e2b08a45e78bb91bb60d7492e46b784a2135402e848725220b6425c822905b6231426b84cd02a6014c08184b30d6e1cb43be82b9118624e418284ef14bd1ade11486b68a97336c24341c7838e0f7440043ed8e9a1d0c5de41b9817213bc2a5415382a60fb406880d302be06e41289203022e32b21f6c2510372054c091819d82be345c0ce439fa0fe3db40f48f08869f0f9c0b08139073d054e091811f02a5067625681bc82a712b48d481b90956094402e898526ae133426a84d7090e24840a983490b761cb4471415380ba06e426a848723b6094425584a309ae13542669357043a088c8d482d925220fb41a78715033a222c4238152869f05ec8d4834f0792446c2ac893d108e1cbc5868de687db16ec1d891a907b2446c1f688472001165e16d82348373047c0dc422d889e24520dcc597045a057c58c825100ba133426a8209037226949508487062e08a40e582fd0ab2157c2a8844f107a00342168915a52211f2423cdfb00de15342ab8fd51079165e116815f163212ac26684d509ae08240dc8751045246a402e8487035209444908cff108e36842cb854f2661211e243929105b206e4115866b01d2200439783730b6235cc5814597845608a45e08da1161a165c39747ed85820b62378cbc3209e2eb2116c1b304590e7e05b839e8a87150c797463791163ca415e86f109e5150e7f690d90fda432a116c63709720f9c0d48251022a08d408f805d09ae16ec26a84cd0956063c2438921045a1cb415c90a1122a2a92116c27d0b76128c1d883cf11160e544239213045a3cbc67f8fed21b23e5c72185428d6f0f641e78cb1194e07440ea8f750cd50fb635b8b47164a0fb45a248e38572238a490c5830bf232dc99c937f0ba2003495248e38e5a238c48a90a091c74b0479d88e28eb3160c2fd93391d691ade9779217151d18de02e936d06e606ec0d484d709aa133425582510d6e1d6402e8ab723520d1c08a82db05b208d431b8aab05a62484396877d1e4621dc35982be9243017499c892126fd2aae8d48c5d220233e43968aaa9653428455292171e2a3b1454d4aa59e2a3b145524ab7960a4bbc9098a8f9642495c59447599a52012c02e92030222153406e8487156e1d6495246b789ae135402e83730cb30ec442392170d6e196482048478d6e2e445e283ed8f7e0fb2010c021108e30648054021908e4bbc90b80211651211e5a38a8f108e2c921d6c5fb096231ec1d64c5d80ba160c75946b7972a2aa45d886b7178d301e0f48518973b2ea45d88b99175e22745d34b1593060b6252fd099214a3f2c3f68f149447455c99d8c0689fb2e645ce8503174908b6296822d0a1613f229bc40b1445008629b925710f2008458a4a018816297c11f8a009607072c8738c8716f5230e34b88db11860d649db4a5f8816288c52f44ff96062c1427f8b0a88930f9c5da844b08920d7415a46fd8aae0a5496782bd0df9316e5a5870308ca287a574cae9211d2bc64868e7495df3b4c22f8ecc95d342dc81e901d121a42d256ec45f08aa3e32181c3031d392b061f3835d1525288e1238d0693bf0b6c73c47d192b61f4203cc0531a2e080c03c88fe8deb1bd41ac88c2938f271c51149db8a3a14842918c5c91eb2b7447a8c5a8a1b14342858a12930f27744ed850913bd245690b86ba8c27184c48a8adb15de140c57448f595ba2bc42858c6c91c3238447a49198eda246227ecac309fa2b02476c987122d1d9e6ad88ec8c27184c3b345618c32158215ac0f70569114605c84509dbf1d1476f428d861a0a323a5c74b1ff118260fb86089d7b1c7c75e42b384ca0aca47ec0b111f900563b98014980f2a1c99b877d180d0bce1a3805305e5419677e81ed03d63b6a569cad317892a5e5b48a970a1a2d92433c00f10cd175e2eb875ca0bb05a40ab80269dfb3d8c82a81e91df9413e2828aa4a0832dac9098b7285bb1cbc16e50318eee1ca2816ca9916b140863bb91e29ff7202c9a84f0b93123c2c45949b59ff641fa48dc9b512363f0c1898f3c8a531d142944ffba0c6118478443ad875a0bfa75cc2471d711d9e8d78766817b072c05e4fd5801e113a7e2c06b0ab501be877872f00dd3cfe6ed820298ff1a640ba8c7f097935ce29c877c8aa735cc2a98fd498e30d641cb875c91ef1e3c56448ed838a31c447643e587ca23da792d217045935be0048d6e98d7132494e4bf583f241923b3cc590a0a31aa35ec879116e1d9c5fa86bc820301c408049518e2e1c744a84ec583d207b47bd4bd9847a14da0a0c1410c4e1f2a5c2c29306f926465ec8bdb076a2ac235dc6bb13212ae6113839506e116963108b851d890e8e1ab835907460afc11a40d581aa4272037cdff052e1694037847c91f303e447c43b387662ae21e9c74707a5198e0f8857504ea4bcc295431b894e0c6c33147cb8f960d1a0dfc745037d) (ReplayFast.packedGroup 6 0x6a6180832b062e0e6415984e5057e047c0298021070613ac02e8487022a0b6434f8125023e00841c186f907620d6c2d38293046a074c0d48471073506a608181a9038d0afe15983c909ca0cac1d883010902047c08a839c85670cac1cc858d0042017415f877d05b2047c08a812507060f5416080530d7e13bc27c8be5056513e616c831709f113be1ad898f01e10e6618b8021070613bc1cc86f19bc213ae6ec8784873313bc1cc84e5022a0b6408f802107060cac18082d506b6008408189930ce6357c27544ef822a047c1cc83c909ca0cac1d8830109020e762778f29073919ce3a18542873b12041ce44ef8eee0b64010838307620b5407886e9267a0e7602e81030a8613bc3a186728737040c2a186f10e863c921ccc02100ba0b6408a812507060f5415f877d073a0b3c1cc839b1cc90e7602e877d07aa04942438de706b603c41ce8cda857f0f540108383024a045416c82bf059e0e641cd823506be14e43ae42bf80420e0c08a82d9062e0afc27cc4f9044e497215fc3d500420e0c092811505b20d6c1ae82d3046a0e7429c82be8f0b008426d47438e86116c23290ce8e873c9c22c8f348d6f24b435b8ad28e4f19f461141e18ede078238ac01f20b9088e5c082231cd23fd2377c73b1c191b8e5f18ab117b63a0c5f046bd8f0a20f203ac075031919565d0865517351ade33e8405172119f63b7899c8cef13243714673804201745c48a47175e198e12087bf07d519664998b948cab4d2c5c346318a722ff2313ce7b1cd63afc7298ae11da1050654c81412059184e32d8fd30eb9181e9908b9682f32fc4532817914b517d639085fa81df175407745af970a0b622a9c5712442440a2a5cb790cee1bac3bb872689f3017454a866a89df2e545e58aa9176e08ec2d744c78ce610b2250cdd9259e10ba1d9c9910347068c1df83b287730ee459640e7932a481c073425188e60942200c47d04a302e412882be87732cf459d8b37113a2cd20dcc6d70d8e11f45d580b903710eb68a388c8874b0afc1d287bc872b3b0c40f428382ca0c1414142b984c601dc0134283a3b240b20d4cd75050619f40d4425189e2113a111cb8b15420ed45be421d99fe2bca0dcc4f116f506a67ed81f10371054e2f983b681e30b4c377406f8a52131a010c123023e00840af8251035201bc01080f10656497a078c06f0042057c58c84cd02a643ec94282790022154494e406f8042057c037817f09aa054c02984cd05b20b0407989830d7e25640e588e9052603c40438adf101608240dec3b105220cea037c02102be094403781a99a2e06f2037c1a902a600840af805304a2045410e801700dd087616d82d9046a0b0435f88e880df135402e8487004206a408a895909ae054c0af80531632094426684b900ba0b6c16c9291128e088c0378b031e160872111c01900ba25dc078880b057a157c2ed8d9b043b1fec6b941e58f8242dc2b690b483472fe455e417b8ada17b48a2913482cb17d431840c5953a0efc5c3406188be2332010c11f0246068c062806102ca476c0bd821d0446094488684d709aa1334010805d03ca0d241a18585075907962c0868d144503160d184d709aa1334010806102a601740628607095e16ec0f28ab720c626d48008fbf1d2a421c0748401149903160d184d70042007c030815300ba040c2dd922900a6236404d81e51e123efc7b687fd018907962dd905683ab1c246f741a383aa135c26a802100c201742dd81a320ae3db478481e712d10756030821d004212bc396816509ae1354266815300ba16ec3c6848705720752010c12309aa0084030815304a2017426684d703ca0e548ed822326ae05ec2fd93390962121c39187210e361acc259875d094211cc27c43958042068a174c5f315f507960a980610762135c02e85bb23e20cea0d1c1a31629071e54689bb173d058e6ef847c804313540918061043a05943c684d700ba16ec030821d09ae12bc266816302ca08a411383b102a6063c2a981c7004107560ea8db30be63c020eac0e908e240040f24021936a00820e3c1c503aa0b62010c05d02060084831900101d23a5483585f325d90186091806083673e2c5638d93183d05065bb83b9153502de185866280c306cc030408781d20b546f391c280c3063c0a980b7038e0ccc18c805d26da050426684d509ae0cac043837303520b6c16c81150fea01842f08585144631ec174434f8ae61e22174d1d917063fd460c86bd24262f6454d4087883a262a030c05d02a61354128818f0206021c1a784870e5e25740308b0d09de18da030cae900c2118c174434f89aa4cb414f414180ba071c9b680b706560502174cef51e6e243477d4061a04e3cd47cd90dd20a200cc0304141899a03a426a815300ba3f3423380f508e20b640a085851d650506081932d053e2f3472b802d02810b9e1418f1f1e6a117c79742838caa42d423090d8828338d46728aad0281071e0e380b721f6003426682790a9a10b49149285223213540a9818f02061cb415c8087883a3c54852908f1d4242542318086845b2b646ba82e91c7d071e05b90fb001a133413c854d085a003c2a781a909aa01741e782d901e6260c0ec822d090d06e671f8d7524de2b620a0c27f215902de0e280b700ba4db41b981a909ae1354266815305b2260c0dc81410d1a2ca424192130506)) (q (ReplayFast.packedGroup 6 0x110a115c0a50c8211fc09d80710b620174115426d89aa0e12115ccff043b2d7c5b389ed16b21f2c36f41d5810e1cba088c4c10bfd0296052848105c5029689b82d9014a122c081813b045632c40ea8777043a0f2c038853b040633dc11487250dce07243a991cd0dd2044413e82d504da171c67f86728b8f15f4481426d827632c410e83cb0eee1c9437381c900e214ec101822905aa075467b827d0b8e168413645c7827632c410e83cb0eee0754038827d0a76080c114869f19ee267c2be826d99fe2d72115c4ab0149087609d807104124b6439641d5827601c41e685b10d16480c10441c980e214ec65981c88313197456e8f8308b23e020b7c5210a3e3122052c48b00e202940b7411188a2062410140a589160f3401080a509a60e12052c13b00e214ec0528111040618241718021180a308c60d8a610c061c4a088c11f05c50296038853b03aa080c052821d0b7608ac2f981b502220b8a115c03f0232252a10ec0710a76075410180a5079a0f2c09d87770a5a1be40ee84d9099e087413b91b11d5617cc4918daf0d9a1b0c2db872519661ba40c489110a3221b4411889112f21e2c80841d589a6075210ec1d7129a1c643a541d5827618240fb80710df207742dd852d1e12418c7b6907f0066351442340a5827601c43bb8753014a4d94392413b83aa0f34914813a83933684101413b80e2087431d81d50e46072413692b90962122c052853b18d612cc9508111027508760e4863b0a764e144d981d50eee18ac38d858304564ce449d84d5079a0f2c67b8bcf04fa1c8c1d8826d0bc201c416c82c10caa087467f8627010a28f20eac63b00e2082408f848b039301c429d85c7040a0724115822904121ebc240847f04da4ae425881d518d5171e240847f04da01c43bb83cb079a1c6c2e3822b179e0b7c379c72f1bce186c5ba80e88b8f120429d8203270a4dbc98280a505be1cbc4bd84c1117109b6038853b0eee17448738203040a4e146be80b122f60f2c1e68bd30e36202c23f848108ea245c98280a5046a1d7426a872719f9081e6c2914a80e305ac0ab8071095e129c69a86f304da1ddc2e38cb10e4a1d4c37391cd040e3ca40fa83b1095a13540b484c90a764cf469e8b7b08fe120411a8017031a1c544af81431b6620ca2e3c071095e129c69a86f304da081c79481f5095a1354264853b0b8e433469e847f09024d2445980170ba222c45dc8f0b0e4f0d9c38ac8d705bd081e29d872d1312081a379cd5303fe1cb233ec20703961c521e9ca610e4e3012038c6f300e21d6c0f0c02121f101c6038863b0eb501c63ad84d3264e078403881ff20ad07860b584af1142050c3bb83b107a61ca43a986eb153e4384408407182d61d6c258826d0f264ce4269932700e244fc0f08ddf01d20da20f0c4ad0286078c46c8c23180a30740f08a6080e309b43ad84d3264e12b40a184c9267219f446c842d084e03a400b8071090211dc7fd48d9a36217ca33ec1e30cf91d6e269875a90672ea45238b8903c22eba3adc4ad028633441d881ff0522132426a8bb1175220cc52344ef81120b8a1e9c7550eb60f4c54984ee918717cc5cc48a182d61e3233ecc2302f2298433e8c04806b00d498c8d48908f4d4c8a54833971205d43b5899c903f327c101481196b2132426984d516c22d9c2548a3c8ffb1c2c76547cb93da2d6c0418af28f831dac47b47bfa00a1c0c5a587bd83da02323ddc02106f518a6287850b17910e8e1d1813c8be31dd42bd87170be218a44d78f5e891318d476344878912121a046c08d144213544b446f18ec61bc448747898ed2372c923887b042a483a046c08d12d11e16324812910211d0e95a86f1842a490a364c2410d3234ba046c08d13aa2a6c2648aa302ea2a0c54e92a30d921ee455387a50b361bc2046ca9b04821324551805d154e2a0c04688130f6e2a743a0c1752189188e30186228de311fc5504695847e02043b59371243118863b686010e82371a2ebc5e30c4116d62e88f488a97008402e8baf148e2ea448c8bac8a873e642eb42af8b8a0aba27ec4fd1826090453a44fd84921eea27cc68d0b9113be3a3891c89d715e44d885b4873b167c6d2439b8eba0d644b04399861a35e203ac4c300e90bc66cf82bf80ba43e214fc1bb2361094631a8b128127004400c809283ab245c2c0848b0bf64ce45498cb70d2a11f20e9c0811259058e31d822f091617ec99c83d302c506a60d4816f03520f340e9811505b20cac0108383023e0c5c18089930de24d9c0e781cb1a2e01743be80210706040c92e835d16f619ca0e9c1a905b20cac0108383023e0c5c24083cd0602040c9b391830ce64d9c8c181cf05820c04010805d0206150c0e98de11bb22e720e9c62709fa2bf40428a46835306a439681d52352074c092811f00ba1df40108383090e0a7c26d86b10316336c14885d504a10ace26184da83ab06a41a381d300420e0c1ab8359068e0bc4980805d0efa121c07a9291024a08d4335875d0bb63b720e9c1a90e5a06a408f80210706120402e81d323520c6415982bf1bb23f340ea42bfa33207566ba8ca91c7e06040ea841c8567152c4b28f7d215240d478b826ba122228485141d38352047c0108383068e4c04178826b03a6401485390a526be4282135c54b200a2bea0e9c021201a09ac41980850e06287c0e3c4651d91) (ReplayFast.packedGroup 6 0x1c1c23484a3218d08ce89688570fba21ca01ac571006906be16d81ae831b0b6c0c641d581fe0752077c23301dd01a616d806886371ddc2e442f3940214b429b42b58c2a0ad207ec05d01f90ba6124852d1456008475c42cb89ae3b7a158c3350635088e02e80fd222247642fb413d89921a5a089c237047208ec4e640fd82260b64355802101fa0e141c182cb059e0fa426d818b1ef21972089c2d90d56008407e83830ba63b1c78182230bf60b3c07983e904aa1ddc24091130e96044c0c58e030cb5044e07383b881fb03f424085d31d8e4ce478182230226109c1744113899203f61a084b11b3e3c0c35582d9059603cc1f487e90042099426d8e410e96048c09284870ce204f408980fd0562056417943418d560b6416580210682390426d82d905960d041b48e410ba63b1c99c8f030446120421782e982460ba21a0cf030d56088c01083410902444c3a581e314622cf458e8da316750d066cf82230fd20d04089c2d90d5612c42e98ec726723c0c11185fb059e0fa46d08bb90d66131426081130be640221a0c34120522c42355c22309a60832111c5fb05b20b2c16783e90ff61fa4091883326de202c00791bb0446207c38d86ab0db21efa355c2d90596048c419880b001e46ec2e98ec72001088e16c88331016003c8dd81230596088c2dd90008447211c16c87fb106617840108a2b07d20b3c1658f2910c6088c405800f2376007400b81230bf61fa41328383070a16ec802871b065a0c5c5dc8ca31bb21aac781929c90c700848d982b30cb9211e16c88331016003c8dd936f0ba6048c2fd82cb07d21fec01082550cb63b1c5a590010e060e0c1c2835f14b21ef480248338fd20b641f482cf059617ec09186eb103e00844198383070a0f240df8f1c90670b643f483e9059e0b2c2fd81230dd6207c2dd8d9f2001207e2e982650da62eac8008585159920468328efd1e0e079c7b547fb849a17ec3fd92ad24a60f2c79847fb902203cc01085fb2616014c12685d30ff61c6c6d082350316136c1678d32902317ec0798021261609342e987fb1b420f2c11a880b0c9613141678bb88ff709342e9811f256d1fa62c08c7a832709041df8faf03251f9612588fe83a7074c83747718ee21da43b58c088ee330f43b88c0a833b092c0ce45538fca3e720d5cc33183a178c61a403588ba028488181ab0b86117401a85070aa500fe01f93408fcb1d447b847cb80d644f23ccc03f27491e4e08f938c8ea702c4024915e8e9718ec2fd811f19de18c6029848e89df19fc67542dd84520884101408781d2379c95d808682c70b6c9d380ad01562a2c00b84af095a058c16e853b19fa02bc16d894f06b602ac39342dda74e011c9d282dd01b60b6c05680ab151607e44a7848f090e0acc81d41639e0a036c16d93a7008e4e9425784ad03f2253c0b1872d12220ffe38a8bb285bb132c16d81c5008e0ffc3208d8f09de005c6ad8bf505b913be97a82dc87ff134c1ff84d7119631bc81f81f924e607cc16d8069095e12b439481c5008e16343c9863111de26fc27787530bbe23e43a544ef838a02bc013897509dd18c646584d7207e31bc0fc9273008e18c41c582d88c63232c3c984ad095e1ca42c684a709ae40fc63781f903e6134c16d81c5008e08d4318887d097118c60fc81c505b618c42478487118211f23c9c4d7207e07e40f984cb05b607140238bf5001203a468980af01561d6e16a82d88ea7071447789bf08fa177c3a5c8e11b1d1ca606d816b04ed0da60c383688e4f324c17147159cb2416c82a870720b11a7e01b88628d1707ac339c03b029a46ac8a545f18b0217c44a8465f80420e1232ec05d0cd6049432dc5d301660af232ac5730cdd0e8e32d83a28ca717444d643d786020f5c48d464b980202ca318c94f015e0d5c32f462787624cb22ffc08504821dbc15145af803a003c15889768aff15fc48143ef87de404a2a3c57b26890fbe02e88c520490f760f3808c873b3eb400b839c834b06948a143bda0a60ef42dd864120a50ef682986d9205d0cf60ee8cee835f06bc19e43a581623eb219ec021182d09b60f4808c84630824046422b8afe167c2a341a5834a023a066c09f0fca1e6444792ff019a0ef419e421d81723aa20e4c1fd126e2f5a0c6cef903fe06b40d08af48277113c83840e18112123a065d1b10111029620583f280f30e14070838280a7134c02940718cee4664044405385b204ec3fd80a500ba014c48f822b0fd212ac308847f027601c429d87770c8201e4341820524e223f411483a505aa4664065821d07ba2e62065c1890122032c187821c80f3029411584ab00a6017448f807905a209b40444079814a08ac38c83ef00a6017448f89170a7601c431384ab0c220fa45eb863109aa06346f983670111014e11584ab00e201e4942805309aa46c203cc22b00e2082432580a5038a14ec47f847f0406460c255813b0c12072c1148719076218443bb83e90ca62f7c03c82d50502466443b829300d616bc11885f3195a2fba03cc071041217fc05281c508fe14ec0e482cb0aae132426a8427236201e2313c1c50022006464f88fe8bff04ec3bb85c78dd638da221cf3f041108ae052861100ba04ec038853b0eee16c4396872507961b94221822b05fa33dc40f444382761ddc39286e50dd216c403891a921f60044635427d9bda))) (q (q (ReplayFast.packedGroup 6 0x53602892288297014413b412984960dea089c7070a81033e4e98ccc815b044c4eb89c6814715dc01e82710fb62094464408b8ede022a011c0230032055447f407d87a60514563405f87fa04ac5f64057a23201463a880a3015a015c02882ef005a0c0402f807d0ada1c2419e8784813701740108a3680fb017c2c5805f009202b4051826100a20ccc0f280cf00fa026c09483990ff21ec4354412980be028c02b8261070e0e240d2902680fb02b4028805705de00b4051812904be0984180814d0322016403e918d12da0e641a583890b0a408c8778ffc80fb00b43d5881d029601f44b7419187ee04a412f877f0f0e1eac45387f7038105361fb805b086225fa067c051015a028c02f814d07324634130805705de0c04067414d80ae028c13083870712069480f40cf809200b409487ab029a0774178901f24120afa02fc0a3015a015c028829f04c20ccc18091a903ca033c85a8f3503ce04a4482867300be38fc13f8d67204d033e02b80ad0e12098419991a903ca028c028832b06620c040c8870902523c7c0678e1d0a4902b610d805700a20bbc130832b06320ccc198872d03be012468580d901b602b42228fd7040a14ec316906f00fe083210dc11f0666015c028832b0662077e1a78230819f117c345405780ae0cac1998751214d015e067832b00ae0cc405f8230819f0c04195805101460bbc02b91a904c210240ef80cf03d24232067c649005a04a423188c9093609cc339881d10461bfc8c6889712da0e64974821b07ee01f406783372551077e8d4805701460984028832b04d5015e195826100ae4294195826100ae45b478b405786020cac02880a303be46a4177822b22da332c7878f110862015a0efd1a90146192402882ef005a0cac18081df0756428210dc649005a0eac6de80578c9200b411a896f22921bfc37d80571039077e195908e813b00ec1fb86490252118c24d88c904e619cc37f86fb103a208c11b81df231a225c4b6839925d205cc92a869b100e202440287ff043622241a9809d0b820a32177c2ef06560e4414f91a91d360ccc752805100760c04051864907563a7a0d4c05d0b7606a21c8c29f0666014405182ef072209841f38301025246a41f043e7a3520c04324856d0e122bc401d8525121a064432a81dd1c5e22b402488251c8e482473b439185de46a402880a302520a7c130832b06660cc418083e107ce0e4411843e783ba0bc471543e19d623b34577856f0d150bbe8d480a3053e0984028832b06663b4c7518eaf05de39f41f087fd0a490bbe1998261053e3b4c02891a91d5e028c1958ea306020e2402f83991c761fe402487b10faa077417792091d810f860ee81e705e238ea1c8c7090ada028c14f8051060245b42b442f18092289a0c8c03303ce1e12051c7510145049e01081a907ce0e0a051c319065640cc180831900a2098414f8333077a41348288e870e1607ac2b6802d15aa412c251903d01460eac22f8673086219149b18127208a13747b940a388be386441188971042223c178405792d624ac11b918d0732070c4b6812904be00ec1fb819107220f8402b80a30efd06460c888068b0b0e1c0d245698a4a1e140168eac8a6f428486d870921b1149e29381eb03d23c52293cdc32141131632491fc8923091434d838e87c30f8445f80ce881315b42b99090869f07ac0f38f3285e31c242b6852682f7126c2a4817a80bf079c01981290c920e2402f814c857f243417790ae838315cc09486490381098615f91bb001a09842c282f123520ccc19890f9004217e42e885cf267217ec65b82db0cd616a43ae88870eee121c26d8f7f236508d61a78408844728944ec41898ba231d2028c18900a20cc43a88f9a80a30cac900833104120cc418c832b0ea20a7c2c2920123760034007801100a20bc411a90f904462de47bd423585b632a487c863b024a04546898fad044619ac2d58dbb046a17ec10481db0b72325a0d2cc8122d5062619983310aa60c040d28709092213140c4849b8ada19bc8f988c883130cc418c81891db20ccc2a981a50936243476b449b8632126c1958568898b13148d4849b034a0ccc198855306560c6429b8569961a4edc7944537921a3d42262c331063246a47ab449183120ccc1988553034a1c242b683190a9219243238ed909223d6c2f68893104a23242518f568937062419983310aa60694384856d0bc20c648d48bcd0936152432485ed1db23d647ab8893006e2094723449b866217840c491a9179a0ccc2a981a50e1215b4180866f115a22a4412888f0bda170c77088c91f01062619583330ea60cc40d2858b0bc21cb42a9870903122eca234c06d2279037e1fc80de834b0cac19887511ef5045e08b81a48877142c046442f89a6121a20fc5691106256c39543fb86d2119419a82ab21810da61b491a91ddd0da61b484ad1dc50fa6001827486d312ac79b887306d2128c79543698fb2225c18a864711aa3cba19ac3690ae2096419a845d08aa11642e183fb21623cbc02584ad094612ac7218f9721a6436c01c88730466191c3e9843b0f9e21343bf849b00aa12d420f86bd21810ee663b814886d30cd422a8459216246a47f642ef862604a432482ee866b0cd4793846521950d06319848e866b389c19a84ad1f1d0cd619a91a91fc10cd667790cb03ba0cd425590d0866b) (ReplayFast.packedGroup 6 0x1c24021848919d2337422f8cbd08ba00ec9d1449f893e047c021862a893f010c24f84fa8b6736d469642078ae6081a24fc031093d14a622f939a89f7047c66744f7886210848a9896e893f047c22ec7090ae6010c2448ce919ba081e22f82072735085e652845f195d06ae39588371c8d06560f4813f90e60c544cd40438e1204fc2b68195006e118c8d1914b104621b43c28e07032a1c2409f80370ada118c8a5882310da1e1441387dd103a20a4883877f1bf2010c8a7855d06020c2c6de8d8911b625f41c392ff1ae1010e0048deb1a7610843cd8ca5008635720cac49f0946117409f8709032a37dc9d0885110d61e146fc4195893e04fc384851f0a42147415591a90f0e1cf40ca81ab189611947038d3b04664eaa0d5c48709f646a40d593a110ae21443ee886b0f0a12b469d88731a1d06ae2658de90f3635641318e0b0afa168429486ed0b6618bc27b41958992122418d91a9027e1c24291851f0422085c10c85210356310c6308c2908ca178c62f8e071a76017426a8233142a065453d41aba3520aac05f852109f611fc24081ab0f661cfc5078a190bc6285a39fc73f0422086439a85210f7e313c62687070f52381c69d939d22051efe0618ae70bc62b923d9d0e7049e4e0a39ec51f0a422eec15584c90e791e1e417885310da4e843c28e068e7b0c948d4851f0a3a314461b8bf708ca132c63484cd14fa1cf46f58787106220bc3ee885322064e8469b47878e6a1e6c88e449f827e1c2424f8dd32742214443587851bad127e22e8dcd027e122438485211bae1c1c232939b10da22449a68d6d0f462c3418d849f189d1176384813f08ba148c220883b10da4e6c3c38dd68f47147c290851d276a312a3c3c45d0a46110441d886d2736214c9d087868f37148c2908e4a88530284291851f085104fe244879b1bc612b468d80331c2a07a409f442988b64e3c380413f891212b468d87092352128c6a38e0f062a33849d04009897e11c421489db027e14ec004479b8e1212243cd8e0f2742214c41191231c291e6e2448e1509121c2428f851d22461184411886d0a2607a42538d1a8f0b11949cd462b824631f2244c7090e961e1431584888e03147c28e845b27251226244825119c5122624482511bf912263cd8ddd0c6a15e42448cb70b9e1c041938d988f3715cc3bf462b8e121e143cd862b23521e8c6a0863509121c042e782728f470c54439863b0fb2225c3e991090b0626b42fd8c7b0df2150435a87011bfa172c6bb479b8b0610541288d148f0f128c70347858ba21d2c38484890312160c31d85fb0df2338c6ee8e110a3e147489184611e891dfe22b879b272d08de25f82368ebb147c28e84530a211d062fd873f0a3e084410c87350a3a014c95c8c67229a286a36acfad08e202d405c86d5090d1cc6414881d258d010e02187ca87b715bc1ed44218a46148402d843108411cae22a93988e1338943a88db0832319040c844eb8dba2e42239c36706be02220cac081057e1e8c0ca43ef8a42303c28e84c918250cde04f80a107dd087631a81230af2174498f848b091e11d42398777043a13ac45986e9066d1bfe0d380888df70c9c7c346f3801210a20cdc081047e21e443d87b70f4a066c10a82be871f09141c744bd848205d43a087b50f6e21644098731097917de18c86e90bed0d5e1ab811a8ddf0fdc23445f18e46007c2f846d58a7606d2369c2d305bd1b06360872c877b361c369855306120ef2369c30b120d0b6e2b882da8d83418439242db8ada3f0a11dc08d047608e44f841a985b606a220fc2db083d19c616d86708d770b6c7e844ef85b613ba325c2db0c9517c616d85f083930b6c0e4421d85b60872059c2db0165044616d81108d670b6c6b746ab85b61bca2a1c2db0a8513ae16d84ea87370b6c1cd44c785b6131a1d1c2db07451aa616d88fa83730b6c0dc461385b6184a078c2db01e11a7616d8c708d370b6c3e8469785b62c0a209c2db08251a2e16d8f0a8d0b0b6c54f467385b633aa337c2db1351197616d8abe8cb70b6c7d9465585b63652324c2db16f504e616d81388c5b0b6c5ab43ed85b60fb2303c2db17ad16b616d85ac8bab0b6c2ea45f785b62ed22e9c2db1569170616d8b528b570b6c74245a985b62f522cec2db1771161616d86c0836b0b6c0da457785b61a722b4c2db1d790b2e16d82ca8a4b0b6c73841a785b6069a1bfc2db06fd126e16d8cb888d30b6c68e444585b6314a20dc2db1755102616d89c487ef0b6c4ba43e785b623b21f0c2db12f5046e16d811a87a70b6c49c400985b600221ccc2db0d090e4616d895a87130b6c3fa435385b6254a1a7c2db129d0d1e16d894c86870b6c4a5433d85b6336a19bc2db0b390cce16d88ba86630b6c4a0432b85b6231a193c2db0da904ce16d813286330b6c3ae431385b634320bcc1791846301420d8a6085e32c045838aff113a2c22177d1b11bda3a5215fc23f24950a3e14a82d8851b0a3c1d38d3f04ff02343e2860684e70b6c369426b8dde4a02130d21b2422315212fc6bb182508de2388326846b121c1a0847c84370114234417b8626118c384817a83cf0d1c028834283bf369c59c41c18c8215fa0d2cf7b0ea23d8a0c8c57d25f105565238b99010a2bf208bc2db022d05261288f7a818b03145ad400783d20c543d9879f0fba001c0a4807f0c7d)) (q (ReplayFast.packedGroup 6 0x4642528e0a823306c46a08119006200149c88853104625e466b84531c3e0e946fe41198362010c08c81ad03ae322c0dd84af190625e440e884d2722129465041d7822e00120d6c003000a32540d68d9c8377000c64d8ca5000a085c22983a5193906ae2578d0482df12946f441198006001402181bb0956372408c816f035506ee02184ab1931015e38680568363010c4938004835b046401f41ab80da48f2037c02f054209c2001c043094a01bc06b8003000a010c28f851d1ba610c47058ca10012349c08c8e0f1ab21e6c417882d10da20e43958df70ece0774703845f0a2501be00180d700de374c0028043035637dc0d881ad124e34da0d8c005023e02fc7078cef0c761d020d6c4550e5620dc69541ab800601bc00280b10356450c65041ab8006035c0378dd3000a1d4c69b8731084106363668cfa80df1294021400381ae000c02181f900064e4442787830f3635540378ddc82df06ec6cc406f9a4e010a001c003103a20a4426939102dd000e28f852100de4e4424c8003035a34540048d1b19ae343a037c84f0f0601bc0b7c79b008605bc0c68d27095e33d20c6c0051a2a06c46b0416f884206b4641406f909e1e0c3cd8421008601bc6558d27191d01be01d884f0f061e6c002806f17d63582037c79b000a2fac0048d6519ae089a004c219008500160d5816f0456010c28f851d043a1184002806f03d2144c434886d109a208c9c888c900121b546f886cd031900260d58df50012383a037c06f035606b468284711a2a13240eb400582de08ac0d581ad0086001468a86cd031a346c4648211103900160b7822b08c2148c28f85210a3a07a4289886910e221b4414879f1046225429e8423000a498a10ec1ab045605bc11982371bd6384411381c51052087440e88c91c2908de03781ab08e213242de4233835a343c0d5822b02de010c65284a51c0e4e4442788530f06208c21088c91bd638441ce8e14844f010c3cd8d271ab90846414879b1a4e33d20d5c34f035a05bc02181ab094a08da0d5c34f035a05bc115803700864e5c41d886d035608cc10882198d9a18d42f88438842305bc0d68e110e023452037c51f0a3a01bc61b822b02de314423082110a3e1474291806f18c611c4115851f0a3a14846328deb0862329426691b08423147c28e83b900df01bc0b7821100ba14741f7406f8a4614741998c450a3a0ccc62a821115b6010c03787a309e6325c1f6918b043101be28e833304222b6c021844708e216d410c92c10a42147462589a100861e8c344911b044e01ba199c043069e16d419943ef99ce2eb210cc1ad02de346c0f48e148423121c0d6851f0422086439a851d0412345c1d8840f066631440e78fb10d7629d450883ef07e2205c3d382bf1841103e0d682090086147c28e85810e4617f479085d1244e0ee6628834f845605bc22b84611bf10cce115816f08c6118470a42378a3e14746fc8d09272a37da115c043095608aa119cd1b1c0210a470a422b9bba19042dd80430d9e3662103c6410a8e010a0fcc4af1a0507060e78604835b12bc02141a1a172010a0b7c04302de12bc65d416f808605bc40e884d2722129466c416f81ae333c01d8cdd19ae33a40b78cd3008616040c4418d8ba217c49e1416f99ba010c06b8ccf007606ac67485810c7631ec66185cb107621b453f875c81af12ac02140578a3e147401d856f08be3d32021c043031a015c06b84a319b1035e021818d01ae32ec38481a102de32fa0d0d1a900ad063602b91ff2352128c0c68e0b0e1205bc6a0418d80ae035c8ff8d1482df147c11940d7895a015a034c0d7034206b41a7405780d2127c244870903f200c422e8057031a081c9d48e0108a605ba0c6c1f900d200c422e849f00ae011c2448e1503564e946fc416f8e1215cc8a5882310da122428f851d040e14446d6870b031a371202bc1f900d200c4384833300ae13dc884884d0a2a4e8422e84890e12148c28f81c1040e383c11b84bf1c02114c2e5843d02de35ec2df93ac8383122470a8e07035608dc6fc405783f201a4018845d0e1215cc03d849f09121eac3e9881d2296103c21883b909f6145402b8e151c2206ac0e0822b0a5237e202bc06903f200c403d849f09121c2410384531c3e015c70081c10a530224663451589121c246f582071be913ee24487091a76081c6a343b9862a18fc04283b8866712243848d0f040e346a0fcc49f00861224384851f0a3a333c6f18dd70e0e07e4434833283f3010c66787090912378c6eb8707093e147c28e81f9066731dc28a41f98e1212246f18dd703f237340218ccf00d2127c438886f0fba22b41998729033e07fc2d943338e1221349d08dd3105212246f18dd703f237340348d03066608dc6e443338a46148402d84231bba163c2a288d50cd20c5435a927d1a5901a624f804309121c240348ccf1bc6375c64c81f90f3237320fcc4590ca101a627d849f038a12240348e15194a14a468787291a7600f40d58df90162067c0f981f902ae0cca294c4891c2a127c01d81ab0f3237e2034c4890e1201a401d8207195e1224384803b040e25c470f406989f6127c03484890e12387c315803d040d01a624f84fb00d245b424487091a8e33c4645852924fe358c434806d1a4220a43cd8d3080d31224384803d040e346c0348cae8c5734543948d4089f7) (ReplayFast.packedGroup 6 0x3f8493c8f8e830746a479b85e1134e105c793812d8e0e191c2e184df0f5a20ec884889710a621b44468669093a125c28885170bca1a64096823d250505de7978fed21b605dc8a7910310e60c2c5a5907f230e3d720bbc7d3221211048654113882e12ac8d484a3095a064408941478cee121a09fc41703220fea09dd31d0a9a355a089cfe907f63cac7ca90d3032a435a047d0dd02063e6a037c6550539018e51c8a370bc628c2019c123123e00cc9758f088067128c09192eb136600d403191a9263a161c01e80331f8211947de40339366421498e854f08ca00cc83c4063a64a018c01e803502464bac8d4931d0a9e01bc7df80338c8e04ac2b68033062a21cc6798ced0fa61f6c3eb818f03d24424426879d111e023c4798aaf09ba04ea037c0bf132e04fc7dd4063a5d626cc842403d807a3a649759086807b00f48d48fc2807b00d40169083210e47fc78681e9007a41dc22d8d4f0f2e442442684a320fa04ac172403d894641f4095803d210647fc78681e90afa09a40168641120645c4801931b211201bc16d84370fb6388c3d88081028d00f68ff9347211210dc5cc40359eda018c7b280350c8200f4548859f1ece10c469c8e44807b00d41168f6f007a3b6c0318f65006e3dac1ed88232232225c1808cfb0d6a1b34089855280c746a401acf6b007a3b6c01a8f6508c23cf41168f6f1eda33ec3668182806b00d43208f6c806b3db41168f6f1e7a00f476d8f6b046e00d47b482ab1ece0fe488187d30fbe15c412c857d120620ac7a5801102ee166403182c104763d3c9998b0d0946222a11dc34b220e171497f87cf070e0bac32282ff1ea508de7b686410afa240c9758c3a81332044118403d8e9600f203ec82512f100f601e818d1ed900f611b8f6504763cf401e8f6b1ede117c2a9870700fa208c4108897111e1e2c7a780990a821ad467d8f6c847745b47b64237a3fe3db2119c0b10096457a0c1c183196908b61288f6c83f31c7418c406f8ae201ba04cc91b077a0c0404c41839eca154c79e857512360ef423181831e9e0e4c7948f69119202842e188210d3e223c0ee85ed0df20f5a0c1cf6508c63cf42a98575123617141d683010df201043c081dd101902661c98cb3015e3bdc2af81f905fa376c32e80110306046c04c4031806e00c401e8e2c845740e472f4227849a49cc00f82bb0cfa082210ec3cd0c764cb2108c8e704e501a609185f280870c442ba86472766137c45388af109a1f741f4849c807f4a442178cfa8013134c02182770c76084402e803f0432374436386d90ef2071426b848706821d2416c872f001201a210cc04b274a036426980ab0469084602e803f0ef21904108804b09560364269820b0db50846320805d123e00fc2698152808719043438211007e1de402e81c505ea134c24384d70e92025c48b80d90086012c044421189a61de402e80db122e00fc0e2848706821d2416c80d902ce1cbc02586d10d8e106c7aa8648807f00fc02e8162807f017448b84d3090e11e426580e900ba00fc3bc84c7085a15342ab92030422086439383a11965086604486d103ce09dc182880084231de41088d13063201741d4872705b208a411080ff0d66121a10bc633063108463a686a5098d082e3aa8749090d081e18b879083af019c23e406986321bb43244047808e01a481f41038072040a0c5c9290f2e353a09ccef11dca3ce486f8f2d020718fc3ed87b10fa6213418a8abb225a141c89840e1930e14344678a1c80fb15cc8a5407980f2038432b83231bb61c7c39187190762099c0918139023e049408a84b70f92165c35483cb06ca12940b7818b004201742b383e100fa3d8426d407d82e20e1c010805d0206120430584ab05224124014822d16b601f453040cb8d56122a03cc07903ae12ac070820702de0d8c06582e2840f18cc171407983ae1c8c0e48323079e195c6ed86d100f1075e39181c9064628a41e786890e4612ac07086570646376c38f871904ce13542438341091e05bc562869d0bbe0d8c23a86fe81c3195c19182fb260e35fc39180e107ca075a070c4ab0cfe195c19182fb260e00741e5820b1bb61c8c3328207047603844b18b8916de3ba45d8420785f604e609281150271038613386570d12185c0b7832321d612ac6ed871f0e3207242498b7f06fe14ec12b82cb034e21dc07041d781b607260e483cd07961c7c38c81d707360b8c32b82670fe1075e32b81c9079a0f2c17e8c9f03ad07e616682b683af07241e583290cae0f3417e80110032099c3f282f903061a240eb836305c6146c255808883af195c133816f06de22d436941c98d120b8c3ba85c703924cb498341c985c61dd42e383291382410c32b826724e2107c33f81d70cba092c1c281c883af0c740e4c28f06dd06ee23b842683631d2c39184af0411015e335805705b106b6212848683570b0435f88bc813b0dec14a866a8007000c04e41a18006442a0b7c71f0e320c6208cc695172103c6375884281af0fdc14e405781e20e0a021c9bf0b81002616c856106f500160fb81c88007000c06b859f040d000e02180d7000600148ff8dc9001237d408c8d3126ca06846db8d0500ae37aa08cc0031bd6000c021816f0006035c0048df5000a47fc6e4845f008625e440e884d272206aa06bc0031be2046406b8ddc8233010c2578e111a2a)))) (q (q (q (ReplayFast.packedGroup 6 0x2841c28a490eb23c8402b40a1a1be3db48358e95073e405c784907b1f7e028402d825d066e017a003c021094612ac8d484ad000a00bc06389b303d6136c25a832507063efc01e80351e1241fc74a800720f507ae243811509962482018c01d015e25da015c03103e2398c0158eea83af134c24740d581aa42820cac6c107b10646308860d0c1e24fc8cb418f8ee613ba0c5d29510f1060e3b181830486062c744932310f6227c2eb8b88831731cc0c2cb9300ba27c20c1c19b2599009e5b9921716d500960c2802711f21094012847c82ef178c3b0866703061ae430f873702ed060e333873b0e724d646ea417791361c420adc02100ba2c145168b09160e090c1354149853e415a036c06d03ad051e2cf8dde828b158c2aa85f8827f1c5c0fc413b898212fc259868d0b021df44ef413981860232097c01d0b5e0bf2096c2e909ce2b0a064c63b0ca501ce32085a10bde032409780730afe123414e85bb06c20d142698800819319042dd86411c2e01cc91782d30b420a7432785ef095e377c064836106960b041ef812f0d6a09cc48084a7025a04d608f8162825b12b41ca8139027604d4256812c827736bc0ad8b551d56466c808900f0fe6405209cc03103e23ed209ac1351f6a3eec7d382ed081904d613a93090fa640ac492905e825f19041809119120615ec2d08073053a0d842f783bd1bf6050c8708cfb02e2134c35b412d9b664d1c0f1411b83ea07ec2cb4113a306093c34191850401040e01d80391b51022e5308c23184a301460e808b02ea1a6436488130cca216c25d84b281f3345c8df40d18ee61722063ccfb0c8215f44818191107a003c90f85b705b209cc06380cb889e13b431b88d6818f134c8dc40a1862a00f2047cb67028a29aa02cc0d110fa181a02acb3d14621a5458e404b8dae1df2021c33521b100be08f891f19de00bc251823309e900be25584ad094633bc0ee92030ad615348d491ff0096010c02a802f00b23fb486d90d3136e3e5a02ccb4b1b7641fa02ac4ad00aa33ba021c4ad19de010c02ad0430096001408f82190cde0364127824b0416430a021d2030a9e45cc00284ab095a128c67780430aa246a48ff804b005e023c02a811f13720f4402c839719fd023e0179173078e32cc37b8059845e047c11a811f0992135429c841300b20c6431980cb05bd016611783670e4d01565b18b5d0a062da2021d2030a9e1ebc0258cb10e5a34d4029802f22e608bc23e8486805f15dc0fe866e800b12ac8d48005095a0644017804b0f5e480c2b58055043615346ef804321ba42947cd80591fde26ac736405980722b5486c4055805e1ebc00284a303224352017c00b0b0620f40068013005e3c8402a86390be9015626384c1073212c434d402f805e002c2c1883d001e46a425689b321be064425184ab00aa016404780a10aea4ecc56a88af0fba157477140a18aa63cdc09a84dd116639fa047c4ab235212b40c8800b136600bc02a805904120524047826d1e31023e0c891a90206415c80290ef01d213a426684cb0709016610480590b2a023202cc0590f7a3b5202cc1eb0119015610491a900aa3bb47e483dd1e85015685090db0aea3e5c0958ad71e5d00be0c884a321a600bc25181911e5500be256800b00aa02340f481ed005e069202ac4ad0412002c017c14708f218ec49089ad0bf61304390839080170644251800521aa002c2518005235212ac2568191005e03a409d8a1f21be04e40478f471cda3fdc7d0864704b6016402a812b07fa02840978660811f12b48d480050956002c017813b032203a450f808e805f06440028f35095646a400284a3001612b40c884b504363fcc86f84cd099203e415590cf0142116c26f81130aa600bc09581e909ea24a460f8a730f2e0204063411389be116c0508647092e214441c843f08ce121a07cce551da60c540958647133225ca003c6470256001c6c5405585563f8a017cf3904da154a005c00503224362002c21b235212ac25184ad0226012c901854d1bbe0014005802f0aa63fc415581471fca119c22c84df0f5a20ec436804316e23f3a017c005032246a47f682ab0226480c2a68ddf0096010c2518113000a002c901856b095a46a420b814708ce00bc7338f4113563f1a021cdb907ce046c21580d901b603e4303400ba40615ac02591a909563fac7f387070556051c7ee846708b2047c6c18fa323d644244469114800b044c901854d0096002c6dc8004805f116409640059bbe001408d80da801712ac25184ad0322044c0a3846705561784396802f02ee010c66f81e70016062a017c4ab094612b40c88113028e119c1558055005e41e202ac5e10e5a01540c1908280ab46a41a4891b00170aac0058707066a2fa2021c4ab094612b40c881132406051c23382ab0ad646a40bb818b001601540d293b3008622bc72687dd233d015601c8ad50206461c802400b8556154c86880390256096402585c309be1eb441d8853093212d435e8055001602a409f8a792035062e86d81838c8e428446988af0fba467c4398e5082ef434c017c02f0aa6432484f813f80720c3c660402f8e0e04fc0178ebb1c9e00e46a6402f827e1c1c0178d4d218d04fe18a83111eed044e089813f235212b486f819109560aac0a3846702ee060c0c78553025607a40c590d0831f105c2b68707025a) (ReplayFast.packedGroup 6 0x5348d88d23083612b426584d3010e034c20e80c50dd217ea069c1410dd60592062c0c521421b8c871830308c206ca04dc24d00ba03f402c866b05b203cc02b85fb2672014c6dd85970396073c4598487237207540d6822680b3026c3a7875500ae01742fd85a92061015e02c805d01fa00842fd87210e361674363805680b3173402c82d905a60b040698d8d070e01743a387550b5649ac30083b1029a00848d880fd0bc226b40ce814f170e2be4356886116961c0c7568ed105521f8c89140d380ba17ec9488053090d016602e81d101a617ec0a2810f00b20f343dd41d18f5e01743a387550b5636340fd81d103b20b641698ab90f7607e4272832d150e2c5c25941fb9b1a1d3c07e80211d4e0ebc272835706f5022e27284db1ad6022c57541e383c2129c12893390bf63eac0fd84d50992014c691892f085a0bbc2408e6f03c6230a0fdc2511f561d2c4da899281e318c4008c67f038a190431d915b04361cb41d886e90b6247343b980f1001218cc02982d9002207ec0a1815f0d0a0bcc1bd8221052a46841b882a71e5205c42568291148e3ffc0cb885d0f6a30449558bfa844319fc4d184ad0b1907ee008863b0cfe07ec320915b043648b437285b10012014c22184d70479004631d867f0e5a19048ad821b0dd218cc42a801083f719fc320863b22b6086c916872d0dca1ba42d8877301e218cc0298221049607ec11d823d002346a452a8011031d08f613e880084770d4c540801d1f321c9a10ec22924c908167d283d484033a1c218904483ff09046928d1e82fb302c1e18ad08143176c0be408b8dd20494037866a80f300843a6874500f2340404584c1068e120426d408b824601e402e8755011613248dc80c902a5022e08a812500f200843a6874509b6120404580a11496165c0fac3670ddd028601084db090201e43a5805d0142078c5ce40a180f203f43a584ab094612b48d480a0811701e407e81150eaa1d6a03cd1cd24e21a3425584af00ba15a4344807900421d343a281f50992014c2408123023e0d1c2f98db3011602320fac02109b61304034858917a22e320f9c3691e6906761008a51033a2efc56984d3179648745c941e78a1e084a0cecb930992484c5e241879e6202c4299417780ba49b2090c46b07e61cec1a64063833a018c029820c81374a44243406380c6026c585406380c60b8c585806315f611fc26484d316121d7c26a81211392278c4f389e904823adc20c885f18fe206438583f082431354516847f0992134c584875f047e02040908b1f167e1f0c3858e60824313242698b091f6e1a545904063833a018c27f81cf02ee04845a4417780c6026e2848b0480c7008402e84d31612018c5a68a391b462caa031c19d0a06134c584802100ba018c5a18a351b462c8a031c4d31612008402e84c9039e04840bb81871466018c34c85a50135061e3af823b03ce204c40a8b41116e227c2f192c282ef048402e85bb049a2c9c0bb816b040617ec05f818682ef2c240bb8b0e824309341d8820502d604820f3c699048212a4170814307621a0a0cec43b160a0416082848100ba2bec26484d305e1061e08f81f482630cb40d4410585c604c44f18b1b151213542648a2f1642041423f8b1e826304c426a8a2c826313242698b09026248744f4413189a62c2434a8afa81b30e9c197831a802b0cac37580650c1a0052055c3cf01560f62058c16302d607fc0f9822707ce061c3dd401b86e60de426a8021016203644fc89fb003627ba06cd213178e12445b940b193e22dac2758b9481574734032404984ee381410e92010b1618cc02e804901b202ac05881c51c0a245c4748d8304ee0144394892722d60b64393854d0f260a740a88131047a079c4a1824f12221c547c28d81033a3a2c509423d84ee014402e891722d6153402480d90156360c393829d0f2602c4320831f122244fc6f288c283930cb419784b28047004401140df84b6037a088c74d022100c60078030836f0f2c0db40d18cfe03420ddc5a3037501e603c8c84836306c40e4423b848247a211bc3b1050508d600f8758837308a40dc4233a2721122116c1cf0d2d04463a2811084371dcc4ab42198c321bf20a8c26302a107860f091b084031354100420b806a3efc18a90868403008424741f980420e0a0facf3506d20b9a0f8c2cf057a1b9c18c41eba34219e20dbd2a700ba0724387419d833a29749098a74833b01744e88a5d048a06dc53b8a311a3e205c3d3819c836f017423f8a6f14ba27440728a6114623ffc2cd92190f421ccc420846f0832133c538419d94c2166c23f8a6e81c301fc36f403d807a0174936803d00ba031c26a8fff1d2900f6319800500ba004c003803d25d6011441e8097227a153c0db806720fe0d0c2438643080201b40f5869321ce23d4070838f04bd00f68d484ab095a128c02e861d000e031c83f819d1ffe00f474b8e91045620fa0ced1a9018e12ac256802f000e0674268872d069214bc82b41eba63a2634243863d0a9e161c6e7806c8027031c00391a9005e12b425584d3137e4da4268891b069208245f48a970a6d001e31d8583107a004c007800d000a3c0c003848f091614e40f58de70e5e186c2e8844f277e1ba418941eb85be001e0108f030b0620f4009800f094612ac8d484ad000a00bc06389b3000e120429c84d31806)) (q (ReplayFast.packedGroup 6 0x1ba41ba80510ee61394340800500ba0cb40e48673003a00643f7866b052e03cc09283d2800f0f344e14005800e0164010800500ae07e2002c005002701641064005800e1b5c09184ab095a0014017801f00b2121c8d480c70042004c1bd8125252206e420d833d26ce034c1ad81952009004e0038375000e001402c84870042017409282d925221cbc0dc841b0c5a0cf4009866b0176032a009c3f701ae153441e84cb1fbd001e02c80750042001c06384db002600bc784907f08ca421203ac123018e016401084cb1d2a056c038c92d010a0eda003c4ab000d016616c805900e2441463c809c80e301648d48123023e00840388cfb0192055474a4071823e01648d484810042133c0648a4717122e9c57e8b991752106425e405980e2048c240805d00b219ac07e911300ea134c67d9001010e2bf203ac071023e017402c866b01fa022c24088c509a6132403a8b9d095a0b9a02cc021023e048c02e819d0502025424091990116026400f88c5016a0a444988059170e2e6c5228077174902d604c808b095a027626980748133008408f805d033a0a0404a808b01320274063908503e611940d6409d823e008402e819d0502032404a4099800e0322045c11f00ba06740388021031a022c07e85b50cd612ac14080e70129022e255848100e2047c091805d013219ac889818d0522022c33640998956008408f812300ba06741408095031a022c0644095948e2e2457e85ff1731022e01084af1be6082404682e702aa38ca03bc2410c4501c608f805d0eaa18043a3861500e216a4255808b00ee027402e819d00420a4452387131711022e2c48c792172026203bc6190c2a01c403b82c10d7e19e203bc12300ba1d5403885a9007e01dc6468afb095638fa03bc2d305821afc0108077200101c626981230c2a017403889ad196212b48d482d3007e01d48008c8d210901c603884d300ea132408f848100ba03245ce40758246008400f807480e3134c01f802100ba022c03885fb09ca078a038c021007e022c658811f00e236cc1ff408b8e9e1d5400f9105070a163415881aa810f018c02140778e9e1d1c3aa89550c2a19d41c2867b0d1e06aa03ac1a9070901c603884ad0762047c010805d033a36cc5238b890cc62ec2038c32d0cbd01663bb831b09024cf4392402b828605c41d8811f0246017401580c9003e441446287bb06b624c462d92bc8057008402e8a4709fa065c3db881304c2304c2028c14804b01c4015811f090e00ac94882d905821afc079807108e2016401280fd05aa01dc82e40258d7e093423880050266050c0b484a7004a0a442a5405980b200ac12682d901e604cc16086bf00ba057c0078017039602f40d981110b4e01d46ef836b0ab205ac097405985b20b0435f802b01e60934038815f003e02c40b4816b095a12e432f80590dae132c0dd80e9010e0c641d185db1c7a4adc05d81bc805701c42478633038a00ac238808b11d602d4080408b82be071c0b5807100b2007c2478643063200ac23884510baa357c257878d095a1d442c684a702ae07140da821f0252040c1b887271a32022a015c07102c6071c00f848f0c3a05ac3a88095095a1e34015815702d2105c0af81430522121c5238fff08f206643dc8835039e2eb457e8b5d1732060c50f85eb0865073e9d881ce838f01c40e3848e839f02f415c41c782c612b40ab8169038a025404493b11bfe0ae44758d5f017901c612781c700e23f643794071838e0b6416086bf049e02540af84cf0986165c46f838500e1071e0e581cd09920b6404382bd0aae3f64213407185b203cc07f807105c506ce1c588e90b2d000e186800280e701cc1b5418984de08943ec8897156504ae2318e1a819336cc12889b4809f07846d94007800e26cc017801f018e4dfc2518f09009e3a42003d1a90256001c00f80c91f7904ae06384ad003e00d41348005005e160c784906b0416421c02d8575094641ec0958189147641ca0d6c0c720fd03260178ee708ca116c7e080c91f71061e0e38ece82b31774348414f84260b0a0a6c245049227e20a2d271065501060208e72827f43bc14d8948821f02dc163410382361cb2039c07306d9035611c83eb102e1e9c45240c58eca43c204ec74f08f60a1c24d409b878e061a00fc01f21f1022e35786131de50166363838109b5015e26d80051b55007e02e80fd00b219ac16c8057029a0084045838306ba0a54149801f0b26047c6af85a9137a3eac2dd80e71325007e00f805d0042053402b80fd00b219ac04d809d011616ec1c180c5020609541ad835d04fe04fc3bb90210d16403408f823501cd007e02e80fd00b219ac010808b0706053402b810306ba043c4de805d01fa0164335802101160e0c1ad82d904aa0a4c1aa85bb013a015c00f814d09d20564253895d01a9043e02e85a882070a2c26d890b1379031607e805d07c617ea045c05d00b2015c0628d9100ba016406280fd0cd6027404d80570042240426984cb020617ec375808a8207017499c40c587da111204ec05d01fa016416c8057003e00841c2809d0b0a031402b814d00ba03f402c866b00420dec1aa809b046e069418282d9013a4b2c1a58385003e46c420d85cf0812160c25981030b72107455890a103d2047c51f40c580ba03f416c805900420274965866b06f60d541c2809b00ae) (ReplayFast.packedGroup 6 0x347c69780731026205c33287b70e2a19041d8807b14062764287907e80f71e9c00280ad00f6022c915878f14c5022e0028fff03ce088a043c6a70d62136c3a686930c76014c05691cd053219942578d2f006a023c5684085801a0ce2039c073141501ee6148c1d00262b2a03ccad1184a004c616407787e601d610a923a80e701cc9098c3e80e72ccc26a847f14da4dac0728c2e80d311fc030c4c91851011e95383cb03621cb201fc00505c500ee002848e8073090468f8813116e0312019c1491d4200cc82b801f214a00e484784630033001400c4039895a069401980bf00c100ce78a803320ae007c852802f00d100ce01f90570076052c7e5800500de069401c801f214a00bc368908f0066104480c853f196a233425291730602295c14f90051116195c540403fa0ae00ec0a5800500de0694853803f008d01be058819e807700ec023c02f211d00ee01d8033a0ae052c7e580af228600ca01dd057003e429419a804700760692023d057000a02c4394804719123f2a01dd0a12032415c00f90a5066a42646e0803b082220744109109111e47ac6a884e309c2441c054856f0b860a1414482af10fe180c38280ed21fe0684451889910921fac401923705924b4432680de80d3423c22f90a080c3149c118404f9abe107201fce211f9500ce00f90a5000a245c4dc8269211e04348028061214100ae0a49004801b00ac125817700ba18ec02c800d039a0cc4243881b0ab6396c23a81a6801b01a40bb8059090e183c01f805d012600ac0af800d0066190c1a991d300de206c027406f8056183c125806d06621334116406980b201747e28beb009d01660bb803f004100360bb800d0056057c02e8033123e03245d6400d801a18749098184801b05dc01f802b048e016403d8659242601a43b48e090aca00343ca887b17161e947c4810b01c62d3a034c65924261b745b540598056135c02e828102ee01ec02c820d242627c45ca818b1c1101665e38b91160a1dac0a682a280af2604586403f89ae00ae02e8096804b1b7c6124023830a2e5c083824721ea496a010cb8917624ca45d6401993ea2e640418afc8027030c084400d878e259a003c15f01f100160119213000a01645d640058026001c0108005001a006401f80690f76197c353877300ae016439682910d8203bc08d8025005501a63968cc51b6500fe0068005007e003400c8013000e197c0688773000a0164265848701ea32c436084b3049a0f4a009c0190cfe004c332806900461dbc02c8021149e2f1c120812080d3484c011c059172200845218023000e2d62011c019001a001402e819d0eda008c5b5835102e62e546cb92d5011a050c126867f023e034465892a1031d008e02e819d0c422e1c02e819d04863a2443a880310f21f84011876d003200846998af90d5a1ba437582a51ad22e3c5bb8309061e459a011c05d033a090c1358b948033008c00c4057800e00840588d22809705940e683ba8047008c034403f823e36ca011c05d033a003400280590246047c24387511c52008c2389007212d008e02c83b6801b003402e8579120600fc07e866a801b007c02c812300420edc49684030419001e011868d0046001c0258069001a015c091813080d3001408f80c880af008c272801f0b3a001c03c404b801a0164268400d801a008c00f872c801b0034011800500b2048c010805d000e16ec26d804b0f9a04ec0a9404b8e5a008a006c3490046001c272800d00b200840b684870096047429280dd05661d22025c00500b203244c9402380ba0674011800d00b2120c0108a2b00ba4b045c8876f0eae0fc2011c00d011a008c5cb87c70a162eca011c00d011a2bb444088191a862e240468aed10f6227c02e85d70339004e02e819c801b004c091800d00b2008402e802300e22c4c74a4023823e048c00681dd000a0164010802300e2010674b8e8d008238c2011c16b049a047c959800d000a3ca472d801980b2264a006c11f001a0cbc92f400d849a01640b58123090e4a440068b192566007c002805d035200649978d81067500661e68023009619ca006c16b0ea2047c00f8005024638a4104832f024e4d9c00f80050c122b7c94881b8800f04940068d6b000e1dcc2728681000a008402e80190e9a26fc375801f00a2374433582d904ca07c42d680b30986192a00cc4e5000e0034340841b00ba19ac07e821a801b1dcc27282730dd61b0c003812509ca016402e866b05b23ca40f880b3028e46e2003c0070d021394006827300b222ac72483b10e59001e3b98681000a01640918007003e4e240748152800f049408a811f001a13940028059024635ac877868103ca1dcc37c86b50602132c27c83d3000e014420d90090dca1bac6ba8fdb030238fc33880a3021e0622003cd6b0ee61a048f789c3000e0f24037400d801a007c00c400d89961dcc34080050042017408f8115024a015c6b583f5137e06fc35186a1079a0f243388073027e11a4037800d09f246ec19f814300d203240bc4069800a01a2039c12509ca0164091802100ba40043358f2902ba03f432591b909f2076c088405789ca09cc37581250996016402e80570cd63ca4050865b2371015e09284e5022a1dcc26582730dd20f4c37586c30d02001402e89010b424cb41e6806f09660c84039401989ca106c34084cb0e5a))) (q (q (ReplayFast.packedGroup 6 0x3a040008519026e3a54911857f1a221a4c46e82fa8087101c03980411c623a4c2b785e11cbe010c0308bdd224602dc9be88211d020c44447805d222a0e4c7948e8e80e704d400140619c62397c03080a28007101c039807d006a3a34648808100ba024c7188041054e000c740831f148209e2040c07d006a3a340bd80811c61024e03e8081a2da3a5203ece5f1d2a0634746822b26fa3a4a020c04100e73a6402ac18d1d29010602a8e731d1a38c4442809f006e15bc2f088f111921e04020812b103a20840e19107019a0ab407181ee80ab38c473985e111e23a3489a881d220e1fb415640439d1a17844788e31008618742d38e730fda0ab403e87e6808717844788e311d1a41b46f08e7280770cd40f9804308b6433a00fc0c50076007c33f87730d8100ee26980290cfe00ec320821a804f00fc01387730c7619fc06283010d81009e2698025804a012c1d88b65242e2d62012c03f018a012c01280290762023416c8611017e35ac36284d701a201d449680270132411c0cd8b91171e1404298404b8cfe1cb431d80ca808f007c06c403980aa024a019c3b10519000e2b6800280370204378400b8016057c104802d003500c632182168017057c125864109aa00e4018802d0406072c26b80330eea121c307837d19ee0b6410c8f1b05ba00a426683d3008e12ac005915b0dce0872023c37d05b20b7401484b302de02841ae81590522264a01cc3cd003500ce0af84d50052092c02385330c8200c200dc641003600c601883b100961252018c03302be092c1e881cd002a080a012c09705d2009406140298c7600ea012c24500e5005667781f7004a0e2400a803905b1009601f80090c86005416c8cef070a0e0c01282d1040e136a012c03f05b21844303835b06be009200ac03f05b218442f3809d022e33bc05881dd09aa11fc3bd802f0ea237cc004838507060c0418b8011002a181c1ad8473004b02bc0188542802b0d2c11782d1071612840148ca9030213140124005800a0052023c005008d01be002806e819700140eb40c5800a03c2061c005025902fe0e28210817b00140ef40b5800a0fba059c1c502cd02be0028726815b00140e940a9800a0bca053c0051b7d02960028f128143071433c409d800a245a04cc00520dd025e00284e6812b00144f04093800a2792047c0051395022e00289f0810f00144fd4085800a27ba03fc00513d501ee00289f680f300145064077800a2842039c00513b901a600289f480cb059402e4061a00206346068e9880bf3354232884480bb00cc002864105c500b631d802d090a0514374917300ba3814029802f1222264a02ec05d01b618ec016872d090a1bac0a28cb300ba06c400481c505b24cb40f5837c805b017406d802d0012014c16c81fd03ee0f341be838502c200e607f8486805b0174016800d01b500b61d8877500ba18ec78280db0092327c0db805305b207f40fb83cd005e1844044835305a2181c320803922b60ef4016827b12223e4a01cc71903ea05ba016c63b22b6163437386e9199245cc3974025840240f200ac2f30cb241bc49681d30f120462008c011170d004e5cf800513e629145d18ded0ed21d0a008c0052426004401c8061015a004c5988a0714d22b3c03f805f0f4a20541f583f3077e1dc41ba8be28027001401c8061015a004423f805b002a019400987a5102a0fac68f83c506ea022a009c0050026088c8a08ac88027004c452401580b611fc002803900c202b400880250d4e0dd4034801507d6205c3d3802d00263ffa016c8a50059005631d83b1002a0eca034c005015a18ec1118ac9156245043d2881507d60ec400a81a2804b016c23f8061007200140128ad104461f02012c01100c211fc02d80250c760e1406c803900d214140828a671856038461c4025800a3ffc0128c1a80d318ec0088061070a016c0028039015a189c0a740398072018626a9213173d00e69098b9f000a11fc029805b09a6022c3b580391bda486201cc05b08fe014c269808b000a1dac03980e514c600e40304065800a3ffc60d8a53184d016e00289f28023484c00280110ed62a1402d806513e601a43b5921900eb00146f64069848a347c40987b708fe03945318b2f00fe48ac0344065800a2cc4503840b14d2029403f807526d5017e56788a5184100b68a08c1a8027004c531807f165d00469098005002228242698a068023484c0028245005a016c02f8b31187a29a4008807f187e45e43b2807680bf00b402d847f00a6134c045402d848a00b4909805f00f630f4568847f00f2022c31987a500ca20545ff83b507d501ee01692130ef201ec32086db09a62b8a03dc4d3166229a456784cb00fe064c0ba8c3080bf135c31d807a805b484c31d80050d4e00b402d808500be01ee61e817704a601ec612408580b618ec503817704a6280c03dc1af095a36ca02fc76b0d26091417b405b82fe0212016c005010e1a9c35884db08fe022c3b58073012e1d34349834b0c7601ec0ee808f11ca273c5028241058a05d436481ff1a3e27f4067866517ba016c409880f227600b438a885b100627fc26283b125921b84968838d014e017a047c005012e09146978bdd148a01fc57d408b800a2c245048c412392294c616407b89b611fc002807b161228246208ad1239205f406a8c2480f70014056863b0ed6) (ReplayFast.packedGroup 5 0x1ccc90c8b88801b00b40158435001e016c03d8095001a01fc93489351096021440c837506e6022c04380eb011d003e00780151735003e16c800d890e0014016802b2226000c31d8611001e113422585570a9e1764023800d0df624c420a81c109aa023481b802e801f18442438005005a444c001863b001e00744bb8641233224c441e854d1b7614ec4ae4015890e1dec016802b086a2bec0088b6d126a2d4400a8031267a112c00b846880632e1c57d80e5008e2e943b284d526d6291200ac487222619043088afb000a00ac00a8003015e235c15a87031a7a03ec05380b3038100ae015802d800a121c26a8075000100ae889802d05b2184446b85d900621d1401c84d505b21844889802d11ae1764018874500720b5407b844b04520054320803300860df41ac86f5041a16440a0802a8087444c16c8611005a235c2ec80310e8a135c01cc6cb070900ce0018f1a805f01d4715402d8322444c16c802d070a0dec3bc86a704661bd42fb83bb07a20172016c1910c7600b41be802f01720b5c27881d92306174c26c936901560c9c0a0808d0a6a18a4850402f85b20b441c4402d85b20b441ae803108a20e2200ac01500a23ea2014c0030191005632091a9000a02247d48f9f2226000c31d84870ef6005427c8033040a000c31d804f1dfe2e6200ac0030382215469f4009800201c4106400580060014022829f01920162002d13d02ee121c00280672362002402b81a6801344f4033806b015d0016307806c8007002400180048013045c002c6410086013400a8009070600140084015809214ec0298043002a11fc004802f009a00b431d802919de02c44e081132086251401c8af7012100a6021801500aa01bc0148cee80ab18ec017847f0a76014c02a8043002a0174004804d005a0e14677809b066a360202aca1f233238fa029c043001201340088382809b33bc0058043805e022432086430c76010c23f9199013a17cc0088b9908d209ec4884043805e022416c864119de00041db85f321de0544056404180be335422d9074806f0f64032403580960592014c47f022500368cc918905a9000e0068cee80033a5400080c71d190006001800101823a5a001c0551d323a4c0008e97005214b420386f900a6000c71880c92246208c44b886d0a32144460381ed09ba00d402e85e91cbe14ac7408321027a3a4426f8e8f0ba21354433844e8007000474b802900a633ba000c0011d32000c85c8042800301cc71880371d26335c410888f104621b444b88270f3e000c021804d080e010422f856f0bc22f744688865222a152430e88551d1e0eac334805d01760c0418386b503da)) (q (ReplayFast.packedGroup 4 0x2fcc1078c58800b00145c4815517621b7c0344009a42602f2002cb89148e001423f8020800b306c03c8695188d000600280010032001c31d80030082017c84040078c82001c238800c800f002c00280070052230a003c00f001a002c002847f0006001c004400f801600f4001863b1e1212b483f846504da3e6a005c00f00160de41ba800d08fe0edc04c8027125a425c00d8b911a962dca005c00d08fe003c00a837b0016023400b8b5b173e2e647098b86802f003c006847f002a0dec005801f002e007200fc3b100690076046861d15f22e240458b91014a142c00f80830045005e00b9217003e2f2200bc6f9006d00561bb801100ea026400f892d1002425c00d8b9122f20f0410a885c80270fac40b87a72426217494b8076801f0054006864108fe0014009800f00ea005c001863b030e07ca007c00d08fe0084006800b011a004c320847f002a0014001863b001e00747c880b503e5007604580a5010638e2009c00d08fe004a00ac00d08fe0054009cb9f1732004c546800b08750056006864108fe11c400280030c7635d44988015002f2ec45d68069148e066c7044015801a11fc005899302720262007c0631cb90036016802b086a00340348ba7003203940078a4706f22e243128bb0801f01a45d380e517320afc3d0884108da) (ReplayFast.packedGroup 2 0x7e001c31d8003000a0a4400040058006000432080070c7600ea000c00109aa264a000c00509a6291c5c48009171202a4523800100160e14909801317ce0ec41e0804b18b1002e5c48a470002002c1ba921318ae01dc34a8010801700041808b890152291c1c180252426))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28674 : (runProg 6 (evenMask 217) (s28674,get4 s28674 0) p28674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h52 h84 h86 h88 h96 h100 h102 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28674 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R (R Z7340 u28 28) u52 52),(R u1 Z4 1)⟩,⟨Z718,(R Z4855 u96 96),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5701,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,Z6623,Z2806,Z2806⟩⟩,⟨⟨Z159,Z3764,(R (R Z7683 u28 28) u110 110),Z159⟩,⟨Z917,Z5053,Z917,Z917⟩,⟨(R u104 Z2065 104),Z5958,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3004,(R Z6806 u28 28),Z3004,Z3004⟩⟩,⟨⟨Z349,(R Z4084 u100 100),Z349,Z349⟩,⟨Z1288,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1288,Z1288⟩,⟨Z2352,Z6130,Z2352,Z2352⟩,⟨Z3189,(R Z6973 u28 28),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z545 79),Z4468,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1444 u84 84),(R (R Z5360 u22 22) u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2572 113),Z6406,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,Z7129,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z7458 u52 52),(R u65 Z30 65)⟩,⟨(R u79 Z744 79),(R (R Z4905 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1787,(R (R Z5757 u100 100) u102 102),Z1787,Z1787⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6704 u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R (R Z7727 u52 52) u110 110),(R u1 Z201 1)⟩,⟨Z973,(R (R Z5080 u22 22) u86 86),Z973,Z973⟩,⟨Z2135,Z6007,Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R Z6836 u52 52),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4156 u102 102),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1320,(R (R Z5262 u84 84) u96 96),Z1320,Z1320⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6171,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3218,Z6999,Z3218,Z3218⟩⟩,⟨⟨Z594,(R Z4606 u102 102),Z594,Z594⟩,⟨Z1491,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1491,Z1491⟩,⟨(R u113 Z2624 113),(R Z6470 u28 28),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,Z7186,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,Z7596,(R u65 Z63 65)⟩,⟨(R u15 Z764 15),(R (R Z4940 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1894,(R Z5788 u100 100),Z1894,Z1894⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6733,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z256,Z3866,(R (R Z7791 u52 52) u110 110),Z256⟩,⟨Z1129,(R Z5143 u96 96),Z1129,Z1129⟩,⟨(R u108 Z2223 108),Z6038,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3101,Z6861,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1336,(R Z5300 u84 84),Z1336,Z1336⟩,⟨(R u49 Z2511 49),(R Z6223 u52 52),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z7045,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4724,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1513,(R (R Z5407 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2701 49),(R Z6521 u52 52),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3454,(R Z7236 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R (R Z7648 u28 28) u110 110),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5012 u100 100) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1942,Z5827,Z1942,Z1942⟩,⟨(R u113 Z2958 113),Z6753,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z3986 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5167,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2303,(R Z6090 u52 52),Z2303,Z2303⟩,⟨(R u63 Z3128 63),Z6893,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z499,(R (R Z4310 u22 22) u86 86),Z499,Z499⟩,⟨Z1381,(R (R Z5334 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u113 Z2535 113),(R Z6283 u52 52),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z7106,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z678,(R (R (R Z4768 u22 22) u84 84) u86 86),Z678,Z678⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5546 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,Z6562,Z2753,Z2753⟩,⟨Z3510,(R Z7269 u52 52),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,(R Z7367 u52 52),(R u1 Z15 1)⟩,⟨(R Z722 u110 110),(R Z4866 u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1724,(R (R Z5713 u96 96) u100 100),Z1724,Z1724⟩,⟨(R u63 Z2826 63),(R Z6660 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z164,Z3773,(R Z7687 u28 28),Z164⟩,⟨Z935,(R (R Z5062 u84 84) u96 96),Z935,Z935⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5962,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u106 Z3008 106),Z6817,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4098,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1296,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1296,Z1296⟩,⟨Z2362,Z6139,Z2362,Z2362⟩,⟨Z3195,(R (R Z6979 u28 28) u52 52),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),Z4504,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2576 113),(R Z6435 u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,(R Z7141 u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7567 u28 28),Z35⟩,⟨(R u79 Z748 79),Z4916,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),(R Z5762 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2886,Z6710,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z213 1),Z3845,Z7732,(R u1 Z213 1)⟩,⟨(R Z1044 u22 22),(R (R Z5086 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2170 106),(R Z6018 u52 52),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3056 127),Z6840,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4172,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R (R Z5266 u84 84) u96 96),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6190,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3226 u110 110),Z7014,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u108 Z601 108),Z4632,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1495,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2635 113),(R (R Z6484 u28 28) u52 52),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,Z7216,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,(R Z7619 u110 110),(R u65 Z67 65)⟩,⟨(R u15 Z768 15),(R (R Z4944 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1918 u102 102),(R Z5802 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),Z6738,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3875,Z7807,(R Z270 u22 22)⟩,⟨(R Z1154 u24 24),(R Z5149 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6058,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3109 108),(R (R Z6878 u52 52) u110 110),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4282 u22 22) u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1340,(R Z5309 u84 84),Z1340,Z1340⟩,⟨(R u49 Z2518 49),Z6230,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),Z7052,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4734 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1533,(R (R Z5414 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u49 Z2717 49),Z6535,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3462,(R Z7244 u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,(R (R Z7656 u28 28) u110 110),(R u65 Z116 65)⟩,⟨Z864,(R Z5017 u100 100),Z864,Z864⟩,⟨Z1989,Z5864,Z1989,Z1989⟩,⟨(R Z2986 u42 42),(R Z6760 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4016 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1242,Z5183,Z1242,Z1242⟩,⟨Z2318,Z6095,Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6906,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4364,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1388,(R (R Z5339 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u113 Z2540 113),(R Z6302 u28 28),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),(R Z7110 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,(R Z4778 u84 84),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5558 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2776 u22 22),Z6579,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3525,(R Z7280 u52 52),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7424 u28 28),(R u65 Z21 65)⟩,⟨(R u15 Z730 15),(R Z4872 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1737 u42 42),(R (R Z5720 u96 96) u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2841 127),(R (R Z6691 u52 52) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z189 u100 100),Z3814,Z7695,(R Z189 u100 100)⟩,⟨Z941,(R Z5070 u84 84),Z941,Z941⟩,⟨Z2083,(R Z5981 u28 28),Z2083,Z2083⟩,⟨Z3013,(R Z6823 u28 28),Z3013,Z3013⟩⟩,⟨⟨(R u104 Z383 104),Z4116,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1306,(R Z5231 u84 84),Z1306,Z1306⟩,⟨(R Z2369 u42 42),(R Z6156 u110 110),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3199,Z6983,Z3199,Z3199⟩⟩,⟨⟨Z567,(R Z4568 u100 100),Z567,Z567⟩,⟨Z1471,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2606 49),Z6442,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3342,Z7150,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7578,(R u1 Z39 1)⟩,⟨(R u79 Z752 79),(R (R Z4928 u84 84) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1822,(R Z5775 u100 100),Z1822,Z1822⟩,⟨(R u88 Z2892 88),(R Z6719 u28 28),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R (R Z7763 u52 52) u110 110),(R u65 Z227 65)⟩,⟨Z1063,(R Z5105 u100 100),Z1063,Z1063⟩,⟨(R u106 Z2182 106),Z6025,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3063 127),Z6847,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4188,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1328,(R (R Z5273 u84 84) u100 100),Z1328,Z1328⟩,⟨(R (R Z2476 u40 40) u44 44),Z6199,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3233 63),(R Z7032 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4680,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1500,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1500,Z1500⟩,⟨Z2684,(R Z6491 u28 28),Z2684,Z2684⟩,⟨Z3418,Z7226,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3701,(R Z7630 u52 52),(R u65 Z71 65)⟩,⟨(R u79 Z789 79),(R (R Z4949 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1923,(R Z5807 u102 102),Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6744 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,Z3881,(R Z7816 u52 52),Z275⟩,⟨(R u88 Z1161 88),(R Z5155 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2275 108),Z6064,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3113 108),(R Z6882 u52 52),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z486,(R (R Z4294 u22 22) u86 86),Z486,Z486⟩,⟨(R Z1364 u28 28),(R (R (R Z5317 u22 22) u86 86) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2527 113),Z6250,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),Z7072,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4742 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5463 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2732 113),Z6546,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,Z7249,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R (R Z7663 u28 28) u110 110),(R u65 Z127 65)⟩,⟨(R Z887 u22 22),(R Z5023 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2004 104),Z5879,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2991 u42 42),Z6778,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),Z4044,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1262,Z5192,Z1262,Z1262⟩,⟨Z2341,Z6103,Z2341,Z2341⟩,⟨(R u127 Z3164 127),Z6915,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4392,Z512,Z512⟩,⟨Z1393,(R (R Z5346 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u49 Z2548 49),(R Z6335 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3274 63),(R Z7117 u28 28),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z695,(R (R (R Z4788 u22 22) u86 86) u96 96),Z695,Z695⟩,⟨(R Z1630 u24 24),(R Z5611 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2781,(R Z6591 u52 52),Z2781,Z2781⟩,⟨Z3543,(R Z7289 u110 110),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R Z7441 u52 52),(R u65 Z25 65)⟩,⟨(R u15 Z739 15),Z4893,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1770,(R Z5747 u96 96),Z1770,Z1770⟩,⟨(R u127 Z2850 127),(R Z6698 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3826,(R Z7709 u52 52),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z965 u84 84),(R (R Z5076 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2105 u42 42),Z5991,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6828 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4136,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1316,(R Z5257 u84 84),Z1316,Z1316⟩,⟨(R Z2374 u42 42),Z6162,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3210,Z6991,Z3210,Z3210⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4588 u100 100),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1481,(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),Z1481,Z1481⟩,⟨(R u49 Z2610 49),(R Z6455 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R Z7168 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,Z7591,(R u1 Z43 1)⟩,⟨(R u15 Z760 15),(R Z4936 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1879,(R Z5781 u100 100),Z1879,Z1879⟩,⟨(R u88 Z2900 88),(R Z6728 u52 52),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,Z7768,(R u65 Z238 65)⟩,⟨(R Z1071 u86 86),(R Z5128 u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2204,Z6030,Z2204,Z2204⟩,⟨(R (R Z3093 u28 28) u52 52),Z6855,(R (R Z3093 u28 28) u52 52),(R (R Z3093 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4260 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1332,(R (R Z5281 u84 84) u102 102),Z1332,Z1332⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6218 u110 110),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3238 63),Z7036,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4704,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1506,(R (R Z5396 u22 22) u86 86),Z1506,Z1506⟩,⟨(R (R Z2697 u84 84) u100 100),Z6510,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3436,(R Z7230 u28 28),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R Z7641 u28 28),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4975,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1932,(R Z5813 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2952 113),Z6748,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3885,(R (R Z7849 u52 52) u110 110),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5160 u102 102),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 Z2287 108),Z6079,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3117 108),Z6888,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4302 u22 22) u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1371,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1371,Z1371⟩,⟨(R u113 Z2531 113),Z6271,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z7099,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4758 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5522 u100 100),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2743 113),(R Z6556 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,Z7256,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3760,(R (R Z7674 u28 28) u110 110),Z139⟩,⟨(R (R Z912 u84 84) u86 86),(R Z5028 u102 102),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u104 Z2010 104),(R Z5942 u52 52),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z2997 106),(R Z6789 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4060 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1283,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1283,Z1283⟩,⟨(R Z2345 u110 110),Z6118,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3177,Z6961,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),Z4412,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1436,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1436,Z1436⟩,⟨(R u113 Z2568 113),(R Z6340 u52 52),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3295 127),(R Z7124 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z708,(R (R Z4795 u22 22) u86 86),Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5653 u96 96) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6615 u110 110),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3560,Z7296,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7342 u28 28),(R u1 Z5 1)⟩,⟨(R Z719 u110 110),(R (R Z4859 u100 100) u102 102),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5704,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),Z6624,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z160,Z3765,(R (R Z7684 u28 28) u110 110),Z160⟩,⟨Z922,(R (R (R Z5057 u22 22) u84 84) u86 86),Z922,Z922⟩,⟨(R u104 Z2066 104),Z5959,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u106 Z3005 106),Z6810,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z353,(R Z4086 u102 102),Z353,Z353⟩,⟨Z1293,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1293,Z1293⟩,⟨Z2356,Z6131,Z2356,Z2356⟩,⟨Z3190,(R Z6974 u28 28),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z550 79),(R Z4470 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5361 u22 22) u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2573 113),Z6410,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R Z7133 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7459,(R u65 Z31 65)⟩,⟨(R u79 Z745 79),(R Z4910 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,(R (R Z5758 u100 100) u102 102),Z1791,Z1791⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6706 u52 52),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R Z7728 u110 110),(R u1 Z206 1)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R Z5082 u22 22) u86 86),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6013 u110 110),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3049 127),Z6837,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4160,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1321,(R (R Z5263 u84 84) u96 96),Z1321,Z1321⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6174,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3221,(R Z7006 u52 52),Z3221,Z3221⟩⟩,⟨⟨(R u108 Z595 108),(R Z4616 u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1492,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R (R Z6478 u28 28) u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3394,Z7196,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,(R Z7601 u110 110),(R u65 Z64 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1896,(R Z5790 u102 102),Z1896,Z1896⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6735,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z262,Z3868,(R Z7794 u52 52),Z262⟩,⟨Z1141,(R Z5144 u96 96),Z1141,Z1141⟩,⟨(R u108 Z2224 108),Z6043,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3105 108),Z6862,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z459,(R (R (R Z4272 u22 22) u86 86) u96 96),Z459,Z459⟩,⟨Z1337,(R Z5304 u84 84),Z1337,Z1337⟩,⟨(R u49 Z2512 49),(R Z6224 u52 52),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3248 127),(R Z7049 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4728,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R (R Z5408 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2706 49),(R Z6524 u52 52),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3455,(R Z7237 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R (R Z7649 u28 28) u52 52),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5013 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1943,Z5828,Z1943,Z1943⟩,⟨Z2961,Z6754,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z3996,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5178,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2304,(R Z6091 u52 52),Z2304,Z2304⟩,⟨(R u63 Z3140 63),(R Z6898 u52 52),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4312 u22 22) u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1382,(R (R Z5335 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u113 Z2536 113),Z6286,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),(R Z7107 u28 28),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z682,(R (R Z4773 u84 84) u96 96),Z682,Z682⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5547 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2767,Z6563,Z2767,Z2767⟩,⟨Z3517,Z7270,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R (R Z7392 u52 52) u110 110),(R u1 Z18 1)⟩,⟨(R Z723 u110 110),(R Z4867 u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1733 u42 42),(R (R Z5715 u96 96) u100 100),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u127 Z2834 127),(R Z6663 u52 52),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z172,Z3774,Z7689,Z172⟩,⟨Z936,(R (R Z5063 u84 84) u100 100),Z936,Z936⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5963,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z3009,(R Z6818 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4100,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1297,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1297,Z1297⟩,⟨Z2363,(R Z6153 u110 110),Z2363,Z2363⟩,⟨Z3196,(R Z6980 u28 28),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),Z4508,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1464,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1464,Z1464⟩,⟨(R u113 Z2577 113),(R Z6436 u110 110),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3325,(R Z7142 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R Z7568 u28 28),(R u1 Z36 1)⟩,⟨(R u79 Z749 79),Z4917,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),(R Z5763 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u104 Z2888 104),Z6713,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R Z7744 u110 110),(R u65 Z221 65)⟩,⟨(R Z1045 u22 22),(R (R Z5087 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6019 u52 52),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6844 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4176,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1325,(R (R Z5267 u84 84) u96 96),Z1325,Z1325⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6194,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3227 u110 110),(R Z7024 u52 52),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z602,Z4644,Z602,Z602⟩,⟨Z1496,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2636 113),(R Z6486 u28 28),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3412,Z7217,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R Z7620 u52 52),(R u65 Z68 65)⟩,⟨(R u79 Z785 79),(R (R Z4946 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1919 u102 102),(R Z5803 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2926 49),Z6739,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3876,(R (R Z7812 u52 52) u110 110),(R Z271 u22 22)⟩,⟨(R u88 Z1156 88),(R Z5151 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6059,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3110,(R Z6879 u110 110),Z3110,Z3110⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4284 u22 22) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1341,(R Z5310 u84 84),Z1341,Z1341⟩,⟨(R u49 Z2524 49),Z6234,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),(R Z7056 u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4735 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,(R (R Z5415 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u49 Z2719 49),Z6538,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,(R Z7245 u52 52),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3745,(R (R Z7657 u28 28) u52 52),(R u65 Z117 65)⟩,⟨Z879,(R Z5019 u100 100),Z879,Z879⟩,⟨Z1990,Z5865,Z1990,Z1990⟩,⟨(R Z2988 u42 42),(R Z6761 u52 52),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z318 15),Z4020,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1248,Z5186,Z1248,Z1248⟩,⟨Z2319,Z6096,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6907,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4368,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1389,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1389,Z1389⟩,⟨Z2541,Z6310,Z2541,Z2541⟩,⟨(R u63 Z3271 63),(R (R Z7114 u28 28) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z690,(R (R Z4784 u22 22) u86 86),Z690,Z690⟩,⟨(R (R Z1627 u24 24) u28 28),Z5577,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2777 u22 22),(R Z6587 u110 110),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3536,Z7282,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7426 u28 28),(R u65 Z22 65)⟩,⟨(R u15 Z732 15),(R Z4875 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1758 106),(R (R Z5721 u96 96) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u127 Z2846 127),(R (R Z6692 u52 52) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3816,Z7696,(R (R Z190 u84 84) u100 100)⟩,⟨Z960,(R Z5071 u84 84),Z960,Z960⟩,⟨Z2095,(R Z5982 u28 28),Z2095,Z2095⟩,⟨Z3018,(R (R Z6825 u28 28) u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z385 88),Z4120,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1307,(R (R Z5236 u84 84) u96 96),Z1307,Z1307⟩,⟨(R Z2370 u42 42),(R Z6158 u52 52),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3200,(R Z6988 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R Z586 u28 28),(R Z4572 u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1478,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1478,Z1478⟩,⟨(R u49 Z2607 49),Z6446,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3345,(R Z7159 u110 110),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z7585 u52 52),(R u1 Z40 1)⟩,⟨(R u79 Z754 79),(R Z4931 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5776 u100 100),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6720,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R Z7764 u110 110),(R u65 Z232 65)⟩,⟨Z1064,(R Z5106 u102 102),Z1064,Z1064⟩,⟨(R (R u106 Z2187 106) u110 110),Z6026,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3068,Z6848,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R (R Z5276 u84 84) u100 100),Z1329,Z1329⟩,⟨(R Z2477 u44 44),Z6202,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3234 63),(R Z7033 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4688,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1501,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1501,Z1501⟩,⟨(R Z2694 u100 100),Z6494,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3420,(R Z7227 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z87,Z3703,(R Z7631 u52 52),Z87⟩,⟨(R u79 Z791 79),(R (R Z4951 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1929,(R Z5810 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2940 113),(R Z6745 u52 52),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z284,Z3882,(R (R Z7837 u52 52) u110 110),Z284⟩,⟨(R u88 Z1162 88),(R Z5156 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6071,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3114 108),Z6883,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z488,(R (R Z4296 u22 22) u86 86),Z488,Z488⟩,⟨(R Z1366 u28 28),(R (R Z5323 u22 22) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2528 113),Z6254,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),(R Z7095 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4747,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1549 u96 96),Z5509,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2733 113),Z6547,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,(R Z7253 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R (R Z7664 u28 28) u52 52),(R u65 Z128 65)⟩,⟨Z888,(R Z5024 u102 102),Z888,Z888⟩,⟨(R u104 Z2006 104),Z5883,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2992,(R Z6781 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1267,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1267,Z1267⟩,⟨(R Z2342 u110 110),Z6106,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3165 127),(R Z6929 u52 52),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4400,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1423,(R (R Z5348 u22 22) u86 86),Z1423,Z1423⟩,⟨(R u49 Z2549 49),(R Z6336 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),Z7119,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z702,(R (R (R Z4789 u22 22) u86 86) u100 100),Z702,Z702⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5621 u102 102),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2790,(R Z6592 u52 52),Z2790,Z2790⟩,⟨Z3553,(R Z7290 u52 52),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,Z7443,(R u65 Z27 65)⟩,⟨(R u15 Z741 15),Z4894,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1773,(R (R Z5753 u100 100) u102 102),Z1773,Z1773⟩,⟨(R u127 Z2852 127),(R Z6700 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z194,Z3827,Z7710,Z194⟩,⟨(R Z966 u84 84),(R (R (R Z5077 u22 22) u86 86) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2107 u42 42),Z5995,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),Z6829,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4140,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1317,(R (R (R Z5258 u84 84) u96 96) u100 100),Z1317,Z1317⟩,⟨Z2401,Z6163,Z2401,Z2401⟩,⟨Z3212,Z6993,Z3212,Z3212⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4592 u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1482,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1482,Z1482⟩,⟨(R u113 Z2621 113),(R Z6458 u28 28),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3376,(R Z7170 u52 52),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R Z7593 u110 110),(R u1 Z44 1)⟩,⟨(R u15 Z761 15),(R (R Z4937 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1880,(R Z5782 u100 100),Z1880,Z1880⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6729,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R Z7772 u110 110),(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),Z5137,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2212 u44 44),Z6031,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6857,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4262 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,(R (R Z5282 u84 84) u102 102),Z1333,Z1333⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6219 u110 110),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3241 63),Z7040,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4708,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1507,(R (R Z5403 u22 22) u86 86),Z1507,Z1507⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6518 u110 110),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3437,(R Z7232 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z7642 u28 28),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4981 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,(R Z5816 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2953 113),Z6749,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3886,(R (R Z7850 u52 52) u110 110),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5161 u102 102),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6086 u110 110),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3119,(R Z6889 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z496,(R (R Z4304 u22 22) u86 86),Z496,Z496⟩,⟨Z1375,(R (R (R Z5330 u22 22) u86 86) u100 100),Z1375,Z1375⟩,⟨(R u113 Z2532 113),(R Z6278 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z7101,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,(R Z4759 u102 102),Z669,Z669⟩,⟨Z1553,(R (R Z5532 u96 96) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2744 113),(R Z6558 u52 52),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,(R Z7262 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R (R Z7675 u28 28) u52 52),Z141⟩,⟨(R (R Z913 u84 84) u86 86),Z5030,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2015,Z5951,Z2015,Z2015⟩,⟨(R u106 Z3001 106),(R Z6790 u52 52),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4068,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1285,(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),Z1285,Z1285⟩,⟨Z2347,(R Z6122 u28 28),Z2347,Z2347⟩,⟨Z3182,(R Z6968 u52 52),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z539 79),Z4448,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R (R Z5354 u22 22) u86 86) u102 102),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2569 113),Z6343,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3298 127),(R Z7125 u52 52),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z709,(R (R Z4797 u22 22) u86 86),Z709,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5654 u96 96) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6616 u110 110),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3561,(R Z7304 u52 52),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z7350 u52 52),(R u1 Z8 1)⟩,⟨(R Z720 u110 110),(R Z4862 u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5708 u96 96) u100 100) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),(R Z6658 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z161,Z3769,(R (R Z7685 u28 28) u52 52),Z161⟩,⟨Z927,(R Z5060 u84 84),Z927,Z927⟩,⟨(R u104 Z2076 104),Z5960,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3006,(R Z6814 u110 110),Z3006,Z3006⟩⟩,⟨⟨(R Z375 u40 40),(R Z4088 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1294,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1294,Z1294⟩,⟨Z2357,Z6135,Z2357,Z2357⟩,⟨Z3191,(R Z6976 u28 28),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z551 79),Z4492,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5362 u22 22) u86 86),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2574 113),Z6426,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3321,(R Z7134 u52 52),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7465 u52 52),(R u65 Z32 65)⟩,⟨(R u79 Z746 79),(R Z4911 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,(R (R Z5759 u100 100) u102 102),Z1809,Z1809⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6707 u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z207 1),Z3832,(R Z7730 u52 52),(R u1 Z207 1)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R (R Z5084 u22 22) u86 86),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6015 u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3050 127),Z6838,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4168,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1322,(R (R Z5264 u84 84) u96 96),Z1322,Z1322⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6182,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3224 u110 110),(R Z7012 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z599,(R Z4620 u102 102),Z599,Z599⟩,⟨Z1493,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1493,Z1493⟩,⟨(R u113 Z2633 113),(R (R Z6480 u28 28) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R Z7199 u52 52),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,(R Z7602 u52 52),(R u65 Z65 65)⟩,⟨(R u15 Z766 15),(R (R (R Z4942 u22 22) u86 86) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,(R Z5792 u102 102),Z1897,Z1897⟩,⟨Z2912,(R Z6736 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R Z268 u22 22),Z3873,(R Z7795 u52 52),(R Z268 u22 22)⟩,⟨Z1142,(R Z5147 u96 96),Z1142,Z1142⟩,⟨(R u108 Z2225 108),Z6050,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3106,(R Z6870 u110 110),Z3106,Z3106⟩⟩,⟨⟨Z471,(R (R (R Z4278 u22 22) u86 86) u102 102),Z471,Z471⟩,⟨Z1338,(R Z5307 u84 84),Z1338,Z1338⟩,⟨(R u49 Z2515 49),Z6226,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),(R Z7050 u52 52),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4732,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R (R Z5412 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u49 Z2707 49),Z6527,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3456,Z7238,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z113,Z3739,(R Z7650 u28 28),Z113⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5015 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1944,Z5853,Z1944,Z1944⟩,⟨Z2965,Z6755,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),(R Z4009 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z5180,Z1235,Z1235⟩,⟨Z2312,(R Z6092 u52 52),Z2312,Z2312⟩,⟨(R u127 Z3151 127),Z6899,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4316,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1383,(R (R Z5336 u22 22) u86 86),Z1383,Z1383⟩,⟨(R u113 Z2537 113),Z6287,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R Z7108 u28 28),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z685,(R (R Z4775 u84 84) u102 102),Z685,Z685⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5550 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2774,Z6564,Z2774,Z2774⟩,⟨Z3521,Z7271,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7395 u52 52),(R u65 Z19 65)⟩,⟨(R u15 Z727 15),(R Z4868 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1735,(R (R Z5716 u96 96) u100 100),Z1735,Z1735⟩,⟨(R u127 Z2837 127),(R Z6664 u52 52),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z178,Z3810,(R Z7693 u110 110),Z178⟩,⟨Z937,(R Z5067 u84 84),Z937,Z937⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5964,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u106 Z3010 106),(R Z6819 u28 28),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4104,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1298,(R Z5223 u84 84),Z1298,Z1298⟩,⟨Z2364,(R Z6154 u110 110),Z2364,Z2364⟩,⟨Z3197,(R Z6981 u28 28),Z3197,Z3197⟩⟩,⟨⟨Z562,(R (R Z4556 u100 100) u102 102),Z562,Z562⟩,⟨Z1469,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1469,Z1469⟩,⟨Z2593,(R Z6438 u52 52),Z2593,Z2593⟩,⟨Z3326,(R Z7148 u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R (R Z7575 u28 28) u52 52),(R u1 Z37 1)⟩,⟨(R u79 Z750 79),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),(R Z5766 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u88 Z2889 88),Z6714,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R Z7745 u52 52),(R u65 Z225 65)⟩,⟨(R Z1046 u22 22),Z5102,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6020 u52 52),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3061 127),(R Z6845 u52 52),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4180,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1326,(R (R (R Z5268 u84 84) u100 100) u102 102),Z1326,Z1326⟩,⟨Z2454,Z6195,Z2454,Z2454⟩,⟨(R Z3228 u110 110),Z7025,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z603,Z4648,Z603,Z603⟩,⟨Z1497,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1497,Z1497⟩,⟨Z2645,(R Z6487 u28 28),Z2645,Z2645⟩,⟨Z3415,(R Z7223 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,(R (R Z7627 u52 52) u110 110),(R u65 Z69 65)⟩,⟨(R u79 Z786 79),(R (R Z4947 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1920 u102 102),(R Z5804 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2927 49),Z6740,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3878,(R Z7813 u110 110),(R Z272 u22 22)⟩,⟨(R u88 Z1158 88),(R Z5152 u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6062,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3111 108),(R Z6880 u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4290 u22 22) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1356,(R Z5311 u84 84),Z1356,Z1356⟩,⟨(R u113 Z2525 113),Z6242,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R Z7065 u52 52),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4740 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1545,(R (R Z5417 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u113 Z2727 113),Z6539,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,Z7246,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R Z7658 u28 28),(R u65 Z118 65)⟩,⟨(R Z885 u22 22),(R Z5020 u100 100),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2001 u40 40),Z5871,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2989 u42 42),Z6762,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,Z5188,Z1259,Z1259⟩,⟨Z2338,Z6098,Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z6913 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4384 u100 100),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1390,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1390,Z1390⟩,⟨(R u49 Z2546 49),Z6311,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),(R (R Z7115 u28 28) u52 52),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,(R (R Z4785 u22 22) u86 86),Z691,Z691⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5589 u102 102),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R Z2778 u22 22),(R Z6588 u110 110),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3539,(R (R Z7287 u52 52) u110 110),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R Z7428 u28 28),(R u65 Z23 65)⟩,⟨(R u15 Z735 15),Z4877,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5722 u96 96) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),(R Z6695 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3817,(R Z7702 u52 52),(R (R Z191 u84 84) u100 100)⟩,⟨Z961,(R Z5072 u84 84),Z961,Z961⟩,⟨Z2096,(R Z5983 u28 28),Z2096,Z2096⟩,⟨(R u63 Z3019 63),(R (R Z6826 u28 28) u52 52),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4126 u22 22) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1308,(R Z5241 u84 84),Z1308,Z1308⟩,⟨(R Z2371 u42 42),(R Z6159 u52 52),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3201,(R Z6989 u52 52),Z3201,Z3201⟩⟩,⟨⟨(R Z587 u44 44),(R Z4580 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1479,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1479,Z1479⟩,⟨(R u49 Z2608 49),(R Z6450 u28 28),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3352,(R Z7160 u52 52),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z7586,(R u1 Z41 1)⟩,⟨(R u79 Z757 79),(R Z4932 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z5778 u100 100),Z1871,Z1871⟩,⟨(R u104 Z2897 104),Z6721,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R Z7766 u52 52),(R u65 Z233 65)⟩,⟨Z1065,Z5111,Z1065,Z1065⟩,⟨Z2189,Z6027,Z2189,Z2189⟩,⟨Z3071,(R Z6852 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4254 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,(R (R Z5277 u84 84) u102 102),Z1330,Z1330⟩,⟨(R Z2478 u40 40),Z6210,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3235 63),(R Z7034 u52 52),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z608,Z4692,Z608,Z608⟩,⟨Z1503,(R (R Z5393 u22 22) u86 86),Z1503,Z1503⟩,⟨(R Z2695 u84 84),Z6495,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3432,(R Z7228 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3704,(R (R Z7639 u28 28) u110 110),Z88⟩,⟨(R u79 Z793 79),(R Z4970 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1930,(R Z5811 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2943 113),Z6746,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3883,(R Z7840 u52 52),(R Z294 u86 86)⟩,⟨Z1181,(R Z5157 u102 102),Z1181,Z1181⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6072,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3115,Z6884,Z3115,Z3115⟩⟩,⟨⟨Z491,(R (R Z4298 u22 22) u86 86),Z491,Z491⟩,⟨Z1369,(R (R Z5326 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u113 Z2529 113),Z6255,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),Z7096,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4752 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5510 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2738 113),(R Z6554 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,(R Z7254 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7665 u28 28),(R u65 Z129 65)⟩,⟨(R Z889 u22 22),(R Z5025 u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2007 104),Z5887,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z2994 106),Z6783,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4052,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1273,Z1273⟩,⟨(R Z2343 u110 110),Z6107,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3166 127),(R Z6943 u52 52),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4404,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1424,(R (R Z5351 u22 22) u86 86),Z1424,Z1424⟩,⟨(R u49 Z2550 49),(R Z6338 u52 52),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),Z7120,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z703,(R (R (R Z4790 u22 22) u86 86) u102 102),Z703,Z703⟩,⟨Z1659,Z5640,Z1659,Z1659⟩,⟨(R Z2800 u102 102),Z6595,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3557,(R Z7291 u52 52),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7450 u52 52),(R u65 Z28 65)⟩,⟨(R u79 Z742 79),Z4900,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1774,(R (R Z5755 u100 100) u102 102),Z1774,Z1774⟩,⟨Z2859,(R Z6702 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R Z7720 u52 52),(R u1 Z195 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5078 u22 22) u86 86) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2108 u42 42),Z5999,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3035 63),Z6831,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4144,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1318,(R (R (R Z5259 u84 84) u96 96) u102 102),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6166,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3214,(R Z6997 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4600 u102 102),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1483,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1483,Z1483⟩,⟨(R u113 Z2622 113),(R Z6459 u28 28),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,(R Z7171 u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R Z7594 u52 52),(R u1 Z45 1)⟩,⟨(R u15 Z762 15),(R (R Z4938 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1892,(R Z5784 u100 100),Z1892,Z1892⟩,⟨(R u104 Z2902 104),Z6731,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z244,Z3863,(R Z7773 u52 52),Z244⟩,⟨(R Z1074 u86 86),(R (R Z5138 u96 96) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2214 u44 44),Z6034,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R (R Z3096 u28 28) u44 44) u52 52),(R Z6859 u110 110),(R (R (R Z3096 u28 28) u44 44) u52 52),(R (R (R Z3096 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4264 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1334,(R (R Z5283 u84 84) u102 102),Z1334,Z1334⟩,⟨(R u49 Z2509 49),(R Z6220 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3242 63),(R Z7041 u28 28),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z612,Z4716,Z612,Z612⟩,⟨Z1510,(R (R Z5404 u22 22) u86 86),Z1510,Z1510⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6519 u110 110),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3451,(R (R Z7234 u28 28) u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R Z7644 u28 28),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5003 u96 96) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,Z5824,Z1934,Z1934⟩,⟨(R u113 Z2955 113),Z6751,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3942,(R Z7852 u52 52),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5163 u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2295,(R Z6087 u110 110),Z2295,Z2295⟩,⟨Z3124,Z6890,Z3124,Z3124⟩⟩,⟨⟨Z497,(R (R Z4306 u22 22) u86 86),Z497,Z497⟩,⟨Z1376,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1376,Z1376⟩,⟨(R u113 Z2533 113),(R Z6279 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),(R Z7103 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,Z4764,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5533 u96 96) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),(R Z6559 u52 52),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,Z7266,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z150,Z3762,(R Z7677 u28 28),Z150⟩,⟨(R Z914 u84 84),Z5047,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2029,Z5955,Z2029,Z2029⟩,⟨Z3002,Z6791,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),Z4072,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1286,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1286,Z1286⟩,⟨Z2350,Z6125,Z2350,Z2350⟩,⟨Z3186,(R Z6971 u28 28),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z543 79),Z4452,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5355 u22 22) u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2570 113),Z6346,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R Z3316 u96 96),Z7126,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z711,(R Z4816 u100 100),Z711,Z711⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5663 u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6619 u52 52),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3572,Z7305,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R Z7359 u52 52),(R u1 Z12 1)⟩,⟨(R Z721 u110 110),(R Z4864 u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1712,(R (R Z5712 u96 96) u100 100),Z1712,Z1712⟩,⟨(R u63 Z2824 63),(R Z6659 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z163,Z3771,(R (R Z7686 u28 28) u52 52),Z163⟩,⟨Z934,(R Z5061 u84 84),Z934,Z934⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5961,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u106 Z3007 106),(R Z6815 u52 52),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4092,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1295,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1295,Z1295⟩,⟨Z2358,Z6138,Z2358,Z2358⟩,⟨Z3194,(R (R Z6978 u28 28) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),Z4496,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R (R (R (R Z5363 u22 22) u86 86) u96 96) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R Z6434 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3323,Z7135,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7486 u52 52),(R u65 Z34 65)⟩,⟨(R u79 Z747 79),(R Z4912 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R (R Z5760 u100 100) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6708 u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z211 1),Z3842,(R Z7731 u52 52),(R u1 Z211 1)⟩,⟨Z1023,(R (R Z5085 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6016 u110 110),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3051 127),Z6839,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z4169,Z406,Z406⟩,⟨Z1323,(R (R Z5265 u84 84) u96 96),Z1323,Z1323⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6186 u28 28),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3225,(R Z7013 u52 52),Z3225,Z3225⟩⟩,⟨⟨(R u108 Z600 108),Z4628,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1494,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2634 113),(R (R Z6482 u28 28) u52 52),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R Z7215 u28 28),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z7608 u110 110),(R u65 Z66 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R Z5794 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z6737,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z269,Z3874,(R Z7805 u52 52),Z269⟩,⟨(R Z1153 u24 24),(R (R Z5148 u100 100) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R Z6054 u28 28),Z2241,Z2241⟩,⟨(R u108 Z3107 108),(R Z6871 u52 52),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1339,(R Z5308 u84 84),Z1339,Z1339⟩,⟨(R u49 Z2517 49),Z6227,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3250 127),Z7051,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4733,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1532,(R (R Z5413 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u49 Z2712 49),Z6530,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3460,Z7240,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R Z7651 u28 28),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5016 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z5863,Z1977,Z1977⟩,⟨Z2978,Z6756,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z315 15),(R Z4012 u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1239,Z5182,Z1239,Z1239⟩,⟨Z2313,Z6094,Z2313,Z2313⟩,⟨(R u127 Z3152 127),(R Z6905 u28 28),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z502,(R Z4336 u102 102),Z502,Z502⟩,⟨Z1387,(R (R Z5338 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u113 Z2538 113),Z6290,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R Z7109 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z688,(R Z4776 u84 84),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5555 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2775 u22 22),Z6566,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3524,(R Z7279 u110 110),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R Z7411 u28 28),(R u65 Z20 65)⟩,⟨(R u15 Z728 15),(R Z4870 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1736 u42 42),(R (R Z5719 u96 96) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 Z2840 127),Z6667,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z188 u84 84),Z3813,(R Z7694 u52 52),(R Z188 u84 84)⟩,⟨Z940,(R Z5069 u84 84),Z940,Z940⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5967,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u106 Z3011 106),(R Z6821 u28 28),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u88 Z382 88),Z4112,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1305,(R (R Z5224 u84 84) u96 96),Z1305,Z1305⟩,⟨Z2368,(R Z6155 u110 110),Z2368,Z2368⟩,⟨Z3198,Z6982,Z3198,Z3198⟩⟩,⟨⟨Z565,(R Z4560 u100 100),Z565,Z565⟩,⟨Z1470,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1470,Z1470⟩,⟨Z2594,(R Z6440 u52 52),Z2594,Z2594⟩,⟨Z3327,(R Z7149 u52 52),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R Z7577 u28 28),(R u1 Z38 1)⟩,⟨(R u79 Z751 79),(R (R Z4926 u84 84) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R Z5767 u100 100),Z1817,Z1817⟩,⟨(R u104 Z2891 104),Z6716,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3849,Z7746,(R u65 Z226 65)⟩,⟨(R Z1048 u22 22),(R Z5104 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6023,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3062 127),Z6846,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4184,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1327,(R (R Z5269 u84 84) u100 100),Z1327,Z1327⟩,⟨(R (R Z2475 u40 40) u44 44),Z6198,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3229 u110 110),(R (R Z7031 u52 52) u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u108 Z604 108),Z4676,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1499,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1499,Z1499⟩,⟨Z2678,(R Z6490 u28 28),Z2678,Z2678⟩,⟨Z3417,(R Z7224 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,(R Z7629 u110 110),(R u65 Z70 65)⟩,⟨(R u79 Z788 79),(R (R Z4948 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1922 u102 102),(R Z5806 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),Z6742,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3880,(R Z7815 u52 52),(R Z273 u22 22)⟩,⟨(R u88 Z1159 88),(R Z5153 u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2274 108),Z6063,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3112,(R Z6881 u52 52),Z3112,Z3112⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4292 u22 22) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1363 u28 28),(R (R (R Z5316 u22 22) u86 86) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2526 113),(R Z6246 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R Z7070 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4741 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5419,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2731 113),Z6540,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,Z7247,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R Z7659 u28 28),(R u65 Z126 65)⟩,⟨(R Z886 u22 22),(R Z5021 u102 102),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2002 u40 40),Z5875,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2990 u42 42),Z6763,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z4032,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,Z5189,Z1260,Z1260⟩,⟨Z2339,Z6102,Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R Z6914 u52 52),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z506,(R Z4388 u102 102),Z506,Z506⟩,⟨Z1392,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1392,Z1392⟩,⟨(R u49 Z2547 49),(R Z6334 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R Z7116 u28 28),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,(R (R Z4786 u22 22) u86 86),Z694,Z694⟩,⟨(R Z1629 u28 28),(R (R Z5608 u100 100) u102 102),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2779 u22 22),(R Z6590 u52 52),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3542,(R Z7288 u110 110),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R (R Z7431 u28 28) u52 52),(R u65 Z24 65)⟩,⟨(R u15 Z737 15),Z4891,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,(R (R Z5724 u96 96) u102 102),Z1765,Z1765⟩,⟨(R u127 Z2849 127),(R Z6696 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3823,(R Z7708 u110 110),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z964 u84 84),(R (R Z5074 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2104 u42 42),Z5990,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3023 63),(R Z6827 u28 28),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4128 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1315,(R (R Z5247 u84 84) u96 96),Z1315,Z1315⟩,⟨(R Z2373 u42 42),(R Z6160 u52 52),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3208,Z6990,Z3208,Z3208⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4584 u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1480,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1480,Z1480⟩,⟨(R u49 Z2609 49),(R Z6454 u28 28),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,(R (R Z7167 u52 52) u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7587,(R u1 Z42 1)⟩,⟨(R u15 Z759 15),(R Z4934 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1873,(R Z5779 u100 100),Z1873,Z1873⟩,⟨(R u88 Z2898 88),(R Z6727 u110 110),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,(R Z7767 u52 52),(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),Z5114,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2203,Z6028,Z2203,Z2203⟩,⟨(R (R Z3092 u44 44) u52 52),Z6854,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4258 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1331,(R (R Z5279 u84 84) u102 102),Z1331,Z1331⟩,⟨(R (R Z2479 u40 40) u44 44),Z6211,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3237 63),(R Z7035 u52 52),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4696,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1504,(R (R Z5395 u22 22) u86 86),Z1504,Z1504⟩,⟨(R (R Z2696 u84 84) u100 100),Z6499,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3434,(R Z7229 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3706,(R (R Z7640 u28 28) u52 52),(R u1 Z89 1)⟩,⟨(R Z810 u96 96),Z4974,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1931,(R Z5812 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2947 113),Z6747,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3884,(R Z7841 u52 52),(R Z295 u102 102)⟩,⟨(R u88 Z1218 88),(R Z5159 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6078,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3116 108),Z6886,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4300 u22 22) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1370,(R (R Z5328 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u113 Z2530 113),Z6270,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z7097,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4757 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1551 u86 86),Z5517,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2739 113),(R Z6555 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z7255,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7666 u28 28),(R u65 Z130 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5027 u102 102),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u104 Z2009 104),Z5915,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2995,Z6785,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4058 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1282,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1282,Z1282⟩,⟨(R Z2344 u110 110),Z6110,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3175,Z6960,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z530 15),Z4408,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1430,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1430,Z1430⟩,⟨(R u49 Z2551 49),(R Z6339 u52 52),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3293 127),Z7122,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z705,(R (R Z4791 u22 22) u86 86),Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5643,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2801 u86 86),Z6607,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3559,Z7292,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,Z7451,(R u65 Z29 65)⟩,⟨(R u79 Z743 79),(R Z4904 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1785,(R (R Z5756 u100 100) u102 102),Z1785,Z1785⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6703 u52 52),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,Z7722,(R u1 Z200 1)⟩,⟨Z969,(R (R (R Z5079 u22 22) u86 86) u102 102),Z969,Z969⟩,⟨(R u106 Z2110 106),Z6006,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3037 63),(R Z6835 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4152 u100 100),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1319,(R (R Z5260 u84 84) u96 96),Z1319,Z1319⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6170,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3216,(R Z6998 u52 52),Z3216,Z3216⟩⟩,⟨⟨Z593,(R Z4604 u102 102),Z593,Z593⟩,⟨Z1490,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1490,Z1490⟩,⟨(R u113 Z2623 113),(R Z6462 u28 28),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,Z7177,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,Z7595,(R u65 Z62 65)⟩,⟨(R u15 Z763 15),(R (R Z4939 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1893,(R Z5785 u100 100),Z1893,Z1893⟩,⟨(R u88 Z2903 88),Z6732,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z247,Z3864,(R Z7784 u52 52),Z247⟩,⟨Z1075,(R (R Z5139 u96 96) u102 102),Z1075,Z1075⟩,⟨(R u108 Z2217 108),Z6035,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),(R Z6860 u52 52),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4266 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1335,(R Z5286 u84 84),Z1335,Z1335⟩,⟨(R u49 Z2510 49),(R Z6222 u52 52),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),Z7042,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨Z1512,(R (R Z5405 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2700,(R Z6520 u110 110),Z2700,Z2700⟩,⟨Z3452,(R (R Z7235 u28 28) u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R Z7646 u28 28),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5008 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1941,Z5825,Z1941,Z1941⟩,⟨(R u113 Z2956 113),(R Z6752 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3980,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5164 u102 102),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2300,(R Z6088 u110 110),Z2300,Z2300⟩,⟨(R u63 Z3127 63),Z6891,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4308 u22 22) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1377,(R (R Z5332 u22 22) u86 86),Z1377,Z1377⟩,⟨(R u113 Z2534 113),(R Z6280 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R Z7104 u52 52),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,Z4767,Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5538 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,(R Z6560 u52 52),Z2750,Z2750⟩,⟨Z3498,(R Z7268 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3763,(R (R (R Z7682 u28 28) u52 52) u110 110),Z158⟩,⟨(R Z915 u86 86),Z5050,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 Z2064 104),Z5957,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u106 Z3003 106),Z6792,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4076,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1287,Z1287⟩,⟨Z2351,Z6126,Z2351,Z2351⟩,⟨Z3188,(R Z6972 u28 28),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z544 79),Z4456,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1443 u96 96),(R (R Z5359 u22 22) u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2571 113),(R Z6402 u28 28),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3317,Z7127,Z3317,Z3317⟩⟩,⟨⟨Z714,(R Z4839 u100 100),Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5670 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6620 u52 52),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3575,Z7321,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28674 ok28674)
