import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s32960 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 89619861536784) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 131955220676686) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 134153237332048) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 127550328537124) (lf 16846315699) (lf 16846315699))) (node (node (lf 756683911430455428) (lf 9663873040) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189349415) (lf 8265123247394833252438) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430036119) (lf 7231925392399170682888) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 9002857875967457067046) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 12214255640) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 860285395295158292) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 76971183046668) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 134148203872304) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 131952670539816) (lf 51129237020685) (lf 51129237020685)) (node (lf 5704851525) (lf 860288695843356722) (lf 5704851525) (lf 5704851525)) (node (lf 108807751456828358694338600) (lf 1098959680723877908) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375437) (lf 8117477222917199183932) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 11678277678) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 131956428636256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192783) (lf 6936606350433440595976) (lf 62128917192783) (lf 62128917192783)) (node (lf 138555110105316) (lf 1044936275599491108) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13624500363) (lf 100065222246416) (lf 13624500363) (lf 13624500363)) (node (lf 1369155862660497448) (lf 115461539487826) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 138003542139091) (lf 7305793433487435923464) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050869) (lf 6789203553321033809962) (lf 17249050869) (lf 17249050869))) (node (node (lf 46731190542357) (lf 1008919572671741976) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297257) (lf 1098959680724262932) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 7305793435686459179020) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 882803388868755506) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682645) (lf 9150566937645734903848) (lf 121506840682645) (lf 121506840682645)) (node (lf 963883583311200390) (lf 891813887665029176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925323) (lf 8560117993903508357140) (lf 1925323) (lf 1925323)) (node (lf 3375445) (lf 8560199085085080240196) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 14362632278) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 138546787287112) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020456222141603906) (lf 747672307484622856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2039929) (lf 1044943972181000228) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 981863889644355600) (lf 3154255887) (lf 3154255887)) (node (lf 3825623061) (lf 105012487913480) (lf 3825623061) (lf 3825623061)) (node (lf 51133398294557) (lf 9003056017858387312648) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 846777889042399280) (lf 974943) (lf 974943))) (node (node (lf 12282159251) (lf 131951865233436) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 120959097602084) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258149) (lf 1044912086343876620) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 7453367412465659838520) (lf 3162407) (lf 3162407))) (node (node (lf 778273) (lf 123157516910646) (lf 778273) (lf 778273)) (node (lf 6107553867) (lf 1098981670956818492) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 891794095449096212) (lf 7584211023) (lf 7584211023)) (node (lf 3490145) (lf 945866977925791818) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13356032135) (lf 10939433032) (lf 13356032135) (lf 13356032135)) (node (lf 127555698237576) (lf 8265105228598277226574) (lf 127555698237576) (lf 127555698237576)) (node (lf 46734814781461) (lf 8560036922513145774088) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114361) (lf 882796790993518630) (lf 16712114361) (lf 16712114361))) (node (node (lf 26939175837705) (lf 9150566924451595370512) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852236821) (lf 909804096918732812) (lf 7852236821) (lf 7852236821)) (node (lf 139103322218653) (lf 76971182948364) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 909834881834975280) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 8265123215508996046876) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198940) (lf 945860936517435434) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577798375) (lf 1098959680723779604) (lf 16577798375) (lf 16577798375)) (node (lf 3440955) (lf 8117513249515194957880) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (node (lf 5033730061) (lf 1044943972181205062) (lf 5033730061) (lf 5033730061)) (node (lf 13577380161132323012656) (lf 882796790993436708) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 89619862028304) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 14630469716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998051014) (lf 1098993770618060882) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867093) (lf 882803388063301668) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885787659) (lf 1116971880478343184) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 9298167937122211463254) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950551) (lf 9002812823478508863496) (lf 16711950551) (lf 16711950551)) (node (lf 2072701) (lf 8117450189224807006246) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 13825064984) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 882810540257738772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095471648) (lf 6789203536828359393292) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178761) (lf 1098999263142838320) (lf 3178761) (lf 3178761))) (node (node (lf 85837127537679366701088780) (lf 92364614467624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125357547602052) (lf 891817741525762098) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803301) (lf 7305712375291212873748) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408207) (lf 1098981670956695612) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409359877) (lf 13087719478) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 138554572243056) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965257) (lf 8559919828922833928200) (lf 7583965257) (lf 7583965257)) (node (lf 8121147447) (lf 103359462211620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946296333) (lf 837748700360425488) (lf 1946296333) (lf 1946296333)) (node (lf 3959873587) (lf 630578720997998600) (lf 3959873587) (lf 3959873587)) (node (lf 138003407855819) (lf 8560172030501967134728) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224522429) (lf 846770193803214890) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85771907383428) (lf 92369446043676) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475176) (lf 6375735332) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990887) (lf 8117450174931155845132) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 9002920932959310135346) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 102266258800686) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453701) (lf 990896933730746424) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846250187) (lf 7453331363877431509012) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 1098986069003206724) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (node (lf 57728186064937) (lf 1135024762163740744) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020456222074355730) (lf 846751500763168776) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872496543863466164280) (lf 1044946171204288548) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956871) (lf 7896134284241535614992) (lf 9731956871) (lf 9731956871)) (node (lf 7852236851) (lf 860268902083624972) (lf 7852236851) (lf 7852236851)) (node (lf 6510321749) (lf 6936642381429482881036) (lf 6510321749) (lf 6510321749)) (node (lf 2105583) (lf 101160438923312) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 963856087936204828) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 134153237332004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1908965) (lf 765693303332306964) (lf 1908965) (lf 1908965)) (node (lf 3195179) (lf 8560172056890246201400) (lf 3195179) (lf 3195179))) (node (node (lf 86441664369572614215221262) (lf 100061195862070) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 909834883244310596) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 990873288056635412) (lf 16175194343) (lf 16175194343)) (node (lf 3342691) (lf 8560280153176907939914) (lf 3342691) (lf 3342691)))) (node (node (node (lf 22541666230281) (lf 1008919577168183374) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550791339) (lf 8265123242996786741326) (lf 12550791339) (lf 12550791339)) (node (lf 64327672045589) (lf 8560054936911655288840) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712016057) (lf 1044926379994775590) (lf 16712016057) (lf 16712016057))) (node (node (lf 82209907356971112272592904) (lf 85766739034136) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772796967) (lf 990896930777956364) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 6789149493632830849036) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 1044942872669356080) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 95668786282536) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 105015708942384) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 9002758786880050085908) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 9003056044246666379320) (lf 3178821) (lf 3178821))) (node (node (lf 2214797329) (lf 1008908577555513402) (lf 2214797329) (lf 2214797329)) (node (lf 6241787917) (lf 111057050402890) (lf 6241787917) (lf 6241787917)) (node (lf 1990771) (lf 801734195516096548) (lf 1990771) (lf 1990771)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 10939432984) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 16912449620) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092016033906830) (lf 1098999268176199772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 990889780730806308) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9597722763) (lf 6420223621556246741008) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 105012756471820) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2031830) (lf 8560117987306438590472) (lf 2031830) (lf 2031830)) (node (lf 14020102025499227422780) (lf 891803991053746214) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12013756563) (lf 15033171992) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 105013293219860) (lf 3825655833) (lf 3825655833)) (node (lf 1153045214564941984) (lf 7453313345080875483148) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408145) (lf 7305739413381651562546) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736230924) (lf 1134999473396187176) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821735768226848834) (lf 990896933328093234) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9150666052579048063144) (lf 9002812830075578630164) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211601) (lf 7453376426261984362564) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 589859) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 981897974504865864) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965201) (lf 6789068426640514777096) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 891820483057057828) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940491) (lf 117657408552976) (lf 9731940491) (lf 9731940491)) (node (lf 133603213598867) (lf 74773166325768) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 9002902895471056437256) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980353213) (lf 8560172049193664806954) (lf 16980353213) (lf 16980353213))) (node (node (lf 85771907383428) (lf 8855193845887406506012) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064487979) (lf 107764957872164) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 8560181039900245147660) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 9002956961756329164850) (lf 3440927) (lf 3440927))) (node (node (lf 8117288054694580748428) (lf 123156980039726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535120453641) (lf 882808887433527356) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974507) (lf 9002857866071852417044) (lf 1974507) (lf 1974507)) (node (lf 3391835) (lf 8560280149878373056580) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597689991) (lf 16107044899) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160359) (lf 1135026961187029064) (lf 128105521160359) (lf 128105521160359)) (node (lf 1089990970954113218) (lf 1044909887320260616) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130805) (lf 134148203872292) (lf 16712130805) (lf 16712130805))) (node (node (lf 13892706443) (lf 1080943082922999824) (lf 13892706443) (lf 13892706443)) (node (lf 4094107685) (lf 105012756086796) (lf 4094107685) (lf 4094107685)) (node (lf 6510321693) (lf 9002677717688710758412) (lf 6510321693) (lf 6510321693)) (node (lf 2056383) (lf 882808885621522480) (lf 2056383) (lf 2056383))) (node (node (lf 10330320810210796666888) (lf 7896134290838605381660) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4094124061) (lf 91265841102886) (lf 4094124061) (lf 4094124061)) (node (lf 1876165) (lf 846758097832935444) (lf 1876165) (lf 1876165)) (node (lf 3244337) (lf 9002902921859335503928) (lf 3244337) (lf 3244337))) (node (node (lf 1564833) (lf 9298086854736732602422) (lf 1564833) (lf 1564833)) (node (lf 981897982089117834) (lf 990899676537126980) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 8560235087493820203028) (lf 16040943791) (lf 16040943791)) (node (lf 3342697) (lf 1098999263142838352) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79790579942186610048679940) (lf 136350381572180) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15772115115) (lf 8855446074954330406990) (lf 15772115115) (lf 15772115115)) (node (lf 12544308438262509764628) (lf 882780298319101960) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615675) (lf 7231952430489609371686) (lf 8389615675) (lf 8389615675))) (node (node (lf 720655664502898824) (lf 92363808899096) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 1098983321835044876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 747674509326467084) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 1044943972181000240) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627475) (lf 8264961092519480180776) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 108858027065392) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 801722100888240148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 8117450201319434911804) (lf 3342661) (lf 3342661))) (node (node (lf 15100813469) (lf 14630469704) (lf 15100813469) (lf 15100813469)) (node (lf 1495245659191197708) (lf 1044946171204460618) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7718199347) (lf 1098971775351734308) (lf 7718199347) (lf 7718199347)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 11274616867) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 123159932829786) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465169) (lf 5460866824533992112136) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863588) (lf 882806686598234148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476787339) (lf 756683907872915472) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688745) (lf 105015306608690) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398278219) (lf 846751502105542664) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 8117477210822571278374) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1220629) (lf 117653516124184) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 990873288258060308) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 9002839847275296391180) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 846774591849726002) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230797) (lf 1008898681950863400) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 860290895269298232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621449384) (lf 7453313349478921994260) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3227987) (lf 9002902928456405270596) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630814725) (lf 13825761358) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 119852807913544) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192721) (lf 7748299118475156291592) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 990899676335603748) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537279629) (lf 136349106503696) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376418857106) (lf 882810539452432392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057755) (lf 1098953083654373384) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 846774590507466800) (lf 1056879) (lf 1056879))) (node (node (lf 1677910023) (lf 10469572636) (lf 1677910023) (lf 1677910023)) (node (lf 138001394393267) (lf 111057050353700) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 8560199054298754662412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 7453331383668640809016) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615890572) (lf 9150512897748741242926) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259970569) (lf 945859282216828988) (lf 57729259970569) (lf 57729259970569)) (node (lf 2072817) (lf 7748515297854340235284) (lf 2072817) (lf 2072817)) (node (lf 3375457) (lf 990900775847329862) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208351879) (lf 16644333688) (lf 11208351879) (lf 11208351879)) (node (lf 127555698237606) (lf 1008919572671791182) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132995625029) (lf 6936723444023752441864) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283625) (lf 1099005860212703268) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7600842263877932630150) (lf 9150548910053085855760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852204069) (lf 860290892316508172) (lf 7852204069) (lf 7852204069)) (node (lf 8389369885) (lf 828739301008506892) (lf 8389369885) (lf 8389369885)) (node (lf 1958079) (lf 990895278289027120) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345582600) (lf 1008892084881096732) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12685107357) (lf 860288695306485802) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 81369229459476) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 945857082321141816) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 113262180548666) (lf 1826971) (lf 1826971)) (node (lf 5436432453) (lf 1098986069003329604) (lf 5436432453) (lf 5436432453)) (node (lf 8855513644349823500462) (lf 9003056024455457079316) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3482023) (lf 9003056058540317540434) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92918464454791) (lf 1080987066810892384) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400973) (lf 1080981565829988436) (lf 1400973) (lf 1400973)) (node (lf 14430134471) (lf 990866690986606600) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 9002839861568947552294) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662170760) (lf 1080956277062172696) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107859607) (lf 860278798225293332) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 828739301008605196) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 1098989367538040880) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 113260972589096) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 120952655151152) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 909808493555744788) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342663) (lf 8117459208518689669180) (lf 3342663) (lf 3342663))) (node (node (lf 319523) (lf 16912449608) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 120959097602128) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 107756703318052) (lf 16443662515) (lf 16443662515)) (lf 3539325))))) (node (node (node (node (node (lf 155659) (lf 10939924496) (lf 155659) (lf 155659)) (node (lf 10773348921001831055364) (lf 136353267253326) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 134148203995216) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 134148203610148) (lf 16309182643) (lf 16309182643))) (node (node (lf 92368171745412) (lf 79170474541072) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941189316623) (lf 8855419057754612645974) (lf 26941189316623) (lf 26941189316623)) (node (lf 16577650839) (lf 7305712368694143107080) (lf 16577650839) (lf 16577650839)) (node (lf 16846250171) (lf 7453367402570055188518) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 981884780365135896) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 860288693830090772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695248) (lf 945832893065068556) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 990907372917112880) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 136350717116456) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681115941660810297348) (lf 860290894866645042) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803303) (lf 6789203541226405904404) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391821) (lf 9002920938456868274236) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 13087653934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 136354475212896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412305) (lf 7231754255613330292744) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 1098979471933243428) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 819734301850910736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 127556167467103) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003542139083) (lf 882780299124572168) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 6936777505910978658346) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1677893637) (lf 1080981565829988376) (lf 1677893637) (lf 1677893637)) (node (lf 12416630952) (lf 105014500835364) (lf 12416630952) (lf 12416630952)) (node (lf 1876163) (lf 7453367388276404027404) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 9002893911361545863218) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 8855446054063609479208) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035941177349128326) (lf 909832140437930040) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925291) (lf 9002839851673342902292) (lf 1925291) (lf 1925291)) (node (lf 3391829) (lf 945863679390908484) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 981902372551442504) (lf 57728185999397) (lf 57728185999397)) (node (lf 102157552558725185994768402) (lf 74770012209160) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306077753) (lf 1098987168514752548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301739535) (lf 1008885487811231760) (lf 5301739535) (lf 5301739535)) (node (lf 7852204083) (lf 74773166686216) (lf 7852204083) (lf 7852204083)) (node (lf 8389369947) (lf 666609713080860684) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 882806686598234160) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 136349911810076) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 120952655151140) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564549) (lf 1098955282677628940) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 882806687403638840) (lf 3211559) (lf 3211559))) (node (node (lf 221207) (lf 131953610063926) (lf 221207) (lf 221207)) (node (lf 7181393995) (lf 891820491177246788) (lf 7181393995) (lf 7181393995)) (node (lf 7584210991) (lf 8560181044298291658772) (lf 7584210991) (lf 7584210991)) (node (lf 3514795) (lf 990902974870585418) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 119857706909768) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8855401038958056620110) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 7231889363602151653384) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018089) (lf 909818389160394790) (lf 17249018089) (lf 17249018089))) (node (node (lf 44531361882121) (lf 8855446040869469945872) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852040213) (lf 105012756348940) (lf 7852040213) (lf 7852040213)) (node (lf 138553499295962) (lf 990868890009763852) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067553) (lf 107757508788272) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107144219) (lf 9298140883638609985564) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 990885382885965866) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 6936723450620822208532) (lf 15638257863) (lf 15638257863)) (node (lf 3506491) (lf 8560235107285029503032) (lf 3506491) (lf 3506491))) (node (node (lf 2214830105) (lf 102260219117626) (lf 2214830105) (lf 2214830105)) (node (lf 6241738765) (lf 1098987173548294214) (lf 6241738765) (lf 6241738765)) (node (lf 16175194345) (lf 909818389160312868) (lf 16175194345) (lf 16175194345)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 1008895936393117712) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 15033172052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 999912930287337614) (lf 1098993765584724050) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389599349) (lf 891810587452260388) (lf 8389599349) (lf 8389599349))) (node (node (lf 5033271307) (lf 85771570872336) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 8855446081551400173658) (lf 131403384971407) (lf 131403384971407)) (node (lf 16644833494) (lf 7231952413996934955016) (lf 16644833494) (lf 16644833494)) (node (lf 14020102025499227619420) (lf 8560172046994641551398) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161191059) (lf 688152) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 882786897200971796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450596896) (lf 801717704855011340) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211529) (lf 1099005860212703280) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 981877083783888936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125357547602052) (lf 105015306485810) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835899561) (lf 801722102901522452) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440975) (lf 8117513251714218213436) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483101701) (lf 100066497560630) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 138555109113976) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416017) (lf 9002641686692668473352) (lf 5436416017) (lf 5436416017)) (node (lf 7986667575) (lf 990895278289027108) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946263557) (lf 9664266256) (lf 1946263557) (lf 1946263557)) (node (lf 102816619585683) (lf 860268901815189512) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 9002893888271801679880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549853) (lf 9002857878166480322602) (lf 16980549853) (lf 16980549853))) (node (node (lf 85771907383428) (lf 756690504137375772) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475176) (lf 105015306240036) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892547) (lf 8560172032700990390284) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 990889780731052082) (lf 3522845) (lf 3522845))) (node (node (lf 121508719730837) (lf 11677532206) (lf 121508719730837) (lf 121508719730837)) (node (lf 57729259987013) (lf 1044940129259290680) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 846758099175309332) (lf 16846250155) (lf 16846250155)) (node (lf 3408215) (lf 8117513256112264724548) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 1008926169741606984) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605361377491) (lf 882780298319003656) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259417144) (lf 1098989367538040868) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11745239183) (lf 8265069165716397735952) (lf 11745239183) (lf 11745239183)) (node (lf 3422855189) (lf 666609717040283660) (lf 3422855189) (lf 3422855189)) (node (lf 68725987057749) (lf 7231790286609372577804) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 990893079265738800) (lf 2105535) (lf 2105535))) (node (node (lf 963870385950048390) (lf 981870486714122268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 134148203995172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443580645) (lf 81367081975828) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 9002893914660080746552) (lf 3359023) (lf 3359023))) (node (node (lf 1319067) (lf 981884780365283382) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 107764957970500) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 1044916484390387732) (lf 16175194319) (lf 16175194319)) (node (lf 3178857) (lf 990907372917112912) (lf 3178857) (lf 3178857)))) (node (node (node (lf 40133852274697) (lf 1008919579315667022) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452171) (lf 8855419053356566134862) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 801715503818473480) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812360888) (lf 6789203551122010554406) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 82209907429036952849072140) (lf 819747494782369816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 990868890211549196) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553297944732) (lf 7231871351402665394188) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 1098986069003108400) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 783718698971414568) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 107764957872176) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 6567806583544469602324) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 7305793462074738245692) (lf 3195205) (lf 3195205))) (node (node (lf 6509830169) (lf 13825065032) (lf 6509830169) (lf 6509830169)) (node (lf 6241689613) (lf 945866978798223434) (lf 6241689613) (lf 6241689613)) (node (lf 7852679251) (lf 828755793682972708) (lf 7852679251) (lf 7852679251)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 123159664394326) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436465225) (lf 1098999263142862940) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028083) (lf 1044932977064558628) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403029131) (lf 92368640737296) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 105013293342740) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644833494) (lf 9002839845076273135624) (lf 16644833494) (lf 16644833494)) (node (lf 14020088513050675216444) (lf 8117459196424061763622) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14161240211) (lf 16107044888) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 81370236452884) (lf 8120639543) (lf 8120639543)) (node (lf 843877) (lf 828739302619283468) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 828760193340211250) (lf 3457297) (lf 3457297))) (node (node (lf 86322065875085) (lf 8265069178910537269288) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 1044940128856637490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461608) (lf 6936804515414115024916) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244369) (lf 891820483728162884) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 1335368) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 1008919572671742024) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192777) (lf 6936642379230459625480) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130743) (lf 909834881834975268) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246859) (lf 119856431841296) (lf 10537246859) (lf 10537246859)) (node (lf 837769598262853778) (lf 105012487651336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 909801896888844296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 891806190077001770) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10470203524) (lf 9150341751067296202780) (lf 10470203524) (lf 10470203524)) (node (lf 94905178124558541550665754) (lf 107758515421220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 909804095912099852) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 9003001997752602951730) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615939732) (lf 131953073193006) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729259986953) (lf 909830485197799484) (lf 57729259986953) (lf 57729259986953)) (node (lf 2072811) (lf 7305793440084505690132) (lf 2072811) (lf 2072811)) (node (lf 3473755) (lf 9003002007648207601732) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10134560903) (lf 16107462768) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 1080987063388209224) (lf 128104447402121) (lf 128104447402121)) (node (lf 981902380672499858) (lf 1098953083654012936) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130793) (lf 990907372917112868) (lf 16712130793) (lf 16712130793))) (node (node (lf 11745222791) (lf 1134986279256752144) (lf 11745222791) (lf 11745222791)) (node (lf 4094107669) (lf 76972189679628) (lf 4094107669) (lf 4094107669)) (node (lf 68725987057693) (lf 747674506507878412) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 891816085010481200) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345598996) (lf 8265069172313467502620) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107771) (lf 990883183862710310) (lf 8389107771) (lf 8389107771)) (node (lf 16443547845) (lf 882786895388770324) (lf 16443547845) (lf 16443547845)) (node (lf 3309873) (lf 909828285167910968) (lf 3309873) (lf 3309873))) (node (node (lf 1269911) (lf 1008906378532257846) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 1044942878508122180) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 9002956945263654748180) (lf 16040911055) (lf 16040911055)) (node (lf 3285391) (lf 1099005860212703312) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605864921497911300) (lf 1008923975214694486) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 9298167932724164952142) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 891787497708060680) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 7305739406784581795878) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 92364614205464) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957927) (lf 1098955282677751820) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 8560036924712169029644) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 1098987168514752560) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111123) (lf 102265856147496) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 12818448432) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 828743699055116308) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 8560172059089269456956) (lf 3162439) (lf 3162439))) (node (node (lf 15100813457) (lf 15033172040) (lf 15100813457) (lf 15100813457)) (node (lf 1495245658788495372) (lf 1098989372571549770) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16577896691) (lf 97859890708516) (lf 16577896691) (lf 16577896691)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 11275624488) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 131956025983066) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 53331750412361) (lf 630578717038575624) (lf 53331750412361) (lf 53331750412361)) (node (lf 138555110105330) (lf 891813885987192868) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13624270987) (lf 8264898028930557345808) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688721) (lf 105015709261880) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357961242) (lf 8117414143935113560072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599005) (lf 8560199068592405823526) (lf 16980599005) (lf 16980599005))) (node (node (lf 15944596496403) (lf 119852807815192) (lf 15944596496403) (lf 15944596496403)) (node (lf 8120639529) (lf 1044940126843371540) (lf 8120639529) (lf 8120639529)) (node (lf 106994141370981130044981282) (lf 7231970430594467725324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 8117414167024857743410) (lf 3473689) (lf 3473689))) (node (node (lf 121508719730843) (lf 1134999473396285480) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023109831) (lf 882810542673657912) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 828743700665794580) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 909834882237677636) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9463472261) (lf 13826023502) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061861) (lf 123151745450056) (lf 31339370061861) (lf 31339370061861)) (node (lf 101553901350691461298454544) (lf 8117233999950018412552) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781943) (lf 1044942872669356068) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246853) (lf 138548129792016) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 882780300131205128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 8117513223126915891208) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 882803388063301680) (lf 1056863) (lf 1056863))) (node (node (lf 3691192343) (lf 113260167282716) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393243) (lf 12818448420) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 9002920912068589207564) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 846777890384609336) (lf 3260709) (lf 3260709))) (node (node (lf 270363) (lf 12214403126) (lf 270363) (lf 270363)) (node (lf 57729796874249) (lf 990895278490615868) (lf 57729796874249) (lf 57729796874249)) (node (lf 2072805) (lf 8117450179329202356244) (lf 2072805) (lf 2072805)) (node (lf 3408225) (lf 1044943972181082182) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 13355835527) (lf 13355835527)) (node (lf 127554691580040) (lf 1080977167783460942) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045651) (lf 7231871349203642138632) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249018101) (lf 7231889380094826070054) (lf 17249018101) (lf 17249018101))) (node (node (lf 1187857) (lf 9298122862643030704144) (lf 1187857) (lf 1187857)) (node (lf 7852204053) (lf 882810539720867852) (lf 7852204053) (lf 7852204053)) (node (lf 139103322218715) (lf 846753699786424332) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 1044938474622779440) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 1080949679992766492) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 882810541734133802) (lf 16980091067) (lf 16980091067)) (node (lf 7986798631) (lf 945837291111481364) (lf 7986798631) (lf 7986798631)) (node (lf 3506487) (lf 990893079265935416) (lf 3506487) (lf 3506487))) (node (node (lf 1237135) (lf 12482936890) (lf 1237135) (lf 1237135)) (node (lf 6241787979) (lf 108864469598278) (lf 6241787979) (lf 6241787979)) (node (lf 1974385) (lf 91262686642212) (lf 1974385) (lf 1974385)) (node (lf 3506545) (lf 9003056064037875679324) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92918464454789) (lf 1135030262339436640) (lf 92918464454789) (lf 92918464454789)) (node (lf 1548429) (lf 1008926169741606996) (lf 1548429) (lf 1548429)) (node (lf 16577650899) (lf 1044909887320358920) (lf 16577650899) (lf 16577650899)) (node (lf 16980598971) (lf 7305757421183091310630) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662154376) (lf 1116985074618007576) (lf 87970662154376) (lf 87970662154376)) (node (lf 135802102669479) (lf 747678908379611156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 846753699786522636) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 115454224498736) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 11274977320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 127556167467056) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 81369229557780) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424585) (lf 8560181066288524214332) (lf 3424585) (lf 3424585))) (node (node (lf 352291) (lf 13825114190) (lf 352291) (lf 352291)) (node (lf 100948774286038799349235726) (lf 120952655151184) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880275) (lf 111055640854564) (lf 16577880275) (lf 16577880275)) (lf 3359103))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9664225296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 138552290541646) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 990907373118521426) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 828760191729549348) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 92368641532038) (lf 963849490866044944) (lf 92368641532038) (lf 92368641532038)) (node (lf 91277957943849737030778894) (lf 9150566962934502342742) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116164759) (lf 801715505831755784) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846119099) (lf 882796791798988838) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 12482723864) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 860290892853379092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600452128) (lf 990868890009862156) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 1098993765584617520) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569869) (lf 138549740404776) (lf 51131384569869) (lf 51131384569869)) (node (lf 15302435010) (lf 882810542271004722) (lf 15302435010) (lf 15302435010)) (node (lf 132506789404841) (lf 6936777493816350752788) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457357) (lf 990895278289190972) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 1008901984982138926) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (node (lf 62127843434513) (lf 7305541231908302716936) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147495) (lf 882808885621522468) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 9150404794865009737744) (lf 1155085) (lf 1155085)) (node (lf 1369155862660448272) (lf 134153237332063) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 121510733373595) (lf 7748515291257270468616) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050845) (lf 9002812842170206535722) (lf 17249050845) (lf 17249050845))) (node (node (lf 5704458261) (lf 1008926169741606936) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475176) (lf 105014769303588) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876131) (lf 882782498147827724) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 891810588123512882) (lf 3440925) (lf 3440925))) (node (node (lf 121508719763613) (lf 9298167911833444024360) (lf 121508719763613) (lf 121508719763613)) (node (lf 1035945575395639430) (lf 105015709139000) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 7231970434992514236436) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 990899676335702084) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 14631067738) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 1008923970718318664) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438002440724053245970) (lf 801715503818375176) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515496) (lf 111056043720740) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301985295) (lf 1080943082922901520) (lf 5301985295) (lf 5301985295)) (node (lf 4094058533) (lf 1044909887320743944) (lf 4094058533) (lf 4094058533)) (node (lf 6241869853) (lf 666609713886167052) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 891813885987192880) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 138548935098396) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 127556167467044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564517) (lf 9002956940865608237068) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 7748515317645549535288) (lf 3326247) (lf 3326247))) (node (node (lf 188431) (lf 136351656640566) (lf 188431) (lf 188431)) (node (lf 6107521035) (lf 891820484734795844) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 9002902902068126203924) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 1044946171204337738) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13745036271623) (lf 123156241842248) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 9150548944137946316878) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045637) (lf 7305676339897124077576) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956185273) (lf 91264834207782) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 44533509398541) (lf 756690501989793816) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716797751540088852) (lf 76972189941772) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 123160135155868) (lf 1044912086343516172) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034801) (lf 945863679390810160) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 9298167905236374257692) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 1098983323848310826) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 7231871355800711905300) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 9002956965054864048184) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 1135009369000837178) (lf 2214830097) (lf 2214830097)) (node (lf 6241787973) (lf 1098987168514957382) (lf 6241787973) (lf 6241787973)) (node (lf 17248952553) (lf 91264834125860) (lf 17248952553) (lf 17248952553)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 1335320) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 16107044948) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978770998050958) (lf 1044956072647655516) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121131093) (lf 909824986230177828) (lf 8121131093) (lf 8121131093))) (node (node (lf 5033385995) (lf 702640712344371216) (lf 5033385995) (lf 5033385995)) (node (lf 131403384938639) (lf 9150666044325327929434) (lf 131403384938639) (lf 131403384938639)) (node (lf 1835222) (lf 7305739390291907379208) (lf 1835222) (lf 1835222)) (node (lf 14020102025499227619388) (lf 9002893904764476096550) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12013723795) (lf 14362001432) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 891794096455729172) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 9002812825677532119052) (lf 17248821469) (lf 17248821469)) (node (lf 3293449) (lf 6936804531906789441586) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280076) (lf 1008898681950765096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 97862910869554) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 7748434233061047418900) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457359) (lf 8560280145480326545468) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630585349) (lf 12483584058) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 113255335444552) (lf 57727112241189) (lf 57727112241189)) (node (lf 7584096337) (lf 666607514057605128) (lf 7584096337) (lf 7584096337)) (node (lf 16712130803) (lf 1044938474622779428) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887580933094851559428) (lf 113259361976336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 666607518017028104) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 891787498379329544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549821) (lf 7305793452179133595690) (lf 16980549821) (lf 16980549821))) (node (node (lf 10470203538) (lf 756690504942682140) (lf 10470203538) (lf 10470203538)) (node (lf 16644513960) (lf 105015708942372) (lf 16644513960) (lf 16644513960)) (node (lf 1892515) (lf 9002893890470824935436) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 1044932977064804402) (lf 3359007) (lf 3359007))) (node (node (lf 121508719730829) (lf 11677630510) (lf 121508719730829) (lf 121508719730829)) (node (lf 40136939708425) (lf 1044936275599810616) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 8117414150532183326740) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 8560235113882099269700) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999369) (lf 1080983764853276744) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092909203) (lf 891787497707962376) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710125199416) (lf 120952453726244) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13892722831) (lf 963849490866536464) (lf 13892722831) (lf 13892722831)) (node (lf 7852154917) (lf 105012755988492) (lf 7852154917) (lf 7852154917)) (node (lf 53332555767837) (lf 666609716033650700) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 1044936275599491120) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 1080949679992668188) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 860285396503117862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 801722100888141844) (lf 15638241477) (lf 15638241477)) (node (lf 3178801) (lf 891813886658396216) (lf 3178801) (lf 3178801))) (node (node (lf 1319063) (lf 1135007169977581622) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 107758515519556) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194287) (lf 1098959680724140052) (lf 16175194287) (lf 16175194287)) (node (lf 3211625) (lf 1044950569250865232) (lf 3211625) (lf 3211625)))) (node (node (node (lf 40134926016521) (lf 123156241842260) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772016811) (lf 9150566958536455831630) (lf 15772016811) (lf 15772016811)) (node (lf 12544308438262509879364) (lf 828737101985349640) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056315) (lf 6936777503711955402790) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 837761893560287256) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 1044940126306500620) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553499295900) (lf 7305658327697637818380) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249050865) (lf 108857020432432) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 8264925063722461151272) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 107758515421232) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 7231889370199221420052) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 7453367414664683094076) (lf 3260741) (lf 3260741))) (node (node (lf 6509830161) (lf 688200) (lf 6509830161) (lf 6509830161)) (node (lf 1495245659191197764) (lf 990902981514461258) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 7852679219) (lf 846770192460890148) (lf 7852679219) (lf 7852679219)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 131955757547606) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223439) (lf 1099005865245966440) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028069) (lf 1098976173398310948) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476770955) (lf 756683907067609104) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 12818571300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2031840) (lf 7231970428395444469768) (lf 2031840) (lf 2031840)) (node (lf 14020102025498824769596) (lf 8560181054193896308774) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14161436819) (lf 16643981336) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 945860935041040404) (lf 31339772715033) (lf 31339772715033)) (node (lf 876645) (lf 8117396131735627300876) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 8117396152626348228658) (lf 3375385) (lf 3375385))) (node (node (lf 103914386186389) (lf 8855364989270316662824) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 1098983324385181746) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425576) (lf 7231952420594004721684) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162451) (lf 7748524331441874059332) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483200005) (lf 589891) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 1080977167783411784) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750363153) (lf 7231790284410349322248) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880279) (lf 107757508788260) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720901) (lf 123154966773776) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620322978) (lf 860285394489851912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1810525) (lf 990866690986868744) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 8560181056392919564330) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 95667980976156) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 108864469516324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 7748542315054057996300) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 9003056040948131495986) (lf 3178789) (lf 3178789))) (node (node (lf 8117414157133615939724) (lf 136351119769646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729796874309) (lf 105015977574460) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980517093) (lf 7453367392674450538516) (lf 16980517093) (lf 16980517093)) (node (lf 3490139) (lf 9003056050843736145988) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 1135043453861691464) (lf 128105521160329) (lf 128105521160329)) (node (lf 1089988771729391762) (lf 747672308155727880) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775456441) (lf 1098993765584617508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892706439) (lf 8043744265628499492880) (lf 13892706439) (lf 13892706439)) (node (lf 7852236857) (lf 860285394758287372) (lf 7852236857) (lf 7852236857)) (node (lf 8389369941) (lf 76969035464716) (lf 8389369941) (lf 8389369941)) (node (lf 2023615) (lf 909830483788398640) (lf 2023615) (lf 2023615))) (node (node (lf 10330428896601853558792) (lf 8855364982673246896156) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 1098983323579875366) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 891794094777729044) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 8117477220718175928376) (lf 3424565) (lf 3424565))) (node (node (lf 1269903) (lf 8265123229802647207990) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 1044942872669577284) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 8560280123490093989908) (lf 16040911023) (lf 16040911023)) (node (lf 3441009) (lf 8560280157574954451026) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760605869319544422404) (lf 1008926174237950042) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12684976269) (lf 9298239990318203011150) (lf 12684976269) (lf 12684976269)) (node (lf 12618104422856248672278) (lf 909801896485978120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 828753596270444582) (lf 16980599027) (lf 16980599027))) (node (node (lf 79724123619464) (lf 963862685005709336) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957911) (lf 105013292859412) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 765688907835981836) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 111056043720752) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627467) (lf 837761894499958824) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 6375997488) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 846758097833033748) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 9002893916859104002108) (lf 3211591) (lf 3211591))) (node (node (lf 123156108116112) (lf 16107044936) (lf 123156108116112) (lf 123156108116112)) (node (lf 1695823) (lf 1098989367538212938) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 101158828245028) (lf 16846332147) (lf 16846332147)) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 11274838056) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 136354072559706) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62127843434569) (lf 6567671468958578475016) (lf 62127843434569) (lf 62127843434569)) (node (lf 136355885498596) (lf 101160438923300) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11476885643) (lf 8855193839290336739344) (lf 11476885643) (lf 11476885643)) (node (lf 62125695639569) (lf 105015977697340) (lf 62125695639569) (lf 62125695639569)) (node (lf 104576584825608357357895706) (lf 8560136001704948105224) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598973) (lf 1044926379995037734) (lf 16980598973) (lf 16980598973))) (node (node (lf 1946329107) (lf 131948912115736) (lf 1946329107) (lf 1946329107)) (node (lf 8120639513) (lf 1044916484390510612) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 846753701128798220) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 8560136024794692288562) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 8265105207707556298792) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 882806688410271800) (lf 118211393151111) (lf 118211393151111)) (node (lf 1958123) (lf 7748461254658811691028) (lf 1958123) (lf 1958123)) (node (lf 3293523) (lf 7748542345840383574084) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10000343173) (lf 1335380) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 131948912214088) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 8559955857719852957704) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 1098986069003108388) (lf 16577650871) (lf 16577650871))) (node (node (lf 702640716170477700) (lf 927820693310603280) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094107699) (lf 891817738707189768) (lf 4094107699) (lf 4094107699)) (node (lf 6241869909) (lf 9002956938666584981512) (lf 6241869909) (lf 6241869909)) (node (lf 1007735) (lf 97861903990832) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 10469670940) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 6375997476) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 945832893065330700) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 9002857885863061717048) (lf 3309861) (lf 3309861))) (node (node (lf 270359) (lf 12214501430) (lf 270359) (lf 270359)) (node (lf 12101532530700077023240) (lf 1044938474623066172) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 138554573144292) (lf 8560172037099036901396) (lf 138554573144292) (lf 138554573144292)) (node (lf 3440993) (lf 1098987168514834502) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468488) (lf 1135020364117213262) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995624981) (lf 7305658325498614562824) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114409) (lf 828753594659766310) (lf 16712114409) (lf 16712114409))) (node (node (lf 26939175854093) (lf 8265123208911926280208) (lf 26939175854093) (lf 26939175854093)) (node (lf 4093943829) (lf 882782499154460684) (lf 4093943829) (lf 4093943829)) (node (lf 123709890977949) (lf 882782497342259212) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 1098981670956531760) (lf 2105473) (lf 2105473))) (node (node (lf 1946378259) (lf 1134992876326518812) (lf 1946378259) (lf 1946378259)) (node (lf 139100906021021) (lf 882798991828877354) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 990873288056274964) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 1044936275599687736) (lf 3522871) (lf 3522871))) (node (node (lf 1564815) (lf 123157785346106) (lf 1564815) (lf 1564815)) (node (lf 5436432397) (lf 108858027147334) (lf 5436432397) (lf 5436432397)) (node (lf 62129454063665) (lf 828753594659684388) (lf 62129454063665) (lf 62129454063665)) (lf 3277173))) (node (node (node (lf 756683911430455428) (lf 702640708586242064) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12617859212) (lf 1080983764853276756) (lf 12617859212) (lf 12617859212)) (node (lf 14430134423) (lf 1098953083654111240) (lf 14430134423) (lf 14430134423)) (node (lf 16846315739) (lf 846767994779959334) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 1134999473395925016) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 860280997248581652) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 882782497342357516) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 120952453726256) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 117659019165736) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 134153237332016) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 945837291111579668) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457353) (lf 9002902924058358759484) (lf 3457353) (lf 3457353))) (node (node (lf 1368227) (lf 119860592590926) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 127556167467088) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 5369102372) (lf 16577880243) (lf 16577880243)) (lf 3383707))))) (node (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 14362001492) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532684431) (lf 1044950569250971730) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 846774590507466788) (lf 2007157) (lf 2007157))) (node (node (lf 92368641532036) (lf 981863889643962384) (lf 92368641532036) (lf 92368641532036)) (node (lf 96218744414351) (lf 8855446079352376918102) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 8560090965708674318344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 7748515307749944885286) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 589848) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 846758100181942292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 1098955282677366796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3482023) (lf 1044956066809086000) (lf 3482023) (lf 3482023))) (node (node (lf 85835946946058649289785356) (lf 927833887450136616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13222035588) (lf 882803389875388466) (lf 13222035588) (lf 13222035588)) (node (lf 136904835915945) (lf 7231925398996240449556) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359055) (lf 1044938474622943292) (lf 3359055) (lf 3359055)))) (node (node (node (lf 872488965) (lf 12215148598) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 136355548954736) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223433) (lf 630578719991365640) (lf 6510223433) (lf 6510223433)) (node (lf 8121147479) (lf 909830483788398628) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946263563) (lf 102264245534736) (lf 1946263563) (lf 1946263563)) (node (lf 1466419) (lf 860264503768612872) (lf 1466419) (lf 1466419)) (node (lf 138003542139035) (lf 8117450172732132589576) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050813) (lf 9002839863767970807850) (lf 17249050813) (lf 17249050813))) (node (node (lf 5704491029) (lf 1080983764853276696) (lf 5704491029) (lf 5704491029)) (node (lf 16644513974) (lf 12818186276) (lf 16644513974) (lf 16644513974)) (node (lf 1925351) (lf 7748515293456293724172) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 9002902918560800620594) (lf 3473693) (lf 3473693))) (node (node (lf 103914386137229) (lf 100067235512366) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489704943750) (lf 101161445752888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 7305757411287486660628) (lf 16040943787) (lf 16040943787)) (node (lf 3490133) (lf 1044942872669454404) (lf 3490133) (lf 3490133)))) (node (node (node (lf 882786900221427845) (lf 14631329882) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31339370061833) (lf 1117010363385823304) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438020455122562727954) (lf 828737101985251336) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515448) (lf 990902974870536228) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956875) (lf 927820693713305616) (lf 9731956875) (lf 9731956875)) (node (lf 4094058517) (lf 1098953083654496264) (lf 4094058517) (lf 4094058517)) (node (lf 68725718605853) (lf 6789068428839538032652) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 909828284765110320) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 927827290380369948) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 127550328922148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778560549) (lf 8560280119092047478796) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 8117450199120411656248) (lf 3162411) (lf 3162411))) (node (node (lf 778263) (lf 138550679928886) (lf 778263) (lf 778263)) (node (lf 99740291233317385788735498) (lf 909834889686761540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 9002920916466635718676) (lf 16175194347) (lf 16175194347)) (node (lf 3162467) (lf 1098989367538090058) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13745036271621) (lf 131952334995528) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 9298122896727891165262) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995510293) (lf 765686708812726280) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018041) (lf 990883183661023270) (lf 17249018041) (lf 17249018041))) (node (node (lf 44533509398537) (lf 10469212184) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716799950965997588) (lf 945832893937762316) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1135030266232520860) (lf 1098955282677268492) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034785) (lf 990899676335603760) (lf 8658034785) (lf 8658034785))) (node (node (lf 85232590957988797898440714) (lf 9150666010240467468316) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516143) (lf 105015306240048) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 7748380189865518874644) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 9003002001051137835064) (lf 3547567) (lf 3547567))) (node (node (lf 6509830173) (lf 9298086856935755857978) (lf 6509830173) (lf 6509830173)) (node (lf 5436383245) (lf 111063492853834) (lf 5436383245) (lf 5436383245)) (node (lf 140753663541480) (lf 1044926379994693668) (lf 140753663541480) (lf 140753663541480)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 1597464) (lf 1597573) (lf 1597573)) (node (lf 96218610196615) (lf 16643981396) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770998018190) (lf 1044956066809110620) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389566549) (lf 97861903990820) (lf 8389566549) (lf 8389566549))) (node (node (lf 5033517067) (lf 7895909104260166680592) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 105012488036360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16644833494) (lf 828737103596027912) (lf 16644833494) (lf 16644833494)) (node (lf 114852675792889672658288700) (lf 7453376409769309945894) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161207443) (lf 14630469656) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 909808494965243924) (lf 3825655849) (lf 3825655849)) (node (lf 15101304993) (lf 7231952416195958210572) (lf 15101304993) (lf 15101304993)) (node (lf 3293453) (lf 7231952437086679138354) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663780156267462668) (lf 1080956277062434856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834058006599) (lf 945860937054306354) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465828) (lf 8560090972305744085012) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490127) (lf 9003002003250161090620) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409392645) (lf 13087752250) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061863) (lf 963883575726948424) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223377) (lf 6567707497755597504520) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 1098981670956531748) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720907) (lf 9664364560) (lf 86321394720907) (lf 86321394720907)) (node (lf 133602945163411) (lf 105012487553032) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675162) (lf 8560181037701221892104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 882798990822244394) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10000416900) (lf 8264898035527627112476) (lf 10000416900) (lf 10000416900)) (node (lf 1531963) (lf 105015977410596) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 891789697402585100) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 1098976173398556722) (lf 3408159) (lf 3408159))) (node (node (lf 6936696433977169445004) (lf 117659421818926) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729796874311) (lf 882810542942093372) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980517099) (lf 8560136008302017871892) (lf 16980517099) (lf 16980517099)) (node (lf 3359067) (lf 9002956971651933814852) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 1117012562409111624) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361344659) (lf 74772159692808) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554793) (lf 127550328799268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222795) (lf 1008885487811330064) (lf 11745222795) (lf 11745222795)) (node (lf 7852154901) (lf 76972189581324) (lf 7852154901) (lf 7852154901)) (node (lf 8389402717) (lf 7748299120674179547148) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 1098979471933243440) (lf 2056431) (lf 2056431))) (node (node (lf 84626873552489231146975240) (lf 1116978477548503068) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 860288695038050342) (lf 1548349) (lf 1548349)) (node (lf 2007269) (lf 828743699055018004) (lf 2007269) (lf 2007269)) (node (lf 3211569) (lf 8560181064089500958776) (lf 3211569) (lf 3211569))) (node (node (lf 1319055) (lf 8265069186607118663734) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212802) (lf 945863680263340100) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 8117513229723985657876) (lf 16040943823) (lf 16040943823)) (node (lf 3309929) (lf 1044956066809086032) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40134926082057) (lf 123158389325908) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550758539) (lf 9298140911126400680014) (lf 12550758539) (lf 12550758539)) (node (lf 12544308438262509879316) (lf 846751500763267080) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615707) (lf 9002812839971183280166) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520417976457) (lf 11274616856) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 1044912086343999500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 7453232280287582666764) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 990900775847247920) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698127515) (lf 100066832859176) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 108864469516336) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 9002776801278559600660) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 882808886426894396) (lf 3293509) (lf 3293509))) (node (node (lf 10805813393) (lf 14362001480) (lf 10805813393) (lf 10805813393)) (node (lf 12249052440094292082700) (lf 990902975072010314) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7986896947) (lf 93463857414180) (lf 7986896947) (lf 7986896947)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 1008895937198424092) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 138552827412566) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965263) (lf 1099005860212703327) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863588) (lf 846777889042399268) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624254603) (lf 7600815242275805528080) (lf 13624254603) (lf 13624254603)) (node (lf 26941189333009) (lf 105014769737770) (lf 26941189333009) (lf 26941189333009)) (node (lf 1794139) (lf 7305757404690416893960) (lf 1794139) (lf 1794139)) (node (lf 16980599029) (lf 909818389563260966) (lf 16980599029) (lf 16980599029))) (node (node (lf 7748434236364146507923) (lf 16912449560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 945837291984273428) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 8560117989505461846028) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 9002839868166017318962) (lf 3408153) (lf 3408153))) (node (node (lf 121506572230805) (lf 9150512894450206359592) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 1098976173398679602) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465768) (lf 7305739396888977145876) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3195219) (lf 8560181070686570725444) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630683653) (lf 1597512) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 117653516222536) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843385361) (lf 666607517010395144) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880247) (lf 945863679390810148) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940485) (lf 131951059927056) (lf 9731940485) (lf 9731940485)) (node (lf 1089971177395601554) (lf 860288693024784392) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510321755) (lf 1044909887320621064) (lf 6510321755) (lf 6510321755)) (node (lf 1056887) (lf 828760191729549360) (lf 1056887) (lf 1056887))) (node (node (lf 1677910035) (lf 102265050841116) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648923) (lf 108858027065380) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 8117477196528920117260) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 7231970454783723536440) (lf 3195173) (lf 3195173))) (node (node (lf 8117414155484147122316) (lf 138550143057966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120437257) (lf 103360469008444) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974501) (lf 882786896194338836) (lf 1974501) (lf 1974501)) (node (lf 3318163) (lf 909835981749305414) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (node (lf 101166412513416) (lf 963883575726997582) (lf 101166412513416) (lf 101166412513416)) (node (lf 1089990970752647314) (lf 6789149491433807593480) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130745) (lf 1098999263142838308) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892968591) (lf 8265105194513416765456) (lf 13892968591) (lf 13892968591)) (node (lf 3825508373) (lf 860288693293219852) (lf 3825508373) (lf 3825508373)) (node (lf 6241820701) (lf 801717702841630732) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 103359462211632) (lf 1958111) (lf 1958111))) (node (node (lf 10330428900450345598984) (lf 981870486714220572) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107741) (lf 1098969576328912934) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 909808493555646484) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 8560199078488010473528) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 12482838586) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 1098986074036666436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 9003001981259928535060) (lf 16040714415) (lf 16040714415)) (node (lf 3457393) (lf 9003002015344788996178) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760605869320014209028) (lf 1080983768276009050) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1548459) (lf 1008923970718318676) (lf 1548459) (lf 1548459)) (node (lf 12618104422856248573974) (lf 74772159791112) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 8560118003799113007142) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970662170764) (lf 981877083783626776) (lf 87970662170764) (lf 87970662170764)) (node (lf 135802102669491) (lf 81370236092436) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 801717702841729036) (lf 778319) (lf 778319)) (node (lf 1157563659344281824) (lf 990902974870536240) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 14698111115) (lf 11274879016) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 115461539381296) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 882786895388868628) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 891816085681651772) (lf 3293511) (lf 3293511))) (node (node (lf 303139) (lf 16643981384) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 115455096930384) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 103358119936036) (lf 16443662547) (lf 16443662547)) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 138553095848026) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523123217) (lf 6789032397843495747592) (lf 44535523123217) (lf 44535523123217)) (node (lf 138554908754148) (lf 990893079265738788) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13624369291) (lf 95667175669776) (lf 13624369291) (lf 13624369291)) (node (lf 1369121227842846736) (lf 107764958093380) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510733439179) (lf 9002857859474782650376) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 9002956955159259398182) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946361877) (lf 963883575726948376) (lf 1946361877) (lf 1946361877)) (node (lf 66524279021593) (lf 1098983322371915796) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 9002857861673805905932) (lf 1925349) (lf 1925349)) (node (lf 3244315) (lf 9002857882564526833714) (lf 3244315) (lf 3244315))) (node (node (lf 103914654638229) (lf 8265123222106065813544) (lf 103914654638229) (lf 103914654638229)) (node (lf 1035945575865442498) (lf 891817741928415288) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2056427) (lf 8117396136133673811988) (lf 2056427) (lf 2056427)) (node (lf 3342675) (lf 8117477227315245695044) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221568645) (lf 1597524) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 136347495596104) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033618231379) (lf 9002677715489687502856) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 108857020432420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 79170474934288) (lf 1171471) (lf 1171471)) (node (lf 3825623077) (lf 891787499385962504) (lf 3825623077) (lf 3825623077)) (node (lf 68725718605909) (lf 9003001974662858768392) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007711) (lf 1098976173398310960) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 123155772080156) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 115455096930340) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 990868890010124300) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 7305793459875714990136) (lf 3326245) (lf 3326245))) (node (node (lf 270351) (lf 117659958689846) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 1098983325056270396) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 9002893894868871446548) (lf 1957999) (lf 1957999)) (node (lf 3473761) (lf 9003056051943247773766) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468488) (lf 8043744299713359953998) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 747672310303211528) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641238713) (lf 846767993437683750) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26939175854089) (lf 8855419019271705673744) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852236837) (lf 891789698409218060) (lf 7852236837) (lf 7852236837)) (node (lf 139103053766813) (lf 909804095509135372) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 891820483057057840) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378251) (lf 8855401011470265925660) (lf 1946378251) (lf 1946378251)) (node (lf 16980091037) (lf 105014769614890) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 1044916484390027284) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 1098979471933440056) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627507527822) (lf 131953878499386) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241738821) (lf 990900776048754758) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132323209296) (lf 846767993437601828) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3252619))) (node (node (node (lf 79174032212100) (lf 756683904919994384) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 1080987063388209236) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 6789203534629336137736) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 8560136018197622521894) (lf 16846315707) (lf 16846315707))) (node (node (lf 1812111379) (lf 11677319192) (lf 1812111379) (lf 1812111379)) (node (lf 135801968418983) (lf 105013292957716) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 909804095509233676) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 127550328799280) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 123156577386536) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 134148203995184) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 990873288056373268) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244363) (lf 909830484191166524) (lf 3244363) (lf 3244363))) (node (node (lf 1400995) (lf 123159127523406) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 127550328922192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 120952453464100) (lf 16846315731) (lf 16846315731)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p32960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc261b5830886170dac185445186fa11421a6c36906990d1e1b48346868b0da41a2422183fa088210ec1fd0439088e0fe82228567080415942b784020ada229c37d08a5086e0fe821a874b0de41d2448789fa121a181c36b06050c1e1b583068577080415d42b584020ad215cc201057109ce0ff827287470de41d1439f86f20e7a1d0c37907410f4e1bd83d287ab0dec1ea445786fa115a259c4fb096512be27d84ae895b13ec25644b189f612c2288c4f90a2141261009048a05f0dac81750d180861d22810c1fd2041433e0228798a19b17342f350cb81f2016410f50c982a6431e3de87198fce1c62397c72f0391431601b83828eb31f9c3ac50c380b2077a746c16d035d359e6b38e8c8adb15b42b2866a8b5f16bc2da8538a18305dc09650bf840219ec33a82baa17b034c0678022a0c341847eb438386de0e0a743c90713760c544bb445586fa11526b3d0bd1ace11ac74350bd88c6117c6b250bb86da032c1784fab88c63eaa85cc46b08c63eb285bc177018e077a85ac5490b291f160f387c503161cae3b3872aa1670594339843f093542c633d83469abb357471b8d5308ba38e2285c4f10a150e2e01f838aa15f15942ca50ad8b92171c29c50ab8f7a1f963f387e49faf13c40f384cd0a0d3ece6eb8fb308c23f5a22ac60308a93a7e0b580b3035d3a366b48e9f08c23a32782ceeb1b0211847824455822a1152854c37b0b5a14e21a4c3690691429e0858456a14b015411050a38ada15a436d50a184d20d1a84fc29b136942761be810b08a9394e33d83489abb394c6ad84591ab9394e23384611ca5426e1be8454a1331f3c386c7b70e193be601e80828f930c240a280828bdf0de42b183a28ab73bcc77c83f71e010bb60fe85650439082e2ad85ef05da146c10587050f910d2e1b4834aa12f0da433d834aa12b05b40da50938dbe182c347509183de02e407b429586da0a52847c53f0b014236148908b8baa174429c5089877214fc1c1508787d20f9c1ee8f9ea10b421463680e319f1421607280e7183d420e1b485f50bf20d32840c3690bea17e41a3507f83f6023c133476f8f6e1dba83ec661065932fe2a786ad0c3132ee357861a994f32ec65f845f194d40262b79008a0f7049c0c550798a92159482e440d89f203342065077819603da83ac4f10dd210e4284479b817202cc3cd8059004541ce82e86eb0db5416e0f9905a8cab195433286da81f7023c13240f581f6073c07a50718532227a837c5390c2616f2177c36505dd41b6385876a874f0de402d80d7074d41ae1799008a0d3008c80782af060d419e27e9011004605a40ef474b8ffa1d2a832c1d103ba03ca831c4f10a120624830c7bb20bf1fcc391505d8cee19d429c505b819603e282ccdfd1cca08ac63b421f83fa087a82bc09707a540260fe9008a0ab16a41e983cf003619f429c4fdd89fe035c7ee5053812e0f52828c0cb01e91f063e187c0a09f19cc0b28332a09b0da434185c70db5412e27d83690d0a1b6a1c4c045071141263018115056d06e62f985390c5e18720dbc1b7039606e2823c55d009e0e5a822c22b208707dc820c073207f1cdc385c7ed0e1540f633d86daa077054c81cc7a90ffa1c5281bc24503ed40d637d8768a06708fc0fb50318a4614741d1502f8c7a0524183502d8bca178c36d502b8c9e196436d50298e3a1f0c3f45027839e073414a86d306110bc62e6829482670d9409d862905e2192c3ab87fd0fc104b633c84ae810f04cc005812c810b021c0038084a04b194c811c6630db540761bd901ca043159412882f900ba088280fd003025140762d680a107a5406e29c85d90bea1b6a801c107020a077a7eec5d708190a4e1b682928f9b13fc2eb84108f37064c0ce80b303be04140fe80bd0046064c0ce8fdc8eef0804801474589fe1032382c7050e891dce3db87768df71bec3b947858fb21e123ccc37720351d1e3f587468e071c0c3cd43958aae0e5237fc6ff0f991dd637f8774870f0ddc1c3477f8efe1f7c3cc501b8aa60e2a3a4c3770a9a0e22147c36d051d1d0e3a187ed0e911d063f58740a0330ddc1c450178ab2160280ac10b0261404e3df87138fb21c4a808c143028e008a807c1450282008a806c67902de12ba805c5490bcd402603082208e0f1efc38387d70bc1401e08482b68c4301e403d80228c371884290861a938b401c4e2830f1305401e189831b12dd4016802831d06262402802c9c506222452801c1090bf20ada800c1cd03a606d27ffcfff1e8e0f847aa4fff87c60fac7a04ffd9ffa3ffc78982c91ebd3ffe16a82bd1e5d3ff678c8f3b05863e227fdc1cf03aa06d27fcc46508b23d92101c2f3064d07de0fb82029feb07f429482ad04453fa67f68ff51fd13f867f08ff9057a0b447074ff99e320afc7144ff59fea38bc15f8f1e9fdb3fb416a82bd05a238527f5cfeb05aa0b447014ff78d961b140b683489feb0b0c16c8e069fe7215c403829b10453fc66fb82cd1d713fa67f68fe89fdf0424011853505713fb67f682c905be38127f6ce23058a3c5a7f5cdf505be3b3a7f4ce171e1a0b3479e4fe79fc6232c7f2ca53085e2312465c4270856104c4654fe3885210b420b8a329fc33c4c70e82c51e753f7e02c8fdd80ba077a60cc041026100a60148c19004e00ac6614c19805230b40188c18805300a401780351835) (ReplayFast.packedGroup 6 0x165e2cb851d0b31061e80980ea829f05b483340df81a6085c14a40dd82c20d8c0f280df030e0374070871f0e32053a06fc7250e421c6438080df029d46568ca8173056546862a78618a33f01ac4fb51898bae46228cec28f03b60c2a8cad049232a0ad28cdc11f03c6062a3adc2ef02ae1c743ad51998ec6062a8cbc2cd18f9465630084aea32700f403f519187fa463e3c687bea09f0aa482746c3827e1b0a3aec10905651a3e86b90710d1d1b0e27a83630c560aa4177875d0d8526e606180c1137141e63719078a31b42f414a518b86fa0dec256518981ae0a528c3c5f9197d461631582eea24b10d489247fb8ff601fa3d6c7ad0f15460e0b981dea3031b1436484b122ff07543a247638e521d8a3fcc1610ce21fe40c6472389a61c8a8bec26b052545ee0ea84b0a2f30834148828f0da6076c1845177840e0c3c72e50d984d2057606b90d8823b04740ae5125862244928bac5cd04f20a4a8b2d16504ad44ae0f8912aa2e7400c097514786d2451a8b8c03d20d2008a8b7d07121ad45b60ea80f8a2a700fc1c350df83c604840ac90df03113f5e0f3812122a63f5a8b5c16f09ba06d28b4c109025d459e28f852f0c39459607c82610192161411185390c6e1fca8adc26f22b5458e65b8c4f045a317a8b0c7af0f7543be37790eea2bf1b3c880515d8f2a1ee4285515b8556008a0b5c16902d61882833c269212d02d605a9066866b058419a515982d205ac01147078dd21c1c284433586aa0cd23c4c7af0f11455e0b69096a2ab142c8a9d0c702b14546085812ea29f341467e83df19fd453631a86daa2970f048a4c5c507f9451e33f8349228b17f436d51438b02450637f8736a25b05b4896513f80ae01fa89ed13d07d60f8c770513d9dce0f8477b513b8d060d2a89cc269220244de0ea9096a26b1dec1de510b86aa442a899c7b90a0944c626986e30a1144be13486c50d920d2c0ea9100a25b09a488086cf06950cd63388334a2571bd4288477d8efa1efa894c253184d1eb63d68476a24f1a443fb87c10a0544960f6806b2247142c8638156a243010c1c3511f8e7e1dc288ec38107823e6a88dc6730782127288cc07b016e03d288bd00f0611445606283fea2271a14259415d82ba062a888c27b01e9443e2db8538a21b02dc0588022a1ff43fc243510b82c2134c0f387bb20be02a40c65109808202f2882c67f2209441e06480f8a20b05c4158834ca207032c880c269052543fe824834ca1fb1ea4390472fa0be1cba3fcc6910e571cac3fc50fb8ce21a4287cc0cb212143de02a821ea1eb1b8c2679079a0f21422879c565043d43c62a88384a1df07c42708510a16f172c06685e7201642dc20750ed82de12c23edc56f074903ce0ea80f28bc31f6c2f050eb82f21a1425850e9866a098c14950e781960a4a872c0cb21b5438e2a58594a1c33b9c1f38d04a1bf417c38b47db8a161f043ed50dd819609a486dc5cd052543662eb8292a16f158c2ca50b38a9a0e12850c7030ed9126e337849aa11b0f8471a5089a1ae41e634890718f621eea837c2391c0141a6028805303bd418e2e5840ea0ab004403e50458b96179a819c6e309a6435a813c45f1aed3fbe2e682908fff045430182b88ffb001c3fdc01302611e6e020879a8fe70dac83447f18a9e41ba3e4c36b0f91082e0fc820a8fdb0db484647eb83ce418a3f3c02b2089141e373850682670c5c09947df84023fba3eec4fb216d1f6627990b28faf00b484447d386da42823e1c29d20e11ede0fe907881f7166c07d47b583a2409a1cac37107291d9e1bd9054878f1504819426783f6099a132c1fb04c90dce1b983c68a1313c4284439186e20e421cbc371072d08260fc8208850b0d9c142444586ea11121c9c37107250e661b8839888830dd4220444986ea1122221c37508851276279849c87fb13dc1fe475d8ece1d720e4c7c303911e9e3e187a68e531f0c394478f8f861e3a3b2c7c30f691c763e1871c8e7f1d9439f470f8f6e1c3a3cec7b70f391f1e3ec87d68f1b1f643c6477d8fb21df23d2c7e70f491d563f387548f5b1f9c3d6477b8fce1dea3d8c7f30fe11ebe3f987b08f471fcc3d147838fe61e0a396c7fd0e591c063fe87008f531ff43d747958ffa1ea23c3c7fd0f0d1d7e3fe875e8eaf1ff43ab47938fa61f720b3c7df02cd1e463ef87928ea31f7c3a8474f8fda1e42399c7ed0e9d146e3f5851a8df31fac37c47318fd61e52361c7ff0d851cb63fd86c28a371f1c28d41c98e66072238fc73103911c0639681c882cf1c7c0b340058e02001237ec6fd00091be637c80048e47079c27885090f761fcc391816103161fc4338868f0f721ff43af82cf06670d8c199433586c60cd224dc4f3093511d627a847488ef13d423b43fb89ee0fea1ffc4f707fd111e1ba8446a1af13c4283450389e2140a282c4f10a09430627d90c0a1630da4858438b86ee0e2a096c4fb025942960fe90a4a15307fc8544e5386d2394a853c37d214d41ae2b7906aa0eb07b483a507f8b3641fa829c37b20a5413e1b1904ea0af0dec82b504786e2411a1c4c37707110bc61b682f0a1ab010c80c500d89be4032869c045070d0a461b68290882313fc20844ab89f612aa1c2c37707090f5e1bd83d687a30dec1e843cf86f60f3a803c201200d102e27f840a881313fc204440f89fe103a182c36b0609)) (q (ReplayFast.packedGroup 6 0xaf45978275164a2c9c14089a683f307e4566836906d61d7415a85f904f62d2457a82e1165d111e3a0820883f30a9c0fc85470a8a48b20fcc1f916222c242238bf316122c440fc844705c62b22223c44705c60b7458a827b177d2bfe01d921e95fb002c00c80bc888f0da41b58b1b056a48ac581866915fe14bc2238afd0a4214a401c8049044e07dc39c87510b1e176c28d522b84f60b445824c0983ba074407b4bf3962a2bc25b2c66906552c8e1db923e962b0da41b58b2296230da41b5875c8a370a04150444786d20db491541f986d20dac3ae8b0924220da41b581f9162a111c22f8b23163d111e01c844707061dc439f83c715fd111e1da8b1083f32c2401c80490ab248441b4836b06da0b8c15982b501fa00642f4852f0bf209cc5788b65181211840fc83c716f907e61b7804903f21cd4398851b088e166c24b922117e52c26153836906d61d7491682e3161149261b4836d0b4648aa5b7c3ab16dd491e2ab83af248b17742bf4aa7954e00b40138ada954f2ae40198aa6a473155c2bf506d80aa464a57cc29b11fd2ad62fb909a8bdb0da41b6923a80932be487880490bd92abe4dd831713ed012691c8aaf156a012259ac65d0b1d2ad61b58b3505ae2ad458f4b3586d62d2455ac65d20092abe024836b06da0bb41128253244a48e4922854305b22cd45578af5075a00b40a6846b156a41b41c1524585b22cc25e3c08901162d6c9148bc6a4730dac1b685652471490e1d683b717b548fe016838320da01ca91dc27d0b4609ca91ac6b1241d01261b5836d05da09445cd836b06da0bb41288b6904a62adc5968039044a48945cf83ad0aca088c024854703ee1cf4386807301ce2e928fcc61d0c82423a2f6d0f10bda47e42a0853f166147e65e98547168917b687885ed15f147a629385bca36b153c30b852f0b7940a609e91b517c740a40a94bd7853626b25ccc5a120ad2e3e2a786ab0c2d2e261b5832297030dac1934ab5809a01d2555c52f0c3117b691885ed16622e1491a82c505962f5c5d78b090a9e1ab491d45eda46248941b58aab168a2cd459583ab17022cb45f18aaf005a2e245a485ed059e0b2457a8b2f156a1a243588b4108ca0e0c3b6879323f2184255ac36915692e26555923116562e049028b2c97030da416182c1057a2d2457a8b2f0d5a2ad61b081ab034e2d041f58acc955748941b5836d00722e0455a82c505960afc5c48b8f0a9e47a45cc827704f607dc39e87370e1e1bfc91f8aab00aa2f8c1118bab173e14a48fb8641197d2aae91d8aaaa47f0da41b0817d247e06ac902924197520fac56b523f95922bf457f80e1247b0224056523b86d60db430f85292473088c91bc007002604ba8f4c6ad173348145cc4be3849e47a25c7cbbf163e021c0d581a718220fac5784b89844a47a4112836b17120c8c5d54b89847e09145594ab5a46248945ca8be317262e24112824523d22ad25c4c03903ee0eac2a7873d0e6e1dbc37f838323ee190430e861b0bee1aac5c7845917212e0601c9231244a181c16682d917022e245c983ab064a08940fb873d0e6e1dbc37f83830c1a47da192c36b064948d659882cd170948ce39b86ff23ed48c61b4836b06da48be15a82b30a52004c1114be386d20dac5f1522d86d20dac5eb8b2317092f8e5c48b2317c548ae04a8272a4530da41b692278b5a0284139503fa07e07da8d1c7350df60e523cec79d0e79232e8d188cb14661064461522586d60db4911c56f00c2088a910c5a120a5487e03f921d802202f21c8c5570721486e24f9052a43311e490bc057074948562a98384a42717dc30b521186d20dac08a86030575483e2d085bca41b15341c54b55808a1d22591c5f905692be657c8b22969f06a40434b4d803204ba57ccaf9169a0afc5a782cd240a2d52905c669064d48262a5861ca40f00f48a8520586d6480e3308326a40306a460c51ff8d56186a8fec5f70d56187a8fdc6b106c147e63208326872f0ecc2ab804d072d47de1d58557211d47d623c909ca3e711e48f8c563074947be2f88103088947ae2a9838a95f30da41b582b50eba17e457c82e316a90c968f58324a3db14a485a51eb8d960dac36a83230cd547a61b5836d23cf015410d51e586c619c439651e386a6275a88fd11f03ed478629483a323b9477e0ff81fd052147762268486a28b18048a251db9b363d7c1718e1ca2fb008c85e917ca3b302a40f2818ca3af154c86a51d58dea474e0f98510a3a3168c2de5149818a45228e7c1ed0186464428551cd82f21a14257468f8dc61a3a8e5c1eb00d610d48aa415f818e032401140a7814e057c0c651c982c219c4199509786b6425a8e3c63b0615471625b83c1082a3f0a8e1c1ed086a142a8e0c13d0c4e11d23b0c7590ec11fe626c87f8a37f3bc41d68ee8a37b09047005071a0e21a523fcc3550ff146ee8dd91bd1c4208f476651bd849609146fa51bb98da324411f8c46a373052424351b783d6055a8dac6270c8d05a60b481ae8227044c08781dea36715e41de4963899e134425b8962a36300f4095495d899e1344264895ca35f00240088082a24707ac89151ad86d205b40ef51ab89ba14428d4c16d0695469e2eb80d7081d461609f9184a34b1d747f4515786ba455a8d1c415085e109c45e4e5382da394a833c5f90c391c7e27081f1212916660b184c120f5) (ReplayFast.packedGroup 6 0xe662ae8398a66f05e40b88456a5fb4bf40fb5335805640dc1d9804d20814cce07388c4a66305241844447888e1cd2997c01300fd4bf697e8734a027404c074526b8aba49aa996c20d064d30be7a18c8f075a3d32399c7330e6e07da0ddcc2f187e0b2c644418f831e06ec0c8532b8c161b8439487f70d2906f601a81f682b319343f4871d02ab05640de8154a653070c0c547238dc61c8a993c3a301a60a3a992d30300c2175c8de532382e21882990c249263f08bc6f348899112229618e8880911322941888888a63b25e4210897ea6370c7c4895319a63232441198c56a633092c1188e76a62f091c1178c409c870b3c6a44d559c8635541678e0aa62b014c243531391e2047c495530782f20d32981c061043d4a8e620823318a132c64fa872d9402106c51041c9a546263a0b3c0cf2605048e6178c5281ff313c9838e34811b182c937850a80cb32c466083ab1955001630586df018613dc0f486470fd21f8438e878f03924794396815302ae0ff407f808d0cde047c091806502ce0012988c05f09020e923acc1eb0c5204ec373850b0f7a1c643ac87e505de054c1678646995336f46548dd885cf049430682e6a61f1b7c3058646a61b0154029830aa61733840708c4ea60b39441618e0ea5cf38649828c468e8704ec89142098e86082289ac00925cd1e2e89a878aa613314c1d68e42a60f0eb471f5305875a386a3bec77d0a152c8e0738b22a60702541475301823e4bfe864850aa07718ac81d8476a5fb1d1c07d52fb83b603c297cc20d06114bde3308494a5eb18a432552f380ae17ba3eac7e50fa94bc6065828e8f8f1efc3e385dea5df19a42cb52ed944e0c7448952eb85121762974c1ef01f14b9e008807ea5cb07bc0d752d985560c2a964c0570745487e14d857e8f3707f43cd517da3be45f28aac1eb22a91fce29a87f2a3bb07e490f4077847a01da283c6df0a0d473e21191ce8e470d4c39151c98abe4b2283ac1ed20e9431629f90c4a07b0da481e514b818a452a896c3592259446e0b2911aa357094c96c4f97828a3e5a81bc02b206d45ae31a91dca2630d548e4414f86b6053a831c1f123551f5e0f8916a86df079c89841fb86de1f5a07dc1fb01f54036066906289f713ec80652e38396075407b4e918aae156474852e1875e0ed471852dfa37608ec1248c50a5bb127c1ea52db807a04ba96cc54b0cba42ba96bc55f0ac21b6a177c62905dd4b5626e912aa5a714248c783fea5a300fc03f52cf85ae0b6c62951b780de0c548db52cd8da61b3c30290aca597017c1d051e18026050c8f052c98b3a152429c52c784aa02128dec56707453eee02d81de91c7109c215842911c53e5e10983089bab091c12691bc87f7030c21183fa995f07bc06481de995311942358dd4994332846548fbb07663e5a654cca1195e328c1d78ca8994332847dd92c71f2d32866578ca0a58f3eec1dd8f929f2f3e5c7d34fbb876e3eea962c3ab076a38fa961d2c307560ea47e952c39f7e0ed47de52c1a5820b2c1718f2ea58337341668d8aa57f4afc16682cb1b894afe6c482e31e4d4af695e8f3505c6363a95ec2cd059637627ddc3b9075a3eea7cbc3bb07623e5a657ccaf196e0eac6564caf876a0ea465752bba28a0ae227fc4ff019a077a95cc1fd06f215bc82e52b7a56e049c08f890aa56f239c092893ca56b16b405084df07a94ace6e48e4d05c63f42958c5cf0a714abe28881cb039e12c43678744a0eb0a6c0608439030e41d2956c0c3084a17041ff52ab813e12941ea518389f6460a8e0c1f301ed43a60ad81d521d1457637381eb22ba4702862c3ab21894aa62fc8618a23f447c1c147738ee61cf2953c00720314a961799006a547268c20d8994a5430104097529f82124a760d38c18a5370bcc15a52458a8208fc92252998356021a823c6fb208d04c600c81308fcf012c3f35297821204a294ac031078d4a4e2ac804b0472082281bc541206d4a462a081f6965717e4595437586ea117c3eb528f87560e0a946c05501054a2e2fc928982120ae2943c4f909fa1232855d0ab0c954a1627e84ff24ed4a0e2f385bc87af02842d683d6a50317e415c527f8d72142293ec045025d01de01380e1207e01da93dc281041149e62d083cea4ef015c1d052758dc61a528a7c68502f20d2a89ed13d229d49ce26786472156435a938c1fd04b11f6e03087da8a0f13c426586090a0e49be8558646a07b1bb481e40f3839603ca936c2f31fea0ada935c04f041130be61782cd059e30b2617cc2f05c63112934c6790955499e31c8538a4cb14a411052638b420f4a930c5ad07a9497e8a081f6a4bb199c36d525b892a494c92cc6f10db5495e271816f09d949560b784b2a4a71254318848ca4a3155c1d98580a49f0bcc15b524d8c8212428dcc63d2371492e00883d28e3f0d7438f522d84de05d41a2521f95aa0afc90f522b844e07da582c36903562c1290fd20515ad2c0624f90a695932c0457a81f904f62b541658ac8a3fb00641394bf38cc232ea5c1c5f70cba1872582c6af06c12c0657a81f916022e0c1658b04977f0b1456a4b0195ea07e45804b4983f22cbe1628b8496030b741628b0096571aac592c54f0c3d2c262a791fc9607198430d4af583f22bd45848b2f165a2cac1648b02961309ec5664b03a40a2d2257acb2b159a0124174836b06da))) (q (q (ReplayFast.packedGroup 6 0x3348484285850a098c13e544f8a9e16f2a26c6d90dae043499d532382ea4c8aa25c1f32893033407b5427860e093c185540b813a509a3bed40b0bb215a412c43bd8efa0ef2a23c20102221882a22c52d0a661762a1dc3792875510e49f89dd06aa2892a0ccf2f058a394278cce291e320b347c45199a33203d2a07c6e50bbd466636c86cf0dae1b4c05b80b1279a45b4a0785cb0b6e40b412d81fd283212540f991990921503e8b693cd0b3a1b64a0784ff288307cc24a543fa2b65084a13543d8bf20adaa1dc37b278a50e6066840aa86f277c1a88940a86b1b9c510543386b24a22a18c28124d550be026942d8056410aa15c05d27f950a60f381eb11cd509e2d38272a84b24e41ab89f8a847152c9de542180320ae2a0fc567073d4bee0e692faa8131474a04541d858e3c5aa0dcf3d1b260b3c786541980c246f27cbcf970fe5505e41b8413107550561008539055e44329fcd3f9120d4f360e693cca82724440f1893ea81f1764a05940ea823157ca07c56904b532c67f18cb0a81b15249de540b8db21b3c36b86c925ae4ef4a04c51f0bb1501e25984eaa78b14ac9e253fd8db21b3c36b86c927f94fee2d283d2a7934fec9e451998da64662a02c6d90dae0246049809103bd225e2178415112d500e08883370565500602d83a2a7ff15ec4c053fda146088a9fdc55f0ad2097a9fcc413121145b60e5916ca7ef008400f910521594fd6193825ea7e74e644ff841313e54fc6193824f237205249d7830aa333121c1be9198a7df27ec20989eca7db4e6442751998b961b6436b86d3215a40448f09198a7d707fc1008845260e20b29f4c6df099e435a9e5c1cd27951cae33784c702c61caa5f1c31d2769192e313813d17c6192a9e9c6df03c6048430493d2946b105451a47eb89a21faa855d3770c4e42aa8cec1ff03fa08048ce53e78da63e5c8178149237a4ebc24353e58d5a187a9f1cc5f047a37929f0c55f0b254f7e00a83a2a6bf435465047ad818a106c3d652c3a5864d7a9eec1fd04ad4f6e2258604a7b307c428853d78a5214bc2ec50938d7a1ec484953d582921242395c18b0e56424a9e9c13b0c524de29e8c41522954f3e1838305028a087a994c6e3023e4ca29e6c1db01f14f2e0ed80f6a7831b3c36982ad27820c2a3b9d0370ee60e5a9e4c22304bd4f1e09083811b6d4f1629885d8a78705841a8907aa783074c1a652f5a5ea054a994c4d326514efe0fe820106094ca60f190d70f7a1eec38c905f2652054a8ccc15f03bd44c6898835502c246629dec55f0b1d4eee09c8575208300ac8209036a563174c958415783d2055a863c4cd024214148638150a76705249d991b8a7731b6436b901ea76f049c0548cd0a76b04943069378a767180c1855301827607ac1889300a76308341909330a75f08041be86030a714eb601d8082a757138435953a99c820eb471d53a783fe07f4978464d8bee1872324c64d0d6e192296fd2df048e46ea9d1c6e327454e9606c81dea4df1b9c30684c924dd4e8e2678502a7431af48494a5594aa18345204789a2361e248a5539f8966074c243492d824a24b28dbc13b236d43260f5813b21914e7606287ad827e1eb29aac6df26aa19329cdc13b12dd4e6620a842713d545be1028258a1f745bc87d538b8c164e2a9cbc4d507020494307939508e21e9c3fb539589aa183c34a420b84160a123d6c38f0c561eb29c9c23f044e31829c8c6e322454e3e7ae8f4d07563d0a939c4cf24e61eec35e938d8f621a2a961d2c31f6a0ebc7cc526fa4de140a9c4d3891c9e089c74e538b8dbe4e2a865d0f721954e2e26781eb24e94e2611f82331bc94e1e1258231047a379a9c2c05500fd4e0e035831d0832030c0f481250c1a0e040aa87150e2e1c6c3c387a30e26452423883e301d14e0609284d50702055423887a30e2d4dfe20a88aca6fb049423750ed89be43b29bdc6e70c16133c32386bd0d15055e0358156a6ab4d5434a537997c6191a9bbc6e70a154dd63de87a508dd4dce00c801301b143268648504a6bb047c18e86e726ba4bfa9b8c149061549d68b7927486df1b9c305836ea6df13440548d3ea0e304fc23a436f89a60dbc1ab907092b7047c092895a8f8b1f14284536d841a0962960c1bb0bba4afe95e92bf26da39620ddd2c11ca235641678e0e824706ec091471d8c161b7c38b871d0f621fa434686bd0c8d1f566138d41077234922efc5df0faa19329b6c2cf05c6384a9b5c3a91c754d0e2199342a5eb1c743f492f4a6c310cc9b053698e2603a29b3c511039612ba3d6c7ad07fd4d969628e4e88ef07bc27f4157827a11dc81c8156a6c725f41c0838f1f254d860f587c6a6bf4b0c7d452c5a58a38d223bc13d08ed4d760e187eaa6af4d5c125823f189d4d6e0e9830a8e1704ec17746fd80e61c2c37e5359896212ac0b9909aa6af393c11e8cb6a69f4d3c4bd4477871e189c23b53558f621f8a9a9cca111554d46374850aa57f4af46af4d55a57e35529a7c38109ae04846dd534d89b612c29a5c25b041a0c9c130534987720ecc7185347989e38d41dc8e4ea68b051c11153438aea1f1a9a0d00302954cfe20e89fe867b0cf40ef47c78dd21f1c285533d81da01ec03c85250a46147c28e86d90dae1b4c2ec8223267218848078307267704440ef5339819a024c04b84ff2622102a996d32d04b5) (ReplayFast.packedGroup 6 0xc7484f806b0aea0562142d1cb213d07160c585df0efa1c2c1af81c5041728540f8871f09c206d4a05827c838b1df445b877d0d92062c2ef903f114a1c2c3aa88a715f24f9c3ac935303d60d7c11286cf0b7e1b4c21693770f72227c402874b041606dc359900102324a2c18592ff040a0714142420b83d610b49bb87b90f521d2c3de87e50f4a12d426f82e5115e22cc306812508e249bc0b286730c924bfc173853f093a071409c83310786082a3aacaf927ce1d649a9835f1fe60894367816d23520d240ff82a7055a10b417281b7023251dc8aa806328210b960f593770f7a1f943d28755096a22bc306812508e219248aa92ff05ca0ee409c90408eb310b43ac470b8efa062c452870b069e0d6445b903f1176182c9f388a70ce21a3430587f50fca4f22385c77d116e177c0c5877d207e22943f08a150fae22ec38588a706a622ec459860b098651e49aa470b8bbe062c3be903f114a1f8450a81f115f21c2c9a98ff30db21b3c36b816d235209bc1a481af03fe0aac15691712392096c17982608fc349cc57c470b91761b3c314930f0fc21d5ca3d870a8317177c3be8af90316021ca30811f015251f4666418b8efa22dc3be818b114a2be4a44903f044a222c08f90932656229c0b088af05ce1c9426b907a85cf183438c87550fca054c0aa82e727761922995c88b15f2047c81f835b010e22bc30684d71b621aac6d6509391162be408f88a5207e0d3c1a888a72126021c457860d2656503c9af87e3279351e4324535f915e135ca44905f0f460624238837f07ce524a995c6cf0d92136c0bc86b3069216ec8335093a07e2854a4485bf27d1062e3be8af9207e22ec45288b70c1652249f3888b023e0d5ca46932b0316070c0a9937921261c5a9a9d45711411c6e1a883531289177e38d85df0b9612540f8940d0efa4d4c895819926be4f54a02535f8db21b5c109906904b54d4e38d849503e2177c2e4940d0efa1b6436b912b0332430c9fa906928b5467e50289b70832520238dc5df0b721c6c3be91990bbe172ca068aff237a241c2db935e8e37177c2e59353233e1c6c9c1c93b126a24e49c1893c8e371c6c3be830d281a2bfc130471b8bbe172c9a9877d233e503438d4c3b89b2289238dc1e915fa30648cc80a515fe46f49e48c3b292a01aca4b871b0e2610ac26c80e901862812a4ac4d913f130ee0f48c3b0182525403594970e361c4c21580e8a92f047c0aa549593f2047c36f860b06ae0644814872513de1e948dc843d08de27b261dc9b71356182c1ab811f00d630cc61d8cbb187d467e05289431372245451581e5023e13641ab81910e4e1c4c5018419233e03a2a49c8af11564f1c445549184c20be412d54058db21b5ca0293a4a6a71df42ef85cb281a16dc9a9548d89b2222aa07c8b302c6222a9a9d199237a2bfc86a9352a7930c9c9e445df8bbe503ca3ec42b213d503e3be88b70efa177c21488aaa7434e8498745dfa8fa1df4a468a1521de1df457c85df281e40fc9c0d45d0c160c7484f806b27022832a07c77d15f240fc2ef831d0b7e5174305940f0aea427a2efc77d114a22dc81f88bb27ce16fca3c85dea91f0b746e645df8c16177aa39c32728e552363be948d15f25184a488afd1832523c50654918efa2bf460c8af9291a51845eb948fa2424f1c84f548d8efa2bf460c8af9111622bc89093c71155522e5eb8a0ca913078c44554878fc24c3aa42c59d0b79520e18e8916a90328148a58a1ea8ff227c456914b116551f62808494a8f70a9c15488a702da0d641a454798aea22aaa3bc59d28eb16ec29c547384c2096402a93fca7d34d0c455527383d61b9c45d860b24e64fa2a15d44d0045430e36c86d72856430c11149b583d61b8c26789b5140614243de87b90f4a1e1c8a58a1d02de12cc21e8a0f28e30494307846ea70b098412c803b270951be3be88b8a027404c28450ab8dce42aaa36cafd183151ae4fb831d120d51a608a8456a8cf324c1d68f4a914b229445c546581fe0b64a31cfa91f7a0eb465c5457a8ae270aa30c94128bf0a6c49a545d94520a6c4db4399809e0e62a2dc03b00fd515e14d89a6a8ab1b8c96948d38c16183446953d3914222ec45793d3111550362f1940ca8a7072c288543b89d614429f3c6e5116d427e9f389f4935f26bc4584a15a13e22d24d7c9af0536285284fd43b144140fe45c909f144d01d681f807495f3244c57c8880a8770a6c4d853e7853626aa90ec00d003602f28ccc00724391df6a1d91990efa172c2e485c700f246f42db93e709214e7e36786d3273d50fe1d59238a7cf1b4c9f893e6a87746643be80790d9e1b6436b86d3205a514a9e2c3ab1aa94cf636f8a24a5b30f7c1f58d38a1f71674a2594568efb16748cc849503e61df405c944b278a5024a22816b0b7a13841af81b48efb12540f9919900f61b2436994550efa093c87d93c5288a516c99e8511279603dc35892d8a67b466403c807b092a51543be824f21f64f5c9e2944503e6516c2ce943f0bb11df62ce877d281a49c40f9807b00f21b4ca2590fb287602c499e87f3256150fe13e943f2796471a87dc1f3019a512ca1d80b127aa43ea96cc15f25b20d82a2dc07b016203b480790faa8b30d444eb5457a81216f2a2ad199281a01e4a29c32727fa096287dc6d90dae1b4c185944703bd134e26990faa8a3)) (q (ReplayFast.packedGroup 6 0x11ac6ad49ff9aa635941168dbc8dbf27fc36f8f049b9f23bc7eb897a9af335e476d4dbb87d20fac77141c9a63a07226cecd9d1b0211946bb4d9d88d2119c7754d7d9bfa3bfc1168e649af337dc1168e5e9a634d649318019213643024a3c947082e253268cc0cb01e131262b4821c937f04f44df49dd9892277265ec56925d508e66368ecd04723972614cecd1d860ee46364c25984a0eac6144c7b87720eb47df4c739c4a0f847134c61a182498a62ac46508b232f2624d38727264a8a620c5431cb12f5e6ca8da308be3672120c24118a909361268bd718a2310411b8c4697af2f5c121822918c12f5e5eb8c90849b312412682350482379a624cc491bba08e47104c49848a08ac73b4c398ad2087a5ebc22d18ad28ae515846b08c23d92515cf4b08c63d12511ca23186a30e422f8c3e9447288c23584611979288e65584631949287e2308e54943b010480a49dd943a31ec4ee8c42943b28748378dda943b09141158e68943731ec1218c4293ff27fc7824a039af235fc1ef8d7693ff118c2358ee493bb09141168c54937326e464e8c49045a31624dcc9b91c5a08e46ef49b98456091473f49b59c6e354c2318e3c8fc31f8477189b518e11f863f089b5075231ca3f0c7e118ed26d61d883b71dbd26c62af895b8a92164a4aac29911fd245e51082991361243e4878c771dfe0ee4771490f921e0ed41dd8c70921f31ec1db8ee8920b121c24648d3a79a45b407c84ff280122e645c8c7b18e60eac63848b9a37e0ecc1dc8ede916b263c20b89869167109c21488789163173c829943890a321448b148ad9e86323c1dc8f5c90ab36f41db8c3c90a3214411c82451bc92146727822b1d3921364268c9d192a0ed464c484d909a0eec1dc8f6e909b3dcc1db8f8690930804a1548058c0651a23f0c3ad1dd91a3e3f0868f1dd20ea477847e19dc63bb41d58efe8efb11e424646258c4a10b421489f28ecb10a420989548eb3105c8a54755a71e0ed41d78f3e8e9750a4a0946d78db21b5c396c11308a51cae7f18a528e3f373c22f8dba8e3b256c489470b8e5a10cc99f46dfa04e35f2347c3af076a3b7a346c38114fd19261d68d308bc31ba42f0462593ea109c51045df8bbe0f941ed8f6c8bbf3e041ec8f708aff09a40b68359069511c6052827c883f5024a4243c58a9e4aa21e1c3e11ea50cce64980e11a31023631483130dce0232177d45d06ae5182173c6d90dae169c139940b0132077a0acc2ef03860cca0aac60909961a3a033c0670b9605540ac85b90786245c48a8909101e1b7c89592d5096a0b9c305890506a61a543fb87652236243a1e1c3c502aa019c0ac85b90b96171c2ef85b725aa0f3c1e1861b08e215fc20f43c382aa05640f885df078515fe2bf84190c163f1c6a180e107c232e41c58fa88aff1b7c4ec89fb06a64e5c4f5441f940a284420f8a1e88e3186c5158a030832283c50e860f07823f1a20fc419078218347e343c582aa019c0ac85b90b961df445d88ad100e22e436f912b25aa12d445788b30c1219bc34587f70eca446c17388a6878705b41ac82e7035e003c010812e85cb112c248415982aa019c2e585c90b8e1b3c2dc85b70786056448b89151212203c36f880d11fe244429c81ed085e133c28487b90f0e452c8a4890f077e0f120acc3c300ce16dc2dc81550b9617242e386cf0b7e0564511884f1096289499e89b1109221344ff853906ce1064173860b000a277450983530ce21a343fb878f2296452450c83bf089649520c5c4b309c505661e181e900ce16e40aa85cb085e05649bb87bd0f721e943c3818b063a0b921e1c77d078622021e2d2550896123a1e1c0670b6e05542e585c90b8e1df436788b5113e22b440388b9100607ac9bf93770a721ee43c3947f22920efc92a843d0896457445842e780ce16dc2f181550b92171c2ef86cf02da0d641a482850a720ab4a3942e583d24ddc3de87e50f761ec49bd418b8dce1b3c2df919f140a05bc8e783bf096612c421e84b5142218349be415983d2055403385cb0d9e16fc511842f1456280c4dc81590dc6133c1df91910a110566511842f136a28aa0aac1550b72019a0aac15902aa239c48a891700ce172c2ef93f90c1602a430d8d4282b31df40aa888082af01fc12d415582aa1df4445894300ce172c9c1415583160c740c5815702b2177c08f83570e3a0554073806b01c2525468e8ccd253234fa105cd1301c2323a0abc067031605642e485c70b9616dc08f9483136e28142df86d313f201ac20f815702aa285c38a8787010e186c50891150c1a0e346d193f1187d07161e08d3282b3062c0f180670b92171c3be88a50322082c36f81c51006201c29c860b023e1cac81488b31162112c9e9861b02b24b341568360850b07fc13e420b8efa22ea0acc8d302b107162db806683230d5c45d418ba8de019c2e58a2b1406106408f83571372078c05484d9032227dc393806b26d1001618e8627027a00120acc0870c3636c209bc7ff2371019e2ef877d031640fc57c81c502b20d7c10581e9044a1b9c21793770f7a1ee43d287e50f520c74142885510a22834306812524de132432491cb25fe455435e862508e211bc0e181370272019c29f843d0afe13ec3e58a1b0df20f1424e4285863a1b9c5eb8125050905660e2877d15f240fc9c0903f17ae0494a2e860b0dca) (q (ReplayFast.packedGroup 6 0x30141e391f505c62c621e3c03917be0e443bc873f078e2de254ac3e71602041c55280b50a762b3c5fa845f16ae29f4012802d006e1e5c3ba839107b21494291851f09de2a545588af7166e2ce402b81a9012e415c011810516952fd65808acf0a3e2cfc90d83d916712c0655280b50a42147c29d803916ae0f9c1ec82df05c62c045dcc27b1766486c5dc4b0195ce2b2c5808ae0820f2a9405a810697cb13cc51c4bd988be29f25abc45f17b1041e083846508be0f9c1ec8b56820f14ec1f383e507b2041c5ab8bd98706428453e4b578a3e15245778c0f17e2486c6034a7d89e613d42f58440820f152401c8b46816b147c28e8549016a0edc1da83a9158a2f84964931100ae041c55183e707ca0f645778c0f17e22d5c2529052820f516c1f38aee816b15245ea83af07762f1455d8057016a041c03f40b58a922f541d78bc507762aec05a8add0a3a485c23c8bcf0bd64b2402b9311019a29f45b68bd90f3e1cfc94a8b3297b313cc27a844901fa04048d88b0a94fb2a7c292852309de07bc0ef9159020f00f458582e3166502d628e92172592015c54f85250a46041ca2d80cd015e07bc05a410780761474964805726222a7c29285230a3e13bc0838bd115fe03bc5ab8091004605cc1ed90531791041e01d851d242e11e45e792c900ae4c4454f85250a46147c27984ef16962bfc06680ef16ae1d145b680910b961774011810702e62c2c2318a7c96af03bc27f4b4b8076414c2018097094a077c07780bc96430b8c0438b0a95e7025c0114ac783424052552cb21154a43c45ec83b50a92305a552caa521e22f62552cb21154a13bc1db83b507520f9c1f283d9158e305c5f28af318262fd42b192f30802485c2d0922108fe128c36d902d0d4a16f2590cb57164213cc27a90f117b200dc1f383e507b22bcc6098bf50b42486c605810108c2110c381876d0706151c5a5439189ee13d41c84bc1a1422e5e27984f50202110a5abcb5721a62f625bfc10b00450e5e37d839696af2d2c2a39413158e503c5ab8be5009a0f9c1f283d915e6304c5fa8b7f008206a404b823d20852d5e5a59413158e50445ab806106f207f41f383d915e62fd40208097004609ec0848bc1058a2e5aa09d41307ce2bcaa09c03d154a13bc1f283d918262fd40d485a1012e415c05e80cd01de400c60c479188761e4439c541196fe151ca0780e70fcd503e1dd83b7182e2d545ec54098026084c159522b8a8e48aa821c02b017a036c82154058dd214229fcd2270e894fd6309861525614fc61b586330db5443e2d8910ea7d317349395261814249829f3c5cd0bce158c9dc815d1fba168c05083d509fa17341b6900b215245149d893d30c6a19f430253df80c24f7a9eac5890b0614e29d4c6310cd5476637a85cb0a22073c2074fdf9fbe088a758d1d905c60b346c34c639d5a3ac41d98c62a6934f549a493a8a7bf15bc1d153d598a2312c1d58c4ca3b3354c1678e088ec7451415a433582c20cd43b191d894ab295451fc60f0c1628fa9e9c5ff0bf61b6a9e4c6350db617fc24353bba4c64074067829285434a5411f87390ea20a829dcc5ef0ac6500403082f08e671ccc15053b38aca08829d8c5f50be61b6a9cbc251215d4e4e872938f84f24cfa9c3c5490b1d40e60908153207211d29c1c62f0c5a14e29c0c5b328e94dfe2e58e438dea179a66bccc3059e335a6f4ce431bd14df600d83d4a6f72e9456b83e71735113e22784b2a67f032c8e04ecda67e2602700d48b115d08de7668e01048608dc6ed5377873e507c9b4c56b0db54d7e96b858ea61f4c3c2cb53598aca095a9aad1e313f1427e84f88aaa69b519c7a8533f92d20a6c449533d8fb60a542eb941e9fb311642328fd8a663477c01190bd00aa0a52654cd65217232a273bc227047639da995c00d002a0202992c35313b527664ec8dcaa63b1b4c184405b80b6102298acee31dfa119c6bd530f84ae15942c74d659aca3ed2981c52d27bd367629494009aff36747738f0908d635fa772c4671dc94106040805100ae103a766cecd208237d202dc3a500b61d125b7cb6b16de2dea781cee71e0611846bf52ff8b520f3a975d0ef085a2372951c5890b064172939c58d24df1bc42f351e18ac6164a59ac55f1669473e92b92e509d9472e2a885bc93b336dc1d58dc0927724ec4ec8355140932f6494898506aa25ca48bc91712fd1d569c787551e920ea47a745a78b4e32f250ec1a9143946fe0f49488a33f1b94a1a51918cf24d328b8c633276145ae31e93b2a22b171488a51638c6a4782876c67921d9457631e9330a18315bc9815093828645aa729c35d1ca541ee02b93149cd31f244e24e019cd208a4700506f8ad24c923e4c7c9061200ec9e549b18bc626c2820c22d1cb9409e1f583e51a253f5e3218f009f7f002c00980829f030f941ed8ee09ecb16941e74f05931e10b44c64d7da71235f2778c00d002a020a774c05723793b7e2af85d89d3b0f647684d5b92ee27d414c89aa93ff359c4ff83b51ab6359273fc42914fd397e01e93b89cb30ea41da8f7a9cab159c20092c89c6f015461c4e2787be34ca4a3c4c509a229ea3b2c765128d349e2318d269bcf33841ec8cde9acb3f642308dd899b741dc61c4c7398e6336a6adc45f08d6356c1168dd093ff359c4da89ff045a42e47da4a1f9ab6287c6b04d5b88be) (ReplayFast.packedGroup 6 0x13dc53084290856298c8ea88c8954713d427884f714c21bcc8e98a2f08562322547c4f3141123765f083a917a91296066840e8907303c232846917aa0e2458e4133826613dc27984f5090620242528a5f148610a42158a83201a2352404c4f709ea13c45308a45085210ac543900d11ad1296252849f090604cc05a8aa509ee13bc27a850f09b60e1440488dd14ae28bc5338429070218245318a9f178a2f3c53283b108c6163455d8b0b20d23be246ec1330906127c05a838510122a94251850d09b60f2446e85cb0b792a0651b842914f1237627784f5081e077406686db0ca621cc46d842b1492182452348db91b6182446c4873946e10ac466480980062a9427a8c0717c22f5422f83a9146d120e099837b09ee13d42788483093e128c46e8a8114c22914200880910e62a2e2148a8690e713d42788873016a13bc249938324b1202600180b5154a1b2c5458385242e2022540c4a50946127c0998003016a2a94277850f0a1a0e14540840308022a2c988921703be202654f8809005a2a3a545c4ef0ac615ac55186da950313bc1cf93770ac62a8a46ec52707920e7a241c13309e613d4521842b11aa168427a84f309ee297c20184f11502414c8e0413386f6000c05a84f309de13c42d0813309062ac41e783d50012006c04d901917aa2a7c4088ae1081e0f2c2878a4b085210ac54588dd03de40b434d84e895c313cc27784f10d921b3c2e5935f09122b4e5258ac788522a2a558c133154316844384a93a77a163c273c563081d120e09985a109ce120c438c09f07a9139e099837b016a2a9427b84f309de13c40e681cf03a2143c43a8a6910e22a44207847f073629ec235845f162e0684273907309292a463698401090d21c609984f709e613c42878a69039e11e420785cb1516138c272843103de4baa241c1330b420f3c241847910e2077436c840e90e3120c23e85a109de077c04d92dc890704cc2d08aa509e613bc82983cf15a6117c1f38a3915220ea456f83cb8902100c0ef41338b42000c55284ef093e128c25281330a862ac41e588710a1e143424484dd09062a8c6038ac70006301c551837b016a13bc5548a932022077c2018405090e4f249334a93954a150c0018025007a2d5c382c3b71589120e1bd80b5154a13bc2418aa910221c14012803d10124d7c2e586da9013150c5508a8f076e2d5a382caa91022404409584870212158c3824483954a150c1bf837b016a13bc1f38ae7152611ac01b838308562b249af85cb0db6120c40884ff10112a4e2778a9315c24d7a573c7690e622b9c5ec8b1695cf1da4398846b14fa0b8c59f4ae1952613bc1f38acb205a11fc408900d24392b1e58e803716ae0f9c1d483b715de2f845628481169521c655883cb154a02d400185a10266128c24f8ac708d6117c58b8c07154221c4569c3e715cd21c627784f10352010427685b9116621c2563caa5000604cc1bf83e715a62b1c577827b168e0b7c5de4ad389e20da4548924903f22a5c54c89e904f60cc454e4ac786f6168425180b509e221b440884ef205a29fe53f842914752ac655280b50006168409984a3093e0dec27b84ef09e20f4c82b801b07ce2bbc5488ae71022117c81685bd09b62962382c6050a7104ce251849f0b420dec00180b5154a13bc099838517aa2a7c5e7846316161c14286848909ba4d7c09883d30b961b6c4088aa9801a007c0954131801204c2382c705016a0e142d0882a916722cc432487186f6204480884870ac61004811858e905702d45528b330b7a1ac416f8bb08e0b128c2d08003016a0e145ea8705153e13bc2e5925a8e0b2a7c1bd84f709de13c44348811205904ce25181330e0920462b086350a711c1600180b509ee13bc2788a59092a18c41c28a3b17aa2a7c21486630db6172c53f41338946127c2d08003016a2a94277850d09120e145ea8a9f179e4d7c96b8a7d0b2a1e7c1128705153e2f541bd84ef0d7640b45b686350c7a11fc29c90a910562f14438881116ba50c40994a6d94da18245374a9594961d3e21588dc8a77015ca2d443b807e44fa001d0f10005043e2d08538820f2c641718b428007000c0878aa507b214ec1f383e50876025c083827b0e9e1e465a182df17751d3e2d0921b17720b7c59f41078a7a13dc278845f16ae29f40128039006e1e5c5a18b2915ee1d3c0d485dd020e02f221dc3d90a76168429e84f709e22bac3c88ae708be2d5c53e8025005a1e5c55487750e9e2b4c1c885dd15be10ec02b80db00fd1e4624f92dd0012006404d809f152213bc5f2845308d611f45658ac703bd14ee29d83e715c114ee13d8b3905be2eca1b9c46b15c22fbc5f58a1d161d023e27b84f3011e166c1b943c78b961032087c0030f222a92083c0db0875000e05a8aa509e613d41da83af07760e145e28abb00ae2ccc0878bcf0bd6041c22d846317a22c2c01e807f01b60f1c095817d03522b74018853b0e6a1cf4398870f0892000c05643c782120b345c3410f80ae2a7c90c84790a5249dc228909b02e6002c087807f091a07cc27f410794fa1e7c39f853b078e2b7205ac551154a041c05a854917aa1e46599877915ba2db427b84f10bba4a5407287908ef31de413d8bb08ef30b7c599453ba52a2db21e3c2df05c60b345d88b0b253e2e1a083caa5020e2a5405a85210a760f945a1803916ae))))) (q (q (q (ReplayFast.packedGroup 6 0x476443a88ab086227d2047c77d09e6023c1ce87450816173c2e583790fc612243238791149d191e24484f30c8e21e421488770a71191e279864712351f8e2e584f309e22b4a1cec37b011e000c27984f1242a0e7422b8479003e103c958854b0796292c244891b149e191e18e8646873b000c047877d242a13cc1ce8863021d1afe2a586168c8f13cc52780030c0e1b0435f81c1038e1aec9bc864702421f8c4a587b103e243bc2888a51096a1a2a3bec5d30736103a1cec08f0efa21d4207839b073921d600185cb0802508c1e5c8dd076a0ebc5e2439d881e0e7443a808f0efa0f2c1da83bb179e2aec442850f03e62f4403f845d007a2c2a442c08f110a000a1e5c40f08fe023c00184ef07962a7c5ea88d70db50f2e207847f10ea023c3be800309de0edc44386db11ae301c562846108b22c74607803d0a1e0f2c80181970255235e2d4837b0a962022443c1d1110b2e3c2884875811e12543bec00309e613c433084890cba249443a877d081e0e6c087477f975a0ed45ce477d9496100490a91b90eaa0c444ea408f80061b0427984ef0382071c35d84f10bf2023c3bf877d0cc2122432e902f124a27541888a9b175a4ec41d7840117411df627886bb038e070427986c100061dfc277877d110e22149d8488789e6172c3c8c42915191df627886bb038e070427986c100061dfc2fc860709de1df444293b10b961e449bc8429124d1e4618e8790910b0dac902900515351df627886bb038e070427986c100061dfc2978495024a414ca25877c8f230c34817831312051dfe2fc877e811f000c2fc86c109e607040e386bb09e21d142e5808f0eff292c244891b149e4ed41868317205e272a047c0030a422cd40478521070a1e42047c0030bee17e42f483b50efe2f245c3808f07ba2b723bfc5210709023e27984f504f244845e48bcf16ba040c224877f011d043e1bd854f021d21e62a7800290cb234436d87450c6a0f2429c482b82e6008a404d37d0a711df62158886878f10ac470413389ee13cc09984291462033421888c0826713dc2798a6b149a033421588de820f0e2c07a4003820e04cc27b84f309e2000c5348a4b078e1d143a7c0cd0e9d0f1e2788003026613cc27b8a691496172c56343738812102c36980b583b6121a001c373020e04cc00183c70b960df405a84f10efa202445988848efb04cc3be8002878f13d427887450812033423c88d708562912001c3c706e604cc08380b509e221e44fd837900061d1455881d510f61a3633c84b280070dcc0838133078e21e44fd839d06f2000c05a84f10d9e172c259817702e61a344328a5300460e143c8843127c24464461468d8852041c1b985cb0b9e04cc25580b509e20e14346882a90f313d42788a89148a19e425981d508521d142e58a86878f0f1c3078aa490174ac4432880b086e21e248fc40908161b3c8bd44ab895612b4367917e86e72a9427884f702660f1c1b9860f14e52466856925a91b705e4889437382660f1c08380b5154a43b433c88db09660e140b984f109ee254c490837302422f2458583dd0256010456e48db89ee13c409980b5078e19e427a8a6108f6112c46cc4f709e221ac43484ef14660e1438583810dda42b454f86da878f04cc27b84f114b20f1c46c8133020e02d4278886f90da28ec4378ab10b9639fa46cc133119313cc2788a7a911f2194215880a910b112c958448383aa102a1e3c4f509e204cc08384f714c229141e38745019a10ac46b43c789ea13c427b8a610b962a2a099c10709ee13d4099848314ae28dc2148873078e29e2241c133020e13dc27a84831232247c214842b12460f1c442448389061bcc08381331192418c46c84f709ea25244a884290856257c1e3888e91b302d424188c9070a2a943799063020e04840438373161523260998107119123563778a628f232fc41ec8bd4890704cc08384f709ea120c46484db11aa295c43987910819235646c8aa50c12235246cc4f709ea299452387910856103446c48d5954a13dc27a8a4914ce10ac3c8840d11b5232627984f5148613d427984f714be10a42158a83078e2352241c13309e613d42418a43085210ac54191d511a9120e083848323024aba241c8c9026704cc05a8385090643bc52d4a6389b6514c8c84a5b820e2a9452d837387ca117c1f383d906e5296e5318aa4890702d41c281330912041c0018aa509ee296c53686c90a1a1bd4241858f0ac61024214838114ea13545e84ab188121d1423c839b03aa23442594a6d94b602d41c281330912041c0018aa509ee13cc1c08bd517920f741ed8add17a2503455884eb03522c2c2318bcf08f210245364ab1870a418c531cb211665296e552848914a927ee9cf8408826704cc4f648d18cfa1a0429c413389ee27ec0838133151e136c2158791081a22ba3c8c0b509cf172ca424133891227b408380b5070a000c05a84f7085210ac2738ae1026614448e981cf11a21de62e5874489cf231c8ea8a5a82671b2437a88d10b1e033427341078266000c0838c0f1562041c00180b514c604cc001810707d2303a083caa5020e0f941f4879121a21de23c8cadd16aa2b2c1718ace820f04cc552879116aa041a3c8c133154a2f441f38aeb04f61e42573cb6316a60a045bc4ae1981e2ac61f28bd494c7435457748c989ee13d451784f509e2) (ReplayFast.packedGroup 6 0x14fc62045318a6614942de45238a62148c2de47058a4e147c2c746c186d6050499d86818c660c1a323d159035d0826598820906d20db43238b5b0b4609cc00c8b2f06d20dac159464796620d3c131827d014a2d22104cb6b00922ebc13b8b5b0c8e082455c804b046209ec56d8aa704ca2cc2104cb6b175e1b0413b80490db2077413d8adb16621a045e380310412013c5e1874525e51b065b58baf04ee191c0248bd3046609ec56d8b31252a1ce43a8829f01ca2f2a340d229014a2cc40188bc7009207740e8836d16d6191c1138209009e2f0c3408b9b179603dc12a80e5112108265ad80490c8e089c1044681a452191c5e5868100920dac1b689a7113e0ba407281f917091aee2a491e08d034bcc36c81dd0e8a01240ee81d106d60db491480f70c8e02944d381f905d22e12323c04905022d6a322c65d21c5185e2e2939c8be70c449a94519885a501228ac6e324e9144e2898d9108be3632289c46b08c23cc2223c551241d09960448209888e1454289820904c9111e0fb84470e6a14643a382648b331504122903722824942223c44703ed0c4e47c811f1261056618982a90c5219c4a4387570ebe0562277d0c101ae4f7a273c16f03e213740d944bf897e1f62260c04122d112ae260859921fa1f62254c7af0f55101609281eb02a50f1e1b685d50db50dce0f780b903690cc660e8c2b059a306a047d0ad0bcd000e27984f7011e000c4fe412d8ac60e7a001c12d078e0cc40018373079743bc30d4373825a0cc4047800309de0f2c377867911aa14448e9837b039612bc2fb8087242a153c3568d3124c6168423d801b012e14e42548373080a17243b284d7163205fc57543cb825a0f1c19880030a9e46d430b86f50bea17dc9b343c78662023c2448aa2825b0cc4047800309ee13d490a83c70912197451783cb24ee04b21e3c3c7066112a604784f7145a10ac463417782ee20aa236c03b15e50cc600183310cba1252198c08f095211b427884f7146604b4964852914b213d4530847f066213cc53480030956185c33c88d8895712a4047846d09e213dc51993df09ea2984001866122ba1dfc4908311139d12a6278808f09ee248424a84f1011e13dc51984a912a60cc4001865d14b20f2c09091eb2032011458683b1155912a623684f709e2023c2798a6914b20cc4435886909de232c7f18a3314e20e0454f84a90a5e1a0448c44a98172023c56e83dd1792424404d83d288db4854001440597762ec42338b068663000c2a585530a3a023c27b84f114660f2c964812c811f0cc404780030cb61252198c08f00061bcc377861a8267143424a40b5816a103a047c4f1011e04cc23684a90a420cc443788c8866304cc04784f309e229ec00184a9080a04cc04784f10662172c53f43318be617e427784f12762412c1b5804924522a5c54c89e913a60cc41748a9d17e62a6a254c46d0266023c27884ab09ce21b443c92b115620f2429c863909521df2273c37d06f60de44fd44ab8266023c46444058266101427984f1143110162368405095611e448f440588da04cc27381d5080a12a4366847b095d139e2368133000613c43be84e70bea19e432281ff03fa22cc447887b21ca2094848881709b22b9a322c10f0005139e277800308da139c3be8133011e13c4436810e89cf17dc25781d303ae2a449d8446d8266023c27a84f114ed04ce099808f09ea2a04099808f09ea11b446680cd03e640348228563242e03e2236c4f5011e04cc06d88728267023c547848902660f1e27380028267023c8e988af0a22073c099877d03a2072c047800309e613bc504918b085621842188a3d0a9e172c4324133811e474c27a8872811f04cc047924c873b05e40e3c685069104ce099808f09ea13c45094133811e04cc0e3808f0006485427784910ca219741e5812d242e147429485d30c3e0dce33c84db0db6074428841c789ea27ba0e0c563242d04ce04784f309ea2a1452184f3011e13d4001865d208a10a4541408f89e6023c066839d0266070424483c7149d070627984f1152904ce27884f3073a04cc525839d011e04cc27984f10e9d04ce00192150c8e023c0e78511096a19041ce80d5019a076c00186070d821aec09985730c8a1fa43d381c1038e0dcc1d48abf2356516c963915d15be2e845b880e511110dce303846d157610f403f848706e600342f98639021d071e1db83b11789070636084f30382071c35d8be3123504ce047839d208a04ca323c08f039e144432081dd000613bc20393b1171d04b6096870517a90e7604781cf00060e74244851109cf136c30d439d811e0e74254847b073a023c25486310d9a07742778003276207545c784ae895303340ee81db09de1b6c2548379073613c4447887911a112a624384a908110e7604780cd03b6000c3698407090e0df42fb84e709120e72273c6d3011e076c2038487000617dc1be8405019a07541ce919110f2185a1cec5cb09e221e4405412d876a0eec55d408f825a023c3be84e7073a102c323840e873b000c047839d08f211fc3c884010d5612aa3c8c679000613bc36d86ab03ae12ba1cec12d011e1df4001839d0792139c32e86470a9e4a0a323c3c906f6000c27885cb11661fc2273c12d09290e763a2887909cd04b624480030c36000c04792150912136c46a851123a6072c0968479081e)) (q (ReplayFast.packedGroup 6 0xe341bc874d067a07bc3a287c91032207483592c0903b247c27647c98cb64ec4087433d8fb611e49ef944b2012052453a83bd02ba41bc277836d250a077c19e87c910321984940902e8f93495c375877b8d361b6a3a6c90b141627b40f5877a86874a141de86e709de4f7c837900914ea1f6c0a4808500ae4eb4041803d007e11e43a6944b02ba0db41a181df0f9241ac33086670db616ac525925710391f2637393df010a015c9d684ef06861f6c8048149077a0db494281df06f215bc8378a75010600f401f84790e9a440ca258fbf03fa40bc48f9257250220721a1c3bd0dce41bc80487db010a015c041803d007e11e48818fbf03de0d0c81792810f92092411d871d1abd247e375892127510d0e1de86e727be057483784ef010a1d142d6900914ea1f6c02b93ad010600f401f84790e9a440c0f7944b20d619845258361239e207219ec1df067a0d0c92e8680903b283440ccd5d047e32a23e4c86314191d3637387db20120ef443c8a270dce402417993df010a015c9d6944b010600fc510874d26361f2411f89511c311f2668b83e71e911d369ef808500ae4eb4a25919f00c60e343a68a6d13e91d360f589128e9736847a484611ec51b9e1de80570dbb46248de8295019602121dec11b01090cae53485e683c30d647464139835e05b491d411b80ae020c01f91af275a1d2c860811b24ee0cb48ae89c524c60f0a08dca7114e6046c2138976823743043a583bd14ca29ac2f386c70dce1b7402b93ad28920784a2885db14e229cc041802501b6018c28587bb20be0cac40e88ef10320a94494912322aa1d34268811b014e04e2195d0c10dce015c041803d0f920cac6cd82dd1c391b9e1868e68877b29c43a58a73130623bc6ad8063071a109c37381eb123e0ef253ac56b0c7a485a538c0571de24eb4535874b00c60e341bc8a7514e629dc1d1851d0a5225fc53c89831ab625e4538898094f31bd40474a77a89625fa538c57514e129d64b48a7394d61d2c860832d12911086210898694e310743c5c78b222929b62bd83bc92af12dc26884c912ad29ae3a58a698ac642d23e4c32d0f91290e8d79262929715ac318921692932524990894a93ff46bc1e949b3939e272c1f089ff044e26ca4ffccf3047e334a4cdc3eb07c22fb2432c4cf0992266a3a5d28500ae0de43a586f114ca179c805856325e6485c06687790b424eb48d78ef101ee074443283d48e971aec3a5866114d2015c9d6944b010600fc6ad8ef92182123423c89ff14d2015c9d6944b091a0e6c1869451122e020c77891af2182018c47789290646246c53589850dc6290a535c03f1ab6015c77c8a6b055a48ec358934e94d70de49c0474ba182356c02b8083007e29b453493ad28a2512c3a58917091a45745354a6da712273c4a4894b076a4c7a4ffd38913fe27ea535cd5b00c623bc4b78929130204ec21990c712f529a6860838d25e649dc244891714c635f447781eb130225a44bc9351231e4452532c5cb1dd11df6758877c94c71c2c6ad4a61862225ba52fc59d0b3e1b6a048c0912749296e28e91e89457151c5154a4f8c1e293a52cc8ef053a220252bc54f0bee187a529c36104f9293e2658514867b0bf419e4a4d8d8a1812525c56f03fa0de42dd853925721812523d15903de077c07b80af201d29162ce85a321cd290e6e78928947b08fc95e4a31a3124fec5184a338a3e2aaa518d01d0521270e4e183111225115e2fb8456879b03441e64a2f8c26185429c4a2b8072447a50cc29d12f5284e1b680cf013e077a4f0c35713c12826367829093fb49148a092948be717cc57c49fb935a0a6450649e98de2023a4eac9ad052e22ba4e9cd5f058e384a4e7c9cf1bc208cc71d49cf847e089c74549cb939608fc1138e9a939739241198de2920714bc48149b3846633923e1c7c313660a5c45b49a78832264a4afc0cd018e0f4a4a9cf5d07b23d5a4a8ccd907ce38724a5c9491bba08cc7104949847e39da49bc0b302611be62e68066827304e437c49278d8e1b4c2f343cd879a1d12492c6ab289d248e06582948ef303343bc4707885a1344383477b88661dec9a84921a7ea1854839477b8f7a1dec21991b2923f15d49ff491b8c7a4dc248ccebf059636023bec77d1c79240e13687ec8ec30d4c154904f0ec2461247cc5a909460f52470c5892705237e29485210b1d23762fb88d9893e115a46bc2cd05be0b8c6c248cd919a0b2c16e8f1e919b36c41628d90831b05841aa818c826f04dc81748c98a3e14bc30f48b3848a4cd244fc985053a22ea448c71b126d223e8678208910f06ac8fd488585523c3243dd287276113f627e914c8ce7021c6bf449d89ae4f0a0dfc5210b7905961e0867302ca446c24e87b3037e1e341fe4879829218f4817830b041a0cb243bc03d16fd21d631b882a893b14248b0849c90e70b3c701486f98920bb42f3486d8a3a14a430f415986a60562435c229045631b2120c2411cb921a6250845090c728ac5eb48619dd6341c1f38f0090570cb41844825904a4234722482587ba0f9c71948178b420f52405cf731ede0ebc7b547e98b0e162c29c47e3a3ba2b323d7d34103bd1eae1f383e117cd1e9e1938791a00a0f0e1e18d0f1a260f6468843c387863d0c1ee8f4087870f9c1e1477f8a5a14942c7477d9d623c8c1658dbe8eaf151c2a08f488e9f) (q (ReplayFast.packedGroup 6 0x2041bc837b28720fb441d4081906e20fc04080bf003a04d47f9837707023b9a040c00f10be02fc0408847097a20fa05fc0bf014a04d442b8807003a208c25a80eb20ea213a05fc807001e217c05f884f07de0fe427081c487f3007409a8ff30ef50fbe007885f017e213c1b28847003a04d47f9837b06fa0fbc67f84991a050fbe05f884f01d6007409a8ff31a0903ae007885f06ca211c00e81351fe6215c4118807018212d42708815107e10c40f2816301d61c4482f8127031107160548814817f201c05f81ed003a208c09a88570b863fcc2f0416586f60df43464135801e16e442f40bf8872108c1f78856801f0fe442b8135001e05949f6400f826a213c26783f910ae1b8c0078815038a0074411837907f61f2442384110f721eec3c387b122961a4441d834f201a20644038837017e3fec0f680a507fa404a1fdc689026a0fec24b84e2882304d49d1884e87fb01ac40743fb908e04d442784cf0dc6071428187bb0f621a441be837b11b60d4c41743f98bb60fe209ac00f102a21e4423883f07f2059441d83c102690fe6344852287df059441d41c586f60df4338881c801f1a242918165282e20fc0be802106ee003c41b880f02564f1a0b2c37906f61f3200ec411107600744278165083620da0b2c1c502ca20541be837b07de236c423816310be007442786e306ae079c26387c5023e203a1f7c3ef003b059400e93930a450fbe0e28165105e217c40a8411109e4fb4391416582ca16e442b416582ca211c040837b06fa20fc25a88db105e071440a83ef109e079c28c87bb20be12720b2c5b910ae104441d83c107de4fb41fc86b1038a205442784bb03ce1704374851902ca1eec417878304d211c41f843f9838a20541f7884f082220ec41b841b078212ec1bd8fc287df104441d8365108e0fb61e0883f026b0ddc1bd8837282e04d21b2c4db01010cd60f58518838b43e400e414f91ae233209fc13b06ca1cbc8cd40c38da60a42040c37b06fa49a200ec01d0b9a053a00ec4111076201c1bd837d0832020441788db108e0f0400e80c3015220541ac80bd84d209f200ec41110760204417837d06f6236c42383c1003a0ddc0078379017a44042bf81db107e1b342438843087e3e741c0883681870dec69940818102213c40384111076106406181c510bd030e0618081109e201c208883b003a003c1bd8671027e205405e81e5015213641aa83ef1a6e1c841e0875f21d2462c423413f86ee0dec43c8847106e0f042618f9f01d30e0441f40c38102213c4038411107610641bb837b01d2217c06181e5102a21e4423883f223a20da09ac3811f3503a6403801d06ee003c1bd84e109b6205405e8847107e20dc05483c10702348a061c4b506c6104441d8419018613dc1bc837b06fa19c41f68815015205841aa833507de098c39087270ebe1ea43808713223604d4074884721d20a4425986cd090e210c09f8829041a207c036883687db19c425a8411107610640618879108e20fc1e0911b0f661ea43c2878d0fde0ff435c83ec8103201c208883b08320dec1be81ed09f612d43df884711b620bc1fd885f0dc619c428487bb0f62020442d883f0c121a2a1f7c0a9031902061f784111076189c1fc88070832053c00b800f06f21e042c68837103e02040368cac8f0349bc0a7462789f612d44038411107610640f683fb10be1b8c28487b906fa0dec3df884711b620bc06184f728aa47943138843071e20da313c62710b613ec25a8807082220ec20c81ed07f6217c37185090f7a1c640a7837906fa46e4414880f106e46dc939881e8c4f0de41be86290c4e20a48dc884287f716e40a743ef89f612d440381ed082220ec20c80c307de1ae41fe878722650fbe40384111076106427d84b5018607b43c0891f07de142480987b90f0e24841fd491f882220ec40380c3083207b427d84b50f021efc423837b06fa02a440a90ed24aa217c41f866d0dc614243dd87b107db0dec1be83ed0d16117c7e047bf89f614040a784970b72138a3c0c7810f0a1e1c3df927f07f913ee208883b100e106400e800f06f6471442387c9102a02f49b7414f90ae201c208883b0b82109448f884f0dd22544291841110760df427d814f108e20bc25b816492a31ba440381ed0b821094061801d06ee003c40a80bd09a202a480992d31a4a24861d68836923f201c41d8857084a148c0e2c807003a003c1bd90ef11aa205405e88470152071243cc4dd0f9110462eb8410903b20bc33788db108d10461bc837b01ae104240cc37906f6172c20847cd8b9610223e4c16f23151dee1bb837b22791b7606b87cc89df17fc22843bd80ae4eb219ec3bd067a29941b6928509de02149c9832b0d8a496a35dcf5f1ca20b447c444ef810a1bc406593e726790cf635d83bd00ae1b7404287db20120ef4277906b10f213bc330906b00ae020c01f803d067a4b040dd92bf0efa0ed44c7474d8e9a0b7c466474d8e9a35841648d4c8e9b0b1c1708e1489df41bc27793df0fb640241de836d0e8a40bc02b8379250a29d49d6944b1f7e15bc3a6910305721484907474d83fa247c24a46e7a31246f414a43438d4a1dea19ec6e727be021402b93ad28960d0c19e8494894f129c0bd433d8fb611e49ef808500ae4eb4a258083007e00f47df900914ea41bc2b784ef03fa0ef41b6928500c6) (ReplayFast.packedGroup 6 0x4722423c00f22f9057e007815e908b003c8454843801e443241fc00f22c916be00785ae907b003c85647ed801e1fb23cdc00f0f351ede00787b69077003c83947f1801e1fc20dcc00f037120e6007905c906f003c80d482f801e403a416c00f2021188600786208047003c0114539801e14e2414ccd719cd208e4398df2904307f44ee82251de114b636785e6826b075c09a45258a4a14b42ca44d383ce134a211c1e70845207e1ad91388e9b0d3c3a6481d809221ea40cc22710d5205601c922a8c3314dc30c452b8a6e14aa3afc1710ebd020601c80808e9f17fc434444f8a8e1d3a0b9c173089d0f362e783cc8007000c589481380062dd2407c003179920260018ac2900f000c5ff480180062fea3f9c00316a11fbe0018b8c8fb3000c5d347c980062cf23e2c00315c91f0e0018be88f7f000c5fb47858006300a3c0c00317b91cae007827f0f5a42f2393c1e70f89134e37184d28e0f07ac9ae46b58e161caa34ac8b10949186631b8f968ad30d5c9944531a5c24b12295c6370fe5137e26b8946898f15a486142858482376c6fa823518850a0e267885c840f1b8c89340c18f5a200c14d885280fb01f434a80c082af03343a2413f89be0dca03ec283027e1494296859300f904fe10085250a5a04fc2c7865d0cd23fa209fc01503fa00340ab407d903600540fe800d00fa277208dc07f04b90306409852b050a081c06086ef23a61aac08d813e850b030410081ff21620a121f9c5250a5a164a1e0c85906a6209a103c207040207fc06090b110260a161a8882c840f0a14413820103fe0304858882d0552081a142c84b01821eb414283530b72204c429885903ce170c9a18832850b206c14187ad1026214c0f385c305321c1a141c5b9018108ae336866f0ce24faa09fc7ad03fa07fc115411b840e1eb410081fd03fe3fc41668ded0502377a060c0c1040207fc42e811b050a20b429a83450f7e1ad4422815b104e13cc26188130f5a007c0fe800d101a04a40f1811f027e35d41418d62850b081c14282a9104d0a161428353840207f419080ea850b21743d685370a4a07f40ff88590c32182c115cedd1d020a0475542078f5a08040fe81ff1d463ae41408e6c831b000c5db411b90ba046c42e86b506ae204a08dc3531059030610380c110ba20b41a9881b077e1eb413f81fd031a0a6414b885310061de441c822b1bbe08f462c811b1cf60fdc73e422b8f5a07fc14082271bd90636142881b03fa35e476b90d11d39061e42581eb101903060c680c11026206c3d6869510060a5c0fe82850a624cac96a87c3078237ec1158c74818306343d6881b10ba204c42584cf01820a5c14280b91005030642e86e303fe09f43d680a50172200c06081ed085e061c284418d90ba081c41683f30f0213640c643f383c620320c6c18d107a1c9c3c283f3070220ca103c85d040207fc1a2816d040e204a1e0d2211cc5081e3d6820103fe0d140b6881b0f7e209c1038535108a131c13e8535108a1eb40fe922109d63a6473382970532200c4298779078220e23e1c00f0a6e1494299852d10111efe10081fd03fe0d1c1a286cd26b5142e371850a8f5b20843d693a710051eb641091df0da6467441388210f5a07fc0fe8fef10a61ba4406813b224a20ca3d6c7ad10951ece48d849080db01b40378800895312a43ec43678c560d9a3d6c82103fa07fc7f791df0d920a3c0e785110f5a136c29847ad90424e9c0fe81ff1fde477c364828f039e1eb4288921d09d607fc358827c8f5b43bc298478d9f1e38ac1668f1a8f03029414246b5840207fc1ac80e88d2b02e4142453582f214d2049c00f019a0dac0a4863d284e13fca23809301ed1a4e34a86b50d251dee006801500fd1d7e155834c8e5f175c9fd47238aca094c852471388f21f6a388c0cd01f11c06328865b0db51ae60d48097221116062ac8541045a1602346c62f0ae1189e51c89e3148228dc3b089c88c131bc433485e68bc317847c08ef707b23b9a2f0cef51dfa0f7c77145c59fe23b722cdc00f0cfe1a0c9ea45438b9649ba0c0cd1d1f0a06046d54535840207fc342834c8a57487414245238f863b32281ca0d143222ba27dca59122512fe2a485bc896f12dc64a83b31ee512de1d683ab193912761d98f3e89371df49e292be893317143d64475991a0eac6484471875a0ee47a743658c560d92211c4cd27851046378858d0cd50906435824087ff1b3c35943fd87723ad21fdc63306110fe637190d687df11d40e1849a87db0f9c22f8d3a86fb3ffc68a437b9ee2117c7c543798d9a1aca1bbcfb11a560f8c7d0436786ca12a425f42eb9a4a0bac69e4365887e41c200bc415002d0bae22f8d4284cf07bc05c8d1884cb35246b582cd1add08de9c687ba83b30f847c141c591b613a2045c08b0b36099a0b2c1e3226104d60ec86da81d718cc18240e982da0d12062c4f509e6112205fc03104c902062a381f68043150c91f401d929208da00bc4b70f11003e41b80bf109e0204007885f06ee0de41bd94391076106c00b881521da211c1e080e91f35005e05f884f106e0de4040837b287220ec20d801d104603142e284f1001e217c1b385350042005c1bb852b06fa079c26885050f721e1c1ff914b071e211c42188db02ca46e415d883f02b6088c41483810e023a141758f20817f003c42f8365108e)))) (q (q (ReplayFast.packedGroup 6 0x3e40ee88d29767026406c480b901639647c383ab1eed2ec603e886906950ff66318bb107fa31925d8c3ab075a31a25d7cbaf193a2ec464c4baf975e3dec1d88f86975f2ec45d74aaf955e241a5d8c3af0776325a5b6c8d70cd512de25b8b6d1ed52ebe1d98f76975b3cdc79c83d91e752e9e2b88838973b2e7468e4ba18c6619aa5cec0e501c232625adc20500922aac17f8a5f0a71177e2ef8b5b1edd2e6e102804903be20bc5634b8d8442248441781de970f004c4a34b858d9a1b143354b7fa68e2dfc62583bb1c752dfe1da83b718a1068e0d1819903bd2ac6558904b09c52de659e8d5896eb015c9ef86e696e3039c4554b6d9ef60ee464b4b6b9e7a0b8c6c94b5b8bbe2d6a5b1c23f12ed2d76158853896632cc47c44b5b9f0a0f7c7bf4b579eee32641d68f6e96a7163c5a8c8d710752d2e350887a969312041d04b47a7ae213a48cc2db1c5d223654f82229107042401148239232208a43ec883024a049c43e48839106047c4464b4385ae0b6c701485985ae37f2413c82d090d0c5e42c880d062e209a59fcb3900a601fa59ec2d705b6394259cc3fb061215842c7491985c6246259bce1b1ce6089c76243c18782203259ace1d1d92089c73a4b33845e08ec6f24b3185c636aa597caab056d2ca616f82c51e6105ee33c817a8b370da42cd86da96470b7416f8d8096432c8416b82bf1b152c866cd82cb1e2505d60ba8b1d82e2008a58cc5cb27c12c5e2a4920e962733f477183dd1dc129a63478ee9121d041e8908551020d268e0a08116913b158c988414f829e29a46a8488586222212210c4a52081106e20d889d112a26342528420913b10cc20e889b094a264a20dc98f1346227420d84a513292c3e02e805903bd2c3629e846b251d17ae08a8603249d03062f580c0961714f480b4b078326077a580c55913f91c7e38f8b011ba611946dc4b0188b2116c6df471f8e3e375a57bd0c124460c848174af3813a077a577c3d307a216a425747b78f6e12fa575c0ef01da2a5c0ef4ae782ae0e8a02fd28700bd16ae94385aa89534a1c2544a41a50e2902380d2870e011d8e943876294274a1c5094091a50e024252fd28714bd0d0e943834294334a1c50c47afa50e1eba572d28722e52b869439024878f4a1c1e346c1a50e1b0256fd28716951cb6943872c95bb4a1c9e44adba50e4aea569d28726bd2b3e94393d295974a1c9bb4ac7a50e3f7a561d28727e12afe9438cae95734a1c96b4ab1a50e40f2556d28724b52aae9439144954f4a1c8d64113a50e044a552d287228d2a8e9439068953f4a1c851479ba50e1e6a32ad2870ca920ee943883a953b4a1c8154a9ba50e40b254cd287209920de943883694374a1c80f498ba50e400a36dd2870db5077e94381de92d70c346ea92df1435005e4c3896b131a25d400b898a952f4a1c0c9901e952b4a1c02f83a2951f14a42fd830b284e43da546c05504a643ca545c5290a42164a544c7370dfe48e22c8c5210b212a1e334939695032be40928e0094ff08c45914a7392ee0c644834a6d8aca164a499c5750af224ca535c66906592106317862d10e513e61b484f90dde19ec2544385870e0e140039030900716dc047858510e51dee26d91d2888b18ac8384331a23610543d487b92745046e00490548203096404240c182021184222406d8a96197c9544015802a4cac08d806d14da29ca036c015103601b44194015818207f400a858d0ef5061e3d6820103fa29ac54082811bba39e41668e6a802b061c1938015001a29fa0c3c1fd0402246c5438015001a01fc12d85731066030408d8803030e01ac406418780fa080400f800d024629cc09481ab034e44ac42c88410662061c42580e521552a1e00a800d061a29fa1e0c31d06220f02542c3a519412a0e1718d82950308040ff8ea11bd60b347534a779d7a29d678082cd1bf914ce66a8cf7059a341a060c0c1023601f4100801f001a29d47018df3059e352c09481a7035633546ff853307d637e2299c07d0a660d7c8e54a7594ea04bc48c4a75859a0b8c0978d7094e708045394a6b840220867678df5059a3ada08dc803104229d408d8a6a904301f429b8821023632fa410c20103fa206c41085250cbe03ac53b882694ff01fc9ee411b802a07f400686610cba046a53cc489074929de3d681fd22ed29d603e8537197d29ce621919718d529c66c08d71059a352a536c80314d71eb414b881a8ef71dec12d461f8a96187a02fc05f1f7505e60bc8685239a11541a44a699c5e0b3c7034a5981aa008a0aac1ed02a9292e05d80b31059291e8608fdd27bd29062d085510ac64064003800907460e941ea84011022234481686db0b1e1bac2234a378a9617dc32f861c86770cec1b04137826e4f7c8ae4a2f8da61b2433549e98b1a150a2d5c56503fa152c32c902b276216ac29c44a98ace4da21b2c4a906c9003e00789e89433003c52349e3801e28ba4e4c00f2319238600788e09207003c4814877801e21da3f4c00f0fd111b6007846c92a3003c9c048d1801e2342408c00f102105de00781768c8f003c323408f801e023a4a3c00f266124860079158923f003c95148d7801e4e0a466c00f222d22c600793f490f3003c9ea4873801e443a424c00f109121ae007915a90d3003c991416b801e05aa42fc00f2829216e00792b090af003c966484f801e) (ReplayFast.packedGroup 6 0x4fba1b2c41314ba299c53789e706ca27423b0c6270ec227944e68a5106ca292224cc9bf00fa0c8c2db849913c21b3c07a883d17624b8c158449981ea26fc103849928860c8c193858d22a627cc9398a65101512664df8323064e195c37880f50b6e07bca24807d049e01e403d827d2176191c24c92db091a458c41e49bf81ea26fc13b832306c20c9c32b848d24e61b3c53293cb25c643fa5aec53125860b8c9f989d893c30c8c9398326937f0c9c32b866103de51241ac832322a60954103848d13e621749398a6527964b8c24389bf240e301a4dfc1ab149d217615991630569185e30b898c840f16e4103422b84e22d741a44207864e08ac13c85b70172081c03e83230b1a19844df825b195e40345cc858d04b632bc32090e50a0249cc8b6852d27fa0d2c27687fd281212c44b1874d10b926fe05b80b100f203bc07692730db2345a115c22b064d1c6e38d89e090bb26fc64d44998b6201f40b592e51a9247f496d422b864616342db820700fa14044f480f518124b8c9e59119020e003c296807904fa407411584ed0962258c24c42b180fa09bc1a482b10c4112669cc82839a7e3f0c1f08fa4845701f40f781b50fba138a103c27b0646318c193820704ee4392103c0f506460c341a789e909324e6442e82830456081a24cc27724e629949e592e30a5a249c4f4807b00c61bc428088031a520d841a69049090e1262694c5012122057c8b18498813b02741394be79f662f9c7d5871e8ec3275c4f889ef0ec226ea4dfcf8d1c5616647bc48ff8dc608dc2844499a7e6140424c88ff0dc64e443a189be921334a48438908996b32d47d283b91f9d376e8d78ef111a20f523eec7dd02e5375e86685e710464ff22dac20d217516be2da86ed0b5e20e427e4dd58bde4bcc8834dd387623cfa6e7c7390ea20a9254fc205009207f4378886f0a5a249c4ce8a9f0cd617e49e74bdd97ba1b6a411c205009201548b68b0e89a70464411435586aa134a6dcd44d0565364e019923c9b1b45040404c59848237d462382311bb9315e62c8201069920662e68c488483090440c823d0476315a6c5cb69044e2cb2681ce19044e39c259ac3390569027e04f83d096672cd45998d029af32c3c10f4b31966238a26b8c6db1ad70ce456d4d639fd63b045a18d749abf3b0c1d48ec4877b512480683bd0e21357643d92089a932ac484a4d45876238c269dc03d1f7e04aa69cd1cd08aa305a69bc205043a34ce0248a9e863f0c7c4834d299f4a421c6944d3187b237ea691c6f12199330e156832287ef0fdc76a4a1787c23b52502c3e719f50d061a081110575271e1b5882f0046077c088830a82e7008c931817290e305dc4384825904a34c466e49b787b234e24cfc92b11e226442b4898c893327e450289c7142e12644db49118dc6422247fc90711fe24424cec6f1124e003c2a7866a932727744bb497187d20f6c1f28d2292db4484564461792e225b44ce89930826185a497c99f098a24ba4b5c96b237526861f583e717f1245601b8cc286370c6418d89148c7318e42b84997932e47144d04d31904a379a68ad0271eb60f9c68a4d218b9a38da68bc8490046044c42b4cf999f23b241f38ec29a0b235c2cd4d039bfa39941148ec899ff37e477582cd1d7533de1b481de99e7010450d48ad915a33cc1dd83b71e9133ce64583b519210c7e18f89f699cf2a8c9d64ce5905e20aa66bd2a70bdd334e1b585390c762aac9e74b4980be2d240ef4ccf970a4ea45654cbfa05e4012657d3e9244532b66fb8edd05c635d2654c5f9001d327676b8ed107b23b52198c9eb13f227cc4eb833113e1325e58983e707b233fa628c30718ea1b1c369900a96f303bc6284b3d96f22cf416c8dcc992b2aac43c4c758c760c1a635c6690d01118e51183b714460ec47cc8db308c63e52634c1db20420a52632c63b0615318e2c6832690ef21dc12b4c598a7244140af4c5181da262c3104c4197ca0d3243bc565158d1a0e43b8ac9022519fe33f86830fd12f861b486db15332a645f04c2b8cfe0d32612c49322ba4012611cf430c863ea260ec7fd232524fe26c893e97bf241c5ef89ec921b4adc4ec490987b234da47fc901121a23fc24c8908983715b433586330445305e34293068a6314c49b2936b1c81304e43d91a0978f00445e34c0fa05e1f6a296c6c50a59302e587821a980f07bc0d84c058d9a0ce418546a9953e2b1a34fc69f0d51300e31d86da97db0db4148829300b22fb25ffc05904412e1e0088b8697d7388c70282cf1a9d19265f58c25077219225fdc48900be0e825fbc073213247da5fac5cd04fe1eb41b686f111ae1b6a5f8c1eb21e92fbe27690ea97db2a7c1104beb9a4234ac1d98c2297d3119c38f4be78e3e11ac7d94be58b3e2f8633f853897bf049438f4b87800e2e1a5eec4fd0c7214e2527d2bf0efa0ed40dd46bda586276417193648a0f07ac527415583da055435e85068663133c1984bd993c628ba5ebd105069a1a0c29c43a786da12a41d34bd591a24f6a5e9c46108d635125e8c11321352f3e6658cd108be333a354c6a90db52f3625483a29797323c7ae83b31e9918ee31d86370a712f262d486da978f00640a54bc58d3a1a9c36d4bc38cae199c36d4b5796ae2f0c64b83a919292f0e1d883b71ed52ef64dd8311120d2eee8178492977307440ee80f8976f)) (q (ReplayFast.packedGroup 6 0x16c431d8017016202dc417813704f24394007900d218220aa007c365001e006c1b585b1125e005c13c90e50162080405b882f0b6e18ec09b8a9f0611003e00d836b0b620d94007892f8de208042f18c94801f005c05c836500360bcc1868b9904f604dc2db82010b6216e40078529055a217c4cf89dd197a13b4497499f80ae43544cf93f31af9267e4cf8997997a202a497d0d50bbd0d9600b827921ca006c0588201016e20bc2db85b10c7604dc196830906ca13a62f185e50aca334a1b2c01b06d6005c0588201016e20bc2db85b10c7604dc13d832d061224bc8b68279017216e45cc852d06ca25ac3ff84b309d124be10080ef01da015449781de802f16c4100801b06d6005c2e589970de22aac43c85e6932f04dc00b900d01ea0cf402b93cb0b6e006c10085b10c7616e419683c5061243042b7815d04d621cc13b852b007a358a00bc01b002e265c2d88201092a16dc31d8ca9139d265e2db82010b6218ec1b585e30bca2aac9e588730aca0c22274c4e9197a26144bf88ef2716265a466ce1d14563d0a17ac23f1eb9005e2db801b040216c431d836b119a005c43c86011535005e00b801b119a0bcc85d85b705ea03d219fca1106ae24f217ac6f1040204dc00d91af04fa48ec19f82ad107a2b0a00bc0f5026e46bc93191530036233437882f321760bd42db85b904020dac971800f0a5a179c30182ad0bf23ba42598361157e3be400b89e79afa272c64b401796ba005a466c13706591de630193370ffd16d69e58927284d04de09b801b07d30c8424a4137803616c42db8137016e02c413d861900fa21cc31d8215119904de00d80f500f616d44f39271149208544398619018e16dc2d8863b00f216e49e58c5121223fd42fc83e908221de409b8492949316dc2d885b501ea279c938863b27960c224f3c5b70b622a349e583030612080431d49c1a77e2332497c1111085234e18e8a0e8933004c2f743e9a44e294a0c5cd1509320fa4687401b892a16e400d82b10b1a062c130858d0de20ac407784159bae09620c5c0f500360ac42c692711082104442089e92796234a00dc5b9003627040c5422b80fa08ac1a5418b882a27140c5486f8222077a0c5c9e70316006c13c827b05da105405c82b114922e64868886f229e13b44978f551e8e0f647ad4a498bca42da4f3c18b0bca0bb420a82b1166642dc9f94415803610544e0c27921c9258e0248235045e2aca49dc04916d208c455b4415831616242c186f100360ac42d885e304f601f429c8415177221ec49d44158562062c00d90d10b6209ec03e80ef0b121bc42f18d0505da02e41de8b9909da10542ef486f975a105665e9443082a2cca00dc0f510de27140c5801b00fa16c42f185e518120ac443c865d12772aac7f4486f831648342f285b1056221bc85b89ff078521be0c5920d056224ec1e14229809208a41178b268e47362c0244617966621bc1d48b368037006c4e282b1031616c42db85e30bca006c391920d12761de429a896325c630249e5861706c1258e40d8d04850724241414617a5e6160c2f285e30b6e16c439190bb06b22afc40d887311c221ec56e8a9b11a23be400b8617084e2cf229ac535166524ee2c18c090b6e16c4521900d1bb6252c54d4535904a08ec64b401b831648342f282b1003642dc52183c28037062c90685e50bc616dc2d882b11276341400d853507aa0f0a49dc18b0b6248341b082b12122257c1e1486f9a063b0a0c5c93b031621bc1a3827906c924be4b1892e86cb14b41b2493b84f621ba1a3d0dd0562479c13d82790a5a01f41a3801d069604444218057224224ec4e2875512ed24ee03e89270de219ac840899c90df03d40c5886f138a0ac486e91e7003a16dc2d886f110362db449d89c0939f1bc4335486fa2a646bc43749c180fa14b4971808f0bf20d2249dc2770b6e1bc415889270a5a4b8c2f3866b069a420c9fb82b684734c6411c418b8316125220ac415127521be2d882b107860f4c806833d19f1126668a8f4683170ac40c580b9016209ec13c90e50de221bc2f3801d0b964fec65e8498937f0c3c4e048d3964a295c24685292592121a0c5c6f105624334493852d01ea19ac0c58361235e48ea0c5d2e318124f2c07a85b1157e424477c895f180e2c240c542b18b72081e10386f503e60ac419189cf137e16145dc93cd11a62796334827b0bc601f440189d195ba12424e7c6f503e6475405b80b10172390c2968dd70b9609ec03e825b0ec301e43b049cd8a6235f411f8227139e0ea474a49cb9afa272c1ec89ce840f482c103432982e2210a103c329056209e413d852d040e2ec41b2d16d0695081e158827b040e02e4a218107065201f42d880b7016227cc405884d00ae03bc0768a650c4249cc2f384930d9620b40ef918310e213a42ef432996ca14b4158827904f601f42db80b10172081c19486f1001e179c2e593fb06ca510c24cc4ed2242177a1b2ccc3068d0ac624c9393238203d497180c7137e390c29685c906ca01f4439832304fa0ac491d49bf84aa2d921b2c49901ea470497185b10b6e09dc191911904aa390c29685c918ae0d941b04761900605cc27543658b6e12648e085b101ea0c8c12a852d223209dc9718e430b92315c53291d522a62fcc25a944b0dea0c3483181ab064e12243b092c30a620b8c4ec83650c1e) (q (ReplayFast.packedGroup 6 0xc6c477831d13052cde14080be966b0b3475e4b3390762f1403e45258a4a508491d4b13821646c2586c61510750bd617a8e1c85cf102c20491a7039e076c1734a719af60b8c78044d389a629c2584cfff1a1d2b0e2dd8b6c93cb00e44f249958852104c4ca4ab393f612fa513ce831d120f8c675457b8af615e45134a9f8f3a0302547c57913012a363758b6c94ff1bac3594a6f86d6300a0bfcf851a7e05fc6e44a679462274252ec3e11a8116b62d68273073a498252bc7670db50a6614c894094a312c467883e11d2d292647c86da948f077c14383fa93ff015400e898093f7149c28f859293cf27ec4bd4915806624524f2c031006a332a4eac16d01390f5e1eb922693a349841ce9226939b1b4c4e5c6cf0c0a216a4e4cedd1aea11ac7684997a1361b7a1ebc39d07ad16462948590862b25ec4de83151215259e24484ec926707440d749319266259c2bd893092eb216c2074969908a0a524a3c67b247524d67df882f251a4c744a3431f863e25da2bcc5790aea260a14cc929053224d20dfc52f037d2596007808492c7258c16e82c51b1d258e78e82cb1b5d0b1e7048d53058e389249dc93b12c638e41f18cdc92c70f7c1f08ce29277337c71983eb1c8d240e0e681ae8b371bc42cd4875809629fa323c07d0c8d16d60f185b490d709545354037806e2c3241fc5e3168d1ede2cf87b69057180c54747eda3be27223eec51f12051e2e39987ec8e47258c49d422984521c8a3bdc6011669079e0f390328ec31bbc3bd4733a74e00522e3c2051a650fb61ec83ec8b6b04f481c453580621cca255c35109551496100886a8a3735cc6fa82e31d9d12c67428e8307ba33aa24bc5b7001e0054439883d0ae1112661d84d512c910564ae8c3b12b10ef664b8b131dea0f84680434785ba0b7c6d1434181b2077a198c023045705c4115431793aa25ea158ceeb1bf20b8c6bb42a7967a476a14bcf431b3611ac7af42079abe3b220b2c22f1acd051645582971355003e2dc800f23aa07cc37a83171c8614b436c85cb0b6e051407a80f9279a444405c80b7019201f404787dd09d5051600783171c86172c29691d50dea081c05c80b7016209ec03e8761001e0c5c103827b0172390c2e58ee9020e17249c981f3219605141588347003a32f44058976828b003c9c981f3062e390c2e490cb0b6e1bd4103827b00fa023c2e385cb20ae03b405880b701723ba4083892723aa12d40a282ad010e0a9c2fc81650d1e27344cb416582ca272c9aa8cac840f003c18b81f30dea081c19882b108290cc600791c1018e16dc37a85b50402023c1578620840f003c18b8e430b8e47044af80510b963ba403181070b6e249c9c981f30dea176c66d8ef9040e12247788083011e00941a082b1139e0f0c2fc8e87066214c459082d7075e0ed46d94341a796036c18585f9104a279c4bb868f258615146e781f6840f003c0f983171c8647040288cdb279616dc37a8ef1011e0d0443a82068683003c0f98e4319b6171c8e0895f2796041c493830909610c5e00791d5062e160c3298589068244445dc80f500fa2a6c05c88d109d50d060078107062e162432985830b1a47547788fbf0682029405c8c1909d62b244688a9a86830c5c2c6800f03e60ef48d7926300c619a49c985832196194c2f181070a4a0c14244857307860cc6743833112fa25e44b4838f08261e2a18bc00f272607cc37a85b10b6e0c5c88880f90e222ee407a93cd00fa031c6ea80b70682279441f4341801e0c5c07a8279017207cc3888dd50b6203e44af80c922224f348b681070b6e4e4c2ca90f30ac20d041a291c70562271462c8cbd17590d0600780f5016e07cc07c807d02be4f3408a848709210c5e00781070bc64e4c8ea81f30bb62a341a082250b0a095403c8317014a02e4058827904f603b403e88730c4217a407e86830a6a01241048af50a8e00e40fb87350e72124427587310ea211cc24b844916ee146c5b045358682178c0079393151a161412a831704f601f443981070a4a1bd443d8fe8862f003c08385b1238229244af8535062e0f0a29ac00f28964704a0093cb18121bd44e888728a4b003c37a820110e62aac0fc80a518110d060079393151a178c2db85b103e61bd485b85250b2a15841a08535014a02e405b80b120ae09ec07681450562003c37a81071a7627145648bad18263fb229ac5b70b2a003c9c98a8d2796471c00782b10b621bd485b89ff020e12c64e283c2868316dc2ca856123da003c9c98a8d020e07cc25880a5016e02c40fc8a9b0a6a0d0467345358b2a15842928ce4896316dc2ca8561001e4e4c54693cb105647b47df82b6866314d41e14165932225d449588f1262605920a2d30d138d003e2dc800e826f05848cd401b85be0b24708400f94ae16c40a2801b14a218cc00786f1026e041c29685e7222203d48b693cd0b960d2405c90570616291c65084ed09620cc252bc14500362944319800f026e4c349d6801b14a218cc378800f026e179c9e58d210615051600d813714ae05149e693ad2795295e528801b001e31aa1fbced307ee3b5a529c307277e20ba528c00f026e006c1968bba860731d40fe830292e33b5c714823f1f0d24264b88908933f241c08f893886cb11745f48fae802f004410f400f80360dac2d8800f0b96005c378892f0bcd005e2db801b0402) (ReplayFast.packedGroup 6 0x12a431f49b5a79e0bb2010c04d0041256616f8f3a90773d7c1668e1c8cb32c3c879464f8cb2193c41d861f90f6187a49ac5f50d32187a2e1c5c326c1244e5b58e169213043415c418b831634547a1440990b61022132c265151e0b2c1718ea4918f18cc46349039e4a3c841d58f2c918f211430b486f93ee15dc4fa43e385be523a141ca1f1369081e4848283040e0f8a3bcc4170862231a38fc50d0e3e13aa3a6ca5f097d137e26f8958813f05dc04f4617975a20ea0a7c74d029d10861f389b6871f258c71642999eda3dbc1ee8d1a84531a8434b8a6e840f0fac713415b83a6240a01bc1a50336077a00ec037275a015c042803b003a1b64210804906d61b541b68053001e056c6ad803f045226545ed8ba512f20e3c4b7897d05d2121c9088b8a82b700dc9d68057010a00ec00e86d908420dac0078b73007e08a45b489951d0d00fe5c4801d806e4eb4029808500762bac01b9121126a00dc04280ef01da003c1038489003a2a2c334865d17a200dc01d928d275a014c1fd808500ae003c01f815b138610a459e415b8c2e218c4bd401d806e021407793ad1546081c49a86f30a22066425a848902b6014c02b80ed001e00ec94680a500c60a641fd801d0ef21d5464b89ff12f226549b147799d0e23c449590df13110a6649a8085006e081c18680ef275a2a8c3798511033212d40ad800f014a018c3bc8caf122621bc14c49ff881612942e792aa8ef324d404280370cae198407793ad1546015c3478037275a0c8c98687790a371b7c4f64207926a00dc04293ad00a6015c076803b251a3bc405c82070a3619a41fd800f15161524531451b840e021401b93ad00ae003c28d853117761d544ff842918d52eee01b93ad00ae021449a82070a3614c433092c3001e2eec61d4caf810a00dc01d928d19512eee3858427234e245a28dc085006e003c01d928d195d081e49a8085006e4eb40298057001e00ec9468fbf19a62a2c334865d07f60adc28d8207177610a44e1451b9d0e146a669c68f19a600744bb4cd3801e198465ec625168d326e8dc8490926b24d48908036926b326c0428037001e165c9d6805700764a341968935138a1d54657cd5b195309e49784935806e4eb4042800f0b2e015c01d91af1de224d46ad831b0ea9326e01b8c9b23ae0cb40b24c9b810a00dc007859701de4eb455180570d1e0c7c1968ec31d920f941ec8ecb1d8e16849554a6392ea25a414c891314c2047c5318d9a955301f40d38aa8992f0c341fd831497af05c45eb4be788e6411a167cd751dba0b3c75c40838106352a4aac1f90219244e4778955122521be86f89e6821b0434437471f91a21b6a234c5c90ae10d965f3871f08d20d9264ac6970b8e1fc201fca73007d318e53088ee96131b54365866a951f37a46f8437d9ffe0df458483df1a2115ee2bd8a8e94c30c645304bc9a52a08fc9194bad84321a325a1c541228607da55fcd571c960b3c7064a43847e28aa519c5a5079d2596a1e85f90222043467b82b482cb059428d49018b4a0f5240dc9250d5628ca187c319061e24023b5cdf714563b4201bd153006d00fe43189ec806f00dc01f808518124b8c9e5831b175a197455f8b3c807f00fc2d0803706360c344b28c63067a2eb44d9876b1036290a4a4c6eb0cd500de01b8965007e02145a18a428ed7046c4a49262806f318c19e8bad007e25942d08c95065a0c8c3208661010a257c07b81ef192e38d47278e511c7e021c6ac80370ed61bfc16791f71792383a64bc965175a318c19e803f0b4232541968661010a4f2c971832306d6325c9618abf1875325e4b28c63067a00fc6ad91a7148532567ae8f431c3a1d5468a823f124a28ac7af846b08be366c9038f5898c72eb46fe8c631a0200fc4b28dbb0b423bf44928c7585b23c02631c085007e16844af80f703de2eb46fe8ec9065a19840438a7097930bcc6be4bad810a00fc4b285a112be4704312481b894a174c517881b0fe12d0e2a489b123c2129252bcdf51ae60b2c75b4949867a469c29145a58b4a2f222c0c5811afd0abe157830a8e9f4fec52b456993e627e448385691271160624f86de883b19848da441b9f8e0f846a143e39a4a0f8c7cd41659686352c16c8d8081070b84701403f92ca2eb419e803f010a21ac906859718124b8c9e594390cba2afc1e182a72796302453985970cba198c2a489b10b262b842b28b3913861c2c20e848923a625e43a78165062900fe5d6833d12ca1604186831b18c600fc8f58083251a02147df8a2f00a2252406d927d2382106c59e4c63810a302497193cb157e16045398bad067a14c46318c6b85ae2762631cbad0b020cf4539853104760214a1c8965132926ce124823b1c9d16068a983c3065a19844b28bad067a021460492e327962afc4d985808d7b07bc0f045818d7a160261dc2e313b126ce4d983c2957f3efc55f808493670cb43308323287230ec8e080cb1366356a62bc3a91b8526ce4d9899498770c8c38589b31e09301e16482df1c1d16061968641064606ec1799389104a294451e89e50b02300e2a0925e97d33e4c52ecd2f07c23eda51ecfa714ba3f124d9c9b3104a0bcc51e4bbb9af62ec66fe82cb1d79216642c8d7a975b454c1de4abf9df22afc8d84b77a4ee485c2e9815696c32324a274b5da7ae2f0a5a3ca711bf9260e1718d7a8637)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40dc02691a28c3b09fc0ae8fe7173225c47148ea919323e1c7bf802b0a824bf2158c123257e1df46aa824b009a2fda03bc0f500ee19848ff8d0f213e01dc33091ff0c36153c30e85f702ba2e74103407785622634457825b13da427c0ae8fe727be125432081bb0bd60a0c66d88ed1446312c2cc8077024a37024c6c27d069e021c1af89ed13e627e42838906915f33ac29142b19a762d1c4c6822504b6134c15885eb0dbe22bc66a8a2b01c6310a4c6c4d313da263436f85eb13b934ee043827d0356343a675c15d19d534d60df928886832c3c17c8340853b0a744fa4d3381c222aa0b9c67507fe05cc2724d2d82ba4f7c3c58d9d051d34ae4a888390c0934a65d3869b0c0a254442d868c9a4f0ffc690d3bb040d335666a8a2b19f9347e9168c549177517445d4d1ba13e345e3128ed69a2b516449c4d11a13e343e68090e11df934066dd8cfd07ca3402682c2230642087a428c9dd04b62142681c1d5055f073c0d740c381860aba67cc205009133de12d8321158d33ae4bb8fe719d34d5c6fe8eff048a31da655c72b05250abe3c5828f03b60abc395489199560eec7da471b8e362242673c54914d926e64bb94251371263644a898f08722632672cce50db529660688a5890a33c14428405980b2103a63dcfd31f520ee465c4c7387c64a244db4c61881e034440b43ff8d920ffa1bcc6c706f12e766309278858b26dc4128b9d05320b7c1624b9d87ce0f6463d41d983b22e741718c7283b3076468f49b7936e3c6266fc489065906860d0819703bd12ce34d834309ca2a442594b298d360d0c25485d890a321444bb49db927a0d444ed43ed904a337c51582dd05be36fa162c2c516520fb47914b4d80122d32672c5c70bb1338e2b0834299971954569463f97ba18fa045cdb51996022c6b64cdf904a28ac14c40a3814620b266dcfa71f9a117c7e94ca59f420f746954c7b87da34d2636c07d0b76317e41c86b298b31d74803860123512e9e03e85bb174d3156417830a989b49e41034ba78d661b3c5d344ef8cf213ba625c44f0a8a15047da4c21959e427260fcfd91f5a116c7da4c0b9fb63ec422f8fd486f70dec7c74c0798aa329422d8caa97a74c9450844df92ae137a4b0cfb11a8e0f847e444bd897a135c4b04bcf9f963f4422f8fa49777116c7d148058d9a1b4c5ee478d900a453c3ff401b80361e325ceccc907c236a2579c2b527ae1d8a54ec1bf09d6453c15a4033806633824dbcc072831006e00d8e57058a3cca47ec6cd0da61b545ee48f7902e139410343e396620f8c72882e11ab108769318206843700dc276417b843a171c33d82050092087410d8c0b0b8e0044009817a91eb359485c8dd108be36f2032c06518f63e641d98fb491df2344259431787020c5a476cbcf17a6349c69648eb9e86117c7ac4897912e0b6c1618d84912f36c41608f1e88e32a945dd847080bf017c0ef8a9501a2008a371cb9d01ca039c610449d99f63b5c0718c6e813302645794471954a26da12ec25d1a8a312a12ec3a9076e313211ac10915b508be117823504be097437a85e70b9611c4371447589120e82238d41f061212244e2425d845e22b412e43158416225212ec22f049a09744bb4239893a11c423a422f84ae23ac44b823511da003c00a86f50bc623ac2c185b10912152468285b915c224bc46880eb01aa3a1c18a822f070208e4449806b0856328a476c31b11d5035609683a50022035440b874491d73164007897711de224c215806b191d225e1b58209062a0e047434367926e334c043819d0a2108e647e88eb11da23dc1b388f4846b003c00a8c1f0de208d412f85b70b622db411c830f01d617e44ce4239983e08d411c85b1001e005437885b716da097c2f3899d0b962a742fc889704f63f8262ec48d179a121a371cca114e50e6e1cd848c846f1b8c11b83f8934f0e742714235983e08d41b580eb07f618cc0a085e30e471bc400780150b362b6a11acc1f0b1a003c11a830f0e4508d660f858d134e0c3c62e827b0469317660f858d061e269c13d8cf8934f307c32e858d0de2003c00a830f0bc6269c62c8c5d1fde168c43c827919b531762c6800f028a16c4497889b1ff9269e2f185890b06003c00a8ec118da194c599859b26a91c8e391836d16d22adc0a28c71112508d6105800f134e224a117c7e1046a091c1178c5f07523172657c479283d307e6128c1f115a307c12f823912ed31b67618caf18d9307e2f285e3001e316412b832b12ee226c6174a9d8472097c007820b1125269e4d38c1f07ce2a7260fcc1f046233a266dd37b07862aac533c0a114cd334e0d49108985330a44bb41918322222a657c3b71d9123fe26788fe893b3d2424e8c8a913710ac213889a8137026c0ef42c985920b846c14c9781d60c3a0a2c14512ed31c603588ee98d7324c1718c3098b72b3c2284c5398a60b641618c4498a7322415f8c5298773c3c70c82cd1e952eee1388538846b08d4117824718b508d663882351cc12dae2e687ec953b323c1188e74934f3b0c64582311ce10c3e1878c62912f225c4d3889a926b24d454e4a8f8b8e35e2242c48517a10c269ef8308907720ec7894285881e03548794241850a31641209316841742141058ec894c72ae429c4309a2ba0e7c965856b0611287e44a842f1319270e0718894936f44ec29c463f8db6) (ReplayFast.packedGroup 6 0x44bc2f5d09f0b8b3b5c78082df1bf914ce03b92ef002a16cc03b8549085a14cc1b583210c7650349c38bc5045214a46394533a41601da273c1bb2566465425e428da45e1d8c1468db889c341241b244a78e560a3a216cfe5086210b446144839a5a430222ed01d04f905ee1a18ba68187006440b407781862d840bd827b01ea255c0bd807708ba0a7419683230de60bcc2699299010e067c288445d840a01240618a5b02f609ec03b845d213e120c1ac81f107d2134c2998cff0356065467b8a5507d63c22241d09f13da021c35485eb0dbd117606181bf02f609dc13d8077041a120c19386f308ba0d640f8929b0a2206ac269445d864e12240ae836108ba343a241c17b04ee05740618a5b041e0e8c10681bf00ee0c34241835903e20c9c32086f30912418c28884510c4e06ac428448384ee0574106827b064e0d84244845d1a72313222ec50f09d6117460b85eb11b511769318bc7142505ee22e817b132511760bd825a86cf33ec50b8ed085df0bbc0c8417b82f6030c5b042cf954e09ca0bdc17b018601dc16781f301ea02e452d882304460bcc5fb42cf82f6081402480c300ee0b3c0f8836704f2296c84f80e907d20bcc0b68ac681d303a49aa85c486cf01dc167817b04fa1f5c930909f07790b3e0bd80c3036b427ca128df71dba0b8c0438d74813b06d484a809c82f70b3c0bd907c85f307cc68c42cf82f601dc16782f90de60c8c17993d917ed0be60bd832c859f05ec06180770a1a143c82d832d0cae0a7419182f905e60b3c13e8367029d0b3e134845d26aa0b3a22ec205009209a41358289050e1b6c0d081df1316129a0bdc0c316c201dc10683270de605ec22e93d9010e2fdc3c68bde88bb01dc10683270de6081402480c30cae297c13c826905121d8c5e18bf70fae06fc343417b80ee083419386f30c82083c06184890a1e1f6c82d817b04fa0d9c0df845d09ce11444f688510dbd117654e814e82f70814024826905120a1c3b1814f010e065c3d741238a1a2922061c5bb024605ec13d82770d621ab41af8323010e011c22e89dd018626246ad867288bb0c8c17980f5053a134a0bdc0770b7616cc091899321de0cb432b866119be0c8c03e82f308ba356c0bd867313d911763ed836b00fa185c46386cf051a0ffc30284db0a1e1cb20bdd0c1040a012487786ef0a1e1a6c0bd8a8f0c760754955840b19c90a764bb829d11550ac60ae92610db9048e03b86ef0b76117413d82770d621ab434e835f04b6171c0fe89510f36096c696820d064e1904043802913da19cc1b286030376048c07382b088bb01dc37785b30b7601f4241825b040a012427090ef111a198440d8697010e0c9c8e985c729220bec114909f12a220dc2fb89ed09222a44501845d1e052236877825b0dde22348e98c6d0d662bf4a368215217e053a446d0ef04b6081402486ef0a1e1a6c04385c7131a0c8467b888d22da46624c6c203029d1386241825b040a012413c807d0b6616ec03b815d1a5a08341088839064e1904244866116a229fc14684e109b6143c043905b0e5a26345a386df27dd26364f68851850623d4511859910a2177499948519f7a0b8c6e0445d88ba3b923cdc0f51a21120e3cd807d00ee1bbc2d985bb04b6081402484830cc2206c34b83270b8e29bca4882fb12a220dc03385f709222a4489e448384fa16cc07a90ef213e120c17986a9810e134a241d09f21de488c193865713da19cc10280490dde136c287869b24c21aa42418ce48f370db42d985bb04b609f410686b5064d16b613c80f480ef01dc13c80f50b591ad60ff821105122d422d6c07704f209dc35a879b12ee16b44ee479b8d6a01dc13c827704b616b63cd909f0b4606fca2783bd014216b4179900719791e6e84f827904ee343c1de86ab0d361a9405092610b5a4ad42e382f313da088c3fe85808d6b01dc13c827704d221444c686b500ee0db42d1827904ee07fc2dd88d70cc2264c144879b068615bc8d38d26931b1ad403b826906da09e413b825b04220a243cd8851a6aa345c37188aa8f37168c0ff85bb16a11ad6996832c8c7f096c190922289bf08140248529268a2b72264c1a10ff90dee35a842d1469064e05980bb00450446114863e80ef01dc13d81110172214426f8b61032618740ae909f1979064e13d82050092137c5b0879b0352064c0858109068a27b49aa837b099227ca26fd157017209ec26f84950cc218740ae909f07d2134a30ecfe707c5137e10280490b7609ec3cd81a90216041424a9253091a198453f92b9090d0fa6179922e822301dc13d84df0222096c4dc411189be06fc52d807704f62d8404383e9029e0bcc927929b00260444111834b0d9e439a1f4d42514b6466430e822307d2087a26fc95709be01dc4ed8c4305e62634917916d212d310e13d84950cc22fde043814e93b709ec0ae89db040619840438cb107c5276e13d90b11a2926368cc8afd24da34524b8c0b7108605dc08984e506ca276a26fc07704f601f44b880b1016e137c4ab898d24a6021c24a848d0cc20c844169223090e1e340a7498d865a0c8c6ad866105e617124abc25b1325137e03b8971016e02c413d815d25e2439c2dd807d108a137c107820d240605ca26fc5bb00fa211419683230cc2085c0b944bd92ae12f426f497180ee09ec30e8d1a915f37dc76d8c6f1da6)) (q (ReplayFast.packedGroup 6 0x44d44c64a498b7616cc46b8641132e198450b4a238c3a223403b803f0642093c89a85bb0b66005446b86eb106e0db4518899721de2354330848915fe284c13b86b10cca0a3a509c5d50d9e16ec359827d0a1e0a2c13486d71b7234aa30ec077007e08944468641106e10b430e909f1dc63bfc7768dfd1b1a47da30ec88d00ee00fc12791350b7616cc00a88d70dd620dc1b691a7146219844cb861d04f2288a30ec0770c3a1ac4103461d8d9e0db4359827d0c3a0a2c04381a1020a4b6a4cbc68d1665223641b807714261b4c01f824f149200ec13d807d132e02c407780ed00f222324cbc27900ee2bfc511909f21de10b44cb4a4980ee00fc50986c90da6292403d8327092a07cca258331288a4f2c07b8511284e031c0af86b1055648ea524c077142620dc89a8a4914de427c4c64a6f906e284c03b85bb002a28d6422803f049e28d42484a4980ee005401f824f0b7610b4249899700ce211451ad16b064d288e01d803f28b6093c00984a68663032c399824f00f601e4978832704d6271a173c6cf0ba609f4198840b05ce08ac52c4a1380ee12543778837142620cc3544a13807e093c377807d0f191aa62d985bb0d3a1aa24cbc03f049e08947718e651dda37f4040873517ce123a461c5bb202a4a5c6954891802a2bf4236483780ee015c46188371122159c53c4891906e01dc4618057112211d44b4d44b02ae1d849104891906e01dc46180570b6616ec4488661091201fc90b800b007a14a44cb89ec91230cf41278890906f01dc461894b106e25a4774856728a2198490c9311010e146c02b8e5516ee3ba436c833d00f612ce25983ff04f6081a259c6b10966139403e817692d301dc00e8a13106e01dc461894b0dd61904112807b064219844b48a17809208245bd8b2716fa36345854a13906e01dc461894b0dd60cf403d83210cc225a44dcc1dd181242440528087159125a62d985bb05f22f1436d867b0cf21d8c4ab80b901de03b450d814e92af081c930827c906f01dc02b88371dd239542eb909f12d120de03b842d00ae16cc2dd883716e60be477e945b1a0120de03b88c31296015c19e8837213e093c5e2918900fe198401e861c918701dc4ab8495003a26e40f980771702230c7748e5516ee280e049832693b71ac42f682f8937301dc02b91351327516c4c6c3bd1a1e136c40b485f90be0ef217cc6b100fa0be24b4d45b0779255e03b85b30b760cf4127849510a22244463cb8111871bbc02b88c304f61a74a258bcc918716cc2dd807d05f2208a448c6ef002a20dc84f82f90cca0a52446c9c7064d214619e8ee92312019a41bc36d213d0e9e14a8a31040e1a6c3528bdd074d0be634d86a517ba12a490b407780ee19a417c80770a922ee4382858f281a12fc2b08343092a208e37791d280ef0be407a827b00ee21345bf88230cc20b7c3cd482380ee0be4650882314b651045db482380ee0be407a82791942197c2d9849517724f348b681f30dde2edc27f91d30ad62ca23ebc0a5159207e460c810b1a5501c6015807085f7197c91142f985f619a403b82fb0a920be4382858f281a158c2b087d7178a12fa3d7c25114d90bee17c827700ee243c650865f05f618fc29142fb80ee0be413b8ca10cbe243c291807705f209dc650865f121e096c0339223244a0bec5e287ae8cab40fc30588ba85f30be43348655030a0be232ac2f900ee208c33490ef0dde15242c785290ac62d5c3eb865515a619eca1b842918e51f5e10487d707520edc55e482385f219a417c807711c615242c7856316ae03fc3eb865505be518a3ebc20924862b02396cf751efa0eb464f42f980ee1cb44878ca10a460be431f87afa07e186c700860d0f3731ec44883b5076e330217cc077121e0be43968ca10a460e3418690ef0f360c842448af926a62a044d791bf027640ea3cdc72d05f201dc487852300ce1bbc2d985bb194200541938a6f2572096a3c6c3270b6616ec1b5863b045205ea32fc15d0cbd1cb617c807719421cb4395848926591cb666f872ba67a034c06b83a08dc71e2c88284a68dbb34341f38f228d0f36dc6e583b9186d197e69693df0a3a4c9a2f5c0e11a490be603b88e3109a2dfc24a866105be31ea03bc0770cd20be40c245339b6e0b8c7d442f98a6643bc03b92ef00ee19a417c85330dde01dca0685490b1e15842f591d2898b24e426289f08bd72ee41a142f980ee19a417c8afd04f201dc12885330dde15242c7940d0ac20a4484f865f15a60d0c33c92210bc10be603b85330dde152434381f320ca0be4a2580f1018e1b7434e85ea8dbb152403e923b107e19ec665468780ee14cc37785b30a920054343869d0cd25034354ca6f064d1a1e03b827d002a094429985490cd2163ca0685290ac21a1c84f83bd1a1e48a405081228d0f1bbc1b68969068619960e785108a6701dc29984bf0cd21c1232fc0a518322b2224ec6e30939189e1188227189d185e1568d1e830b1c1425f418383060614666433180fa489c05083308a6714cc97780768a6701dc30b853304f6189c24a46558a921a5c3508ad28c4f197c332858718d914ce07a85328c2f01dc29985490d361a945dc85eb8cd22b4a299c0770a660da433d85eb0b2e26c432a45eb8a660d6c03b82510c2e197c21685eb04d244dc147461780ee14cc33d835b06d215242168ad30d42) (q (ReplayFast.packedGroup 6 0x27e441281f70e6a1cf43a082e70ede0c2c1c187650c1e4eda0dac077049e06d401d8279094e4bc423a41b580ee00fc061827d04d206d487c84b3064211d415992db029d138629882df258512ce1278475064e0dee0df84910572246a0dac24f231206d406591c10e36202c24a832106f6053c42e848c86f71d741bd89b6836b307412791890e3640740da44b1876a315a23ac00b265d114683d8490889f312c2278e3d0a7a38ea173c74109620b9c9358f9087db029407780ed10862b2408643a7904a27940fb87350e820c2c15d877914190c2e528926b17d10b9e3a3874101f63ab49358e5a85771b7c47682831ace2c0447a429985ee0ce436d41d994b2103a0dac1d9053105ee533827c807f030c0bd859d289e05ec0da80c300ee3ba4a28856724320fb401f848905cd00fe774803f07da07840778a0283c3512c24a41b582f61674061944f00ee015c03f803d0016516c0bd8ee90bae3954061803f037e0ef40338321056e06d20bdc0c316c205ec03b8057018607841858489242e147415d430b80ee05ec02b80c314b648641d1945105cf021c2768365141a27b4214841509da4aca0f0c07702f6030c173849503c2296c96441e183e6280c01f41b5949e427a0bdc07700ae01fc01e800b007e030c52d81bf074a05ec330832109120adc52781b482f701dc02b80c314b60e9423f803f049e0e8c8c49311243206fc03f803d0016516c89a91a108e60e9c22886df064e0dac18582b91a1e143428781230db607846b5817a88a30c9c700865506d62a044768365024637341ee8dc6874f08941d3836711c63c046bd8ee31bfa3bec54f8080874f427c47186f7064e0dac1858d7107c50d9e2168b46867f0da4159433182ee23ba17cc26b094d0b9e52d92168577296c9078ae6836b10b40dd41af84fa14940a7417b867e38041b34173a13e50943b54111a47606d40b681f1035d030e0b9811106620aec33085312586030c41186b105cd030e03b803f057605cc198811102f614c433092c3059a0c8403c86d90d9e1b2436980c30e160be4481827b20924f2c62e42f9a5860b9e16f880a818700fc190866100f201ec12785bb0d921b4ca2880cd0ba6102c17c80c304f602c4077869500fa0ffc424849f1a51030e2dd82e70d620d6c24d82b3232a030a173c5d700fa0b9a15dc331022201dc01f817b02e612540f982bb0d1d0cc60888077007e01e403d817b0db21b4c2d985bb0ace3ba472a83ed24324c44a2883310cc212242594331807e01e42b383ed1caa093c428832710be246a15dc6d30662019a0bdc1110b7601dc0bd86570cc200fc127807b00f20aec4b484750ae2265c87783a718110aee0bd8077007e044403d824f0cc2195c2dd82bb0ae2265c0ee8c0921220e9e0528ac905f3230c00f91b0857705ec0888173137201dc01f807900f6198432b85b30b762f0c17c8bc5166619ec33c82ba8737488413e42bb80fa12341cd84810e16255c05c80ef01da2bac5a48971166105ee0888077007e093c03c84950576208c35886ab092201f40bd86391812254484988428577044424a88c700ed044600a817300ee018c186803f226a0894127811105760e9c32083210cc212241f690ef0d1e14c49618aff010e11444d7935315f204f431582cd237e1d6a228c531189627940fb873b0f264b0c36486d30b761a24518884511aa17a450986110d62138424d43ed8ace485a1d3c0770b7605cc08882bb074e00fc00a868f146a019a1d3c03f049e44d402b885113250aee0888077007e05cc47184950642198415d853125860b8c16f82cd13b2202c481803d06be4a5a15dc6d3002a16ec02b856700fe4864005803d1a560acc1ad83e2822301dc01f824f02e600542d985bb074e044446b83210cc2122415d899706da08245b783811c010aee89a80570e56485ca2d807f0a5213e41f6800b007a0aec84d83651c02134a088c3a70dde01dc01f824f002a1aa4088878c82f71bbc2d985bb02f6201424841118dde44d400a85b30b76015ca2d83ed0bda139c22886970221139e33286e6874f01dc01f824f02e600542d985bb11c6125446b83210cc20e9c4cb820917fa0eac5ed43a78dd644d402b945b00fe002c01e83a707da11441ad82b3149d11464a386b287db16cc2dd89da874f16ec2d9801506da0e9a088cb4b022105ce30e888d00ee00fc03d807902e607cc3eb866107da09ec05c80b109cd0fb644681730c3a1f5c244866100ee00fc19082250b66512c99f93d70bb2155487788230ec2021c358927908a229241de882507da23b44fe88f48faf223430e817300ee00fc12788370b761a3432b8661132e20cc87787d7181105ce30e8077007e01e403d888d049e20dc511866102e609ec05c80b101de139e07680871092053a0b9c173111a01dc41b861d007e0c841278a230cc201ec27393d706f62924358835b06be0ad410381bb202a2e72524c9b7200e0f8a273c61d00ee223401f83210b7616cc41988d7106e093c511866102e601e403d94510ba60b9c46186b106b618942734173911a01dc41b861d007e20cc1278a230cc216ec03c807b25e2032c8c4884504ee09ac8488172944716ec2d9883311ae1a345a889e3181202e43eb461d911a01dc00a86eb106e00fc112824f0c3a288c84f8a490d9e1984537827b27562bfa537d09f00ee) (ReplayFast.packedGroup 6 0x41dca25801903fe003c2a48277107e48ec115856102be296a115c5a304ee07fc5f2822a82bf0d0c411409580f6057c3108095238121de007889290df15245a9486986c213ac46d901d182d1146228807e80eb00ac03a4059a4460164111431786da0c5c0a248678b7201da39dc3770aae156439d8e9290c3015c8c9412f825e123242fc6c71499214e09d81e30dca4bd2428c00f00ed1c460f98710906f003c08380769053154403b4805800e0e1a37ec00f196111f623e8bd086e30dc402686fc8fbf19742c847938cba1e4a3eec0a512d90fce2cb89fb07e615244d88ab311ae0d0a2c8c59124111d9672989a68af71d942bd89768c4f189c9f147d783aa502c9fc47cf8a3e25d23d9c4a907491e4e46f9208897b1b440eb84af097a2ea45c882c318210dde4b092d906ed126e355849a8aef24c4495894f0aee25323c6d0c119411dce07f878d0ee60b6462982bf076e3c8a3b9d34d0ee60b341d48f108f1b519441d477d90ee09822ecc5d916651dee03e883914fd1de61d3848685631cac15847739ba6322a3b5c23926920b64032438f92c6274c1c74765844a15ec437475f841a46223adc9a115d20f94571433f867e2cba39dca2707be0fac6774421884228f2385ca5f19c91bde7a582cd1e1d0bd637b89b305e91bde77f8dfd04863b22373ccb91a86038478046bd93c6235c1e346bb8b8e088a354cdfd1dae0b746bd422b803208ac139445da0ae1172224c605092d10561a2922d1639102e20a895d089104be097915108151a0e49b8cd28ccb307c60546558b662d4231cc21901d510862108ca48c571aac5b0437da00a0df230ec34725123fa224dc5b30d4a2b0a12ec1d7093503fe12e80fe8c2346941a345eda33222420b7c65d241104fe0b7813e8b3b17545d64581803e2f5a2b8c0b90d7915a639987dc8acf0804441453d802a003c4294533802a003c4334525803e1a0a28dc1fd1719139e1b58a1889c32c2466744b383fa2e6a258c20116b5126e0e58a96885b0d1c94b8fe8883b0d1c8038fe883032f948d440a383a6076c051417f830205fa205c105090d0fde7fc8f4a8137026c5e3881681372a8404d881687db08348ae43d78a5218dc9e743d191d63d7a14dc29b114d04e674f8138868f0d1c197c32f07a224646a843d185aa0b4c6b0434792260d1c71182e11a9d0e9e36388fc86f70dec35d82d505b238a21bdc6bb12b238721b3cfe7054d0cbe16b82d105b236c2185cc231f4d0bde6038ca685cf225ca0d42c5a07e0c7457c42bb821a0aca132c1dd0db21d120e2c7450816174c1d241bb838a0d820dac32104b60a249fe41b19e020b8c6fe418391c610b20c0c183030106be87880768223227c51440cf819e3c1a074c20f108d033e63c8dff0b323bba061cc771bfa3bb43b98efe81170fdc457407780ee21ac01fc077003a030c20e8077019e01ec045824f007e030c074827b04ee30240d7811121220d64a2881b503620c843338af3149d06c619381b106f506d60be8c0901b60894419815f036a190419081bb0ef62d7415a41b5864e06c61328115193504460d780cf01d209ec9e58c0904ee01dc03d808b049e00fc061836103621a3c0da83210cae293c824877b090e04445e141b5a7964b8c604832700ce30143af834d04020bdc0af86db23821bda0d8c0c301d20d840d7827704f601dc067807b049e00fc18681b10c820c840da90490a3627e44f688f505060aec476860f0a662f247de41b190660d849e5830d064e30143af815f238215a20d7c0cf01d209ec9e5807700f201ec127803f035e42441ac81ab018e1f7c13286670cae474c0d842658f660c9a0d8d151120906be06780e904f64b8c13b807700f600fc061836102524a5c1a68019182e1b3c25283d12532081a088d0fb091903a601f832f00fa01dc067807b011603a405c909128a209f40af8d030212042c1eb82c513d903a603e8077019e01e403d808b018603a4043814f07da06fc0d740e980fa01e41278087029e0fb4043814f20920f8c15d89ec819f022c01f80c303620c84074909f019e09ec52a886081d31a3c32a92c2819f01dc061803f0116033c0d8913508ea005484f82ef022200ec13c945b105e01440df836701d207c455382b8819f089460e80ce8363022c03b803f01860994185835905ce427c0d8909f08ea0acc26941b1844a06c41938641142d0cbe270880a861701dc06182ef08ea06fc15b814e822304441b342ef807a11d40974265811601dc112803f01863074067827b04ca0b9e34792c31176183c7004265a13e0ef460e909f13da35fc2c084ea819f033c40582ef0d1d033e84f9425019d06ee13292bf1aaa1df48fb87cf0fa21c3c39f80811b2620a20dac64106d20cbc1128c1704ca4afc6aa877d106647dc43487cb0fa20d343a3873f0d9a1b1483f8081157e15a4a258a328363464c0b9c19f032a2a8a067c9c902e5022e03b824f036a09dc978828f00a2464c06781cf03aa09ec112803f0186022c1ac81b109660c8423a82b30936462413f844f03763f9c24484dd1462114c1d3408b818606d41b0832f00ee093c13b92f1051e01448c980cf04f6113c112803f05ce14c496189e503ee1cd43a38a3105c62764258808a85cf01dc12781b504ee0a3c06192f100a2464c067827b231209fc2278225007e22ac03f80251462)))) (q (q (ReplayFast.packedGroup 6 0x3c8a113ce1500e239bc797822719120edc2a387e6806b00d47978041008a1b72039c035075201cc79143a996aa00d2113c43b006a057c039cf2f07ca0f641f38f331e521ae46864035806a01cc794822721663c8a113cd911e5e144c2338f3307ce127c9108d0c80e73cbc85983d91e4500d675f80351e5e01c47378e1500e63c8c2a3887507ce3224686815f0a7501ce01a920d00e63ca42a68f2f21aa0f7468640738a9a2e5486a80f5002a290201ace151b2200d479780711cde3c9c2ae804f1d7e089c1d48f23241a322407383b100e6053c384874124f609dc75243a9875228aa318c0e70f5903962ac88150e6e1bfc39a87410a8e089c1dc9293243e1f9a038c67d01b6385475f80711e6a18c47918f2f01ca0ed46868a4307ca0f647998f290d72168490d85128e1b430434cc2790cbd18c633e8ebf22a6322407086308cfb1a64686867d191200fc13d8fe88d3319f464491530d3119f60388f350fba018c33e807104c220dc455467d9c2a01c479a8ebf11663c9c030856f074a40dc39c8751047e4304804827f0cbe18f415185db0b4619f42b780711e6a07f41dc8f230aa2472c3898d2a8cfb385475f807116c63cd2038c80d19121ffc6868ebf1c2a08f403887530cfa3c8c2a680e10e920e240038d9105ae3c5c12887af21e6176c13f82a280e319f4791854d1d7e1ffc686880d1912038470a823d0e1a209c793804d00e22d546c8814d0efd209e33e8f230ffe34340fe8b951e5e0f745208f288cfb1ffc33e8d0c8fff09ec3ff814e901b094c00e47ff96aa3c8c79783e5169e3cca3eec3bb1e5d1f462a08245206e0ecc54447ad876250b23bfca871e2d1af633490b48d471f6c81782fa8d3f057c04246999e4619f61f38f2e88774834791403f807e02149638e15049e3cd421d8ebf1cde1f4439f8815252a3c8c318d1211a1900fe8a9815f001e00fa21dc43b1cde189e127801c88773afc11f85410ab23cbc9229247076a3c9c21d8f2284bb1ff4028800704ba0674551435786ae24a2309cbdd0f65164e3ff91b910b9020e6568b2301050dce58793b2862f152c32e86270d7d06e636d870122ce06e2164c2c9283a368a114c8d31215075e03e8a4b02b5030e0eb90ef0b72030c8788135007e16cc2dd835f00fa040409f849483af43bc2dc81d7018643c409a803f06be01f40b58373093612520ebc01d018506ce10588aa818704d42dc90f1007e0984061413f8dd6325454640c3a1de16e409f818321e204d401f85b30b760d7c03e84950dd62a3424686970fe21af423983170952148c061413f817203d209ac13f0b720d7c03e90ef0b7616cc0eb86ab0d421a5c2c9818321e2219c3099387281a2b4c2b083c7045204d40e8836900922e940d9928b16e62e2c17493528c27184c3f445938172057c7fd92e883af075c05c848782be03d20ebc5b906be43bc0c190f110ce0dea09fc5b906be43bc859813f017216ec433827927c2060c53682910a463b5c76482d11bf904fe2a485b90b2e075c85985b906be01f487786eb0b66235c09f85931516060c18b8ab90cf2121a18bc209062e2dca09fc15f20ca0d7c03e85b311ae16e409f81d71516121e1af807d21de254442790a70ac60d0c2469001090d075e1af81d7036e16e41f941d783ae24ca313c6a30d3221ec53145c386d6481469b822e8b53003c85785a5810a08ba1c2c38527be08ba29bc54d215d149612c801c89cb0c248dc44bd844a11b600e896a889b198483344058d56304a1e6c62720b10f26102804903fa2c321e0c13b062210121a9c07900390cc600e80f481f3007407c4305a2a601da132d3bf060a17e429c422b992e0c6a0d6c9e51229057e00e807b035a162c80c815e830f15142a38f4a82bf06b432e801d04aa057c0d6818704564bcc03d86fd054e45445a68264845715cc1154265891a18c44134187835a197419880a5003a01e41a9818704ca2b24554846c830f007412a807b035a0cc41a9858701de4ce403c818700450d4e19880ef014a03344aa801d019a01e419880ef0032029429281ad00f6162c00f8353094a0704416894b02ae42440d68663003a01e406680ef0032007c052852502be09541e086d10c0a1fa41e484e509790f0600e807901de007c03d81df0b4a21c21a9c6d31092272a198c01d035a162c2c3815f06620d4c00f885b0032033407b81ef25c61234849844d1caa23bc47b4353803a06b46048331003e00640ab83530a5e2b8433e83d486a730240ab87e90b522b82198c1ad003a09542c3815f0ae608ac31083cd019a03dc0f7800f0c4a1fc409882a6845720cc3d6884b101a170c29e41878782061a0d6d20d001e1c140af801d04a609542a49387281a16f42b08563094a32c46128ba51e862f141a1845d1eb60f7c7a9415f803a094c0af81ad289608ac2c3858b0de6194c60492f1001e297c2ec874c845706b40af800f0e0a003c13e85490b7a1ac441141ad816203b4052801d04a6057c97881f300f2003c1158621040214dc03e877f06a61bcc89084890ca62aa484d91d30382052c56481ad03be27fc43494450d3d08ae00f80ed014a07cc00e807900f6003c89085490a4a02e411585b30dde208c492869b010e1f740868ab915a6235c695422b8a9207cc00784bf14b6483c38283310de650ea0afc279003a07fc04a8c0903e6) (ReplayFast.packedGroup 6 0x40412f41d19b9a074411880771b4636fc1f38cd104f60cba118d0b30462454c61f42319b0208c48908cd08463376407080a500c607446e680f50776177446241d19b020cec11281d1187e08c412582471ad237646d185650d790cee19d8cd1224236fc2018dcc8677074419d84050917017c12d440583a230fc6c080e110ed0cee19d85b7001e005458f8d61080a37642b285e50bc642bc4398aab0cd200d415f8da2880b074461f800f0a76373219dc1d1187e3604007805f1bb234cc1dd8dcc83a3454c6df800f06fe07446e280570676516c66841d19ac236fc0e88dd90bb636041cbc0390a8208fc9489141287d01d6122804d005601d40fb942d0b321f440f487350dca40a41cb440388060f9c66844038b6216dc20185db0a66003c13c8d611b0210145b88c3e880b00e46c0840303a200ec6ec823f00e615542ab855907b214e46e28d691b8e1c3417d8097049e1862201c3b7076a30fc0e88dd88737089400e41d19ac200749068dbf1b02094c6b488150e6a1d043a3822502be005458f805f0736334413c8d6f050249ac07d8dc51b8e39542b185a103a10e6e9068dbf06770f9c6e641d78806068c56f41d18a9221bc2de41a5857e00d20cdc5cb155906662a4940d0b1e338c52d4197a8b62bfc02880530345045e7b283bc81a3017c2f340b591ae124a051c5e70b9629a204ccf0b1de6380c3e88c7c80bf161404c80a503a243c40078683159200542f1858d092216bc24a850f014609ec2a485e50b62200c4088aab0e3e06640eb80bb022e017c56e40a3813202940e890f1001e1a0c56485e30bca005456788028133163400780a301320dac024820505de0c9c12b40998bc61794007801501322aac40140998bca003c00a88030b1a12442f185e50b1a074420285850a92003c00a85af016a13ac00780150b0a16340e880a30bc6179456786350a9212540cd850f17c2034429790f1032e09f404c8add237206946348790834b09f42978b4d04e502669888a9501323f74139419b801e00542f285e30b0a16340e880a301a22b3c35881ab09d6236c1b040d18a5e10142a492ab01a206ac13b86b118820d82068c54901a1028e2f185e50e8a028c36a887b1556053a068c27d07361f9c05ac63517a9028e00780150bca200c2c681d10a92003c00a90f10a5e028c95580b50c761e9a05ac74501460744358819b06762a6a051c1d10d62178c3a285e515562b3c2c68277001e00542c290f1016a034431a80a32622045c245804700be06943ff448ba6224b1ca13879081472b3c00a8add2372028c02392c70f2103566138ca307c232ca068c58d092102d62a4827715561ac462080b501aa0d8426e848a816b2aac43d8acf0c6a13f45ea92ff11f202d4004801901a24c4402f80370fff143c27647e794ce274480e820d07511d168788ac904121634112800f0fce4b1c025c04906d20db41f387ab16762dcc560922700961d123f3c36b200a4dea3a2cb3716bd1b4600d8ac8897319bc25c891083a307442c6849483a316342f285112256072c0e681cf03a2124436885850a92178c2f2800f002a16c4401847117ba2b74468839b0e8a17bc9dc8011233248ea1cdd26107351b562f2800f002a200a368c5e50a2207440e5912b0bc6003c00a85b9100609dc5558c2b06c11b2e81784b122b90a662dc82988c3f178c187927320090a665fc85e30bca187c7e892b30d962fe472682cd05b20b7c7958f5b1f0a04249448299056d1b2e5fc887b15563f4479582cd1c99170e2a780610ade0e9423f83a3244a07f432d8a5f0a7217d42fc84fd0bae2bda23ed2f7010e43bc581445b8bee11f2183c1db060e2ffa1fbc45b07ee3d9a22dc45b1ec2117c7a3445b9ff2116c7a244518cba186a224c94128be222a192c5f30d020b120d4cafd2401006e00d86cb03a2021c0d4851080372d3c05290d303f2114457a801b16fa0b345b3401b84f6114419290d3014a07e400d43258d96114436886b3064a0db422485c3144a02e449f45c386da0c9436584510da21acc22484cf09a202e44a24449942a133c45d4325801e114402482050da21b5402085c3064a2c4412d919300ae454422443258b8611440248205064a434c292822e8b87170c024820506d61a7c5aa8b65045d170e2c2858d001e005422886d10daa0104052912110e607e43029015092a2874895445188a20dac3f3830f08a22e242e18bab165a012455b8b6901ca223a3f3c4510039170e22886d10d960db434f8b550cba170c2cb4451809208143f392050ffe1f9c32e92050a96012410286d50082095c0958451092a43bc90947ff82be095a3f3d2050fcd04ae020812b08ea057c3ee47e7a2de01223eec0ef01da33cc67c85248fa7516c3d7c0550a491eb623a945b092a3064029805103e22c1a3bfd4230a9617dc41e40f9819603e23a9c6f521991c260b68c5906891b7639591a6804328ac6238e1b0042388a35ccc93059a31fa33ec11f1259108e83084228abb04fc2de453b8776270a289d15f0fa510ee45f842f14750ea63ed91a700b1035606a822d98c249e2113c5e50a92003c00a8a9b157223842ca4071897a1594120403f8b2e42bc11740359c2a01c47378f2f006a3cd41168559007e322401583bb044d00fe01a8071007e1492113cebf00e7300c9224035806a01cc06d82270e92)) (q (ReplayFast.packedGroup 6 0x10644c3428d8d0e215434383bb0805097612e919284e3006c5bc426f81f2432a12ec01b04b902ae0e680aa814f2c1405342378a9a335a0f6c4cb06ad06b61bf81ac83d716dc4144095801e0252045cbaf0115072e0fe84e8836b06d413041c58b7634aa0e1c36b0681063e2a5864e8313057c59f417980fa185a0b5c36d0d69058e31f826082c301f4238415186da291a0a2c0d106550476918828c81ef488c26f40ab83b61212053c9351975023607b89f10156029c0468907001e27d44d58d5b0152029405c893903c6058c262899f03121c843c3875913d61a5408e871100f203340338e550912071208ec0a90162205c20640f7811a02ac0538761015202e4483893903c6029400789f513f21b843fc89d7012a453a055c08d001e27d44f986e9015627e4061893901ee275c21189ec81ef023400780f7014e453c138826f073a356c41980ab13f2030c49c890713e607ac4fa86e90c4a134428487bd0e32047415682ab0c4202a405288430e0e084c4fb87e904b504764dd83c113d903de046800f015627e4061893913e2058c4f984bb13ea1ba407b8d15133e189439340f7811a003c05589f90186267c49c89f102c627cc25d890703d627d437489ab0c4a14643f587b9014a1e1c9e889eb019a03dc0e58095212d02ae04680a7015602e405440ab920e27cc34494250a0e27b2053c08d001e029c1af89f906b2275c4fa86e11ab620cc05c8145069e26ac48380ab023a512c4f5841702a213544f641518ce21a443c487f50fee27c43d2878f22920efc256843d28e227b208ec08d001e029c1af89f906b2275c338834f120e27cc3128bf08157023400789f5014e0d7c4fc835913ae19c437080b9069e241c4d584b50d221fdc3e0878f01560cd44f940ab801e27d4a2584dd13d61d644f840a7869e0234483800f13ea24e40f180a713f20d6c4eb899f02c204748cd905f0f7614644f980ab0d5e136c4f6808713e212ac0e889ef0c1a12244fb411d9272029c4fc811d09a227ca08ec4b50157208c04640a792721364046800f13ea1b8449c834f133e029c9ca89ec814f023448381e3001e27d44d588311ab6089406d87f50fee1c643e087290f1e1464053919b023a063c4f981c3014a02aca2589eb082e44541b88150828b05ac07940a9801e025413e408d828a427c45580a90df227dc2dc805f13f2023449c8e4313e60556217836e811b02a44fb909f0b7227e4455823713e205e44f9815503da10bc0464237a13e16e44fc814500be02a437c88ab0cde130c72189f303da08dc054909f0b722952046c08d1375079e0f3910b13ad02a61bc89f9015227cc2448179120e27b44f789f109aa10fc30794710cde1e843d287950f521fd41f786b70d1502a684f837913f205142c6801510821bc445581ed085e133c05489f10cde12e447f86070cd60c34190890713760b8486440a9915610bc0f6837913f2142c3dd8783099e14041d3838b127202a41aa83f113ae0efc5f743a7899e19b4342935520f10e2e455909f085e07b41bc89f90a161ee43c3814513560e2c1df914913d227aa1c5d09f0a0216dc00a814524aa49cc41e844b091905e60bc893909b222ac0548689284a267c0c787290fee27b4307869282f322ac84f81450716241c0f4858d0d1212244f689ef02f2183c092813d26aa0e9c0a98151061a018c13043a789aa1c5c3d886928717427c37a9063115624e405484d90d1250944fb946b133e063c39287290fca1fdc9d0417989ba0d640bc43798b72427a0aac689028a427c00a88ab13e628fc1bc834f02aa4d543638ff7055a017c8d08873042a10bc24b825b10c20f8a1bcc9f3115607b4267851482ab1a2484f81450df20054a358155069e4d540b68aa51005055645589f313ee05544f6435783d60fe21a1c5cb001e232a0f2c1e303ca22020f0c1e11e9e0ec464841e1875e0eec64640b58b4e097a04ac095271e02d404a827920a102d605a815f012a168c0f08289239614ea0f0c1e1012a007406582950c4e083413b82690c2102d604a81e1016907fe23f872a816b168c0ff85bb04f241440af80b5106e252424a409d9db233ec1f58ed0812b168c0f08095013a09dc8e58077059f021c1a341c786ae26120b4c5a3097e098204ec27901ea09dc04e809503c2168c0af915300ee0de44a4816904e604c41a341698cf61acc377849481933fd429c8215056d027613c8c09013902d61d380b4813b16ec2d181ff013a0e9c46b8490813b1a9434d82790b460d0c878809d289603d476f870b0a750276878807704f207fc24a8487093502560618277012a032c1b681ef03fe09e4974826b003a18844c58168812b09e407a82cf02be09e40f781e10b4607fc1c380c904ee027428685bd14b620a429d801d0272512c9718c0900aa2b1c04a810b1836139424840c984f207bc2d1848d01920e2c0e380c701ed071e0ff82cf1242007413c81ef0b4609dc31082730c8e04240e342cf8b46002401e857104e503260f780110192051c167438b84ee09e40f785a309c602720f0c5a30a9e16f42a785a303fe1a842c2853913c60e2c102881d0b4e09e40f0438b8b5a153c1c5815f0a75161635086970b5a057c2e391530a7701dc292453390b6055a27ec1310acd10168908076880730f41da8c34867736941da8dae865f1bbc1a185108463) (q (ReplayFast.packedGroup 6 0x128c24f87bf14fa1e7c39f83d5100e017c11343d5a52a1f220a2c00f002a13cc27883cf07aa172c004801903b218240a286f514f516ae40983930f0a203c2d58465100116ae2d587c48b5b4a6400145ab88be11ac2d5833100061efc88c91508b571efc279838107c21f0c2d092dd093e44d446080e110110e4681a83908b4f0eac1c843938f0a09ec3e482df0319013627b84f5009a0eb41c945a5847a07da0dbc1b72002429c3bc4591809a18c2216d3091c7902de0af800f224209ec05c80b700ee095c2b2842d270d142e9c3912100ee09ec05b80b9085b197421645038a16186a229c6d726e6114a037c9e700de140a1f6c6f901a10ba621986fc82cf032c106892302ce1b4c1744305812a439a174c07900f6271a114c4b9007a010407841e3935a01be0378305127a021c95b890b03c6003c5068a0f0dca08a44f685750c96214c50389bd07da25ec196801d05d10fb641b83ec860b01bc50782290196003c50692e902be27b418280c30aea186c508860b1ed110ce04a815c80df1644037413786a204da037c00f141a032c848893d010e4adc50586e9121627b42199301137a12348b8897b003a01bc61b45918196003c50681f313da10a4848848920ee416c04392b70e5644840af89d88a171644376850a86ab2fac1aa81d1059600d21aac2cd150501fe5c3807e8037006c1aa445b8036116a23bc01b08ed066e00d819a8b33006c3d6432f80360cba0cbc01b032d066600d819882e7006c0b941b9803606e22c6c01b0c25161600d8bfa862f006c18b42278036089a1b9c01b06e515f600d886e8ae3006c3d943f380360fca2a6c01b0bb114ee00d877c8577006c15d451b8036304a28cc01b0ca9026e00d809a8a2b006c61044c980361322091c01b0245086e00d821a8343006c0d0451380361c8a11ac01b0469143600d8c5a8a17006c6ae41a38036068a055c01b0155142600d865889ff006c3a6418f8036063a274c01b1211139600d8900821b006c0864037803600da271c01b0e9d137e00d892e89bb006c5e244db80362f3226cc01b0a35134600d8a948953006c25444cf80362902262c01b0e01130e00d87628123006c04844bb8036297a25cc01b15c912ae00d8ada890b006c569447180362b3a225c01b10f510fe00d8aca885f006c27f44238036460a20cc01b1571044e00d8112881b006c54d44038036286a1fcc01b13150fc600d86da83bf006c0ef43ef945a106445f41e183c22f2a17bc66506ca464c3cd82f707760ee45dd8bce87c7006c376867915710a2600d82890b550efe8f686be876318340e843af857e0b5c6c78d87075636221d3c2d903a10e7642290e6872f07c49f9438ba4be15f21b6c01b15c10dae3668a9886d309c400e40e98012006407442f980120be2182c0cb060a4ba21a5c5b10b6e1734399826922023fbc0ea82110a722f842fe8c40868b006c39988410b1a1bc42e6866b10f621cc10882588677006c5e141f981961ccc0fc4329a8b609f217cc01905f103a607487ec85d301bc61842ab80160aac52942998a9e07f42fc83c50a721a5c35085c68237046c38d4285844a00744ee428182124802104c5cb234e0a12102d21503a1075e1d6942e80e7082461991531b4a01cc6d683e51b5501ce6a882091866454c6d28073040a006c1048c3302be065a039cd751b5e01cc2ee8daa80e736bc1048c3322a636946ba83971b4e081400d8d75041230cc8a98daf047e369401c8dab06760f640398da90aaa16845cc931103ad08268788da5041209e46ba8dab076e0f646d482339732057404642099b4a081666483e71b5507e61348293051e083c36780bd06520d2a0f2c2690dc507764278a2e823709a41a281d50a2502fe4ca88b4814f3284046404b9dfe155c776404983ca46fc473401ba1e2006c104804b014d006e02581dd017e025400d80bf06d20db413b91352475006e00d80490ae6081412d8b88817f082405f8af507ce2cea05fc0bf06d60c9c024801b0ab2082440a87370dfe02fc119853f0c8215f42ed8076817f07e400d8049046615cc102825902362d6456b8b2d067a0a0405f41f9861a077205fc0bf009e2e7a0eec01b0ae6012410285250237006c2b98049040a0db412f822f20ca148a053c0a715a1006e08d804b003608241b4836d04fa489c3d5411b8096046c0fc8bbf1599046e025801b04122b641f38bb480970294368401b8532006c1ce8ac9014a0e2c10483e100920dac1b6854900960e9c08d935305d2490491a8ba2823702941c582090092081436c81dd045e017c19e811b0f56103c931404b84120f9c024820500ee017c00e83cd00950e9e564820907ce2e2c58a82a68533006c5648209014f0f9c5b9401b873a006c10480a7096a1d6a053c0a71622006c10483a707ce0ebc14c82cd18010a6614c8b40875f2c4414c8b90874f2b5456682cd15e10e2e0af906485330da444340a784121b64053838b074e152c1f3899b0d5a0a6490743a784120fac1c5439d84120e9c1ce83eb253230321d3cb4516360e9c60a8b1505962e4a1d3cb4505c62c6a1cec6d115d90e2e36887e286f3003c2d243718bee47d21b7c47902590d7e2b289b486af07f441e85cd07ae20621aac54f107a1c021a0c47915690cd60af807e8657180c95240ad81c202b2071c6e701c6039c68342e1912a) (ReplayFast.packedGroup 6 0x35cc11e81071b420294243801501ce36542c883dd1b2e133c6cc410781ce36542b981071ae5039e6b9819718620edc07385db06fe353c0d18a2b07ce0f641f28cc71b32367c2d0921b124a218a073cd4f0072151c6b981971862039c0d18dcf0b4908ce35083f0832f366c8a98d95032e36841da83e707b235cc6638d9904f208ca181c2f91461065e8a98d9b1b2a057c1f283e71b3e065c66342dda75e0c0a083cda11b360eec073824b00c6041c1308894834708f41238d4e82b7056c0598c6a82b7311c9678c2c822f049409388e8809b056c18682dd001e06049c2804d0dea4dfc83183ed01a243c408b415b892a0136186818105ba0964007801506be14bc18681810de214845b692150a860b749f485f90896068c00180c327be0e9c340815b009a0eac1d7c08d07790eae1d78530874f4ff45de805519410d7e0c0800f002a0c344ce41a3861a060416e800f03450b7618d830d030216dc2d8830f04d718cc4e7800f002a14b44ce8bf50bf20f5a0c0c05f06360ee41d3805f003a0c34859822f0aca187c2f1835f042e0eac13582dd03010eae37886330b12159402f829309620c1a1afc63300be0eac1af43b980be007418690b3045e073430f86810bc60eae2c486f10aca12c21d3c39900be0c6a1ccc30d00be0074859822f0aca003c00a830f246e2d345398633043e07642e6800b0a26063c81787db0ee50e461fd830e870726fc4bf4371923e0db219fc05100a6132211ac2352512198c46f40b58bae197c77480b48453021c0f7822885e7003c28542df87e2234427242dd8176011a059c2d7074d024610680bb01660054109882f1242024215ec6f501a10a3602f91eb10d6152c32e85a8850324a41a88972848b171c10f4227851a2dfc16e884c83f7003c00a883c81bb096413080550d75000600080dc83b3159c52941a384b241b4130418d930637f20c0c28709b1059626982f302c90516001832c826716e402641039ece387c1668f14815f021c8778cbf091d02b621d84270856233a026c5cb27f600448de85a1079e013424f80090bc617342db9019015e328404680ac815f003c89a40ad8bc6172c53491bd0b92173400785db015a232c96a80af04b6098411182f310d102be10f828505c102b66fe8eff1dda1f4463b408b8b9a0f5c624822e809b172c2d085e3001e4fec008800920ae17348de91350b6e4064650808d1a1d000e02680030a9e1bc4007801522421974937808f0bf24e141ab8378809b1984001402d86420cfa001c6f1001e005489085b10b6e235c001866b0822160c26f8379060e45d41af4003801e16dc13d85b904f2448437886690c12000c2968543219a1724051802d25924f7c0b18043850a25da016cb990cd20054016808b26aa0604a12402d95fe32748d493548007003c89086f124de150c86685c9000602340cb8ca126220e8ca0081a32331000e3788543173249bc866827b2242177c0018343005a010c7e882df1c99010e1ef8fc705be3912016cfa905be38d2001d26f001e1224895941f011a2bfc6504001800206340a2854b0ac619742c7805f0c8900060008781015a01343e48807005a000c02187bf08f2115416587ee805b013440383b90f92040c0a28371005a2d3c3df84591001013602680af10120514099818d0f7e198423c8490831b00043c0413380021e04081814500ae1f249d6847d049e000c40987f302661e7440a40af8fb2202400087810f92015c05782d7000502be081801d23262aa409580af04e101360a2804d23d6203a026c103028a475c55d404388c22f040fd402d8a7e00b41c187710e7e40da000c1450a9e00043df84a1101e010c1d5818d100d010e026880900861bec3e581030076051400087bf0942203c1c684f309e2063440385570736423c320921303b228ec51c876121de2bfa0ecc1450bee040c9098b8f0d5a200403e83df08ce1f0c001809724c6042c42d81d8831b2e0c0a2404d828a00043df804d1706201a026c4a1101e013437d87cb075a051400087bf0bee155c8fc82450f91010e250880f028a0e642d3818c8003040c00080430f320512000c001101d03f6322854b0cba031602f858e8003000422c846101fa03143cb8775057903f600181030fde0a04400400180021da437d8731172e0af2000c14509e613d41138b970886110400080fd0a2e17a41c183ab075a0e440b78ac487234b6c00142278f2e1dd411382bd8b4e0e640818145057a201c32e91ab02be166457d42bd809a2022113c7970eea013440483910f2e1dd41cc8145031b1fcc8d58806826711845cb41038266040c2d6818d028a2cac3f791ff028a198415e87d8826704cc3df80ad06fe089c05681450f8a128c1f087c28947168496e801911b904ce3e280ad028a11845cb87030eda153c08186ab07c21f0c90785a1001e0054251880703f643144048781226a395402b88f90b1a131409944a38d5617942f1865d0a35040e056837f044d02b60a29215101d009e01380ac818b17c408180c4894348540a2439187560e44862439989ee13d41cc447b88e21454853847b09420fc20a2c785028a15441c4800305c61f220a2c785028a1f6416c87c887ab16f4329866309750e4e2cf836d0e0905161c98145044f1f1440083eb101d051603b85b1102616ac1c987850f8a203c1f087c3028a))))) (q (q (q (ReplayFast.packedGroup 6 0xce0198e34805300a40d69153005f279466e802f1aa5005e2e685c90b96005c9fd41a7869e07e468a418d8c6627020bbc1830f9a232a0a6c5cd0b964dca08ac00f00ee0b3a057d34b011901b62948521043e3192025c557168500ae2fc93e4803f02bc0368b55003e017c015804b143a0ef458b85a125ba030c098406d80da02be17a81b08097007c0bb80af1e02012c130805f0cba152c987404b815e3c0402581a8819b154c32640af831a012e025806d803e00ac0bb826104b611f41958a768097007c0bb805f00963c0432e854b08fa4c3a025cb551dc600ac77e817708ca02bc334849108f21f844f6401f809642cc015806d0096007c0668f011dc611ac2328d7b1dfa0454020814d23da23641de414d9dc601b4015804b003e0334780846b1af6119477e8663136211ea08ac06d1dc600ac025801f019a3c0423591511af5033632e80fd077e115c1f18596803f00ac0d3806d00960334005801f021604548498d7b029a10443a48ee3262a11ac780877f062d069e01584550922053675e804b0cba29d2066c56308f247cc1cf8013213614842ff91ed16320db2025c04b00da35ec6fe82d71d921aa45388d7b05962fcc98a404b9bfa0534764804b1dc6011416c80cc829b01b423e8f01034e011477184651dfa4a642e240cd8f323c02036c06d1af603340a68045034f4544015414d82ee3b8c4878dfd19d228aa066c0cd00da35ec5aa80af9d9237f40578c74819b05dc0368d7b16aa00ac51b86691e0203343f0808701862952066d1ed23e903162b1830080db05dc63b80c5029a3b2403680cd02ee31dc77f8eed076633a44c440cd82322ec4015811506822d1a062c1191bfa29c40bb81a70a9633a4479402b819a37f4538817718ee37f401580c51dfe33a494880c51dfe03347808efb02ee31dc39e876f21a60dd477140c59bfa033478080c516690b562b28300818b3bec06680c50aca13041008b551a1e0ef42a485a10a7217f4300840d162e01dc35882d4818b3c045aa8ee308be05dc1e68b551dc637f42a48a2b018a1f8216acf011dae0b54764416f8bea1312066c3331af6433c057c47d019a197423e8ec902de17e405743338666152c0d3433382320b2c77181a900950b2e2a981a7823237f442c82cb1d92113475e417782ee069c17acb47035319846fe8d7b0d520b2c8c38ebc834f069c8f58f0102ee0d9c6bd41a782ee35ec7718333009505de177883705de057c02590d31dc50336771804b879e06c42928055009603340d3827901720ca2066c04b079e0dfc0d8801d24e200f458983b9019a17842d08176819b1f740d4404b879e0dfc0d8852505ea3bfc6fe80391d92343c066868f0096021c6fe804d0c563f5c5a143cf85ea0dfc487826112ed0ee60d880cd0a4906c642c8ec8819b1f6c23f93df03fa015c01e9193019a025417d81d909ce04c2062c56301fa3c046fe80c50cd20b6476440af815e186a036c1b11bfa046435482cb1d7a1ab4036436785b63b22199c86b1d920ccc16d8f0086670a343c942338d2e08ca180c54901890b3e06186b10d560b3a169c41902be0b4a17ec0c305fa021c4cf80a485fb1a9434d82fd060215241eb4301860243c435890ef0d561a9434d8755115a12a490b92c90a1e11fc19784071cbe0d1a180c49505fb1ac403e849b026a03c604380f085a70bcc07a42b78bc60dc2110c13104e1063e31080ed0219061e30d860f03a1050616a82d303a104163f88a2e82070ee49c340f1a56e029202ec56503fa152485a83cf07850086078825300be017481081db039a074c2b281fd00420bf408682b712ca0acc29d814b0a4218042bf826902ba040c2c78489010e0d9a081c8431a3100862b280fd01e2094c0a08225204215944108193030e388c1aa81051fd249f4988929918764b9c08184650041061e81080f104a605044108193031e0d5408282250aca088493e93111876061c0eb8f50844340840788253031e05044108193044a15942a282cd04424c44788422186aa075c5aa86f68327063c19980e11a120b3466c418f8d72311a0a0d021031e0d540828140831f159407e414186aa4a747f441278aca17344ad40f181e2159402e822105fa050481081db039a049c25c92a1082e011466c8c3b1fd24a641f58102824f159402e822105fa43cc8108355024e17343ef41278aca07f40c7850281e3159402e822105fa050481081db039a07f400e8301082e029452b82cb18fe08f407881930cfa239409388f281e3007463f80f11a12038444c812510fd105e04380c308a10c062b2805d04420bf481081db039a0d5425c80451876159402e8221060205040a490f320424a845a6837f0aca339c2db85e50dba138c1e1417182e21c6a208c5270a3e03121f2c36d07af106406243cf8cc6194c16f43b9a6b2165a1d8c66900be0cb21c9d48507250eae1d389f5082e27aa1d3c429082628020bbc5ed20a600741d3807902ed0e9e25784ad0d9e025c2528aee8717380481f8a81076101d665c8fbd1ca201d47e9433987e20ce4255435f90ca269426a8998847f09dc2414205a39a489c3eb84ac834b226c50f41a385b206920cbc54904c103160628594820f1f6c12b40e7847e15041c540a59b36039c6ca8551014a331c07390d51b2902960528197186102966a780e71b2a02942a28204814b) (ReplayFast.packedGroup 6 0x2c004800700ee07ac0078087065a0c9c1d8848b269608540648195033e070c04ed37f092901be037808681334fcc00f406f80ba011403b8669004a0104004806f26fe022693183bc80df00340048007007a0104022805d00de01dc334800f004a1234044809d253206541ac819f01320c8c0a481df01b2172c30440998bb61904245816307d222e404c80cf19fe11944f6409d80ee022424686690b6207ac46b86f104fa48ec04e848b064206d40b180f720962ac40db409d9a1e1d945588cc3107902263348d2300ed01d60fa81de80df11f402e406d981e03aa02ec025007a0114020806d00de26c4013865306da0174117824113620fcc55980c309ba19ec140809c80bb01740368045007a01bc01389b106da198c2a480250082003400480070aca4ecc07a88d10d96205c8f88177003d0176022803d00da01bc013865d136200940208009000e122404391f1018601d4038824112b6013402e40758fc229cc4c889890c1e3b3a037c06d007a095c2a4802d261e0094022804100121edc03786eb05a6007c4c6818280df00f4016806d04ae1edc2a4930f290a0db2036c045007a0094487803d12d60984012803d0082007c07a82e1112a287c218937f131d01ae3798ba0805b017c1304025805a011403b83b10b6207ac012803d001a001c23e806b064202bc24583ed0406328410a871310be21ca035c52d065a1bc49378bf50a86023c61c85c9011a136c8b58a8480cb1bd4296937f0ea6136c053402d805a009401e80450016001c032806b045e0bfc03690f3024e144c013406d808a00f4035822f005a01b43c6808c80db0114032803d00d608bc2d885b7005a00941358299089e16e496f804101ea003408c82190ea621cc0d282ad06f60d8411f804d1942295403a406b80ca00f402080f5005a011414e852300d632844568b7f0cbe0b64134928b0f3501ae0168a8b251215241348a6d0f15019601e804101ea00b40128045205e01ac14e85230e56019465087730c7203f2035c025005a00f40228041001208bc03585b70b620d5c135839900b901ae012902f008a00f411787db008203d4016806b25be328444a831f041501ae022803d005a009a032c597053a4b7c11c93490c920afc2bd889301c2321a013c549007d009601e806f004a009c12b82d504c1009e193802580ca02f4013806f008a002c003806b00ee16c49bf8489010e052c0f893e90012001c012827317662a9a035c06500de011402f807680cb01bc016c03d04c2017c0364027804e0c9c035402780d619a4035806f008a03ec03b93e9004b00f412d82fb0082011403b86f10b72003442085db04fa19041128025001600240038d0527fa02342aa802d269219241fe847d2532039c044844f00ca0ddc0fb88170e7a412c387836102fa0b340138c8681f701bc003803d036a01ac022927300ed02f6022885080d700f4037826100d60b5412b406b80de00f4130805f000e095c2b28223008201ac0d880bc80d700f4037826100be001c12b85650446010407d80f51fce0574144806b0c2103ee00582b300de00f4130805f000e095c2b2822304fe08940228041004a00240b5826302ba197c07a816f04164c2c07d80e1057e342a07dcca301021cd43a380fb24c632ca0b7c1a302de321415f8c8e82df05bc6928d2f0a8e075a0b7c16f0a8a151c3c98fa882df07dc0b7873524c61d1c07d8f9a834703fc70788a90552228a0b7c1d707c2498c7db416b807a01bc130800704ae15941118225008a01040b5865f1bde3abc67a8c671d66151c07081d682d701bc01e82610b16001c12b8565044605ac02f91d080d700f4130858b04ae05ac02f806b06c105a6073893a81e7172c8de406f8646001c022803d00da08bc80493b3061e00f496f800f008a010411c831480db021c035c03d008a010400380c300d605a405492fb01e608a4133847703de06ac04680770a760c3c0378ab304720e84a00847904d901ae036806b008a01dc0068009000e00f4020800b04c2095c2b2820d032e4e1c319816f019309f491d85a302da2f94064834882df380406188bb15f20d3c2838a150de613fa036c06b018600f4022804101524bec1ac8077032e09849878d350d0101ae061803d008a010403580a925f603cc133847703de0d640468077061201b43b585090a922ce2036c00d0016001c464928100da2c92035c04500ee01bc06181110c1e13ec14e803d008a0104005816f0346186c436864101fa4b7c11c93490c920b4415f8893096e01ac1ac92811902321c5e48c82834700f4022876b269a10b454582d1034650cc396416f800e01bc14e8523008a002c184865f0e56035c2eb8269029240bc0d09281046a4a2430182f682d3030c003803d008a05a4191829d061e148c088806f0c1e087c32f81f9201209a48c48611237a186c0b78b2483f305a42918045007a0c8c14e830f00de030c088860f043e1cac23c81ab032a067c0fc918909a209b643683f6843f08e43c9934c83f30c8c80481f882d306c4061803d008a010413e807702d106c601e804500ee09dc0cb826103624c3a0fcc29d061e0dcc11c41b1800e00f413082570aca088c0ae804104fa162c0d88045290a4a6469041b18186021a0b5c26d02d500e60af805f010900ce0d1883a806300cc01c80311a4906a6317858308d1)) (q (ReplayFast.packedGroup 6 0x9541298549001605e4364855f290a0b3c03a835b0a2215240e68b3902fb0acc01a4179803a095412981350a9248340878411033205e4062817d097e07340e784dd1672103c22e837c821f0074096815f002a1bcc2c38653021e13fa0bec12d082205e419784be826b04d42a4812d21de0e4c25f413584f2057c8cc827b065104b600e8255025a057c12e879304f60d1a096c69f026a162c09683d504aa0b3a096c69f0f2604b412a815f241a062c1778b3c826b04b434f801f04a648340af85490332003410385a1060604d42248179281a031426e822d04fa11740bf8b13040904b60af8182820b18b430240e7800e004410b89c0818f147c29785a10811025e25a9135043900be347801b812e01ec6508531005e1d54063801d05de096407380b31942015400e85b90eaa01ec30d85b10b7214b400a84c50036150c1a293fd0bf217dc9318c51040e01340e9940681cf01ec89a8ca0818f01ec650913500f632841778531005e1d5400e82590166328400e809700f600542a7862b040e00342d083d30d2e1a842ae91a700ce06e2017c531012e01ec6508627025a195c3339135018e464c01740c7994204b403d913508ea199c32b86270a62025c06391b1005f00bc03b86410bb616dc0d4854309c6108407385590aae3a4467683dd1d1d031e650805100a6001c096864100f644d423a86670cae189c298809700ee176c2db81a916d60bbc014854309c6081c210803701ce04e41cb8e90812f031c04b812d000601da063c07b28b6328204bc7af1941008e07680ef1086044c011407b9942007403c868f00f604b4938817d01da03bc05c88430226025c298407b99420074007807b094a174c2e7807724e2041203dc00f074e01ec06390910262243203dc00f194200744288755074e49c403c807b032a06740d281a30c6607640cf8b3c834b16ec2d9810f0aba1a320d1c00f1942214400e807914b6088c292419f84662d820cecca1003a21440ca800f074e107c061808712190656938818f801e0c1452285d5020905f624a8531001e1d548e0944b018e498c103862b05b24b0a06ec6c70d9a1b4c31e830501b904b603b812d02cb1d4c24a412d99420074313806700ee249c15e8493064e45ac24b40c9804a45a205ec431114901fe491807e80eb01f462f404581861bac34e84a9008a0e9400383870dd61a74254804500ea02f2022c489008902f600a86eb0d3a12a4517810e80eb032490b87db04ae256a022d0f124a6021c00a86eb0d3a12a435880450cd613740cd9311091a15242eb840708f227341b281f503be500c1fd8e0102c901161849303008a1bac270823706de194c2a4889d025a158c2f782b70976153429c8489280220e413f8605246e0b3c42e877b06ca0d7419b81e300e9011618480bd25923ba402b856b09ba125437784f9098601148c98142808b011424a40bd817a0e8c8de856b09ba0c240be83a2817b125406293df04be43bc3fe8309138a029487780c527be093406c8385017905f6294841c82f3158418040f785fa1aca019c83b00664c1201ac355006a0b6407b414382860b9a0bbc173018625ec26a898482e724a426b897a82e33314683846b19f905be1c8831a82d7148c00f41678306007a0abc5b9035d053602f820882971b141b541498e660e720a1c141059102be057801c805f06b4017413f80320aaa095c00f029902ae2fd80aa824f072c1764121861a08aa08cc07d0829043e2dd8518821b18dc0bc40fb83b6116a01ed1530c4e464c0088051067e097401e91510ffa05cc03b827d0b620bc413991cd102e081a07bc2c305b6353206cc0a51c420b8c7b4403583a200d41608354819f112c08740c9a42e1f6c11740bd862615dc08f88fb0aea23c205dc7fd001213f2053c0bb033a12e204fc32d045d025e57f8023803a0164186815f24e2025c1108022812f0c340af927101de01e4076810d1085008e0588279003a0164186815f24e200ec03c802304b203bc07686a3012e085429586c11346448413d895102e2202ca354097803a0164186815f04b2025c93880790446149c28e800f061a296c09f9004812f007402c830d02be49c412c80ef01da003c0b3821104f20a4c2e88105200901be01d80970bda057c076807901de02bc9388259004609c40379261203a029c21181430db901be351806f0e5e0a4a037c06f0a4e14bc25987cf013d01be01183d310e212944d184c680b3007403785ed106e0162057c0ef0402063a053c27513a10166077807901da057c06d8097044a00ec93882590046063c138811314ae448459080a50eae06f439c8751014e1d5421487db0ade4f7c20082a3205e09fc02c40a7814a1d5c0de87390ea20a942ee8f490e9628aa037caff224201bc0af80bd12a63d22049c24f25e20232037c573224201bc57f801d01de02f403c875504b22ddc9ef81571fba024c9fe406f95fe448400e806f014e02bc05e83d91d8502f60078404815f0074890806f014e177400789f4814f003c112801f014e23347a183df02563d6c14b82cf16c1029e1278ca9011901be007806f080a3d4a037c0ef003a01e4076800f224201bc0fe824f1d8e3d042ee8a43123a2534421812107f20292037c01d001e15cc2028258808b0b3c411404193ea10d4510400da41e081a004c06f00ba00f40228041001a) (q (ReplayFast.packedGroup 6 0x7c11d8d2500b202f444a829d01c200e465140bd803e08ec13f8059015607dc39a874124d63a141298d33194502ae2a280aa80973e4c7d3802f0095016600f8e35019a089402c80e502be03bc7d38031000e3d0c12c80bd00f63e4c0468557041a2d0c3208aae817b02f400380e5019a057c00780b5060902f6072815f019a001c12c87db1e86016471a81ef2232488c81792970179039600380e5019901660668059106e03967a180e504c101660668e3501ee02e4071830d00b103de0af801f25c64f2c83b842f011a00bc9ef809081cb03340568e3481c702e40af807924e2008a066c01f066202e471a801d194608f40b98fa504f604540e38f6e817b0b5c6db40ad85b202ae03a8fa8813b0b647d44099817a4bb2048c0070a4901de2a785bd290a167c26240498466513a020c041142a01dc0244041887a2a047008af9013a010445d404988aa26bc21e8e0115f2024406180490892188c05585b5061a0c92048c0991502380429188bb0c1e03540e880510cc22ad423a82608093380429180c309de1bbc22483f100ce135c0208a150186012404c843d1502380457c8489135e115409e809102a60c342f98681039a03ec01a40918186112429187150e2e1e5482f87a3088a04dc23793530122181c190835b0285010606180490892380428084cd015a435c28286e9008222da056ce01018611242668099087a2a0457c85230f7a1eec38c87a520be0f04237813726a6181c048838b0cf60d6c19086eb00e6050407b409d8996183c9ba81ec80ef02645408489058a0e2c05280cd00ed02660049150812326a414d89de8113001c130406591ce0c744a1406193ea109445540538016095a028c793076203f42b28050804306040104051851a4854117403d898600d201bc0870e3a0292014c6cf0802492c26d4007800e43c40144007800e06bc072805f02c900a607281af005200dc01e93df091500f601b81af0052019400383270186003c00a80e500be00bc0468099022e200c0f892d524f20f2c2488a5522d6156c63e809101c622f201bc1af0052001c19381eb01ca093c01e81fb1dd200da01ec1af000e039415e8494800f03940d7805f0a5a00a403281eb001e0054001832127d20cec330800727fa46f4056802f011a007c1a181f125aa12241f784530dbe215c0048b4d0acd00a60d780e50b96182402f809c800f001c0d781eb203200f419380290c1200440d785cb011100a6014800703d640640d780e500be01442e6804680a306bc01e89e0805306bc072802900c2122a01ec1af00520394109848a805306bc007801501ca017c127805700520c840f585b10c76125c01bd16b092100a64028051035e039412782f100ae014c008800f00ca017c01e81eb0b620c9c37881a9005200dc13e923b13aa05841a1808f808e007a01bc0e5049e015c0d78011001e005419381a910821bc40f5805300a200dc103813305bd00a60d782f100ca039402f937f03e2498c09c803706ee1cec014913c80cb06bc007808f0012019408581f50252100c09586088217023c00481af001e16c40f5801501ca017c94b813102520c9c085863b18aa0854439852d08fa181208bd3f307da007a032c1af01ca017c9bf808f0012003ca3681eb07121fec09887fd24c601941de410f80be003c04693e90ea622ac49c89f713e605544fc40ad835e03948a9848a814708448c44029835e000c32085db005205a2047c1af001e023c09a810f21e2039402f80ad0dea4dfc3a983ed0146045a09ac1af01ca017c878800f27d249cc2a18117005e3ba40b14117811a0fbc00f408f835e039402f90f10b72023c9f492730006150c5818117195e507c4b38364822f00bc0468117003e05c41f38d76811f06bc87885b903d6003c00a80e500be043c24a86f5011e0fb433986df05ca13aa056c1af0b72102c276800f015a4aca096ca051da1043e0ab861a81cb03940d7410d81c22252079c0570ae10396535801681ab1a240c3409f8cee19d43f48b848117021c43e80a4808f00bc0464017924e003c00a801d002e011c4ce926f139e17e490a808a808f027c023831f21e200ba023c0d5013e005c00e800f03c212543a9937f008d035600b846c813f43c404f404785c2023400f401781ca16dc06a85cd002e011a072c5b7013e406400380f301ab49bc196409f8b6e16c4296809f21821d4c5fa8494813f0074142822f013e0cb413b85b70b6214b400780150de2150c5fa808f09b6001c0088273021a0c8a04fc01d045e03542db85b90a5a003c00a809f0de2150c937808f095210fc26d9401028e0c8c13e93c106c2122401b93f306be32d44bb409f803a027a06ac01d0b6e000c13c8483013d011e00e8047224205141174047803a16dc2d8852d21e208bc0238bf50659011e00e822f008e0cb42d885430c1204cc22e40478f9a043c00e85b7001e03548788009008d035680c802f05c222541de842114a2209406a80e50bd5043e2db8285002f0cb4860852d00061bc43048245002e001c80c802f075d026637a8098820f017c005407f8382041a03ac05f0f25002e2a4800b00ea12fca42810f082101d600e8335002204b43c9825504a604d416786ef00ea1acc1ff867b00fe48ea03ac01d04aa0cd4009854904a606240af82ef0f260d6c0be400b82be0074177812d0f26) (ReplayFast.packedGroup 6 0x1892002c00f0076009c00287110c490016058803b000210a40078005130214f41b480b900f2008c057815f04f6053c1c791d7076a0b1a013c00f00760e9c0004005801e0004112801d0076109c2098429122e1c44500400180020254000802700fa0234065800f21ce0574364800523a607cc82d91c101f2024c0af80b106d2063c40d8346804f000404680cb004e09ec8e04027800202342198005a7e600ea000c0070002018c0028043011a000403180051fde014400e822f04822d545398895041609d41a34005800200142dc89f8800b00040318005063e02140138051115625dc4fb890700d2182c64940278002018c00b40058002018c00b808d000200142e680150b0616241b68371029627e4013804d115627cc0f38938804f00040318085000606ca002c00100c602342e680150dea001424489ed21e2005c2c1858900a20db4329837111a214341588767004e0fdc43186830785009e2e6804d1d0e13ac06f836500ba04c40ec40058002018c04280170a6e009a000c001137600144fb862913ea1b94455890703d204ec5f189ec800b001c01e89d7000226ec45589070276001449c8bbd008d001606189f900a627cc4f68001000a00f44eb84d503e21bcc48389bb26aa2ef408e82a9024a221478a81ab0149014e01e89d7018627e433888ab120e07a44fa843923c643d201ec29d011a00141088001002a09a401e82510b1619fc2bf8bbd133e029401281290212160201ec08d04d20a74002820f042200040039385177a00f44cf80a5004a464c0948109032e160201ec26906b205b48968709055d0016003829d04b2023414e858b231200044dd8005004a07944eb875d0552001c5de89eb00c23c4a002c0070002241c5de80a5024a27b2000c29d011a0054106875f05f215a44f5806100020c84075818d001208c43f485f9054d0006046829d041a000402c89d706c6241c06189f913ee27d43af89eb0b82018441a8831115600144f7891b13da032409280d48003023414e820d0ad222ac49c80ab13ae241c0298d15133e51ac000813d13de246c05d80bd007a4d2a029c8df127202ac14e808d041a241c02989d7053a02343af820d11560c34023813d13de246c2c98499057102ae046829d04d2001c8bc405984d228242bf403d80c6023400a8059000e00f440f835b0baa1fc41a3403d802a002c9b6825904222f6401e40598156095402c40ab80c602ac00582588157030c49c808d041a2abc052811f120d00f637589e300790166003946b04c2096402a80ab25a20162055c26101862bfa040d15304c1018e0468007068a017c2dc936d00c602341a5912f06b2043a031c9f913ae26ec0ac89f680b30bf40c54047823e0d44000403b8076018c07a803b00c6444400f803b00c60164023808d21a2001c05b80aa808f016486880470076018c07f856305e501660238e29003e02e401d806319d201648908b7e80b302340d38976808f00ec02c803b00c6444401d8063001e036c023808101ba3e1c4598f77003e0254890865f109a023206ec17707e63e12040c03b00c60202023c03b00c6011c040c0070159011e01d800f0172018c4bb8177000e44840168547038e16ec1678cb523c2039201dc03b01f6454c016403b86fe03ec02380b1015e02e41a9801d0076057c003809504f6149407181190d4638a40178d14808f001c00e839b02be0dfc29280470102057c017801d24e2007c2d0895f238202340c784948103057c292839b003a011c72a93df28a21f6c054800f012a168406e84dd0d46513c05d82a6808f02a400f837f001e0f0c1038825084202541678081037e1cdc37f80470a9e106c32191f714ba4f7c389944b28a206ea023d27106fe052429993df008d03ee62780072222323c1688c9881ef001c08140e581b639340eb8fb8817b0d8438d8072815b02dc130409d8ca613fa047d0d30059016611e801e8097012c1238249196d012e647824b1eb900b60258e35005a0b64056404b800e3d0a016c08f00b2005c0038f430b72012c71a802d04b2299491187db24e640bc1e2809c811f01642ed8fa70096007c13f86991a4a0a8471a4059809601640038f430cbe09dc7b782d11c690166003804b01ee096491187db205e38d402c801f017a0394047903e81cb001c3209187061502f60038e3501ca3d0a047c0071e86012c16c85c31f51012e05e804b000e023c2a480fb0b62049c1bc40fb817a012c07bc05902d502f6047800700ea3d0c7d482d91c69023e025808e815b01447d4404b817a012c71a8059000e3d0c05687d3007611d412984a704ea03961688f6e815b3d0c71a80ad04c102f671a801d003e001c7a1823b017a012a070c89318e225da05ec0ab005e25da055c9b104f215240138291000629b2025c0071a4a38d413f801f1e8608ec02580ab017a00bc2cb85db00a23ea42a28534817b02ac71a801f1e8608ec6928059017a043465140bd803a02ae0258e351e8600c46928f93015600bc9b68aae8157007c11d827f00b202ac0fb87350e8249ac7428253041a328c0708888809738d400f8f43047600c4692827f1f26190402580bd015607dc39a87390e821d449358e8504a6328c070829e817b3e4c00f8e3500623d0c11d8641009602f400f8e3500623d0c11d864100960074066c05128c902f67a18e350062)))) (q (q (ReplayFast.packedGroup 6 0xe3414881db02a2260400e8001115a25e40218383255a1ba48c791c28033006401480128033011c36786cd0026000c06183c90c2a4ae40438069256e167453080a48027011c517801305220a5413481db07f60c3c308827501561d7401240138026011c517863301ce0064012c01d097a0232009c047145e2e148048035004a004c5f686c70de604ba009c035011e0c3c0238b85145e009402c8013050e029c055c01d097a064c021408f808e2e145178035004a01640099015020a023c04fc2770c39023e5f686eb06c2184202cc57f04d21ff4655808f02120d3201ac047170a00d42bf800300d20c3c25e867d014900d601a801385660ad40099264808f02bc2b48059008e1b4c2af809f0a96099418780f0808f000c0348059015e0a4414a826903b60fec0b780ab12e624a4021939b008d027e00e8059015e46240018001013e009494b87fd04822d5409080bf0bde30ba04fc01d015e0904046c09f02b5016600180af00b201a4046831918c605bc09087b5016d02360018069018602340579189016207c43da80ab13020724370896f12fe027c3a140b1800602bc02c80b101d60fec05bc1db151613a2058c003018602340578059231202c4148828f0b7e157c06983a3015626044b980b70dc219c44b782b3056a1b0c849897c816f007405b40b1803a198c0578059016202ac05bc97312de0aa404f8c7e81630aec14584c2815f000c67340ad86360cb400e857b0b2e027c64840ab803a0902013c0271eb50066004884700320762018c431006100f65068429086200f2002c00502cd02a6002816a8133001404c409f800a038204bc005110101060028040801f003c063408b800a022a04ac00f013d01160028044812700141774091801e0772047c00f02e9023600281108113003c2ae4085801e15f2040c005058901f600288ba80f7003c0e24079800a064203ac00f12e901c60078bd880df001460e406d800a21f2034c00509f5019e00788b080c700142914061800a380202fc00511490176002903e80a7003c42d404f800a464a021c005112500fe0078538807b001445f403b800a22aa018c0051129005600288a0801f0054002c0070009003670c82e31e950016002803b001e1892002c00d006200140564031806207cc002826f00e200fa018c031007a00fe0028711001e02fc01d403d800a095a018c005048100a60018b60804f393416b8dc88043001457f401780062602006c0f5000b001c002801d02be0202002c005001a02a49e58d0f077a1684167895f2382086a006c01d01620034002815f000e038c9388df51c060da416d8d4a801b001c006801d23ae0d4c07680ef017200ec002815f01c649c46fc8843022601bc698400da3d60014007862b1a1d002e001800b000e344a005cce1004e005c1bf854f001618ac006400b802e33842a3837f006200840058d41000e344c12181f70e6a1bec2a7803b002a00fc35586a10d2e16cc69f820702ee00a467885c70aba033c033801e8053350400b837f012e0fd40148d2f005e013c1ca4029805200f2010c01706fe0144010403f800e00fc0298ce11a26009c6898ce105a20afc68e8d0b00861ab4328865b0eee042443680e70672175c1d14053807e338400b837f003e006c02886691a860b64689403f803e09fc00b8ce10a8e0dfc018803f1a5e014c11281f70e6a1d049358cf1000234bc00b837f075a44a40174053802e0dfc0008597005d00fe01f833d002e0dfc00085970fa900fe00b8ce10a8e0dfc018822503ee1cd43988001000a07fc3958473090211e40038d1325f200fc12c87d500aa464c021c2d7199900fe69e801706fe014446f8d4305d603048f78ccd200e342a01cc1070d3d009e16c8d4280431f540264017802e33846a1808f05c6333200bd2151a49000e01c8027001e005400385b90b6e16c4878801700be178c2f2805107ca0074366822f007e053409385650006137c43c859b27e60c1c23890db04ee010c08d8bd326aa008489581a108c5010e24e8b571155005e01c801700864fca00bc01700ba1bd401390f1005e00042dc937f00c25094831805280c3001c007938480bb001c0078017270a005c37a803901a2009c878802f000204b409983bc80a749e41de4039809a43c401c8007004e30bc0668ca0809b000400f4039a2a6009c00f8001007200ba013c00f000e009c9ef90f1045e4bcc0804027804e007402f937f008714b40cd403d87e211fc0794027804e017c04440278b96005c00385490bca0f94062859f09be01b480490f1045d008e01e80271c26008c02f8df31c1e43c400e80011c120edc62240238046009c7098549008616f420886f30306383a021c023004e384c2a48007001613fc329930e8047009c70985b900461a5c35080750832256a011c015000e010c0268023059e3842011c5a10b72009c70984b507fe15f42b285631c16008c704912102f5008e0138e130b72002c62283ad004501360138e130b72002c2a480070d4e1a742428df3008a000487880fe8087001c7f48e0f1c1a1ac41ed8e10807b00146f940279c1e008c1dd83b5188a454c7044023800237ca00dc02f00010016002803b0036032c8e082e88037001421980050076032c00093f320b6057c5ba91210035001601d800501ea121c00780010122454c03d93df2896) (ReplayFast.packedGroup 5 0x5c00280190026000400d857902ee10a432f872b0d3207fc2108fcf0142407423c84811522048a012c0250062007a012c025000e42cc01387e08007000c04c402f80060102016c003152500ae00180608053000c01e40278006152400291e100fe122407b401784c225ac00b4025a1e2243a011c007004600743758095002a1aca011c0c3010e004c041801d8ca200240338232802b001c167400d800e0242005c00d000646d400a800d00160024001801d003e02043af9004803b00340058003000e3d7c00e801f00fa182c02e401d80160024001800701ae175c8c490d91fba469c14984470e2609dc1e88bd31e75005600181bf001a46d400480150bae035c00382932202027a00ac003001602a2006c005002a1bcc0068025000e01ac878852504b60904009830f1851005624486f3001a002400180070ada06fc012809100d60ea2006c00300ed002e014800b002a001400e80350006008c87880070066029400680d880474bb421b805e802b001400590f10012001c01386f30912021c015843700f2022c03680b3002a074405e80730c6601ac161813f0a92008c19c82ad00a500ae0438003000e283401b871d01660744161802308aa0a0a013c00b0006001c21492ed006d002e001800b13e900760048003000e1bcc24481f114b606fc8318025012201ac04d805a801710c401d40098012000c1d540098012001c00e80470a9e00aa004c003000e0024890801f00020dec028802f27be1a6412c80a88013002400e80070016010c8a9802d06f62cac1f5802680870134004800706f6014487882268013002400e403580060612019c007005e22b402b804e804b000c04e401d8006001c7f080330d5a2d82006c3b50019001600180050002000c31290f1005a0e0403090f1003a00d40018025060250340cc856501460a4407482790439009687880030c4a0074003802f03fe02d432f85a304c2012404982a6803b00d400180070b2e00740128625009602b201ac003006a000c0218004808f00cc1538009801245a2021c0470ca6198c021800309fd011e00382590002010c001862521e206fc017802d27be170c1c080610cbe436404f40438006001c2dd85b3000a004c021808904b1010e001800500021894878802d0702004c2d980c30ae6161c04285bf0006283450594290f8d00fe2eb93fc802b025c1888014806b004c00240258006001200cc00300c5004e0018063000e006400980470ca2196c26283c70ba201c40144019803a004c02386cf0bea00642b4829503b60094346803f02de154c11c8000804b004c90a80030032462402382850d9e0a540ea81cf0b0a)) (q (ReplayFast.packedGroup 2 0x361538365005100063778007002a14440e781cd21e200248778001003a008c043827b008a003c20791a7001a28bc2af852113620d6c12b801105ba0d94014802b003d004636990f1245e4ff403d8011005e2632000c6ef002a14440e78009000215240164001800e09844b58017004a43c4003826112d6) (q (ReplayFast.packedGroup 1 0x8403780090d5a00740c58065000605fa004c00121de01bc01c86ef000e005428881cf039a43c400485bb001a149402a8713081e01d401f91a71055) (ReplayFast.packedGroup 0 0x2800b21de001c87880150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32960 : (runProg 6 (evenMask 217) (s32960,get4 s32960 0) p32960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32960 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5729 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R Z6650 u104 104),Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z4740 u32 32) u76 76) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1130,Z5853,Z1130,Z1130⟩,⟨(R u108 Z2224 108),Z6808,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),Z7352,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,Z6118,Z1387,Z1387⟩,⟨Z2454,(R (R Z6952 u88 88) u104 104),Z2454,Z2454⟩,⟨Z3321,(R (R Z7551 u88 88) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z689,(R (R Z5265 u32 32) u96 96),Z689,Z689⟩,⟨(R u38 Z1723 38),Z6402,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2671,(R Z7094 u88 88),Z2671,Z2671⟩,⟨Z3671,Z7708,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4326 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,(R (R Z5747 u32 32) u96 96),Z967,Z967⟩,⟨Z2038,Z6720,Z2038,Z2038⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7235 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4827 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1204 u22 22) u32 32),Z5931,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2327,Z6839,Z2327,Z2327⟩,⟨(R u118 Z3214 118),Z7411,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z472,(R Z5032 u76 76),Z472,Z472⟩,⟨Z1429,Z6167,Z1429,Z1429⟩,⟨(R u113 Z2527 113),Z6992,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,(R Z7590 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z710,Z5305,Z710,Z710⟩,⟨(R Z1813 u100 100),Z6459,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7115,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3707,Z7745,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4530 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,(R (R Z5773 u100 100) u106 106),Z984,Z984⟩,⟨Z2104,(R Z6748 u82 82),Z2104,Z2104⟩,⟨Z3071,(R Z7262 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),(R Z4863 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1291 26),(R Z6002 u104 104),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2355,Z6882,Z2355,Z2355⟩,⟨(R u63 Z3242 63),(R Z7501 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5145 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R Z6218 u82 82),Z1492,Z1492⟩,⟨(R u49 Z2545 49),(R Z7019 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,Z7644,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5604 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1873 38),Z6531,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),(R Z7138 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3762,(R Z7797 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4562 u100 100) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5824,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2145,Z6776,Z2145,Z2145⟩,⟨(R u108 Z3113 108),(R Z7310 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z365,Z4896,Z365,Z365⟩,⟨(R u26 Z1307 26),Z6071,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2390,(R (R Z6910 u82 82) u104 104),Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R Z7523 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5183,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6326,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2622 113),(R Z7052 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3593,Z7674,Z3593,Z3593⟩⟩,⟨⟨Z758,(R (R Z5662 u32 32) u96 96),Z758,Z758⟩,⟨(R u38 Z1931 38),Z6591,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2883 u54 54),(R Z7178 u82 82),(R Z2883 u54 54),(R Z2883 u54 54)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4022 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R (R (R Z5733 u32 32) u96 96) u106 106),Z940,Z940⟩,⟨(R Z2024 u104 104),Z6670,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2977,(R Z7217 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z200 1),(R Z4749 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,Z5859,Z1168,Z1168⟩,⟨(R u108 Z2274 108),Z6817,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3177,Z7358,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z6130,Z1392,Z1392⟩,⟨Z2478,Z6959,Z2478,Z2478⟩,⟨Z3351,(R Z7563 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z693,(R (R Z5270 u100 100) u106 106),Z693,Z693⟩,⟨(R (R Z1761 u100 100) u102 102),Z6414,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2684,Z7098,Z2684,Z2684⟩,⟨Z3682,(R Z7717 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4428 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,(R (R Z5751 u32 32) u96 96),Z972,Z972⟩,⟨(R u38 Z2042 38),Z6728,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z3025 63),(R (R Z7241 u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4839 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u26 Z1236 26),Z5955,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2338,Z6845,Z2338,Z2338⟩,⟨Z3219,(R Z7437 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5062 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6179 u82 82) u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),Z6997,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z7611,Z3456,Z3456⟩⟩,⟨⟨Z715,(R (R Z5443 u32 32) u96 96),Z715,Z715⟩,⟨Z1819,Z6478,Z1819,Z1819⟩,⟨(R u113 Z2743 113),Z7120,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3716,(R Z7753 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4537 u32 32) u96 96),Z88,Z88⟩,⟨Z988,(R Z5778 u100 100),Z988,Z988⟩,⟨Z2109,(R Z6753 u82 82),Z2109,Z2109⟩,⟨(R Z3095 u44 44),(R Z7269 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),Z4877,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1295 26),Z6030,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u38 Z2359 38),Z6890,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3250 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5151 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R Z6230 u82 82),Z1496,Z1496⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z7038 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3519,Z7649,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5610 u100 100) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,Z6539,Z1911,Z1911⟩,⟨(R u127 Z2837 127),(R Z7154 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3774,Z7812,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z158,Z4634,Z158,Z158⟩,⟨(R u86 Z1051 86),Z5828,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2155,Z6790,Z2155,Z2155⟩,⟨(R u108 Z3117 108),(R Z7317 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z375,(R (R Z4911 u76 76) u100 100),Z375,Z375⟩,⟨Z1343,Z6086,Z1343,Z1343⟩,⟨(R Z2398 u102 102),Z6920,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3272 63),(R Z7528 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5211 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6354 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z7067,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,Z7686,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z763 15),(R Z5689 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1939 38),(R Z6603 u104 104),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2912,(R Z7189 u82 82),Z2912,Z2912⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4094 u76 76) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,(R (R (R Z5737 u32 32) u96 96) u106 106),Z950,Z950⟩,⟨Z2029,Z6698,Z2029,Z2029⟩,⟨Z2986,(R Z7223 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z221 65),Z4769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),Z5879,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),Z6826,(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,⟨(R Z3201 u54 54),(R Z7363 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1397 26),(R Z6142 u104 104),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2504 u104 104),Z6974,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3393,Z7569,Z3393,Z3393⟩⟩,⟨⟨Z697,(R Z5276 u100 100),Z697,Z697⟩,⟨Z1786,Z6434,Z1786,Z1786⟩,⟨Z2695,Z7106,Z2695,Z2695⟩,⟨Z3690,Z7733,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R Z5763 u100 100),Z976,Z976⟩,⟨(R u38 Z2046 38),Z6736,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3050 127),(R Z7248 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4853 u32 32) u96 96),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1280,(R Z5963 u82 82),Z1280,Z1280⟩,⟨Z2345,Z6855,Z2345,Z2345⟩,⟨(R u118 Z3223 118),Z7450,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5070,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1452,(R Z6194 u82 82),Z1452,Z1452⟩,⟨(R u113 Z2535 113),Z7006,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,Z7622,Z3463,Z3463⟩⟩,⟨⟨Z719,(R (R Z5460 u32 32) u96 96),Z719,Z719⟩,⟨Z1825,Z6495,Z1825,Z1825⟩,⟨(R u118 (R u86 Z2783 86) 118),Z7127,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3735,Z7763,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4541 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,(R Z5782 u100 100),Z1005,Z1005⟩,⟨(R Z2130 u106 106),(R Z6761 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u108 Z3100 108),(R (R Z7277 u82 82) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4886 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1299 26),(R Z6046 u88 88),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u38 Z2363 38),Z6900,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3256 127),(R Z7512 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z587 u44 44),Z5166,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1506 26),(R Z6267 u104 104),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7042 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3547,Z7659,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z745 79),Z5631,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1919 u102 102),Z6555,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),Z7160,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3800,(R Z7829 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z162,(R Z4666 u106 106),Z162,Z162⟩,⟨(R u86 Z1058 86),Z5832,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2162 u44 44),(R Z6796 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3128 63),Z7333,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4927 u76 76) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1366,Z6098,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6925 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7536 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5243,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6367 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z7082 u88 88),Z2645,Z2645⟩,⟨Z3641,Z7693,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u38 Z1948 38) u54 54),Z6619,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u49 Z2932 49),(R Z7201 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4209 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R (R Z5743 u32 32) u96 96),Z961,Z961⟩,⟨(R u38 Z2034 38),Z6713,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3013 u90 90),(R Z7228 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4777 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1189,Z5903,Z1189,Z1189⟩,⟨Z2300,(R Z6832 u104 104),Z2300,Z2300⟩,⟨Z3209,Z7373,Z3209,Z3209⟩⟩,⟨⟨Z459,(R (R Z5015 u76 76) u100 100),Z459,Z459⟩,⟨(R u26 Z1408 26),Z6155,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2514 49),Z6981,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R Z7581 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z706,(R Z5294 u106 106),Z706,Z706⟩,⟨Z1791,Z6450,Z1791,Z1791⟩,⟨(R Z2699 u100 100),Z7110,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3701,Z7740,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4522 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,(R (R Z5769 u100 100) u106 106),Z980,Z980⟩,⟨Z2050,Z6742,Z2050,Z2050⟩,⟨(R u127 Z3061 127),(R Z7253 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4857 u32 32) u96 96),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1286 u90 90),Z5990,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2351,(R Z6868 u104 104),Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R Z7490 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1480,(R Z6203 u82 82),Z1480,Z1480⟩,⟨(R u113 Z2540 113),Z7013,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,Z7635,Z3491,Z3491⟩⟩,⟨⟨Z723,Z5486,Z723,Z723⟩,⟨Z1834,Z6511,Z1834,Z1834⟩,⟨(R u118 (R u86 Z2794 86) 118),Z7131,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3758,(R Z7778 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4546 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5819 u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2141,Z6768,Z2141,Z2141⟩,⟨Z3108,(R Z7291 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z349,Z4892,Z349,Z349⟩,⟨(R u26 Z1303 26),Z6058,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u38 Z2368 38),(R Z6905 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3261 127),(R Z7518 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z5174 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u86 Z1534 86),Z6302,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2598 49),(R (R Z7046 u82 82) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3575,(R Z7667 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5655 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1925 38),Z6567,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2855,Z7171,Z2855,Z2855⟩,⟨Z3830,Z7841,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z173,Z4710,Z173,Z173⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5840 u106 106),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u108 Z2217 108),(R Z6802 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3153 127),Z7342,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4934 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1375,Z6106,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6947 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z7545 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5260 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6387 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2666,(R Z7087 u88 88),Z2666,Z2666⟩,⟨Z3651,Z7701,Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5716 u32 32) u96 96) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,(R Z6638 u104 104),Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4006 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R (R Z5730 u32 32) u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2016,(R Z6651 u104 104),Z2016,Z2016⟩,⟨(R u113 Z2958 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4744 u76 76) u106 106),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1135,Z5854,Z1135,Z1135⟩,⟨(R u108 Z2225 108),Z6809,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3165 127),Z7354,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4986 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,Z6122,Z1388,Z1388⟩,⟨(R Z2475 u44 44),(R Z6953 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3324,(R Z7553 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z690,(R (R Z5266 u32 32) u96 96),Z690,Z690⟩,⟨Z1736,Z6406,Z1736,Z1736⟩,⟨Z2678,Z7095,Z2678,Z2678⟩,⟨Z3672,Z7711,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4328 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R Z5748 u32 32) u96 96),Z969,Z969⟩,⟨Z2039,Z6721,Z2039,Z2039⟩,⟨Z3018,(R Z7237 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z244,(R Z4828 u100 100),Z244,Z244⟩,⟨(R Z1205 u22 22),Z5943,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2329,(R Z6841 u104 104),Z2329,Z2329⟩,⟨Z3215,Z7412,Z3215,Z3215⟩⟩,⟨⟨(R u26 Z473 26),(R Z5044 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6170 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2528 113),Z6993,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,Z7596,Z3452,Z3452⟩⟩,⟨⟨Z712,Z5307,Z712,Z712⟩,⟨(R Z1814 u100 100),Z6462,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7117,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3708,(R Z7748 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4532 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z985,(R Z5774 u100 100),Z985,Z985⟩,⟨Z2105,(R (R Z6750 u82 82) u88 88),Z2105,Z2105⟩,⟨Z3086,(R Z7264 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z309 15),(R Z4864 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1292 26),(R Z6003 u104 104),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u38 Z2356 38),(R Z6884 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3247 63),(R Z7502 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5146 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R Z6219 u82 82),Z1493,Z1493⟩,⟨(R u49 Z2549 49),(R Z7021 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,(R Z7645 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5605 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1879 38),Z6534,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2815 63),Z7142,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3763,(R Z7799 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,(R Z4570 u100 100),Z141,Z141⟩,⟨Z1023,Z5825,Z1023,Z1023⟩,⟨Z2146,Z6783,Z2146,Z2146⟩,⟨(R u108 Z3114 108),(R Z7312 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z366,Z4898,Z366,Z366⟩,⟨(R u26 Z1308 26),(R Z6074 u104 104),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6913 u82 82),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),(R (R Z7524 u88 88) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5186,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6335,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z7057,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3595,Z7675,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5665 u100 100) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1933 38),Z6598,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u118 Z2886 118),(R Z7180 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R (R (R Z5734 u32 32) u96 96) u106 106),Z941,Z941⟩,⟨(R Z2025 u104 104),Z6671,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u26 Z2978 26),(R Z7218 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4757 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,Z5863,Z1171,Z1171⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z6819,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R Z3198 u54 54),Z7359,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5005 u32 32) u76 76) u96 96) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z6131,Z1393,Z1393⟩,⟨(R Z2479 u44 44),(R Z6964 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3352,(R Z7565 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z694,(R Z5272 u100 100),Z694,Z694⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6422 u104 104),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2688,(R Z7100 u104 104),Z2688,Z2688⟩,⟨Z3683,Z7719,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4442 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R (R Z5752 u32 32) u96 96),Z973,Z973⟩,⟨(R u38 Z2043 38),Z6730,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3037 63),(R Z7244 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u38 Z265 38),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1273,Z5958,Z1273,Z1273⟩,⟨Z2342,Z6847,Z2342,Z2342⟩,⟨(R u118 Z3220 118),Z7443,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5063 u100 100),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6182 u82 82),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2532 113),Z6998,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R Z7614 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z716,(R (R (R Z5454 u32 32) u96 96) u100 100),Z716,Z716⟩,⟨Z1821,Z6482,Z1821,Z1821⟩,⟨(R u113 Z2744 113),(R Z7121 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3718,Z7755,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4538 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,(R Z5779 u100 100),Z989,Z989⟩,⟨Z2121,(R Z6754 u82 82),Z2121,Z2121⟩,⟨(R Z3096 u44 44),(R Z7271 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),Z4879,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1296 26),Z6031,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2360,Z6891,Z2360,Z2360⟩,⟨(R u127 Z3252 127),(R Z7508 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5152 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,(R Z6231 u82 82),Z1497,Z1497⟩,⟨(R u113 Z2569 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,Z7651,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z742 79),(R Z5612 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,(R Z6542 u104 104),Z1912,Z1912⟩,⟨(R u127 Z2840 127),(R Z7155 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3793,(R Z7819 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z159,Z4636,Z159,Z159⟩,⟨(R u86 Z1052 86),Z5829,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2156,(R Z6793 u88 88),Z2156,Z2156⟩,⟨Z3119,Z7320,Z3119,Z3119⟩⟩,⟨⟨Z377,(R Z4924 u76 76),Z377,Z377⟩,⟨Z1355,Z6087,Z1355,Z1355⟩,⟨(R (R Z2399 u102 102) u106 106),Z6922,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),(R Z7530 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5212 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6362 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z7069,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,Z7688,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5709 u32 32) u96 96) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1942 38),Z6607,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2920 49),(R Z7190 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4146 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,(R (R Z5739 u32 32) u96 96),Z951,Z951⟩,⟨(R u38 Z2031 38),Z6699,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2992,(R Z7224 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4773 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),Z5883,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6828,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R Z3202 u54 54),Z7366,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1398 26),(R Z6143 u104 104),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2509 49),(R Z6975 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z7571 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z702,Z5288,Z702,Z702⟩,⟨Z1787,Z6438,Z1787,Z1787⟩,⟨(R Z2696 u100 100),Z7107,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3691,(R Z7734 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,(R Z5764 u100 100),Z977,Z977⟩,⟨Z2047,Z6737,Z2047,Z2047⟩,⟨(R u127 Z3051 127),(R Z7249 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4854 u32 32) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1282 u90 90),(R Z5974 u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,(R Z6856 u104 104),Z2347,Z2347⟩,⟨Z3226,(R Z7454 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z5071,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1470,(R Z6195 u82 82),Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z7009 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,Z7629,Z3465,Z3465⟩⟩,⟨⟨Z720,(R (R Z5461 u32 32) u96 96),Z720,Z720⟩,⟨Z1828,Z6503,Z1828,Z1828⟩,⟨(R u118 (R u86 Z2788 86) 118),Z7128,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3738,Z7765,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4542 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,(R Z5783 u100 100),Z1006,Z1006⟩,⟨(R Z2131 u106 106),(R Z6763 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3105 108),(R Z7279 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4888 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1300 26),(R Z6047 u88 88),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2364,(R Z6901 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z7513 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z588 u44 44),Z5168,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 Z1507 26),Z6279,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2575 113),(R Z7043 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3550,(R Z7660 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z747 79),(R Z5634 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),Z6558,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z7162,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3823,(R Z7831 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z164,Z4678,Z164,Z164⟩,⟨Z1075,Z5834,Z1075,Z1075⟩,⟨Z2189,(R Z6797 u88 88),Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z7334,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4930 u76 76) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1369,Z6099,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6929,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7538 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5247 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6374 u88 88) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R Z7083 u88 88),Z2647,Z2647⟩,⟨Z3642,Z7694,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5713 u32 32) u96 96) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u38 Z1949 38) u54 54),Z6626,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u113 Z2940 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4210 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z964,(R (R Z5744 u32 32) u96 96),Z964,Z964⟩,⟨Z2035,(R Z6714 u82 82),Z2035,Z2035⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7229 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4780,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,Z5907,Z1192,Z1192⟩,⟨Z2318,Z6835,Z2318,Z2318⟩,⟨(R u118 Z3211 118),Z7374,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z460,(R (R Z5016 u76 76) u100 100),Z460,Z460⟩,⟨(R u26 Z1409 26),Z6158,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2524 49),Z6982,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3436,Z7584,Z3436,Z3436⟩⟩,⟨⟨Z707,(R Z5297 u106 106),Z707,Z707⟩,⟨Z1808,Z6454,Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R Z7111 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3703,(R Z7741 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4524 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z981,(R (R Z5770 u100 100) u106 106),Z981,Z981⟩,⟨Z2055,Z6744,Z2055,Z2055⟩,⟨(R u127 Z3062 127),(R Z7254 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4858 u32 32) u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1287,Z5991,Z1287,Z1287⟩,⟨Z2352,Z6870,Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R Z7491 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5140 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1483,(R (R Z6206 u82 82) u104 104),Z1483,Z1483⟩,⟨Z2541,Z7015,Z2541,Z2541⟩,⟨Z3493,(R Z7636 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1837,Z6519,Z1837,Z1837⟩,⟨(R u118 (R u86 Z2797 86) 118),Z7133,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3759,(R Z7779 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4548 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5820 u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2142,Z6769,Z2142,Z2142⟩,⟨(R u108 Z3109 108),Z7297,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z353,Z4893,Z353,Z353⟩,⟨(R u26 Z1304 26),Z6062,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2377,(R Z6906 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R Z7519 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,(R Z5175 u106 106),Z618,Z618⟩,⟨(R u86 Z1535 86),Z6310,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2609 49),(R Z7047 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3578,(R Z7669 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5656 u32 32) u96 96) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1926 38),(R Z6574 u104 104),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2859,(R (R Z7174 u82 82) u88 88),Z2859,Z2859⟩,⟨Z3831,Z7850,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z179,Z4718,Z179,Z179⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5843 u106 106),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u108 Z2218 108),(R Z6803 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3154 127),Z7344,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4935 u76 76),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1376,Z6107,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6948 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R (R Z7546 u88 88) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z669,(R (R (R Z5261 u32 32) u96 96) u106 106),Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6390 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2667,(R (R Z7088 u88 88) u104 104),Z2667,Z2667⟩,⟨Z3654,Z7702,Z3654,Z3654⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5725 u32 32) u96 96) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1999,(R Z6639 u104 104),Z1999,Z1999⟩,⟨(R u113 Z2952 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4007 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R Z5731 u32 32) u96 96),Z917,Z917⟩,⟨Z2019,Z6659,Z2019,Z2019⟩,⟨Z2961,(R Z7215 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4745 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1155,Z5855,Z1155,Z1155⟩,⟨Z2231,(R Z6811 u104 104),Z2231,Z2231⟩,⟨(R u127 Z3166 127),(R Z7355 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z6126,Z1389,Z1389⟩,⟨(R Z2476 u44 44),(R Z6955 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3328,(R Z7556 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z691,(R (R Z5267 u32 32) u96 96),Z691,Z691⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6410,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2680,Z7096,Z2680,Z2680⟩,⟨Z3675,(R Z7714 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,Z4354,Z35,Z35⟩,⟨Z970,(R (R Z5749 u32 32) u96 96),Z970,Z970⟩,⟨Z2040,Z6722,Z2040,Z2040⟩,⟨(R u63 Z3023 63),(R Z7238 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z247,Z4836,Z247,Z247⟩,⟨(R (R Z1208 u22 22) u32 32),Z5951,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2330,Z6842,Z2330,Z2330⟩,⟨(R u118 Z3217 118),Z7422,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u26 Z475 26),(R Z5047 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6174 u82 82),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),(R Z6994 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3454,(R Z7598 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z713,Z5309,Z713,Z713⟩,⟨(R Z1815 u100 100),(R Z6466 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2738 113),Z7118,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3710,(R Z7750 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4534 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z986,(R Z5775 u100 100),Z986,Z986⟩,⟨Z2107,(R Z6751 u82 82),Z2107,Z2107⟩,⟨(R Z3092 u44 44),(R (R Z7265 u82 82) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4865 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1293 26),Z6019,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u38 Z2357 38),(R Z6887 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),(R Z7503 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5147 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z6222 u82 82),Z1494,Z1494⟩,⟨(R u49 Z2550 49),Z7026,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3506,Z7646,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5606 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1880 38),Z6535,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2826 63),Z7144,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3764,(R Z7800 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z146,(R Z4574 u100 100),Z146,Z146⟩,⟨(R Z1046 u22 22),Z5826,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2153,Z6784,Z2153,Z2153⟩,⟨Z3115,(R (R Z7313 u88 88) u104 104),Z3115,Z3115⟩⟩,⟨⟨Z369,(R Z4904 u76 76),Z369,Z369⟩,⟨(R u26 Z1312 26),(R Z6075 u104 104),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6914 u82 82),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),(R Z7525 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5189,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6346,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z7058,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3613,Z7677,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z760 15),(R Z5671 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1935 38),Z6599,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u118 Z2896 118),(R (R Z7181 u82 82) u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,(R (R (R Z5735 u32 32) u96 96) u106 106),Z948,Z948⟩,⟨(R Z2027 u104 104),Z6690,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u26 Z2981 26),(R Z7219 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4761 u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1174,Z5866,Z1174,Z1174⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),Z6820,(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,⟨(R Z3199 u54 54),Z7361,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z6135,Z1394,Z1394⟩,⟨(R u108 Z2492 108),Z6970,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3357,Z7567,Z3357,Z3357⟩⟩,⟨⟨Z695,(R Z5273 u100 100),Z695,Z695⟩,⟨Z1765,(R Z6423 u104 104),Z1765,Z1765⟩,⟨Z2691,Z7101,Z2691,Z2691⟩,⟨Z3684,Z7727,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4470 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R (R Z5761 u100 100) u106 106),Z974,Z974⟩,⟨(R u38 Z2044 38),(R Z6731 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3045 127),(R Z7245 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4851 u32 32) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1274,Z5959,Z1274,Z1274⟩,⟨Z2343,(R Z6849 u104 104),Z2343,Z2343⟩,⟨(R u118 Z3221 118),Z7444,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z5066 u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6186 u82 82),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z7000,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R Z7615 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z717,(R (R (R Z5457 u32 32) u96 96) u106 106),Z717,Z717⟩,⟨Z1822,Z6483,Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z7124,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,Z7756,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4539 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z990,(R Z5780 u100 100),Z990,Z990⟩,⟨Z2125,(R Z6755 u82 82),Z2125,Z2125⟩,⟨(R Z3097 u44 44),(R (R Z7274 u82 82) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4883 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1297 26),(R Z6034 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2361,(R Z6894 u104 104),Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R Z7509 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z579,(R Z5154 u100 100),Z579,Z579⟩,⟨Z1499,Z6242,Z1499,Z1499⟩,⟨(R u113 Z2570 113),(R Z7040 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3545,(R Z7653 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z743 79),(R Z5616 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,(R Z6543 u104 104),Z1913,Z1913⟩,⟨(R u127 Z2841 127),(R Z7157 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3794,(R Z7820 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z160,(R Z4658 u106 106),Z160,Z160⟩,⟨(R u86 Z1053 86),Z5830,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2157 u44 44),(R Z6794 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3124,Z7321,Z3124,Z3124⟩⟩,⟨⟨Z380,(R Z4925 u76 76),Z380,Z380⟩,⟨Z1356,Z6090,Z1356,Z1356⟩,⟨(R (R Z2400 u102 102) u106 106),Z6923,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3292 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5218,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6363 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z7072,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3637,Z7689,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z5710 u32 32) u96 96) u100 100) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u38 Z1945 38) u54 54),Z6614,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u49 Z2921 49),(R Z7191 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4148 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,(R (R Z5740 u32 32) u96 96),Z952,Z952⟩,⟨(R u38 Z2032 38),Z6706,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3002,(R Z7226 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z226 65),(R Z4774 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),(R Z5887 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),Z6829,(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,⟨(R Z3203 u54 54),Z7367,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,Z6146,Z1402,Z1402⟩,⟨(R u49 Z2510 49),Z6978,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,Z7574,Z3432,Z3432⟩⟩,⟨⟨Z703,Z5289,Z703,Z703⟩,⟨Z1788,Z6446,Z1788,Z1788⟩,⟨(R Z2697 u100 100),Z7108,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3697,Z7735,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4515 u32 32) u96 96) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z978,(R Z5765 u100 100),Z978,Z978⟩,⟨Z2048,Z6738,Z2048,Z2048⟩,⟨(R u127 Z3056 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z284,(R (R Z4855 u32 32) u96 96),Z284,Z284⟩,⟨(R Z1283 u90 90),Z5978,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2348,(R Z6865 u104 104),Z2348,Z2348⟩,⟨(R u63 Z3232 63),Z7458,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,(R (R Z5091 u32 32) u96 96),Z512,Z512⟩,⟨Z1471,(R Z6198 u82 82),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z7010,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,Z7631,Z3488,Z3488⟩⟩,⟨⟨Z721,(R (R Z5462 u32 32) u96 96),Z721,Z721⟩,⟨Z1830,(R Z6506 u104 104),Z1830,Z1830⟩,⟨(R u118 Z2790 118),Z7129,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3739,Z7767,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4543 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,(R Z5788 u100 100),Z1016,Z1016⟩,⟨(R Z2133 u106 106),(R Z6765 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3106,(R Z7282 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z344 79),Z4889,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1301 26),Z6050,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u38 Z2365 38),(R (R Z6903 u82 82) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3259 127),(R Z7514 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z589 u44 44),Z5169,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,Z6290,Z1510,Z1510⟩,⟨Z2594,(R Z7044 u82 82),Z2594,Z2594⟩,⟨Z3566,Z7663,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z748 79),Z5643,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),Z6559,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),Z7167,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3828,Z7837,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z165,Z4694,Z165,Z165⟩,⟨(R u86 Z1110 86),Z5836,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2212 u44 44),(R Z6798 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),(R Z7336 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4931 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1370,(R Z6102 u82 82),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6939 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),(R (R Z7539 u88 88) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5248 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6375 u88 88) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R Z7084 u88 88),Z2664,Z2664⟩,⟨Z3644,Z7696,Z3644,Z3644⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5714 u32 32) u96 96) u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1977,Z6627,Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4211 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z965,(R (R Z5745 u32 32) u96 96),Z965,Z965⟩,⟨Z2036,Z6718,Z2036,Z2036⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7231 u82 82) u104 104),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4781,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,Z5911,Z1201,Z1201⟩,⟨Z2319,Z6836,Z2319,Z2319⟩,⟨(R u118 Z3212 118),(R Z7380 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z5018 u76 76) u100 100),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1410 26),Z6159,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2525 113),(R Z6985 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,Z7585,Z3437,Z3437⟩⟩,⟨⟨Z708,Z5299,Z708,Z708⟩,⟨Z1809,Z6455,Z1809,Z1809⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7112,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3704,Z7742,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4526 u32 32) u96 96) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R (R Z5771 u100 100) u106 106),Z982,Z982⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z7256 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4860 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1289 26),Z5994,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u38 Z2353 38),Z6873,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3237 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R (R Z6207 u82 82) u104 104),Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R Z7016 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,Z7642,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5601 u32 32) u96 96) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1843 u44 44),Z6523,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7134,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3760,(R Z7781 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4550 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1020 u82 82),(R Z5822 u106 106),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2143,Z6770,Z2143,Z2143⟩,⟨(R u108 Z3111 108),(R Z7308 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z356,Z4894,Z356,Z356⟩,⟨(R u26 Z1305 26),Z6063,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2378,(R Z6907 u82 82),Z2378,Z2378⟩,⟨Z3264,(R Z7521 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z619 15),(R Z5177 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1536,Z6311,Z1536,Z1536⟩,⟨(R u49 Z2610 49),(R Z7049 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,(R Z7670 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5659 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1928 38),(R Z6575 u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2878,(R Z7176 u82 82),Z2878,Z2878⟩,Z3847⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4733 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5844 u106 106),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 Z2219 108),(R Z6805 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3162 127),(R Z7346 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,(R Z4936 u76 76),Z406,Z406⟩,⟨Z1381,Z6110,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6949 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R (R Z7548 u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z671,(R (R Z5262 u32 32) u96 96),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6398 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,(R Z7089 u88 88),Z2669,Z2669⟩,⟨Z3656,Z7704,Z3656,Z3656⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5727 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,(R Z6642 u104 104),Z2001,Z2001⟩,⟨(R u113 Z2953 113),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4008 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R (R (R Z5732 u32 32) u96 96) u106 106),Z922,Z922⟩,⟨Z2022,Z6663,Z2022,Z2022⟩,⟨Z2965,(R Z7216 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4746 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1167,Z5857,Z1167,Z1167⟩,⟨Z2241,Z6815,Z2241,Z2241⟩,⟨Z3175,Z7356,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,Z6127,Z1390,Z1390⟩,⟨(R Z2477 u44 44),(R Z6958 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3335,(R Z7561 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z692,(R Z5269 u100 100),Z692,Z692⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6411,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2682,Z7097,Z2682,Z2682⟩,⟨Z3680,(R Z7715 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4426 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R (R Z5750 u32 32) u96 96),Z971,Z971⟩,⟨(R u38 Z2041 38),(R Z6724 u104 104),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z3024 63),(R Z7240 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4838 u32 32) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1235,Z5954,Z1235,Z1235⟩,⟨Z2331,Z6844,Z2331,Z2331⟩,⟨(R u118 Z3218 118),Z7433,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u26 Z478 26),(R Z5048 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z6178 u82 82) u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2530 113),Z6995,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,Z7604,Z3455,Z3455⟩⟩,⟨⟨Z714,(R (R Z5432 u32 32) u96 96),Z714,Z714⟩,⟨Z1817,(R Z6467 u104 104),Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z7119,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3713,(R Z7751 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4536 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z987,(R Z5777 u100 100),Z987,Z987⟩,⟨Z2108,(R Z6752 u82 82),Z2108,Z2108⟩,⟨(R Z3094 u44 44),(R Z7268 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4876 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1294 26),Z6027,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2358,Z6889,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z7504 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5149 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R Z6223 u82 82),Z1495,Z1495⟩,⟨(R u49 Z2551 49),Z7031,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,Z7648,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5607 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1897,Z6538,Z1897,Z1897⟩,⟨(R u127 Z2834 127),Z7151,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3765,(R Z7802 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z152,(R Z4578 u100 100),Z152,Z152⟩,⟨(R Z1048 u22 22),Z5827,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2154,(R Z6786 u104 104),Z2154,Z2154⟩,⟨(R u108 Z3116 108),(R Z7316 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z372,(R (R (R Z4910 u32 32) u76 76) u96 96),Z372,Z372⟩,⟨(R u26 Z1314 26),Z6079,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2397 u106 106),(R Z6916 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3270 63),(R Z7527 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z643,Z5190,Z643,Z643⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z7062,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,Z7684,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z762 15),Z5686,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1937 38),(R Z6602 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7185 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z949,(R (R (R Z5736 u32 32) u96 96) u106 106),Z949,Z949⟩,⟨(R Z2028 u104 104),Z6691,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u26 Z2984 26),(R (R Z7220 u82 82) u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z213 1),Z4762,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),Z5875,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R Z6822 u104 104),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨Z3200,Z7362,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1396 26),Z6139,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u108 Z2493 108),Z6972,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3378,Z7568,Z3378,Z3378⟩⟩,⟨⟨Z696,(R Z5274 u100 100),Z696,Z696⟩,⟨Z1770,Z6426,Z1770,Z1770⟩,⟨(R Z2694 u100 100),Z7104,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3686,Z7729,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4472 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z975,(R Z5762 u100 100),Z975,Z975⟩,⟨(R u38 Z2045 38),Z6735,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3049 127),(R Z7247 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z275,(R (R (R Z4852 u32 32) u96 96) u106 106),Z275,Z275⟩,⟨Z1277,(R Z5962 u82 82),Z1277,Z1277⟩,⟨Z2344,Z6853,Z2344,Z2344⟩,⟨Z3222,(R Z7446 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z5069,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1447,(R Z6190 u82 82),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z7002 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R Z7617 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z718,(R (R Z5458 u32 32) u96 96),Z718,Z718⟩,⟨Z1824,Z6494,Z1824,Z1824⟩,⟨(R u118 Z2781 118),Z7125,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3733,Z7758,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4540 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,(R Z5781 u100 100),Z1004,Z1004⟩,⟨Z2128,(R (R Z6757 u82 82) u104 104),Z2128,Z2128⟩,⟨Z3099,(R (R Z7275 u82 82) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z340 79),(R Z4885 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1298 26),(R Z6035 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u38 Z2362 38),Z6895,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3254 127),(R Z7511 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z586,(R Z5155 u100 100),Z586,Z586⟩,⟨Z1500,Z6246,Z1500,Z1500⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7041 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3546,Z7657,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z744 79),Z5628,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1918 u102 102),Z6547,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z7159,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3799,(R Z7827 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z161,(R Z4660 u106 106),Z161,Z161⟩,⟨(R u86 Z1057 86),Z5831,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2159 u44 44),(R Z6795 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3127 63),Z7331,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z390,(R (R (R Z4926 u32 32) u76 76) u96 96),Z390,Z390⟩,⟨Z1364,Z6091,Z1364,Z1364⟩,⟨Z2401,Z6924,Z2401,Z2401⟩,⟨(R u127 Z3293 127),(R Z7535 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5236 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6366 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z7081,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3639,(R Z7690 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1946 38),Z6615,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u49 Z2927 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4174,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R (R Z5742 u32 32) u96 96),Z960,Z960⟩,⟨(R u38 Z2033 38),Z6707,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3012 u106 106),(R Z7227 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4776,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1188,Z5895,Z1188,Z1188⟩,⟨Z2295,Z6830,Z2295,Z2295⟩,⟨(R u118 Z3208 118),(R Z7370 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z455,(R (R (R Z5011 u32 32) u76 76) u96 96),Z455,Z455⟩,⟨Z1404,Z6147,Z1404,Z1404⟩,⟨(R u49 Z2511 49),Z6979,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3433,Z7577,Z3433,Z3433⟩⟩,⟨⟨Z704,Z5290,Z704,Z704⟩,⟨Z1789,Z6447,Z1789,Z1789⟩,⟨(R Z2698 u100 100),Z7109,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3699,Z7738,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R (R Z5768 u100 100) u106 106),Z979,Z979⟩,⟨Z2049,(R Z6741 u104 104),Z2049,Z2049⟩,⟨(R u127 Z3057 127),(R Z7251 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4856 u32 32) u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1285 u90 90),Z5982,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2350 38),(R Z6866 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3233 63),(R Z7489 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5127 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1479,(R Z6199 u82 82),Z1479,Z1479⟩,⟨(R u113 Z2538 113),Z7012,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,Z7633,Z3489,Z3489⟩⟩,⟨⟨Z722,(R (R Z5463 u32 32) u96 96),Z722,Z722⟩,⟨Z1831,(R Z6507 u104 104),Z1831,Z1831⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z7130 u104 104),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3756,(R Z7769 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4544 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5817 u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2134 u106 106),Z6767,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3107 108),(R Z7289 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z346 79),Z4890,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1302 26),Z6054,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u38 Z2366 38),(R Z6904 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3260 127),(R (R Z7515 u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z5173 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1519 26),Z6291,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2597 49),(R Z7045 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3572,Z7664,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5653 u32 32) u96 96) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,Z6566,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z7169,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3829,Z7839,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z167,Z4698,Z167,Z167⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5839 u106 106),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R Z2214 u44 44),(R (R Z6799 u88 88) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),Z7340,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4932 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1371,(R Z6103 u82 82),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6946 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u96 96),(R Z7542 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6378 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,(R Z7085 u88 88),Z2665,Z2665⟩,⟨Z3649,(R Z7698 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,(R Z6631 u104 104),Z1978,Z1978⟩,⟨(R u113 Z2946 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4212 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,(R (R Z5746 u32 32) u96 96),Z966,Z966⟩,⟨Z2037,Z6719,Z2037,Z2037⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7234 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4802 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5915,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2326,Z6838,Z2326,Z2326⟩,⟨Z3213,Z7387,Z3213,Z3213⟩⟩,⟨⟨(R u26 Z471 26),(R Z5030 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1414,Z6166,Z1414,Z1414⟩,⟨(R u113 Z2526 113),Z6991,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3445,Z7587,Z3445,Z3445⟩⟩,⟨⟨Z709,Z5303,Z709,Z709⟩,⟨(R Z1812 u100 100),Z6458,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7114,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3706,Z7744,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4528 u32 32) u96 96) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,(R (R Z5772 u100 100) u106 106),Z983,Z983⟩,⟨Z2084,Z6747,Z2084,Z2084⟩,⟨Z3068,(R (R Z7258 u82 82) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z300,(R (R Z4861 u100 100) u106 106),Z300,Z300⟩,⟨(R u26 Z1290 26),Z5995,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2354,Z6880,Z2354,Z2354⟩,⟨(R u63 Z3239 63),(R Z7500 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5144 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R Z6211 u82 82),Z1491,Z1491⟩,⟨(R u49 Z2544 49),(R Z7018 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,Z7643,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5602 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z6530,Z1871,Z1871⟩,⟨Z2806,Z7136,Z2806,Z2806⟩,⟨Z3761,Z7795,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4552 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1021 u88 88),Z5823,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2144,(R Z6772 u104 104),Z2144,Z2144⟩,⟨Z3112,(R Z7309 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z359,Z4895,Z359,Z359⟩,⟨(R u26 Z1306 26),Z6067,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2384,(R Z6909 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R Z7522 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z620 15),Z5180,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u86 Z1546 86),(R Z6322 u104 104),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),(R Z7050 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3589,(R Z7672 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5660 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1929 38),Z6587,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2880 u54 54),(R Z7177 u82 82),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4734 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,(R Z5847 u106 106),Z1129,Z1129⟩,⟨(R u108 Z2223 108),Z6806,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),Z7350,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1382,(R Z6114 u88 88),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6951 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z7549 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z688,(R (R Z5264 u32 32) u96 96),Z688,Z688⟩,⟨Z1712,(R Z6399 u88 88),Z1712,Z1712⟩,⟨Z2670,(R Z7091 u88 88),Z2670,Z2670⟩,⟨Z3665,(R Z7705 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5728 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,(R Z6643 u104 104),Z2002,Z2002⟩,⟨(R u113 Z2955 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32960 ok32960)
