import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 936852086518677524) (lf 57349)) (node (lf 10805813393) (lf 1135024766928781398) (lf 1044938474891575356) (lf 10805813393)) (node (lf 7181393995) (lf 963862685677174824) (lf 7181393995) (lf 7181393995)) (node (lf 7584211023) (lf 105014500917286) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 3195235) (lf 120958224842788) (lf 1138699)) (node (lf 12684976269) (lf 837748701971038224) (lf 120960373620818) (lf 12684976269)) (node (lf 8929206034056095482002) (lf 9150449851752004452406) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798484) (lf 1004411581708681284) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570207763) (lf 89619862126608) (lf 8560199068592405823526) (lf 5570207763)) (node (lf 11437260579116744491030) (lf 102259413696536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 139103053766813) (lf 138546787385416) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 1044950575089516626) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 927848737299611694) (lf 127557308317744) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 8855301932278463594524) (lf 16980091037) (lf 16980091037)) (node (lf 7449927719) (lf 105013292859412) (lf 7449927719) (lf 7449927719)) (node (lf 3187075) (lf 9002902897670079692812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3178821) (lf 8560181044298291658772) (lf 1335435)) (node (lf 1368103) (lf 819734300642705424) (lf 1044949475913433156) (lf 1368103)) (node (lf 182526178574348) (lf 819750796135940142) (lf 182526178574348) (lf 182526178574348)) (node (lf 1974385) (lf 1098983323579875366) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 3457393) (lf 1098986069003108388) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 927820694518611984) (lf 1099005867192123496) (lf 91277957943849737030778894)) (node (lf 16443482325) (lf 9150449853951027707962) (lf 16443482325) (lf 16443482325)) (node (lf 8121147447) (lf 1044942872669577284) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 113262784528408) (lf 7231925411090868355114) (lf 46731190542357)) (node (lf 1581225) (lf 136347495497752) (lf 1581225) (lf 1581225)) (node (lf 193522637217886) (lf 1080981565830070358) (lf 193522637217886) (lf 193522637217886)) (node (lf 141304224522429) (lf 1099005865245966440) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730843) (lf 100066497658934) (lf 990899682106966066) (lf 121508719730843)) (node (lf 11806492703664705503264) (lf 9298239962830412316700) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 66527500755017) (lf 114359142178836) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178773) (lf 1098999264753647628) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 120956212051988) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 7822122127965194256400) (lf 8560199086184591867974) (lf 6715398561535624495238)) (node (lf 8781650092566125297806) (lf 9298023799943902789678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140753663541456) (lf 111063492804656) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3154255887) (lf 3187075) (lf 13959528484) (lf 3154255887)) (node (lf 62125695639569) (lf 837755296490422296) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577650887) (lf 927847081589669952) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515496) (lf 120959567388742) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910023) (lf 878307490923020316) (lf 882803388063301680) (lf 1677910023)) (node (lf 102816351084699) (lf 6862945485923151052828) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 107764958093380) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 882782497342259212) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 927848738507571264) (lf 8560235103986494619698) (lf 270363)) (node (lf 125908377182341) (lf 8855256902879259574312) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915945) (lf 122606686879780) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 747678905225494548) (lf 3522847) (lf 3522847)))) (node (node (node (lf 891803995751956615) (lf 3473751) (lf 120957687906340) (lf 891803995751956615)) (node (lf 10920940892388331929636) (lf 6862972500923845558288) (lf 1098987168515063878) (lf 10920940892388331929636)) (node (lf 102158438020456222141603906) (lf 9150666020136072118318) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 114361155444786) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 13086818339) (lf 91266713255974) (lf 7600842263877932630150)) (node (lf 16308920467) (lf 1134999473395925016) (lf 16308920467) (lf 16308920467)) (node (lf 12765696389844702937114) (lf 981890278326222912) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249018089) (lf 1044946177043005514) (lf 17249018089) (lf 17249018089))) (node (node (lf 1946378251) (lf 92369916264488) (lf 107759387836464) (lf 1946378251)) (node (lf 12953559227) (lf 9297942725255005323292) (lf 12953559227) (lf 12953559227)) (node (lf 7852630117) (lf 882782499154460684) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 120955674689548) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 1135014321366990912) (lf 7748524327043827548220) (lf 1237135)) (node (lf 127008023109831) (lf 9298023796645367906344) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 13960208420) (lf 8255266891) (lf 8255266891)) (node (lf 3309867) (lf 120956211560468) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 7305793440084505690132) (lf 155659)) (node (lf 303139) (lf 1117012567442522202) (lf 7748524331441874059332) (lf 303139)) (node (lf 129207314800843) (lf 8855419032465845207080) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 882810541465698342) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033287691) (lf 3178857) (lf 114361826246692) (lf 5033287691)) (node (lf 12617859212) (lf 7600923328666862616592) (lf 127558114476136) (lf 12617859212)) (node (lf 64327135158293) (lf 1135007169977581622) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662549) (lf 114362363183167) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 1116999919636250640) (lf 1044949473900167206) (lf 12013707411)) (node (lf 12282388647) (lf 1135009369000722456) (lf 12282388647) (lf 12282388647)) (node (lf 1135028616763703452) (lf 963883576398102606) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732084797) (lf 1098993770618060882) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 33537319477269) (lf 1080971124630487086) (lf 115455969345584) (lf 33537319477269)) (node (lf 516155) (lf 85768350007324) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 105013292957716) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 8560199054298754662412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 990902978628632596) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 927820693310210064) (lf 8560235113882099269700) (lf 56628540203047)) (node (lf 12322848423038629232654) (lf 7084387489496965791790) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129722695729) (lf 882810541734133802) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9887580933094851559428) (lf 3178869) (lf 120959567183908) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 9298113855443775946768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443416725) (lf 1116994970222919738) (lf 16443416725) (lf 16443416725)) (node (lf 16712130791) (lf 1098986074036666436) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 10939531288) (lf 990899681570095146) (lf 10182981046450943836164)) (node (lf 136352328237224) (lf 1080980466318344216) (lf 136352328237224) (lf 136352328237224)) (node (lf 1585337444088922144) (lf 1117012562409160794) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445872513900345000124) (lf 134148204101727) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682637) (lf 1135014320695902262) (lf 7748524321546269409330) (lf 121506840682637)) (node (lf 565315) (lf 7084333443002902364200) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 120959098060820) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424537) (lf 747678904554389524) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3440975) (lf 1098959680724369428) (lf 1105927)) (node (lf 8486322024707295297670) (lf 9297861653864642740240) (lf 1044949476047650886) (lf 8486322024707295297670)) (node (lf 16107839694) (lf 1116988373153153070) (lf 16107839694) (lf 16107839694)) (node (lf 7986913395) (lf 115455096930352) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154239495) (lf 3416479) (lf 1098993765584617508) (lf 3154239495)) (node (lf 11216124826914795094032) (lf 1080949679992307736) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711868629) (lf 1080969471201968192) (lf 16711868629) (lf 16711868629)) (node (lf 1693423836756623464) (lf 108858899685446) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5838921751) (lf 1116999920441557020) (lf 882808885621522480) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 7895963154052764991516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 666609717040283660) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 120955674591244) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 981890282822516800) (lf 1098999267303784498) (lf 221199)) (node (lf 1026937276495052932) (lf 7822257249148155150376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803241) (lf 105015306240036) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260709) (lf 747678909252026388) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899151879) (lf 3391835) (lf 107756703318052) (lf 4899151879)) (node (lf 58827831894059) (lf 783705506442493968) (lf 114362766164042) (lf 58827831894059)) (node (lf 102158438020456222074355730) (lf 837769591081353270) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 1044940128856637490) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035244966473436872716) (lf 734172510832263184) (lf 7231970444888118886438) (lf 10035244966473436872716)) (node (lf 2007219) (lf 95662343831576) (lf 2007219) (lf 2007219)) (node (lf 138003542139083) (lf 1116998268757999680) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 1098989372571549770) (lf 2056315) (lf 2056315))) (node (node (lf 3959644171) (lf 1116985077504344104) (lf 945864778902454320) (lf 3959644171)) (node (lf 16980091067) (lf 8855256896282189807644) (lf 16980091067) (lf 16980091067)) (node (lf 7852564517) (lf 909832137485139980) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 936852085981806604) (lf 8658034753) (lf 8658034753))) (node (node (lf 8191210140627507527822) (lf 10939531336) (lf 990902981312987196) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 92365419773992) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 115455096930340) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 7231925398996240449556) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 990899680093700116) (lf 1204357)) (node (lf 1368227) (lf 136350381572192) (lf 9002902928456405270596) (lf 1368227)) (node (lf 1053962173196812426) (lf 1116985074618466344) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 909832139229970470) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 3244397) (lf 1098981670956531748) (lf 9597722763)) (node (lf 26941189349391) (lf 8855301925681393827856) (lf 1099005866386817128) (lf 26941189349391)) (node (lf 14295916741) (lf 1135007169977778230) (lf 14295916741) (lf 14295916741)) (node (lf 16980549861) (lf 945863686705791044) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 92369915805720) (lf 9002956955159259398182) (lf 12013756563)) (node (lf 16577388711) (lf 105559559241752) (lf 16577388711) (lf 16577388711)) (node (lf 1826911) (lf 963886874932985940) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 14765514860) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478020867438799962132) (lf 1135014320159031342) (lf 134155183489072) (lf 10478020867438799962132)) (node (lf 1564859) (lf 8855392004271011168284) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 882786897200971796) (lf 16040911047) (lf 16040911047)) (node (lf 3178761) (lf 1044949472155336716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3293511) (lf 945870280889876500) (lf 303109)) (node (lf 88859811120682653817520134) (lf 1080943082922508304) (lf 120959433277508) (lf 88859811120682653817520134)) (node (lf 131405666967755) (lf 8855274920576303972398) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577312605488510992432) (lf 945860936517435434) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 86321394720901) (lf 3252619) (lf 114362765885476) (lf 86321394720901)) (node (lf 35737416622121) (lf 1080943082923098128) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 981886979791339578) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 909835982755938374) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 138551552344088) (lf 8560181056392919564330) (lf 14295408787)) (node (lf 32439015923739) (lf 131948912312344) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 1135043453861691488) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 7231790286609372577804) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 963877535123947578) (lf 7748542335944778924082) (lf 121508719730837)) (node (lf 1614019) (lf 8855220874082240544808) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 1044916484390510612) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440925) (lf 882786895388770324) (lf 3440925) (lf 3440925)))) (node (node (node (lf 581639) (lf 3195219) (lf 114360349671460) (lf 581639)) (node (lf 57727112241189) (lf 7084306408210998558736) (lf 8560235114981610897478) (lf 57727112241189)) (node (lf 131955422773392) (lf 954858784957300782) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986896979) (lf 134153237332016) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956871) (lf 3359103) (lf 127550597431332) (lf 9731956871)) (node (lf 11289668611578869858322) (lf 819747494782369816) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16644751572) (lf 8855365002464456196160) (lf 16644751572) (lf 16644751572)) (node (lf 16712130805) (lf 114362766057546) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642887) (lf 864783498371137576) (lf 1044938474622779440) (lf 14429642887)) (node (lf 1548349) (lf 9297915703657241051164) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 860278797688422412) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 936839991353720844) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 107215269396544) (lf 7453367414664683094076) (lf 1319063)) (node (lf 56630151028807) (lf 9297996775047603634216) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117020816129425576) (lf 107758515421220) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211559) (lf 765693307761541140) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2751668241) (lf 3375457) (lf 115454224236580) (lf 2751668241)) (node (lf 12550791339) (lf 7084369458605781860368) (lf 945866979670638666) (lf 12550791339)) (node (lf 120410819158163) (lf 9150422830154240180278) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867123) (lf 882808887433527356) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114358941237388) (lf 878301992559493136) (lf 936856485773213734) (lf 114358941237388)) (node (lf 1548437) (lf 1116988373152940056) (lf 1548437) (lf 1548437)) (node (lf 138003407790235) (lf 9298276011418640646208) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 14765654111) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 878301994572759086) (lf 1098987168514752560) (lf 10537361547)) (node (lf 1581245) (lf 837755297430192156) (lf 1581245) (lf 1581245)) (node (lf 16443547845) (lf 120955675074572) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 7748515293456293724172) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 138551552344136) (lf 1044949475376562236) (lf 4362346525)) (node (lf 4899528773) (lf 927833888658145320) (lf 4899528773) (lf 4899528773)) (node (lf 7584194667) (lf 127556167467044) (lf 7584194667) (lf 7584194667)) (node (lf 3326257) (lf 7748434233061047418900) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 7453376399873705295892) (lf 1204359)) (node (lf 1315106069458231330) (lf 1135043458626453624) (lf 8560199085085080240196) (lf 1315106069458231330)) (node (lf 7315480589) (lf 9298275998224501112872) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 1004418176765280294) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 3211631) (lf 945863679390810148) (lf 11476787339)) (node (lf 61026049777679) (lf 79171280240656) (lf 1098999269451268178) (lf 61026049777679)) (node (lf 134705007206611) (lf 7600923351756606799930) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 120959433171012) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 107214866432024) (lf 1044926380263669798) (lf 1220629)) (node (lf 2039991) (lf 116553870278680) (lf 2039991) (lf 2039991)) (node (lf 778319) (lf 1135023662652194900) (lf 778319) (lf 778319)) (node (lf 14020102025498824900668) (lf 134155184103540) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 86322065875085) (lf 107214598111286) (lf 7305793456577180106802) (lf 86322065875085)) (node (lf 70922862567473) (lf 1080949679992864796) (lf 70922862567473) (lf 70922862567473)) (node (lf 15503777959) (lf 909832138022010900) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 8560235083095773691916) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3539273) (lf 1098992668220751892) (lf 4630618117)) (node (lf 100616656707719) (lf 6420169578360718196752) (lf 1098986069003436100) (lf 100616656707719)) (node (lf 131405532717255) (lf 7822284274044454305838) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192074449) (lf 105015306240048) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 702640716170477700) (lf 3449251) (lf 111057922768932) (lf 702640716170477700)) (node (lf 62126769446959) (lf 9298239956233342550032) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248573974) (lf 1135009369001033786) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 945864779774967878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408773) (lf 878297595318222876) (lf 990907378151604266) (lf 14295408773)) (node (lf 94905178124557991190806554) (lf 1135039055815114776) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925349) (lf 122606687084582) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 990873291277369356) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939732) (lf 1116999922454822970) (lf 945870282903142450) (lf 8117414157133615939732)) (node (lf 1613893) (lf 7084369471799921393704) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487591464) (lf 81371108990996) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408159) (lf 945837291111481364) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 1098969576328445988) (lf 13355835527)) (node (lf 3288670245) (lf 8855193839290336739344) (lf 120959567495238) (lf 3288670245)) (node (lf 50033483997203) (lf 9150548926545760272430) (lf 50033483997203) (lf 50033483997203)) (node (lf 7718199347) (lf 1004410480989077554) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 3506559) (lf 891803990382477350) (lf 13892706443)) (node (lf 12282388627) (lf 954855485616750616) (lf 12282388627) (lf 12282388627)) (node (lf 67626072694859) (lf 8855392024062220468288) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018101) (lf 120959836610634) (lf 17249018101) (lf 17249018101))) (node (node (lf 2214797333) (lf 954870334661230632) (lf 114362363183152) (lf 2214797333)) (node (lf 68723839311901) (lf 7822203199355556839452) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 860285394758287372) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 882782497342357516) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 1116998271643877440) (lf 8560172059089269456956) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 7896071247040891846696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 122608834625572) (lf 7449976939) (lf 7449976939)) (node (lf 3506473) (lf 891794094777827348) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9740061028098951397380) (lf 3490145) (lf 134148203610148) (lf 9740061028098951397380)) (node (lf 15771984011) (lf 9150404794865009737744) (lf 1098999268914397258) (lf 15771984011)) (node (lf 8929206034056162730178) (lf 7822284278442500816950) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582389332) (lf 120959098388540) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1204243) (lf 107212047974416) (lf 9002893904764476096550) (lf 1204243)) (node (lf 134153036513428) (lf 100060390408216) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029609626) (lf 117654187327560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 13959528543) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 864786790463569966) (lf 111057922768944) (lf 14698111123)) (node (lf 16980123837) (lf 9150422815860589019164) (lf 16980123837) (lf 16980123837)) (node (lf 7986815079) (lf 76973062479884) (lf 7986815079) (lf 7986815079)) (node (lf 17249018049) (lf 936857583540027404) (lf 17249018049) (lf 17249018049))) (node (node (lf 6509830169) (lf 1135020368882270286) (lf 945859283089244220) (lf 6509830169)) (node (lf 1663051) (lf 954855486422417448) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 134153237332004) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309875) (lf 9002812830075578630164) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 990895282047123476) (lf 155653)) (node (lf 12953329821) (lf 119857706958938) (lf 9003056046445689634876) (lf 12953329821)) (node (lf 6107521035) (lf 8855401018067335692328) (lf 6107521035) (lf 6107521035)) (node (lf 7584210991) (lf 860285396503117862) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3260771) (lf 1098976173398310948) (lf 2885787659)) (node (lf 12617859212) (lf 8855274904083629555728) (lf 1044950576230367314) (lf 12617859212)) (node (lf 1744981) (lf 9298023804341949300790) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250566740) (lf 909834889686761540) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570453523) (lf 107212048171024) (lf 9002920926362240368678) (lf 5570453523)) (node (lf 11437512784544503578662) (lf 102261024309272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 139103053717661) (lf 1117024657037197384) (lf 139103053717661) (lf 139103053717661)) (node (lf 9298289549712696230074) (lf 1044950569250971730) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 963877534318641198) (lf 13959528496) (lf 1286173)) (node (lf 16980091037) (lf 9150449837458353291292) (lf 16980091037) (lf 16980091037)) (node (lf 7986798663) (lf 81370236092436) (lf 7986798663) (lf 7986798663)) (node (lf 3195139) (lf 936859782563315724) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3195205) (lf 891794097328144404) (lf 1597579)) (node (lf 30239724216359) (lf 837748699420622864) (lf 114362363510852) (lf 30239724216359)) (node (lf 182526178525196) (lf 8855256906177794457646) (lf 182526178525196) (lf 182526178525196)) (node (lf 62129856946281) (lf 1099000915765919782) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 3482023) (lf 909835981346619428) (lf 1155085)) (node (lf 96218744414351) (lf 9150512881256066826256) (lf 134155183489132) (lf 96218744414351)) (node (lf 14832803989) (lf 9298023806540972556346) (lf 14832803989) (lf 14832803989)) (node (lf 7986798647) (lf 107764958199876) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182728842672787832836) (lf 117658683621400) (lf 9002812842170206535722) (lf 10182728842672787832836)) (node (lf 2040001) (lf 138546787188760) (lf 2040001) (lf 2040001)) (node (lf 193520556818464) (lf 1135024762163822678) (lf 193520556818464) (lf 193520556818464)) (node (lf 139104664395965) (lf 1099005860212703327) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521223348365) (lf 107214598307894) (lf 8560172053591711318066) (lf 88521223348365)) (node (lf 12953559201) (lf 9298275991627431346204) (lf 12953559201) (lf 12953559201)) (node (lf 66527500754985) (lf 122609506353172) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277077) (lf 1044912086612508684) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 1098999265290518548) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 702640713149677584) (lf 9002920943954426413126) (lf 8486322024707362447522)) (node (lf 8781650092566125265038) (lf 954858784151896110) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804368) (lf 122609103093808) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301739535) (lf 3219847) (lf 134154378182692) (lf 5301739535)) (node (lf 62126769446929) (lf 864776894657298456) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430036119) (lf 954868679756546112) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515496) (lf 1044943978019749958) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691192343) (lf 963877533110681628) (lf 114361155076144) (lf 3691192343)) (node (lf 138001260109995) (lf 7084306414808068325404) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 122608834625599) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 891789696731217932) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 954868679756505152) (lf 9002956961756329164850) (lf 270359)) (node (lf 125358554259650) (lf 9297978760649094119464) (lf 125358554259650) (lf 125358554259650)) (node (lf 136905372803301) (lf 105014769303588) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178789) (lf 7231871355800711905300) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1677860871) (lf 3490135) (lf 93465736462372) (lf 1677860871)) (node (lf 15637749927) (lf 7084333429808762830864) (lf 945870284513755210) (lf 15637749927)) (node (lf 102157552558725185994768402) (lf 9298239972726016966702) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 945860937054306354) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 13087014947) (lf 1098969576328527910) (lf 1187857)) (node (lf 8929061901273685835922) (lf 819750793317302296) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 9150566950839874437184) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018089) (lf 1044946171204460618) (lf 17249018089) (lf 17249018089))) (node (node (lf 3959660571) (lf 107213658783784) (lf 1098986069003108400) (lf 3959660571)) (node (lf 12953559227) (lf 6863008536317934354460) (lf 12953559227) (lf 12953559227)) (node (lf 7315693637) (lf 1004410478438940684) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 76973062094860) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 113262784528456) (lf 990900782289698876) (lf 1564823)) (node (lf 118211393151111) (lf 927833887450136616) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 13959421988) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 1044916484390125588) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 7453367392674450538516) (lf 77978150488493595035746308)) (node (lf 319523) (lf 131952334995552) (lf 990900782826569796) (lf 319523)) (node (lf 1053962173398212802) (lf 9150566937645734903848) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110620845065368920025317422) (lf 882796792805621798) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2885902347) (lf 3211625) (lf 120958896013348) (lf 2885902347)) (node (lf 1540236) (lf 7822284257551779889168) (lf 14765654124) (lf 1540236)) (node (lf 64327135043605) (lf 927841585239539766) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 114362364190788) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 1134996725959720976) (lf 114360350244902) (lf 14161191059)) (node (lf 12282388631) (lf 105557948629016) (lf 12282388631) (lf 12282388631)) (node (lf 138553297944732) (lf 1080977167783559246) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727732019261) (lf 1098993765584724050) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537050976269) (lf 1116988376039227438) (lf 1098993765584617520) (lf 33537050976269)) (node (lf 516151) (lf 1080949679992668188) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 860285395295158292) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 9002920912068589207564) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3162439) (lf 8560199058696801173524) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 954842291477086224) (lf 945863681135755332) (lf 88858040197222780681601030)) (node (lf 12322920488879339945998) (lf 837765193034842158) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926084186161) (lf 882798991828877354) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 86321394720907) (lf 3277173) (lf 1044943972181000228) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 963849491537641488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206597) (lf 1135009369000837178) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130775) (lf 1098986069003329604) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046451145187332) (lf 13087014936) (lf 8560172049193664806954) (lf 10182981046451145187332)) (node (lf 1531963) (lf 1117009263874179096) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1135026961187078234) (lf 843877) (lf 843877)) (node (lf 1153060609606779068) (lf 134155384815724) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719763613) (lf 864793393975787578) (lf 990900781618610226) (lf 121508719763613)) (node (lf 581699) (lf 783718698971414568) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 120956211945492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490073) (lf 81367081975828) (lf 3490073) (lf 3490073)))) (node (node (node (lf 122887) (lf 3457359) (lf 91262686642212) (lf 122887)) (node (lf 1384489) (lf 6420223621556246741008) (lf 114362497728582) (lf 1384489)) (node (lf 14027440272) (lf 1135002771931070510) (lf 14027440272) (lf 14027440272)) (node (lf 8255348851) (lf 14765514800) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723143) (lf 3473789) (lf 127558113624100) (lf 5301723143)) (node (lf 11216124835161333628944) (lf 1116978477548142616) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 16644751572) (lf 1116998268757803072) (lf 16644751572) (lf 16644751572)) (node (lf 1693423836756607080) (lf 1098987173548294214) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12282159251) (lf 878297596123529256) (lf 909830483788398640) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 756690505747988508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 105012755988492) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 1044912086343516172) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 981891934036115520) (lf 9003056040948131495986) (lf 188431)) (node (lf 1026937276495052932) (lf 837761896110571560) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117024664621465828) (lf 122607492284452) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309861) (lf 9002758786880050085908) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1677860869) (lf 3473755) (lf 108856349163556) (lf 1677860869)) (node (lf 10994736881380318601250) (lf 8855220860888101011472) (lf 1098992671844630602) (lf 10994736881380318601250)) (node (lf 120410953392339) (lf 7822257256844736544822) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 105015306715186) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059469) (lf 878287698908119056) (lf 7305757421183091310630) (lf 114908697059469)) (node (lf 12685041813) (lf 954858784151683096) (lf 12685041813) (lf 12685041813)) (node (lf 121510733373595) (lf 1135012667535917120) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 1098989367538212938) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107127819) (lf 1116985074618228776) (lf 120959567183920) (lf 6107127819)) (node (lf 12685107357) (lf 9150404801462079504412) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 909804096918732812) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 8560136003903971360780) (lf 8657969249) (lf 8657969249))) (node (node (lf 1318945) (lf 13087014984) (lf 8560199080687033729084) (lf 1318945)) (node (lf 1035945575395639430) (lf 1080956277062434856) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 122609640030244) (lf 16846250155) (lf 16846250155)) (node (lf 3178801) (lf 7305712375291212873748) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 8560172037099036901396) (lf 1335429)) (node (lf 1400995) (lf 136352529055840) (lf 936859786321412164) (lf 1400995)) (node (lf 8634058124478159274122) (lf 1134999473396383784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 114362028441638) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403029131) (lf 3260781) (lf 891820483057057828) (lf 10403029131)) (node (lf 26941189316623) (lf 9150449830861283524624) (lf 134154378182764) (lf 26941189316623)) (node (lf 16443416787) (lf 9298239977124063477814) (lf 16443416787) (lf 16443416787)) (node (lf 16980549845) (lf 945863680263340100) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161240211) (lf 107213658325016) (lf 1044956070969933862) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1080969471201902616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 981901273442500692) (lf 794719) (lf 794719)) (node (lf 14020102025499227619436) (lf 14764834911) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478020867438799962124) (lf 878304194132918326) (lf 127550597431344) (lf 10478020867438799962124)) (node (lf 1564855) (lf 9150539909450900865052) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 1004410478975811604) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 114358605414412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3342663) (lf 120960238911508) (lf 565253)) (node (lf 100617059377319) (lf 1116971880478343184) (lf 1098999268511744068) (lf 100617059377319)) (node (lf 114912858300559) (lf 9150422825756193669166) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323242032) (lf 120959098241066) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9731940485) (lf 3375481) (lf 945866977925742628) (lf 9731940485)) (node (lf 26941189333009) (lf 1116971880478933008) (lf 26941189333009) (lf 26941189333009)) (node (lf 1761367) (lf 9150566947541339553850) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1004413780866187334) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 756694358065217564) (lf 9002920928561263624234) (lf 10537312389)) (node (lf 67623924949035) (lf 136347495694360) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 9298276037806919712880) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 7305577262904345001996) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 981891933633462330) (lf 990902980641898546) (lf 121508719730829)) (node (lf 1630403) (lf 9150368779262130241576) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 1044957719029415956) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490077) (lf 891794094777729044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 120957419438116) (lf 2617368583)) (node (lf 3288670247) (lf 756683907067609104) (lf 945864780647383110) (lf 3288670247)) (node (lf 16107839632) (lf 8855392014166615818286) (lf 16107839632) (lf 16107839632)) (node (lf 7986896947) (lf 134148203995184) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745239183) (lf 3383707) (lf 1099005860212703268) (lf 11745239183)) (node (lf 11289920813158002606098) (lf 837761893560287256) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2031830) (lf 9150512907644345892928) (lf 2031830) (lf 2031830)) (node (lf 16712130793) (lf 122609506795594) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429905047) (lf 878307491728326696) (lf 103361341259824) (lf 14429905047)) (node (lf 35738222026781) (lf 6862972507520915324956) (lf 35738222026781) (lf 35738222026781)) (node (lf 1597603) (lf 860280996711710732) (lf 1597603) (lf 1597603)) (node (lf 2023615) (lf 7305676342096147333132) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 1080969474624847936) (lf 936856487249608764) (lf 1319055)) (node (lf 43435608825863) (lf 864783492264230952) (lf 43435608825863) (lf 43435608825863)) (node (lf 1117024664621465768) (lf 122608700391460) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3227943) (lf 801722100888240148) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899151889) (lf 3408225) (lf 14764343332) (lf 4899151889)) (node (lf 11745452171) (lf 819734301850910736) (lf 9002956974950468698186) (lf 11745452171)) (node (lf 133605361377491) (lf 9297996782744185028662) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306159701) (lf 114361826533436) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 936836693155233932) (lf 878304191582781456) (lf 7748515307749944885286) (lf 936836693155233932)) (node (lf 2007229) (lf 1135002771930857496) (lf 2007229) (lf 2007229)) (node (lf 9224371956933029675210) (lf 116554675683400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 14967079120) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 837765199141748782) (lf 114362765885488) (lf 12550643867)) (node (lf 12953559197) (lf 7822257242551085383708) (lf 12953559197) (lf 12953559197)) (node (lf 134155989721284) (lf 1044940126306500620) (lf 134155989721284) (lf 134155989721284)) (node (lf 17249050865) (lf 990899679556829196) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830173) (lf 113260637192270) (lf 114361826639932) (lf 6509830173)) (node (lf 7047028807) (lf 8855364989270316662824) (lf 7047028807) (lf 7047028807)) (node (lf 8389501035) (lf 12818677796) (lf 8389501035) (lf 8389501035)) (node (lf 3162419) (lf 990889784488902676) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 936857584076898324) (lf 1335431)) (node (lf 10773348921001831055364) (lf 702640708586242064) (lf 9002920942854914785348) (lf 10773348921001831055364)) (node (lf 7315431437) (lf 7084369475098456277038) (lf 7315431437) (lf 7315431437)) (node (lf 16040911023) (lf 120959098208294) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 3285391) (lf 120959432949796) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1080943082922901520) (lf 1044950569519480914) (lf 91277957943850287122169894)) (node (lf 121510330785941) (lf 7822284280641524072506) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147507) (lf 122610312052804) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496403) (lf 105564055535640) (lf 9003056034351061729318) (lf 15944596496403)) (node (lf 12953510057) (lf 119852807815192) (lf 12953510057) (lf 12953510057)) (node (lf 1827035) (lf 9298239993616737894484) (lf 1827035) (lf 1827035)) (node (lf 139105067245789) (lf 134155183489119) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230805) (lf 927848737836482614) (lf 7453367409167124955186) (lf 121506572230805)) (node (lf 11806492703664705601584) (lf 1116978477548699676) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 9076870068535266164902) (lf 909808494965243924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 945832894810177548) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 990907376675209236) (lf 2483200005)) (node (lf 127004935774343) (lf 6862891436130552741904) (lf 936859786455629894) (lf 127004935774343)) (node (lf 113813078204559) (lf 864786792409727022) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419314385) (lf 107764957872176) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171471) (lf 3473785) (lf 1098989367538040868) (lf 1171471)) (node (lf 62125695688721) (lf 9298275985030361579536) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134471) (lf 9150666026733141884986) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 1004418178912763974) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 878301993364799516) (lf 1044956071238369322) (lf 954848892909928580)) (node (lf 103916399648939) (lf 1135043453861691416) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 105014501302310) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 8559955859918876213260) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939724) (lf 1135014320964337722) (lf 120960239157298) (lf 8117414157133615939724)) (node (lf 5704851525) (lf 819747495990444072) (lf 5704851525) (lf 5704851525)) (node (lf 108807751488355205353373736) (lf 122605479493652) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440927) (lf 1044916484390027284) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 93461709930532) (lf 11208417415)) (node (lf 57727649128485) (lf 9150341744470226436112) (lf 1098999268645961798) (lf 57727649128485)) (node (lf 63228026216531) (lf 1080959575597514798) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 891817741525762098) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 3539327) (lf 114360349753382) (lf 11745222791)) (node (lf 16308953267) (lf 92365419511832) (lf 16308953267) (lf 16308953267)) (node (lf 50033349713947) (lf 9150539929242110165056) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114409) (lf 120959835824202) (lf 16712114409) (lf 16712114409))) (node (node (lf 1261025489527685140) (lf 963877533915988008) (lf 945863679390810160) (lf 1261025489527685140)) (node (lf 1423172670715281436) (lf 783712103512260636) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7852597349) (lf 801717705861644300) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 891789696731316236) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 1116999922857476160) (lf 882808888305942588) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 864783493874843688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 111063492804644) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 909808493555744788) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205152083120275460) (lf 3514795) (lf 882803388063301668) (lf 9740205152083120275460)) (node (lf 102816082649227) (lf 9297978747454954586128) (lf 1044946171472969802) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 8043645207327418089526) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250681444) (lf 1098983325056270396) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1543675923) (lf 927848735286345744) (lf 936857585284857894) (lf 1543675923)) (node (lf 1499191) (lf 1080963973643681816) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 119853210615880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 134154378182751) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 878307492130979886) (lf 1098989367538040880) (lf 12550627467)) (node (lf 139101174472861) (lf 864776895194464284) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 1098955282677489676) (lf 7047274567) (lf 7047274567)) (node (lf 17248952513) (lf 7748524300655548481548) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346513) (lf 981902379597906006) (lf 1044956072446328892) (lf 4362346513)) (node (lf 6107553867) (lf 8855392010868080934952) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 134148203995172) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 7231970434992514236436) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 8560136008302017871892) (lf 90119)) (node (lf 12953329809) (lf 119859854442586) (lf 7453376426261984362564) (lf 12953329809)) (node (lf 58829979607051) (lf 9298122875837170237480) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449960527) (lf 1004400584578973734) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033271307) (lf 3309923) (lf 882808885621522468) (lf 5033271307)) (node (lf 1540266) (lf 9297996761853464100880) (lf 115462680445010) (lf 1540266)) (node (lf 64327135158341) (lf 100062001168438) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 909834883244310596) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 1080971122617221136) (lf 945870282097836070) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 1080966172666970136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138553297944788) (lf 1135039055815114824) (lf 138553297944788) (lf 138553297944788)) (node (lf 2072701) (lf 115461539594322) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 95668451147822) (lf 134154378182704) (lf 15944730714125)) (node (lf 1564735) (lf 9298023790048298139676) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 860278798225293332) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 7748542315054057996300) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3260741) (lf 9002902902068126203924) (lf 1335443)) (node (lf 56628540153895) (lf 864770297587499024) (lf 1098992671441977412) (lf 56628540153895)) (node (lf 1695823) (lf 9150404811357684154414) (lf 1695823) (lf 1695823)) (node (lf 62129856946225) (lf 105014769352746) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1946263563) (lf 3506545) (lf 114362497417252) (lf 1946263563)) (node (lf 131403384971431) (lf 954842292282884112) (lf 1099005860212736104) (lf 131403384971431)) (node (lf 16443416773) (lf 102261024423994) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 107759388057668) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046451145187346) (lf 117660831105048) (lf 7305793452179133595690) (lf 10182981046451145187346)) (node (lf 2039977) (lf 113256140750872) (lf 2039977) (lf 2039977)) (node (lf 1585337444088922144) (lf 9298276023513268551766) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153060609606975708) (lf 1099005867393450088) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 1080971125167358006) (lf 9002893911361545863218) (lf 121506840682645)) (node (lf 1153027620231151776) (lf 6715398561528040243240) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 57731273269289) (lf 945860935041040404) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293461) (lf 9003056020057410568204) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 1044916484659019796) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 8855139796094808195088) (lf 945870284245319750) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 95663954657326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663492304) (lf 13959159856) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 3154239499) (lf 3375485) (lf 120960372588580) (lf 3154239499)) (node (lf 11215908654132681310224) (lf 85766739034136) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577650839) (lf 981890277923422272) (lf 16577650839) (lf 16577650839)) (node (lf 1693423836756623476) (lf 1044943972181205062) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5838675991) (lf 981891931620196380) (lf 120958224842800) (lf 5838675991)) (node (lf 138001260044443) (lf 756690504137375772) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 134153237332063) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 909804095509135372) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 954870336271843392) (lf 1044956071775240242) (lf 270351)) (node (lf 116561454579844) (lf 7084387486198430908456) (lf 116561454579844) (lf 116561454579844)) (node (lf 132506789388457) (lf 12818186276) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195173) (lf 7748380189865518874644) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899086343) (lf 3539287) (lf 97859890708516) (lf 4899086343)) (node (lf 15570641062) (lf 783705504831881232) (lf 120960239353930) (lf 15570641062)) (node (lf 102158438002440724053245970) (lf 9298276001523035996206) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 120959098306610) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288473615) (lf 136352529055779) (lf 7231925408891845099558) (lf 3288473615)) (node (lf 1548467) (lf 837765192095219736) (lf 1548467) (lf 1548467)) (node (lf 138003542139091) (lf 9298140903429819285568) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 111063493083210) (lf 2105593) (lf 2105593))) (node (node (lf 6107144219) (lf 1080956280485314600) (lf 909835981346619440) (lf 6107144219)) (node (lf 1548475) (lf 7084369465202851627036) (lf 1548475) (lf 1548475)) (node (lf 7315693605) (lf 891817738975625228) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 936846588423585804) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 116553870278691) (lf 8560181066288524214332) (lf 1564815)) (node (lf 1035945575865442498) (lf 954855485617012776) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943819) (lf 14966980644) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 81371108605972) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 936856484565254164) (lf 1106053)) (node (lf 352291) (lf 131948912312387) (lf 8560181070686570725444) (lf 352291)) (node (lf 981897982089117834) (lf 9298140890235679752232) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 1004410480183771174) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033385995) (lf 3309929) (lf 1044938474622779428) (lf 5033385995)) (node (lf 1433647) (lf 8043645186436697161744) (lf 134155184242804) (lf 1433647)) (node (lf 1531287650685190164) (lf 981884780768084022) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980582645) (lf 114362363404356) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013723795) (lf 1135014318145765392) (lf 990907377883168806) (lf 12013723795)) (node (lf 16577388723) (lf 954868679756480536) (lf 16577388723) (lf 16577388723)) (node (lf 1135028616763703452) (lf 1117005965339394126) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889558125) (lf 127558114336872) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85835946946058649289785356) (lf 1116999921649516590) (lf 127558113624112) (lf 85835946946058649289785356)) (node (lf 516143) (lf 1134992876326420508) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 860290892853379092) (lf 15638257863) (lf 15638257863)) (node (lf 3326211) (lf 945870280353005580) (lf 3326211) (lf 3326211)))) (node (node (node (lf 106501) (lf 3211591) (lf 909808495837659156) (lf 106501)) (node (lf 88859811120685952419553314) (lf 981863889643962384) (lf 9002956971651933814852) (lf 88859811120685952419553314)) (node (lf 12322920488879339913230) (lf 7822257252446690033710) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084153393) (lf 891817740988891178) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9731940491) (lf 3309941) (lf 108858899480612) (lf 9731940491)) (node (lf 1071961176664227982) (lf 981863890047156240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 954865382027067450) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 1099000917779185732) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 131954482479128) (lf 9002893906963499352106) (lf 10537312403)) (node (lf 33539064487979) (lf 1135023662652096536) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 1117024657037197408) (lf 942181) (lf 942181)) (node (lf 1139548161054572732) (lf 666609713080860684) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386137229) (lf 878307492936286266) (lf 8560181060790966075442) (lf 103914386137229)) (node (lf 614467) (lf 7822203205952626606120) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 122610311659540) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375389) (lf 801722100888141844) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3490127) (lf 846767993437601828) (lf 188423)) (node (lf 26940786663461) (lf 6715371526736136437776) (lf 1098992671576195142) (lf 26940786663461)) (node (lf 131955422773392) (lf 927837187193028654) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679251) (lf 127556167467056) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 3506557) (lf 14764834852) (lf 5301985295)) (node (lf 1466419) (lf 1134992876326060056) (lf 1466419) (lf 1466419)) (node (lf 1753300) (lf 1135012667535720512) (lf 1753300) (lf 1753300)) (node (lf 136905775554793) (lf 1098987168514957382) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 878301994170105896) (lf 114361826246704) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 8855193845887406506012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 76972189581324) (lf 1925283) (lf 1925283)) (node (lf 2056415) (lf 76973061996556) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 105564055797824) (lf 1098976173398786098) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 8855274917277769089064) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 105015977410596) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326245) (lf 7231889370199221420052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2751668229) (lf 3490139) (lf 111055640854564) (lf 2751668229)) (node (lf 10994736874783047434250) (lf 9150368766067990708240) (lf 990907380299087946) (lf 10994736874783047434250)) (node (lf 133605092925651) (lf 837769592691966006) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 1098983324385181746) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114909770817677) (lf 878294295977984016) (lf 9002857875967457067046) (lf 114909770817677)) (node (lf 16443220147) (lf 95663954444312) (lf 16443220147) (lf 16443220147)) (node (lf 138003542139035) (lf 9150666030031676768320) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 1099000918181838922) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 1116999921246863400) (lf 1044943972181000240) (lf 6107389979)) (node (lf 16980091067) (lf 9297978754052024352796) (lf 16980091067) (lf 16980091067)) (node (lf 16443580645) (lf 114358605307916) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 7305793435686459179020) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830105) (lf 131954482479176) (lf 909830486070214716) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 1116985074618269736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 14765514788) (lf 15772246187) (lf 15772246187)) (node (lf 3211569) (lf 7453286327881157722132) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 882786898073387028) (lf 1597573)) (node (lf 1466531) (lf 138551552344160) (lf 7748542345840383574084) (lf 1466531)) (node (lf 7315480645) (lf 9150666016837537234984) (lf 7315480645) (lf 7315480645)) (node (lf 16040943823) (lf 945860936248999974) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 3309933) (lf 909834881834975268) (lf 11476770955)) (node (lf 61026184060967) (lf 9298023783451228373008) (lf 1044956073922723922) (lf 61026184060967)) (node (lf 14295916693) (lf 9298276005921082507318) (lf 14295916693) (lf 14295916693)) (node (lf 16443547861) (lf 1004418178778546244) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161436819) (lf 107214061027352) (lf 120957420011558) (lf 14161436819)) (node (lf 1581239) (lf 1116998268757737496) (lf 1581239) (lf 1581239)) (node (lf 778331) (lf 1080980466318442580) (lf 778331) (lf 778331)) (node (lf 14020102025499227619388) (lf 14967079020) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10478020865789331144716) (lf 864791194952532022) (lf 1099005860212703280) (lf 10478020865789331144716)) (node (lf 1564847) (lf 963856088607408156) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 891817739512496148) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 1098992667683880972) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1044949472692207636) (lf 1409392645)) (node (lf 96218610196615) (lf 1134986279256260624) (lf 1044942872938086468) (lf 96218610196615)) (node (lf 131405666967751) (lf 9297996778346138517550) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323209264) (lf 105014769844266) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10537279629) (lf 3408249) (lf 120959835652132) (lf 10537279629)) (node (lf 62125695688745) (lf 1134986279256850448) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426781003847) (lf 1080966172667281466) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 114362497622086) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 878294296783290396) (lf 120960239091754) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 138546787385368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 105013293342740) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056863) (lf 7453151215494289850380) (lf 1056863) (lf 1056863))) (node (node (lf 6936696433977169445004) (lf 102265520914490) (lf 8560199075189475590194) (lf 6936696433977169445004)) (node (lf 1663171) (lf 9297942731852075089960) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 81371108728852) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522845) (lf 909808493555646484) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 1044926379994693668) (lf 4765048839)) (node (lf 57727649128487) (lf 7822176171160722800656) (lf 9002956972751445442630) (lf 57727649128487)) (node (lf 1728595) (lf 9150539919346505515054) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 882810542271004722) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892722831) (lf 3408255) (lf 134148204101668) (lf 13892722831)) (node (lf 11289920815357025861650) (lf 864783491727163416) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2031828) (lf 9298086860234290741312) (lf 2031828) (lf 2031828)) (node (lf 2040055) (lf 945866985240674378) (lf 2040055) (lf 2040055))) (node (node (lf 963870385950048390) (lf 107213658587176) (lf 891820483057057840) (lf 963870385950048390)) (node (lf 68723839311931) (lf 7084333436405832597532) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 765688908842614796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 936842190377009164) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 1080969471201927232) (lf 7748515319844572790844) (lf 1564833)) (node (lf 56630687883271) (lf 7600923341861002149928) (lf 56630687883271) (lf 56630687883271)) (node (lf 1117024664621449384) (lf 108864469516324) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3309863) (lf 846758097833033748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899282961) (lf 3440993) (lf 127550328537124) (lf 4899282961)) (node (lf 15772016811) (lf 819734303461523472) (lf 1044956073385853002) (lf 15772016811)) (node (lf 120410953375891) (lf 864791188845625398) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867109) (lf 945860937725395004) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114359947894926) (lf 864780748316999696) (lf 990899681301659686) (lf 114359947894926)) (node (lf 2007189) (lf 837769590141796376) (lf 2007189) (lf 2007189)) (node (lf 8191345281055680184474) (lf 1080980466318344264) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 127557308317791) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 878304193596047406) (lf 120959835652144) (lf 14698127515)) (node (lf 16980123837) (lf 837755299040804892) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 1044912086343999500) (lf 1892455) (lf 1892455)) (node (lf 17249050817) (lf 8560172032700990390284) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214797329) (lf 113262784675918) (lf 990907379359563836) (lf 2214797329)) (node (lf 7047028805) (lf 9150512894450206359592) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 7248535588) (lf 8389533805) (lf 8389533805)) (node (lf 3227955) (lf 8560090972305744085012) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 7748524305053594992660) (lf 1597575)) (node (lf 10773348921001831055364) (lf 756683904919994384) (lf 945870284111102020) (lf 10773348921001831055364)) (node (lf 182526178574404) (lf 819750794525327406) (lf 182526178574404) (lf 182526178574404)) (node (lf 16040714415) (lf 1044940128051331110) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3375473) (lf 1044942872669356068) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 1116971880478736400) (lf 1098993765584830546) (lf 91277957943850287122169870)) (node (lf 117112149942421) (lf 864793389479493690) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 1044942872669356095) (lf 8121147495) (lf 8121147495))) (node (node (lf 46730922074131) (lf 107215269134360) (lf 1098969576329019430) (lf 46730922074131)) (node (lf 16711688375) (lf 6443040792) (lf 16711688375) (lf 16711688375)) (node (lf 1827031) (lf 9298276022413756923988) (lf 1827031) (lf 1827031)) (node (lf 139105067049149) (lf 127556167499880) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386186381) (lf 963877534855512118) (lf 936856486578520114) (lf 103914386186381)) (node (lf 11806492703664705601568) (lf 1134992876326617116) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 1004413777510744084) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 1044956069225103372) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 945837292856688660) (lf 4630683653)) (node (lf 100617059360903) (lf 7084252365015470014480) (lf 7748542346939895201862) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 8855301942174068244526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541480) (lf 107758515421232) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140973579) (lf 3506553) (lf 14765654052) (lf 1140973579)) (node (lf 35737416572945) (lf 756690501989793816) (lf 35737416572945) (lf 35737416572945)) (node (lf 16577650899) (lf 9298239979323086733370) (lf 16577650899) (lf 16577650899)) (node (lf 66528440393833) (lf 120959567183935) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237015) (lf 878304192388087836) (lf 120957688447018) (lf 1237015)) (node (lf 103916399583387) (lf 6420223628153316507676) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 12818571312) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 666609717912698892) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 105564055601216) (lf 1098992670234017842) (lf 8117414155484147122316)) (node (lf 4899512325) (lf 7896026211044618059816) (lf 4899512325) (lf 4899512325)) (node (lf 136905372803303) (lf 1098983322371915796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 81371108507668) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 882798990016725028) (lf 13355901063)) (node (lf 7046766629) (lf 9297915697060171284496) (lf 1044943972449714246) (lf 7046766629)) (node (lf 50033618214931) (lf 1116988373153349678) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 1004411580500721714) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 107212852977692) (lf 945847186716229670) (lf 13892706439)) (node (lf 12550824083) (lf 1080956277062172696) (lf 12550824083) (lf 12550824083)) (node (lf 67626072629275) (lf 9298113881832055013440) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712114409) (lf 122610312101962) (lf 16712114409) (lf 16712114409))) (node (node (lf 1269787) (lf 981877088682983464) (lf 120959432949808) (lf 1269787)) (node (lf 1423205656265465914) (lf 8855220867485170778140) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7047258181) (lf 846753702135431180) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 909804095509233676) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 1135012670153392192) (lf 9002893916859104002108) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 8855301938875533361192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 111057050353700) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 114359141793812) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205152083657146372) (lf 3539297) (lf 909824986230177828) (lf 9740205152083657146372)) (node (lf 129205167055019) (lf 7084387473004291375120) (lf 9003056054142271029322) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 864791190456238134) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250681428) (lf 891820491177246788) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1812111379) (lf 963877532305375248) (lf 8560181054193896308774) (lf 1812111379)) (node (lf 30239992635415) (lf 1135007169977434136) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766869) (lf 131948912312392) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250203) (lf 120960373481554) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 95668450951214) (lf 115462680231984) (lf 14698111115)) (node (lf 1548445) (lf 7822284264148849655836) (lf 1548445) (lf 1548445)) (node (lf 7047274535) (lf 1098983321835044876) (lf 7047274535) (lf 7047274535)) (node (lf 1157563659344281792) (lf 990900779068473356) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 6509830161) (lf 117660831187030) (lf 120958896406588) (lf 6509830161)) (node (lf 7181295691) (lf 9150539916047970631720) (lf 7181295691) (lf 7181295691)) (node (lf 7584211051) (lf 134155384815652) (lf 7584211051) (lf 7584211051)) (node (lf 3359031) (lf 7305757411287486660628) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 846758101054357524) (lf 155655)) (node (lf 105563922071696) (lf 1080983770423492698) (lf 936857587298123844) (lf 105563922071696)) (node (lf 99740291233317385788735498) (lf 981877084186689576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 860290894061338662) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885804043) (lf 3342691) (lf 891816085010481188) (lf 2885804043)) (node (lf 1392780) (lf 864770298124697616) (lf 1098993771758911570) (lf 1392780)) (node (lf 46734814781461) (lf 1080963973643829302) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549875) (lf 1004413780731969604) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 1116982327450206224) (lf 120960239058982) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 1116994970222805016) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510666338460) (lf 1135043453861691464) (lf 121510666338460) (lf 121510666338460)) (node (lf 68727732084845) (lf 115455969452114) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537051025429) (lf 107214061436974) (lf 120960372588592) (lf 33537051025429)) (node (lf 532543) (lf 954848888547246108) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 860280997248581652) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 990902978091761676) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3293509) (lf 936859783100186644) (lf 1597587)) (node (lf 30239724199943) (lf 79169669234704) (lf 990907379896434756) (lf 30239724199943)) (node (lf 61028197556295) (lf 9297978763947629002798) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926084186217) (lf 860285396771553322) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1946296333) (lf 3539313) (lf 945864778902454308) (lf 1946296333)) (node (lf 855780147877691534) (lf 8855391997673941401616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295802005) (lf 1080966172667084858) (lf 14295802005) (lf 14295802005)) (node (lf 16712130803) (lf 122608700719172) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981044251920580612) (lf 119859854393368) (lf 936856486041649194) (lf 10182981044251920580612)) (node (lf 16711688361) (lf 116554675683352) (lf 16711688361) (lf 16711688361)) (node (lf 1585337444088922144) (lf 1080983764853325914) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153060609606975676) (lf 134153237332076) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914654638221) (lf 1116999922186387510) (lf 7453376416366379712562) (lf 103914654638221)) (node (lf 1597507) (lf 6862972514117985091624) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 945837291984273428) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326229) (lf 1098955282677858316) (lf 3326229) (lf 3326229)))) (node (node (node (lf 107762072780933) (lf 3408207) (lf 9003056024455457079316) (lf 107762072780933)) (node (lf 8486322021408760414342) (lf 9150287701274697891856) (lf 120960239321158) (lf 8486322021408760414342)) (node (lf 132505178595473) (lf 1080959575597318190) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 115461539381296) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 3391869) (lf 115455969345572) (lf 5301723147)) (node (lf 11216124835161333678120) (lf 85768349646872) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798001593970114710) (lf 105559559307328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264583272) (lf 108864469827654) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3691175955) (lf 107212853477404) (lf 1098976173398310960) (lf 3691175955)) (node (lf 7010609527555859234970) (lf 7822176177757792567324) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 860268902083624972) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 114358604824588) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 963877535526600768) (lf 120958225317938) (lf 221207)) (node (lf 125357547602052) (lf 837761894499958824) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835899561) (lf 14965669924) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227941) (lf 990883187419037716) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751668231) (lf 3359067) (lf 103358119936036) (lf 2751668231)) (node (lf 1400875) (lf 7822203192758487072784) (lf 1044949476316086346) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 7084387493895012302902) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 120958225211442) (lf 16846315731) (lf 16846315731))) (node (node (lf 3288473613) (lf 107212047581200) (lf 9002812839971183280166) (lf 3288473613)) (node (lf 1466517) (lf 864786790262095896) (lf 1466517) (lf 1466517)) (node (lf 121510733439131) (lf 1080969471202164800) (lf 121510733439131) (lf 121510733439131)) (node (lf 2040041) (lf 111057922941002) (lf 2040041) (lf 2040041))) (node (node (lf 6107127827) (lf 1080971124227833896) (lf 114362497417264) (lf 6107127827)) (node (lf 12685107357) (lf 819740900531290140) (lf 12685107357) (lf 12685107357)) (node (lf 7852564549) (lf 891789698409218060) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 9002812825677532119052) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826959) (lf 119859854393416) (lf 936859785784541244) (lf 1826959)) (node (lf 963883583311200390) (lf 981877083783888936) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943787) (lf 115461539381284) (lf 16040943787) (lf 16040943787)) (node (lf 3440943) (lf 1098959680723877908) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 7748515297854340235284) (lf 1138821)) (node (lf 417827) (lf 131954482479200) (lf 891820485607211076) (lf 417827)) (node (lf 1053955576127045770) (lf 1080956277062631464) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 891817740720455718) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 3178861) (lf 103361341259812) (lf 5033517067)) (node (lf 26941189349415) (lf 864770299735310352) (lf 127557308350568) (lf 26941189349415)) (node (lf 14832804051) (lf 1080963973644025910) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 122609506746436) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161207443) (lf 107212852920344) (lf 8560235097389424853030) (lf 14161207443)) (node (lf 12282290327) (lf 981890277923356696) (lf 12282290327) (lf 12282290327)) (node (lf 138553297895580) (lf 1135020364117311566) (lf 138553297895580) (lf 138553297895580)) (node (lf 70926889558077) (lf 127558113624159) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10477894764999764770828) (lf 1135002774548742190) (lf 14764834864) (lf 10477894764999764770828)) (node (lf 1581247) (lf 954848889352650780) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 882810540257738772) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 120960238845964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 3260743) (lf 9002920916466635718676) (lf 172037)) (node (lf 88859811084653856798556166) (lf 79171279847440) (lf 1044956072983199812) (lf 88859811084653856798556166)) (node (lf 114912858300615) (lf 837765194645454894) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323242088) (lf 909832139498405930) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246859) (lf 3342709) (lf 1098987168514752548) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 9150566924451595370512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 9298113878533520130106) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 909835989198389318) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 136352529055768) (lf 936857585553293354) (lf 117108525670547)) (node (lf 67624059232307) (lf 119853210615832) (lf 67624059232307) (lf 67624059232307)) (node (lf 876647) (lf 1135039055815114848) (lf 876647) (lf 876647)) (node (lf 1153060609204125884) (lf 6936642381429482881036) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121506572181645) (lf 927848738104918074) (lf 9002902918560800620594) (lf 121506572181645)) (node (lf 680003) (lf 783718700582027304) (lf 680003) (lf 680003)) (node (lf 66527500509225) (lf 1044940126843371540) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391773) (lf 846758097832935444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 319495) (lf 3162451) (lf 882796790993436708) (lf 319495)) (node (lf 2751782949) (lf 6862945479326081286160) (lf 990907380030652486) (lf 2751782949)) (node (lf 131955422773392) (lf 9150512897748741242926) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679219) (lf 12818677808) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 3539325) (lf 134155183489060) (lf 9731956875)) (node (lf 63225878470707) (lf 783718697226534936) (lf 63225878470707) (lf 63225878470707)) (node (lf 16644751572) (lf 927847082797678656) (lf 16644751572) (lf 16644751572)) (node (lf 16712130805) (lf 1099000917913403462) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159239) (lf 878304193193394216) (lf 120958896013360) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 9150341751067296202780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 122604942032908) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 1098955282677268492) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 105559559266368) (lf 7305793462074738245692) (lf 1319067)) (node (lf 47834058006599) (lf 9150422822457658785832) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461608) (lf 107764957872164) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162407) (lf 990885386442326036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899151877) (lf 3318163) (lf 13959036964) (lf 4899151877)) (node (lf 10994736881380117200906) (lf 9297942718657935556624) (lf 8560235117180634153034) (lf 10994736881380117200906)) (node (lf 118211795902611) (lf 8855274924974350483510) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 882810542942093372) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170764) (lf 878297594512916496) (lf 7305793449980110340134) (lf 87970662170764)) (node (lf 16443138197) (lf 1080959575597105176) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855819) (lf 9298239982621621616704) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 115462680338514) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 1134999476013858856) (lf 108858899480624) (lf 10537361555)) (node (lf 139100906021021) (lf 7084387479601361141788) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241477) (lf 945832893937762316) (lf 15638241477) (lf 15638241477)) (node (lf 8657838145) (lf 936856484028383244) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214830097) (lf 136352529055816) (lf 120960239239228) (lf 2214830097)) (node (lf 57729259987013) (lf 1134999473396187176) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126030764498567338) (lf 14764728356) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3244337) (lf 936846588960456724) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 9002893894868871446548) (lf 1138823)) (node (lf 1315073083908046852) (lf 1117024662070427760) (lf 990902981849858116) (lf 1315073083908046852)) (node (lf 5033730061) (lf 9298239969427482083368) (lf 5033730061) (lf 5033730061)) (node (lf 16040943791) (lf 945847187588923430) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 3342701) (lf 114362363183140) (lf 13624254603)) (node (lf 25841409253391) (lf 954842291477479440) (lf 120960372801618) (lf 25841409253391)) (node (lf 121510330785989) (lf 864793387868880954) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618513108) (lf 120959433957444) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7748434236364146507923) (lf 107214597963800) (lf 1098999266498478118) (lf 7748434236364146507923)) (node (lf 1499305) (lf 1135012667535654936) (lf 1499305) (lf 1499305)) (node (lf 778327) (lf 1117009263874277460) (lf 778327) (lf 778327)) (node (lf 14020102025499227553852) (lf 134155183489087) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10478020867438799912972) (lf 878307492667850806) (lf 134148204101680) (lf 10478020867438799912972)) (node (lf 1581121) (lf 9150548916650155622428) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 891794096455729172) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 990907376138338316) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 114359142285332) (lf 2483134469)) (node (lf 127005338443943) (lf 6198808649475800924176) (lf 9003056050843736145988) (lf 127005338443943)) (node (lf 114912858267791) (lf 864786790799114286) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132188991536) (lf 1098983323848310826) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10537246853) (lf 3424633) (lf 1044946171204288548) (lf 10537246853)) (node (lf 35737416622097) (lf 9150666003643397701648) (lf 35737416622097) (lf 35737416622097)) (node (lf 12618104422856248672278) (lf 1116994970223116346) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 945864786217418822) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 783715955829489692) (lf 1044949474168602666) (lf 14295474325)) (node (lf 94905178124558541550600218) (lf 1117024657037197336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 12818571300) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 936830095748923404) (lf 1007735) (lf 1007735))) (node (node (lf 8117288054694580748428) (lf 107214866743354) (lf 9002920932959310135346) (lf 8117288054694580748428)) (node (lf 1728707) (lf 6863008542915004121128) (lf 1728707) (lf 1728707)) (node (lf 108807751456828358694338600) (lf 105013293449236) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359007) (lf 114359141695508) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 91266713174052) (lf 11208351879)) (node (lf 7046766631) (lf 756683908678221840) (lf 1044956073117417542) (lf 7046766631)) (node (lf 63228026200147) (lf 9298113871936450363438) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255332403) (lf 882803389875388466) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222795) (lf 3441023) (lf 882796790993518630) (lf 11745222795)) (node (lf 12550856883) (lf 92363808899096) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 954868680561950784) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 945866978798223434) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677910037) (lf 927848736896958504) (lf 909834881834975280) (lf 1677910037)) (node (lf 68723570860061) (lf 783712101901647900) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 105012756086796) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 8560054939110678544396) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 1080971125838446656) (lf 990899682778054716) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 7822284270745919422504) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 108858027065380) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 882786895388868628) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899282969) (lf 3473761) (lf 7248150564) (lf 4899282969)) (node (lf 15772115115) (lf 8855256889685120040976) (lf 120959835930698) (lf 15772115115)) (node (lf 133605092909203) (lf 7600923349557583544374) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 120958896037948) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114359947894924) (lf 878307490117713936) (lf 8560172046994641551398) (lf 114359947894924)) (node (lf 16443220117) (lf 864791188308672536) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956933029675162) (lf 1135023662652096584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 127558315802728) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 864786796906020910) (lf 1044946171204288560) (lf 12550627475)) (node (lf 12953559197) (lf 8855274910680699322396) (lf 12953559197) (lf 12953559197)) (node (lf 7449944167) (lf 105012756578316) (lf 7449944167) (lf 7449944167)) (node (lf 17249018097) (lf 9002893890470824935436) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346521) (lf 1117005970372755534) (lf 8560235109484052758588) (lf 4362346521)) (node (lf 1477237857281687620) (lf 9298086847040151207976) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8389501029) (lf 14966161444) (lf 8389501029) (lf 8389501029)) (node (lf 3277107) (lf 801722104780570644) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 990900779605344276) (lf 1204363)) (node (lf 1315106069256880132) (lf 783705503086870544) (lf 120960239304772) (lf 1315106069256880132)) (node (lf 182523896823820) (lf 7822239238048180518958) (lf 182523896823820) (lf 182523896823820)) (node (lf 8855513644349823500462) (lf 105014501408806) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 3441009) (lf 107759387836452) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 1134986279256653840) (lf 127558113656936) (lf 91277957943850287122137102)) (node (lf 14832804037) (lf 8855301948771138011194) (lf 14832804037) (lf 14832804037)) (node (lf 8121147479) (lf 1044942878508122180) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496389) (lf 13086818328) (lf 114360618188842) (lf 15944596496389)) (node (lf 16711606441) (lf 131948912115736) (lf 16711606441) (lf 16711606441)) (node (lf 1827023) (lf 981902372954128470) (lf 1827023) (lf 1827023)) (node (lf 141304224719069) (lf 127550597431391) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230797) (lf 981891933365026870) (lf 7748515314347014651954) (lf 121506572230797)) (node (lf 96718788228421268288176160) (lf 9150666010240467468316) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66528037642343) (lf 114362028294164) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 120955675181068) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 1044956069761974292) (lf 4630814725)) (node (lf 127005875364007) (lf 702640711539064848) (lf 990902981984075846) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 9150449847353957941294) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507124957392) (lf 108864469516336) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1140973575) (lf 3539321) (lf 127557308317732) (lf 1140973575)) (node (lf 62126769446953) (lf 783712100156669976) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134423) (lf 9298276008120105762874) (lf 14430134423) (lf 14430134423)) (node (lf 70926621122665) (lf 120959568175174) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677910035) (lf 864780749122306076) (lf 1098971775352274986) (lf 1677910035)) (node (lf 138001394393259) (lf 6715371533333206204444) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 105015306608690) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 9002677717688710758412) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 107215269199936) (lf 990907378688475186) (lf 8117414157133615890572)) (node (lf 97926681115941660810297348) (lf 819747497601056808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404841) (lf 105014500835364) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490079) (lf 1098959680723779604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 891806189405683748) (lf 13356032135)) (node (lf 7046832169) (lf 6715398548333900709904) (lf 9003056051943247773766) (lf 7046832169)) (node (lf 63227757748243) (lf 1135002771931267118) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443662547) (lf 909832140035276850) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 107214597963811) (lf 1044926379994775590) (lf 13892968591)) (node (lf 16308986035) (lf 1116985074618007576) (lf 16308986035) (lf 16308986035)) (node (lf 12765696389844703002650) (lf 9150548936441364922432) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2040053) (lf 1044946171204288575) (lf 2040053) (lf 2040053))) (node (node (lf 1946378259) (lf 981891932425502760) (lf 1044942872669356080) (lf 1946378259)) (node (lf 1423205656265465884) (lf 9150368772665060474908) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047258149) (lf 882810539720867852) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 114358604922892) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 1135012667535679552) (lf 936857586761252924) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 9150449844055423057960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960523) (lf 122609103093796) (lf 7449960523) (lf 7449960523)) (node (lf 3244331) (lf 945837291111579668) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205152083657228292) (lf 3162467) (lf 945853783786012708) (lf 9740205152083657228292)) (node (lf 8633913991695749628042) (lf 837748700360425488) (lf 1098989367538319434) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 8855301946572114755638) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724918087124272316500) (lf 891820484734795844) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 981891930814890000) (lf 936859784308146214) (lf 3422724115)) (node (lf 65424633258023) (lf 864793387331960856) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733455517) (lf 136347495694408) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250171) (lf 120960372695122) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 107214061240366) (lf 14765654064) (lf 14698373275)) (node (lf 2072765) (lf 864776896805077020) (lf 2072765) (lf 2072765)) (node (lf 7449927751) (lf 1098955282677751820) (lf 7449927751) (lf 7449927751)) (node (lf 3162371) (lf 8560181039900245147660) (lf 3162371) (lf 3162371))) (node (node (lf 6510092321) (lf 1117010368419266646) (lf 1098999267974873148) (lf 6510092321)) (node (lf 5302214667) (lf 9298113868637915480104) (lf 5302214667) (lf 5302214667)) (node (lf 7584211047) (lf 860280998456541222) (lf 7584211047) (lf 7584211047)) (node (lf 3424567) (lf 7453331363877431509012) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p37391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ee1db847a8483084412043eb87660faa263c51d098d0b8e10a82e284ff084c13f43e987660fa21f2c3b307c90f9e1d983e6881f0ed42074411876a104223fc3b708fd13ee28d84fa89ef146c27b44f58a3613d227cc51b09f10fb61d983eca7030edc9c045538aa64e1a9aac20326a94f3e02184ae8c8b084432243c9808a0f229e6c0f500ae09129e5c15b279321d43d4c8b90f511ee63dc81cca78f00f41df53c582524d5c1df53c39002218e43d88628fff22e43ff53c18c2618f29dfc67f277b0efc41388aca72703fc9cb4fc59f8a4e4a9ddc20307494ee63d288ac87db017c2cc83ec8de3085437b86f105c54ede06d80d700510efe1d483bea76b151400e8244a763144c3b78524a1e71dbc09093a1265e4ec223ec3b708f93f169da8fc5091643ca9dac489090a3f0a9d9c39501a64b4a9d8c1f106a64ebe0b18190a75b122491353ab8916122491447b5903e1ed29c6c1ff271914a62898528a753163c2e853a78c1e18342aa53a583e61b0628987670a4a1b049d1c875116f22e445b53a18a2607cc292539f816a06f29cec58f0b994e6e20a841b1f154e668219233090e4a629cbc3a9007a049c9ab83be88fb19ac23e538ba71625229cac7730e4d4e4e7e59111090e43e28c5d1631fce121c8c5447d822a11f29c8c96d125e01c4484538f964201c454e538d8a261dbc292930d073d4e2e4ed835313714e261da85ed0aa94e1e2a2801d048d0d2e1c8834a8fc720443f15385821611fa9c1c51d099d4e0628d851d08f14dfe2cb85930eb14df6138834885a7083c169537b857630fa9bcc3b7021611f29bbc48723e94dd637b834aa6e70edc23e488d911a1e564378794a6e30ecc2c683e8a6df08442c78242869b0e441a6536d87221bdc1a640f3840202d407942ad872a0ab29b5c55d0b6d4da615493678c36185c2aa53659f0e3dcc20a8f9ea6c70fd42ae83bea6c3312466582b715394d7e3af8714a6bb105c918426f841a023c137482790de209a9adc1010076122496f93598f46049a3d2c86f0f494d5e41487a790221e9a381c5390a761c0a43cc76f06a60e2443c887b10364a9a8edc59923b50a76301838d0576030414e535586f64d4e3ba83a4a6a31d8c1ce45278a261dac293534f840a0e92397c0b5015e1cbc02b8028a69b15849a5c03125cd4d262b285dd041a020c974826d268f1f6c3e147f3811e09b207bc8c10fe503c607b81d301e14d1615a82bf14c54d0e9a185690aca48e29a1d09f0ac242829a0c25904a6413a99fd069049e435a99ed33d2446159c949533d8ac2158c912533b822a1202182c38b06094ce63c98822a60b0e1c98253378612476a99ac09708194cce28e92bb005205bc0f447e591a61f927e0cfab049e3f02998c5130a4e063c997c8730f5f23243d7532d8de61bc42aa532ba0de093c86d53298bca187a122c21104894c9e04b840ea3b708448ed5325a30610548b95319a4d2488c98c9212a4d349a420b84151f2549a6934841b1f054c8e2f4840f0816008437c8554a64315b436e85cca63f0724074531d8dea1404395531b82ca138298cc419082a3dba98bc603056a18d2220c51f01be110298ac09708214c4e1c1872ca6233e3c945841b243d4c3e28981ff260a149c986c81b261721ec43c5309840a03d2983c3790e4d4c160ff83a083970e2c1118603053e072c183530380824b1c014530187221bfc3068758878f01141e341bf840a03ba0dec1bd039e06fa97fc48b01fe04a210ec55f04394bf612792fb84364be603d92f78f8a1e4e4618792a5eb184c32052f384121f0c10e52f18ee61c92977c25d04354bb612d821aa5d714f429b83e8a5d3082401b821ea5cf082410f489191622242972c7110d011e263c488ab0d014b8e310844ca5c312240808128a5bf15a410f52dd83e6073429287b711a621c296dc3af0c9a040423352d982521e8e3e486d791361e8a366c6cd0dae1d6296bc7ab10f622f296ac6110c814b4e30982aca5a30e2c0a186a1060e1b24370c7fd11a622ca369c6d30dc21d62967c3b5259d19162c78263061e016c123463f8c7e1d0c32252cf8bda028420752c7820e04140f4483b81ca00c40178fab10764b1a220c61d08810aae1ca82aaa55b147c30e84448e5f06640d180af03d20414956472d8e5a1cfc39752ad842202e4014819903464ab23ebc51f08811e3e3c787d6a59b1f54418c86f106120ee01592c89057230441d47818f0220aa965c82b11822222420c8a310810f261d883c88fb723043ed48558f122152445c57b07b51e163c2888a8fef1e243fb482d8f0a20b2964c3b1094e0f12963c033006241a23e8c8c30fa10f262b883c8895f0ec42b783c6879312bc1e442a7872a0a9a962c033006200b40158f4b257e3d02961c4a725830ec41e44f4b9e8215bc7a547cf91821f3a95fc3b1078d1f7e45887dea57b21dc3cec8a30f394aee0a6815100514ae60a7814b00510e961c783a4a3db1bd40ba84f6a3b7017c12348c5900a234c462439f870e0e7a8e8c3b50762476c8f6841b23a1476e20c841723b54ade108801d0a8a092210dc20904354ad63a3873f02e60d2a958c98913ae23dc15d897a93134ac44c482b712094ace15c82c314c14ac615c82c311dd4abe02b92ad80b607a2955c2b9058629b21e5c04307954aa6017802d00623cb2953c1ff0739) (ReplayFast.packedGroup 6 0x37c156543fa87e2122467c8cf032552863d9880aa823058c376941103254d46027857d26a1527e13982aaa93b1e14440548786c6521a9f1c0df27c551be1c8946ea9374da4294549983b603d2a4bc7af0325525699291588f371e6c21554938242063aa48c86910e5523e1cf948d8326522e3d9881aa86750cc1df54898ee64bd2a43d44f04e20e940e781d3289552163a59418a667217443885288fef1dec9a7478784e24db2058c0b1266505060a0813f05a61fdc3c354838232056aa40c267288f058ca23417182de05c4014544786ae511aa3fc20526a51ef63ce87bc908f21a4423547d913a18caa3dc16f025e06e2a3cc7410e921caaa3bc41722c151d63578758a8e70feca38c609085551be37d834b0ccb19943ac546d840651ae3bd83a4a8d316dca33c7850f895196327887ea8c7050c18354618e860ab2a26c1732899517e2f5827ea8bb1bfc1a6545b8efe1f0c973545982c60d4c0c9545786b21d8c1cf479b8f3603a2a2ac1ef28a74c8ca10c3572841514606082b701d1513e138873f0e860d340ed9418a89b09c4a25d4190e960d32a24c163288f1bb419b54458e2e510e4558814a8832214a1fc85f097150f602183c4a8770884132543982c650de0c987af10e6148aa1ac21b28671f3441454318dde0fec270542f816603c2a16c0cd085950ae38084faa85304840ad5427816602b4014542589f613e4235850ea8471a940a484b8a843058c0f988730f5e029c0c9541f81ee21fc16986a30bfe220aa0ec0410171505e30182b9282d506e069941984e20aaaa0bd3fb282b229c31953ff8bea1d7c0b286eb07f61c5c9ff84e0a8271ebc3dc54118e2e233e3da88cea81f05b43778336a81b05b4270540b81a603ca98fd31f032550262c78244a80f05d427c54058c0210aaa01c59907d5500637584e0a7ff204446653fda7d218ca31bc17f0e0213e2318c6370e6618c29fdc1f10eda0e7a9fcc79f10354fde06982aaa7eb034c9f253f3a61a14a29f8c56d0ba14fbe4508634a7db064c9978528a7d71bd427c48a7903a229a9f4c529114b4c2c452479b908a1e6a9f3c0d304e24f9630982aaa7c71874155429f8c120a7a9f0c7a70f814f7e2c685d0a7bb099c9edc0a3050d4f662b783c2a7af215441253d58dd6137a9bec5290e2e4da64558872a6c7095c83a535d904e1efa9adc88310e14d463c587bea68b073444353418c22110a99fc567277d4cc637588b0a6471d84294531b890a3f5a987c80b0ec24c2c29452ff8c260aa297ec80d10f91cbe020872ea5db159c97952dd8a264b7296fc39526d14a9e0f9933083970ad40e548db80624bf246cd341267d14963b3852491af15a497248d5870e4c3a469c41926b92346019936291930e549be48c785824d12461c38726a12306104935a8fe7178c3f948b98ef61902458c5152635222e1d5888a914700ec96f421d8412087243dc3b5264521be01e92fe90db157c97642d1841e0b4210bc209042d0e861c383a084d70834135426d841a09b2203c3ad080d0f5e1d583d687bb0eac1ee430787160c1a118c20b046108b6105822c845f082c117422b841608aa14fc38d053d0c0e1c5830286030e2c18042a1871a0a8214dc38d05350866104821885ab083c16a481f870e4a9a1cec38707390e6e1c3839a88cb0ebc23243d987560f621edc3ab07b50f7e1d583de88c30ebc2304469875e11a2231c3af08c5138628a84e08857146421547bb903e1eea40ec81f1039203640f880c9007207c40147e9903e1fa20e6c87b03991ece43d87b2908721ec421484d90f62132408c87b10d91e7e43d879e8f5721ec3d5400b9022002a3f8c8110fe11f3640887cc8f2f20443cb47fb90221fea3c5c86f0f151e66437879890af21bc42b48a191462282425c8a3109520de451883690b722e442d485f9172217a41ac8b9106922ae46488c690d32324434483f919220fa403c8c9100d220e46988828f1b234c3c6486791a6219a42ec8d310b921164698844900b234c40247fd91a61ff244dc89b1155203e44d880e8fdf22c43f7460b9186182a3f6c8c30fd921fe460887e8eff23043bf484f9182213a39ec8db0e79226646a873c910f236439e488591ae1cf2441c8d10e79182e44c860a8a6b220c29a4881910214d243fc87f0a691f0644385348f7f221429a41cd8f7e07323dec7bd03991eee3e081cc8f6f1eec0e6478d8f6e0732005c78d00151e2e3c5800a8f0f1e1c00547838f06002a3bfc77f0015087e1048561043d4f4e02284ad25810ce61c48338866b0e2419a433787120cda26fc51509bd12de28b84b68973145c25c44298a3210a2216c5190859119e1d784668a43144c29045238a26148a9d8c1ff27610f2e1d883caa713084c9c4537587224dd29c2c3b727094cde2cc9336a7a307f429353058ede4c12137c5e304dd4cd61da9334a67719ac99d5315876a4c52974c56525d14c9e1da9326878f0ec41e352d3872a4b4a9c3c043257d4b0e2b792c2a3db14048f652c9808a4b22154c39505510abe1ca82ae888b147c22244f38a3613ca1e2c3b107890f0e1d883c288270ed4209440d876a1032205c3b5081510fe28f843e887b147c21e44438a3e110a189c393062511e61db8478869f0e441a7434987220d221a3c391068d091e108824684870844121424984220922240c3b70901)) (q (ReplayFast.packedGroup 6 0x1d94a5545cd8b9a0a12315c44701e917367038dbf0062096410b87c7112216741c88395071e025470f827f0aca54942a085390c56549c2e69529178917365f085f90d1a18842e65529871e0d5c5a181af1c35549e70f8e070e9e1d1c1c795271c4118ae6df8e1f0aca00c412c82170f8e2244703874f0e8e0e4c1c782f5064a38843938711162e33c464185f90c564b42a93c7270e222f82a92c391072a175c2ed827f01423842a91c5ed04fd5426a84821aaa43049c3d1821caa3f12cc25d8e0f2a3b0fcc2bd805107b9546e01d81270f46086aa8cc3ef0af64daaa8bc4bb26f1545625d95138b1a0faaa88c65902061192a87c483091654361e18e08aa174b9ca84c67f2a0f226c3e455058c9e19faa81c25b1c01540612c8e00a7874f0c25c5341888e4d02a7fc3890dda220aa7ec7fd102553ee1098211055111de23b84c68cd31ddc2e4863c8ccb19a433254f98dda1c5aa4fc029276e527aa7bc03b042d53d605381ef032553ce2b89386a9db0aac1568275046e1552a38c0cd28e153a63a087510c79539e34f81450971538e03e92f7a5ee086aa6dc17f0e0213daa57c761295d52ce06780d100514fe69fc83a0a6db02940b08192a643058c3768334a63f0db49b6516d8d6a0c4a847c3fb24c934961bb83a4996b07f42944b978d4a05241834303840a034c1818d2505550ce60a2869f096d0c0e1028323242e51fc06982670642539c11092fd06062e5c05a8281290e0e943ad8315067234b46978b99196a2cc48478c8e86730ce42fa8d30867317d419c508f86ae5124a708c6d8ffe202219ccb350672304a5cbcc6d06064bf490b947f0146081405a8281290e0e945cc8d2f196a2cc43ad8b9698db51fc90b80a306420c0c05a9487050208141d2875b22da034ca73831506464bf4110908f18da4c7c1ab8b35067234c2636cc6d196d4c7e5b38ac729b62e6a847d08f04b2454a8b6cc1315b62d2c5e58b9783da504219cc5ab29c50c0e102832325fa034c90b94e7054a0c84051947f06722e5c0f9830315c22b743b085f5282250645694afd8f9a1f02361d16d07e2457a181d321263e1dac5cb81f3062a0814191833901a6485ca738221014651fc14094870bea2cec57e8b090b561a840b18529254e21d408c87ff116e0c0c3619369859a19bc17c531f972e07cc191833925fa099c90b80a328fe2ce4a43931f16094c865cb81f3040a0c8c19c92fd01a6485ca7382a5014651fc9908b3716721d9ca08941916094c865cb81f3040a034c90b94e706420c54191833925fa028ca3f838f0ed60dc41d28745290e4da42d58c71273a19142c793210a7607a4123815d00320b8c17c8119254d4da659d9411160d2e5e191833925fa485c190947f172e4da405a8acca6d302d456485f5159616ac2e98c71a32609648684b9786460ce490b8321016a2af25b5c56b077d2da69b4871886732da419c876103f208140699217012a539c110832104ce084c051838f25fa02d40598281290e0e943a08745062a154c8ed8c71173e2de45b586ed0bea050c294887510e61ffc4558301060e1c4c16686a50cde2e5c17c92bb098e4b1c65dc495027531c60fc8cbb0bea31c298fc16306ae4c7a638c76103f250445e78c71296e050c43a88770ffe2284183873b0c5e097c319541186ae504265dccbb06ae52ca98fd31f289152ce5cf8cbb2892058c98f4b69a5fa53a419c876103f20814069921729ce0884190826701460c545db8b69040a034ca7382a528314bf61b887f6976f07e44014b698ec22da45db8b3f17820d5ca594b69a5fa53b45b4835718dd53b62d587610bea14a4a75c87510ee22dc45094eb0d914bf697e85ab29d953c62fa94ef8dda4df2a76c7610a5221d443988b711561b2439b85f50e2d4bf63b08b6918de512497e8528a9d71cec31754e9816a485a19cd21729d202d419c48038a525384401887ca9d308143ad94cc8673081406994e704420c5419c54e7855a34963a194cc992b0b741a543398642034c1028371074a1d0c15691db0aa61de43a0946b03f2485c04a82670426028ca3f80b3290e0ce45d18c95197e050c0b18529254e21d408c81210ffe34741808307059a1a9417c8d252576539624984c6867307e4294887510e21ffc45b880529c22f0c6398c9316da058c2d586cb0d924a9c337873702320be41668338a60702541099302a9c74b4464854d983e605949f64c6d994a32d458194d918d953860a186a1060d537e459947d82c60d5c376947ca9bb16bc96854db8b564b42a6cc5a925a1535e0a984c6a9ab1bac9be53658d3e1b1290bc3710515234e9b288d3242e106c93b410f8226043c0f454d388d6134aa68c4450891533e09b81b4a99b0dc41d2547f86ea51faa65c17306ce06d2a64c73f0c81531e30e80df0885531619b94c3900e2052a3ec805066d5036377940c853b07ec14e876d0fca204c1d0531fa942064a2eac88328f9174e2e985370ba91e7e0f7879f0f664c7aa5fc0a7297d530606194bf83de4c8c95ed2bd01d11e1e0b98786a97b036c11e82ac8f7b1ef407454bb809e08c2a51c61d294552e615381e1062552de0f99322a96b1bac38b54b38bea5042a58c84b10ed04be0b7812f036d52be29493690e2952b618294ab90061cf2a54c0c30182313a9bec76126f9529e9db82aca94b0edc1da84f4a947) (q (ReplayFast.packedGroup 6 0xa461eb8e1d0e9e07747019371085e384427d82909c0703246c283d71c3a383c704858d1c2a36fc01f856b25ce1f0c427874f03ba005c70f84fb0b9a380c2428e2105ee0a1270fc2911c2210bc2064e0387220e4c21783e907ca005c00c84b3081a103c26b854908c60b8c0818e029c1f15bc9e942918192361425192c90a0e38240d7829087af03246c28dbf0abe0f5c70a83af2592382401f92e70f96209c468848505ea3882703c68d09a9173621792ce87af36fc2af80c91b0a17349e98e09007e4b9c3e187810936042c1fa8d511c22138c9c2847b0a9212cc25d840b1c1e10942bd83d69aa303246c284171aa201046ffc1af027517360648d85093636fc2af853b26f24b24704803f25ce1f0c3c0951e8523105c6a840c98192120c2e68e21091612247048e1505221f0c3c095391c3a37fc29d83c50022547c9b94e0189c64c526ffc0c90b9a543c7104d3b8ae20f0a2e6c6df01920cbe24184d485a312ec26640c9aa6a36fc01d8e1b05221f0c3e587c901ee1e9444d8129024e0cbc6ff8e210192381c39185cc81933804a9a8e1b05221f0c07b87c9113636fc01d87cb0f4a04a4093832f1bfe388470f95250f8e22440648d3b07220e141ca835306b217e43b682e91c060b4432c86570ca6050c70a830709321ffc616860311093806a9a82910f8603dc3e4889b1b7e00ec3e587a50252049c1978dff1c4203241798e0706a60b541748e029bff03240f8952b0d0219fc1ac87631c0e0e7440b82e50ffe380ca7082d28b9b54d46df803b1c360a443e587a50252060c1adc4a10a1d0cbe2e68dbe852336fca8094f68193386c1ad94ab019250f470440c99c023884a9594ab06b636fc0648e1d0abe0cbc01d92e70f92226c3e587a52a6a37fc24586810522049aa55cdbf019238742af832f00764b9c3e588270906127c704873d875223421adce1b06b6381c39e837f065e54d46df803b019238742af92e70f961e9409484831c3e35447008e2125c2385420c8e1109c6141239ece1f0e7a38246df80c91c3a157c197803b25ce1f2444d81831c363804710952b093e52aca81867aa957060c1978e1b0e7a38247008e21093e5434a928dbf019238742af803b25ce1f1c44894ab0cee16ac2fc550d819238746df855f065e00ec97387c9113654ac34095038e0a143aa55cd51065e380471095251b7e032470e855f00764b9c3e388910f961e5433b81210bf2029c2d4807e9c030d6ca9e473d8e7a35426ffc0c91c3a36fc1ad8e070abe0cbc01d92e70f961e94a9a812909160bcc710473d8836387a1adc351051652ac701873d1c420e441ca835b065a37fc04a827f1c3e17b470884151c010d6e19794ab1c061cf47108dbf019238742af803b25ce1f2440787c301ee54d41c8838f05aa0d6c32c8e151c36126464d812115fd52ae39e82e91c4138067048e1b18f315c4a9d473d86a236fc0648e1d0abe0cbc01d92e70f92226c08c866f2a560be4a988e150912235c70f432f9b7e032470e855f1b0a0bc41738e071c0631e412582190f92203c700873d065a0cbc6ff473d87220e4c1c78c6715fe0d6ca70814303da20043d5815a865f361417a8e210192387470086bf0d7a36fc2af8c79049608643e3889105ce380c1788e071a761d3c3a38385072a0e3c1338e1f0e4e52aca92871118820cbc2fc86290e7938066df80c91c3a157c63c824b04321f2444d8d8505ea3884a9582f11c0e19ec3888e1e98f3361417a82f12a4e032470e95031b7d270e3e4889b0cf503266df80c90b9b159470f44ab89560f0a064cdbf0b9a00ec97387cb0f92203ca998e210ada3804064950d13860d7c1bf8e069387120c0c189c31c0e062c6a88e1b0796387c7048415090e384470a89df89c6141a4e1c7231c3503263d295351b7e00ec1048d3b07220e141c98395071e049c09481ed13be337464d8c3918f2270c34681630286336c06494e093bf1e946df803b2a6a04a409381ed041234ec1c8838507260e541c7868f0d2633c44ef8ca319063104a7081630286032640081cd019203143c54e018e0a3804a86c5cd2a665434710553f8cbe1a5aa86c4830ada1b6c34b865f1c2a121ca864e01aa6638846df85cd00764b9c3e587a52a6a049c0948e1b1c0235440c5953d85e6381a700c4a10523028c0f68d3b07220e141c98395071e326c61c8c7906ae058c0a18e0703260a043d68dff1c020a443c6553b89560f2aa95c64f2a56380aa9ac10101fe3854a988e02aa6736fc2e6803b25ce1f2444d87cb0f4a1f0c07b95331c0603fc32782d32a7254d434055398906122c9ec8e08aa6b36fc01d859d0cfe54d409355378c9e00ec97387c301ee03fc16987c91136122446086810cfe54d63ae92d0aa6736fc2e6803b25ce1f2444d87cb0f4a16741c88393071e0b94a9595311c0e3854970848911821a0433f870f06ae4b44633553187220e4ca97c1150cd60b8aa96c56f079554ae1c883930c8e193417181151c2917366c282f10b9954a63d68194a587011496145cd8b9a0b9c70155258bba54946ff54ab9c3e381c3a783910e8e0e3c71087270e22328a3f4c8910bf117362e68e008e7b180c14d87e90e7917366df80311c0e34ec1c881e5070a07541c98395071e096410b87c70fde17346a880ef01ce294453e8a7114c60b2c1978603064a289454986a129c2) (ReplayFast.packedGroup 6 0x14403e41e39b7e078c73e8e9f1b9e3a8c2bd83f304ba54ea0f1c6531b7e384c6b986731baa3b1c12e81e28ce735cc3398df3007e0fbc2bd864f041e0ea4028825d2a3e54ac3c0887f077e0f6c242842507fa3c447828ee509c63542339cd7307de15ec327820f07520e441c983950ce60144734824b0482090c00b854104fe370c2ee84150f7e376c4188e2d081d39a62bd820f075210546ed950f1b86177474587be8ce709743394e138ca636fc7098ec31be239a401f95311e3a3c04125848504361f2c4138eb787e20efa709c3a91b7e384c6ea8e5b007e54c478e8eb704961214a934e6b8be621fa709c3ef1cd654c478e824b1c2637cc782803f090a4bb6a19821a9c273c74125953107de15ec1d4839107260e543398de70c9a121470982490a82150c171801f021209fc6c08dc3007a08342ee935d077d384e1f783a907220e4c1ca8049002e0064171854911a209fc4108dc3041a384a78ec39107260e54120824300324de2339c03f04120fbc2bd83a904364bb43e587c5104e1e141df95190b6a19cc2f8887e8ca736fc1c88393072a194c78e95351cd654dc00c82e30a8619841218ea91d9637e4793824b2a4954de7358393072a0904124824b0aea54dc6e78ea32a7708643e287850b6a18a471d553787220e4c1ca82490a860b8c0848241049654c46df953d2a6e375475b953b1b2954f66f98f051b6e54ee01f821d090e50caa9cc827077d54de1c88393072a09242a182e3021215d4120824b2a6254946f38d81090e00f41df88230f0a16d43148dc4aa4b00fca924e6b9b7e395472d8dc91cd600fc12e9524aa6b0e441c9839507ea3aa472a866105c60bb400f801904921504a99c27f05095406a8782849e3b3c841748e688ca7194c6b98e9e9d5f025413f4d739b7e3b0c1f880511be200fc78e8393072a393412c821b0f861f2c3c0879500f6038c07384151ae63c3477080972a1e3abc124800d01723afe0d982849d5f15042ba93271c5b10941ed4653841e36fc1c88393072a194c125825d0482090c6e78dd51bf237cc02480170a82150c2ba83a907ea09fc6e185dd082a376c2078425111620b4a9988808ca736fca8086531cfa375476381e383c6105475741e387ea00fc6df821b0f961f1c3e2882711221e141df8ebf03c618a471f41e3890636fca878e2d0bba078c3a985bb0bf21aec38284cf0a0a138c26346538ca6373c6f984151bb615ec1d5820f2a1e370c2ee8e8b0f7e191ca99c6591bce0e4c1ca841b1bda352c24c84e3012e11fc20880192a4715041244e8baa1e370c2ee80330af60fcc02883ab041e20c4413888b07ba0efc21284b3090635446f684e31bce133c32c86bb10fe2224a8c46538af60fcc02883ab1b7e1d5c0f283850062548c6a08ea3043a194c3e587c51c521e543c2950f00f616d422280e30c421134745552b806252aaa91c0310756548ca93d43511a1549620d8415043a1e6e2bd83f300a21f0c3e587c50f021e543c2888b00fa01ec2da81f5018618a4311879aaa47120c018857b07e60144a8f878107ba12cc10e87c50f0a16dca90c6bb099d547e01887c30439543e1c883952a1b17b4050827eaa0718a42da550187220e141ca8ea91d9635146fc8f27075200fc1fa86531c6e106c20a8d7d1dd2025ca9154ab90521f3410e46538af6014410785dd04361f0c3e587c50f0221fc3ca878511160f7432c86570ca601f42da85b70c020ce43b28863110d51a670d84649c3f00c410e4e138af60eaca554d65819236fc6b285570ade15c41ca83930a6e090c1258249072214e400b853b00320b8c024800d078a51a470f8e12a8d337c47908e690922129c78095371b5d387e1c8839504fe387c24f8e329c3f387c10683f30af60eac01894691cda3c9c24885dd1e12086c32c8afca8d308342bd83ab28d208743e194ab8f0221fc44585e30bba10942078ee4a8d3193c32684911cc54f4e00892c0a70b150420753798a860b8a6b2c0c90786359495f52e3820219342324e5f8abe51a410e4e218ad2086a70ac76f11a9382607f95209acb36fc1c88393072a003400780110056011402182410492092c2a085430aea163c1718d651c12384e24f8ebe9c1338246d78d9f1b02157c1f9805104361f0c3e587c50f021e543c283db00f616d421280e325c538261c8839305c60e5413f8e090822384c0428e1f1c2a0fcc24f8f0c9c2b082402883ab07220e4c1718e150f021dfc1ee810101fe12cc2408e629c3f127c6f64e118f861f2c3bf87a5014a04a26b2c391072a09fc6b98d651a9638441f98051081e087421287c30f02222a70ec4671c37215c3e54e158f8653da709cd991d5e38bc6ed8e5f07560834041805101fe383ca7b4e119ae6351c6b28d591ad2352c6a983ab041e03fc028808f043a383e3c587ca9c131d3c0ee8491093e13da6dfc393072a36162cc805f049135461c98395081610342a0801704910f5e00b80b88193032470d42d18f9a4b9a064c0c91c250a4602284ad078903260648d8503c61d4c1eb8e1d1c1e382414884a3099a131ca9882d101923614251810b270a35442718e1085a303246c28e0f1c1236fc01f856b25ce128c3e4889b0e9e1d4c32382d11c4219b40858d511c22138c28287050cf6380e35d84d485a3078c3a9865f0db6131c265429181923614148849b05a1)))) (q (q (ReplayFast.packedGroup 6 0x556c26884bb1cc532ee2b5803f0752032465d8d8d84a2549a65dc2f319760d446a580ff05e615ac01f80c9072a4b9c3e587c70f4a209c3f78f271ca20dfc09383bf049a0a3c62b85f51b0301cc1644d5385aa0cc40c9948b1185352e2b5803f0192082c4518d378c9e03fc3e187cb0f9203dc3d2889b05a60b5443781270d0219fc17f833103da1d740c986c9116e1ec265dc56b007e0ea41a880c904160e441c283951a6a36f432792e71b6e36243e487cd0bba0a3c44d87c1185a0df434085850b020cc41998b590e1a220ca944b7382062dca657c56b007e4b9a635c1b30e46143a5b9c65908cd2d8e6a98229882a35da113c0c904160e441ca8229044e1f043bf85d7010209fa583c2eb05f22bd636f84d48a6b0aec1174189903a22fa029c2eb1b9e352c0298dc90312360429a8df09127226c449453585ea37e457a8567008237343a783910e8e0cb429a80f90206379c5838cbb035e04dc3948cae960f0e441c78ded035e126c5b98359193514d6196864f05aa03dc454853495eb01042418d8c8a6b1a043888df2831337240ea81dd02320be40c481b904df1b7ca8f41898cde373413786df031237c214bc0c9070a0a4c14a9344831303241c88393072a0e3c196818916a62d8c5b78b79051e0bfc3b486c5117e207456081f7074106261968391072a04840c4818715ca34dc064839107260a3c14b8af501920e441c2838f05fa073440d8aff160e1da41d0426f9b9a03241c883950a6a370c196826f0cb2379c6e2828f185a12646f6426f9b9a03fc29a8dc3065a0ea4064820b07220e4c1ca82d50fea1fec3ef8dd504de379c6ed8ded09c6126498a8c6b185a37cc2eb82290ac61f026eac74f0e8e216423384d71baa1a4c283872a9bab37b4250850c80a70bac6e783a91a9634dc6e480c904160d4474595011bce196408182f105e636046fc803d0ace0a046f98dc31b8a1774147805310b21f0423285750b0e10542598dd51bc2376c21783e4aa033a2c17882f31b0237e43278567007a0d441d48d4b1a6e032410582811be6370c6e285dd051e37b402987c10b0e10546ea8de11bb610bc04b84e30819014e07f80c9070a1e9c3f187fb001609b413582d30252049c0b4814303da1e343d681928017082c043805300153a2e17882f31b02122c6fc4dff821604ea6c6c4851bce37b40858dfe85d7363417582e91bf10bae6c68dcf05d637c66e18535aa1e5462175cd8d1be63634a988de72a02352c6e782eb1d1636041c8839305c603e400c853525ca37c2a8ccddb082a37ca29ac4850c9a0ea4064820b1152226c3ed884f08ca119c25984d70a6a4c546ed95430fe514d6064820b0bae150429a83eb0b0e3752175c2eb1be522563bf87a085d71524aa58dc32a62379c242864d0192177444a80092a3236041758dcd0e221a0445487db2a8609b244ac5492a96370c2ee853b0a8654c46f384850c9a554c6c082eb1b9a1c44aa48894aaa71524a988de7090a1934aa988ad2aaa1a02aa9c64d2aa555563888df185ca373244ac3a90192082c44a88ad0f7e17e433c857d0c421aec2e58df0aaa7121caa4c85708ce135c20a93151bb5550e1478dc4aa571f3c11755019b1a373c2b18df29b1b36342b5952a9e0b004400f80b89dab12cc35d84d29b1b552417395432aaa00fca9880c91b1a5404245821b0f861f243e7889b2aba013caa982e51e0a39d446b84150a623b54117950f051e38c2aaec21b0f86213c080955b0c9a145c232550185d23c9c20a8ee905ca5402aadd54f043555661c9838f2aaf1b9c1944d8daa6236941748dbd0c9a121401f8db704361f2444d88d705ca3632aaac0c9049a3624064824d2aaa0ba472855558192093401f953125ce554e7238d3d2a9d55261738d5f2a92363aaa8c24d1c75553e326848902020ebc064820b070a1f0c3e587c9109e1e9444d846508ce4b84093867f0d021a7c0a286eb02ca07b43ae86c9117a013c40881cd0efe02242705549807654c474880c91c76093410d87c91136553c71482811cde3a8caa492e589121934972554f819238ec126803b2a623a4410d87c911361f2c3d287c3109e0404133954f09121934970868108ce060c38284d70a163a5aaa7cea905da0a12aa6c28f058d552e1c883951d5d550e17395432a62552c6d294ab090a0ba46de54ab807e0ea4064825129562342aa5d543007e0ea40648251043a1f2c413954b09162342aa5c03f0192094410e95312a960ba4784554b8f96209c1d4848711a1550e064825104321f2444d8ea32a8655261748ea8aa8f38a4aa2c28f1c75550ea988e910c9a0b941738e6f1b1e122446b554180f622342da4d539aa6543c6b4553d8af616d2a9dc2bb05862b9a9aec65f26e5078e2b684a525810326064935d03c554de0d7828aaa6b152413f552b8aca3a8a3c9c7930f8a085aa92c6db0b95547e25084d4aa3303fc0808dc92a62379a9c9c6bb0cfd4de6251813aa67300cc1df933900f54d761c9839504c64dba74fc6db09a90296052877e9acb1e5432941e39aca078c74f855f0aba373a74fce9f0ad637c20f1cd6503c6032296bc7ff0f6d3c7626384d29e03212c4304ec78f9a0862761c1030efd3a2e1c8839302120b8a734c14526ca38b696b815a9c270b0c15d8c389b7f18842da4d73896613426a8c4e308f119ce24593928ca7) (q (ReplayFast.packedGroup 6 0x14e42ab8537075e19e48248fbd0c9a082412e888120464bcc2bd878110fe35f41fe8425081e40b2440c3eb096622024f2c25d0c9a040ca348e1e91030974326821d0f861f24427889b08c2135c82085050e0a1a0233cc5390aae14dc6168fbf1f6e19e47d9897908323ed233cc64d075e15ec1f989e508323ed4208840f09ae10946be882f105a226c42a888108c217cc25995210cf130b612e821b0f861e046169039083240bc207842f084a35f48124c2d84ba086c3e287850f8608241d7864d185a10646a2864d04ba086c3e4889b11ae1f0c4278fff20320fac259846109ae40a46c5c5050702141a616c64d04ba086c3e4889b0f86213c20884d7185a11826c3c0e71fb135162bd83f310fe17c42da4d419a82155c6a24d7d8af60fcc02883da9ab319fc35d8d589aef4b940c588ad0f4a4b826acc64d020235cc2324d538612091a6a5c57d29751e3e3c787c09a8b19340808d45109e22a4701867e9a8304042ab8537005600346a08f4f04ba315c7b3865904361f0c3e2884f0f0a119425983eb09a23e0435d8d478af60fcc2db4d418aae350486a8d4718ae47323c1c7d10f05351e12e81010056196410d87c3109e351663584649a83040429c8557001e3504861841921761044207897909ae1094857857b07e601441ed882f10aa31ac2314d41820200ac1d7820904ba086c3e587a5024e38440348be51a7f0c9426a4d378bea33d262bc2e50515307e2ab8c1f18ae4a948698fa525d2386c080802b25d21f2c3d281290316480c26684b308ca196417291ca98af00ac2ab8c569a6b082442c87cd1145315e62b864d020231ac2328859109e1e9c45492e10d02060c382850f219531ae25984cc98af1934080820911461f0c3e4884f11361194616cc2d0cfd307e82290471f763cec32692e90f92226c33f8c1f185b1aec6b94c1f8c9a4ba43e187c9109e226c230868109ae1c14282903e96c71a4439349df8d6e535a4bcc5390a6e10bc1f487d3802e103a167c10305aa0b3c9734585845e0b24134c7ef0fa508b6126821a8117014c175822d04d2022c17c8585094239e22c2c03f0ad64b9c3e587a50f861f342c28979094236a24bcc69301ee0ea42418395071e03fc09484a109263bf432c82d505a60cb41ab83531c66089c620458589423992045c05304d208b424182eb011635646a389df06a215ac01f80c912f235da045c05304d208b4175808a83131da41ce81890d89022e140856b007e0ea424180c904160e14179808b1b1634d46c38db71b7a177432792e729561f0c3e4887f113616142c086810cfe1c1c3868b0791060a5e45986c881170bcc14083510ad600fc1d484830192082c1c2829701fe2c1c71b8d4525ce1f0c3e587a50252049c0f6804f02ae1dfc043808b28264db2583c28106a215ac01f80c9160e38d497387cb1a6e209c1fa83be960f0d442b5803f019225e6973864f01fe0ea410587c30f961f2407b87a5113621bc34085f310fe15f469b8dc2852f15ac01f84830192082c69f8e6d2956228caa78e63091e3992134c22d0906014c17580c91caa363c13482fd05fe2c1c60f8ea316c600ec1758e5501fe357c1408e2925ce1f2c3d28129024e07b43e387ef0f92226c3e180f70bba0d446a080c904160e141ca838f0c9e0b54340833106661c346a981931c760a5c4bc87ad049a507c1634c1f8ad22d8a583ce9709420be2134c0c92aa203fc01d8b591d52085c07f87c301ee0b4c32c8e9109323a5a116cb07045a09a46c74b598ad2193c10d82d3059f03dc3e1426980a609a46af82cf16b22d8e1798ea896b303241408e29041612247488e9711463a8c71d87c30bba09343ed87cf0fe609b474180051c02138c117854908f2161c25d8e7c859f03246af82812a8d09a66af8b6305d639540648d5f04d20a0471480ff06a2082c1c88395071e30b461c82f3059e3aa41be837f11462d6462b87c303e203dc6a94b63850238a4aa280c884d30a0471480c907260e54aa28c1e845b2c1c02982eb045a351c1758d5916c603fc2b5803f07520d44064820b072a0e3c63582f31afa193c6a582510afa382410d87c30f961f2407b887f0f4a226c16a81290d0209a40f68d53187132ee3c6881298d7122c4efc2f31af908b6635822d1b16122c1798e6c845b31ac65d822d1b4a121c24589df1e323c3477e856d0cbe1b6c1bf869693bf122c24380ff197615ac01f83a90192082c0d98dc904361f0c1798f09009e1dfc04789df1dd13726064824d05e639426d2c0c91b520bcc6de8da5049a36226d2c4851b4a15ac01f80c9043637243e1852f0aea161c4158d9509760f941f58425003211ec26b84e31b32023c203422d819209442be822d1b5237241798dbc9b9315ac01f83a90192082c3278485043636943e1887f0bae178c7008d98845b122c06482510ad600fc10d87c30f9e1f6c3e683a9045936360f8948e845b03242be820b05e63c9c72885dd051e1f0413582cf045932ee1408d8709160bcc71b4c6b850215ac01f83a9019232ec6c38d8d0502389c07f856b007e0d4406492e71c6a1f0c3e587c901ee1e9444d81291c66370c6358e369b87193c16982d50d0219fc17f94490e1a1b2445b8808997715ac01f80c91976093c10d87cb2a72032417994ab049e362c7368d3f0ad600fc1ca83f11cb638e41478bad064a) (ReplayFast.packedGroup 6 0x44ce28e84cca03f1d9c7fbc5291f774e8c3644f8b8d023d3e0c18e7c9e5b193c3404f2b89464e0a792c14503f21d84790d3cb0a513c3628e8e6c9bab12546ea4efd809e1dfa3a6c74d0e8a146c282850703661c9a776c47b27023b2e29d93d29d531b7c9c147898f122092745c49f0785104e28d851f014217b42094e7d8e0a142a736d39309a5396e250872681971ccc29440c7818e032c3bf4e33916e1b226e6c51d0a363732714d3b90d01389e6fc85289c374e1c0774df39be60e82708c76b27a237e645286349be74fbc40c4df181c611426f6c3e707ca003429b92be9bcf0a3c1174dd58a3a146c6ea4de18cbe4e026edc1b50a0d3756085847a9b9b0edc99d45358b6a14d403d47198ec21c626e4c4b907e61b226e1c70102fe0d326dbc35906ae2bfa32bc6570dda0b526dac6c51b674e8c2944daf80be500a6d4c36926e9369612f95029b3f015411742d185a221626ccc5cf0ba218443694d958b1e354a32ac6550cb20cd26c7d2d925d135ee5b988570ff1350603283c28c4f1bd4279445783164b6497341478a82091203fc5ed0821019602180450ae20f042b78679009b003400780110056013424481470202155c29b80651f4e3d3c7d0825d04361f0c3e58781109e1e5403f8f8107d20fac21284b308ae11a426b85050a0e177e1c1828a88af12242ab8fa104ba086c3e187810f961e543e2878500fe3e043e388910f4a20ac6bd8d7f020214cc298865108ae19547ca89791f16101c0028089011a177c0ab815909aa073435d86270b65177e09180790306038c28784530e0a18842fc407f8bbe3e52032c00d001e0044015804d0912051c03290d50a72106485d840f084a01fc22cc25f20f101fe2ab90c312f242bc2bd83f300a235f441987810f2e222403d85b501c62202032c00d001e0044015804d0912051c29c85570a6e097422c806524fe103c212821b0f861e046be9261085e4a4a032c08509124a8c12e8209020200ac00683af04361f0c3e5882b109e1dfc3ca879900a249841f483eb096613046c7806500fe039c8cb4065884a014493080851e4e3cac0329293015210d40c185070a1e135c6a08533080d363e0908d8780c602a222cc00d001e0044015804d0912051c12e855704361f0c3e587c70f02213c3ca87990fde224422c48818c42114a313c6270c46221a22cc4890a72155c29b8881081e10946be8d870a72103c2088459230a18a4164828d1b170a1c145836504fd11666c3851b0aae25e421984311d9645c492d862909d2100422980ef0402133426c84b308b1361e0738d4512f245c2440cd871102106493c4d87883249aa6a2c0e7230922062ef888101ce10648bd4881883245ec92183e907d610d425984c10c521064774917b1dda0b241468459030602a404191330b3f09fc1b5828a88b3143c28387051a8214cc2fc4147a5424a947d29291028e106493e41479e423c9429c800f0822103c274843109aa13643728758809b14e40269045208e3eec79d92e9207e1f0c3e58799083240ac208840f09d2135c79d903f083240ac427864d1b5e36cc81a8431028e100626a84d90eee1d620a3cdaf1b66114c21880e3099a13642598400809b14ec29c85570a6e167c026814708b23efc817825d081e086c21287c30f0235f4812842f2071116629c85570a6e11647da840f1b0e35144404d8784be3eaa6a2c42511121e046be8fb3085e3eda440c5571f6e25e47d98e031a8d116612e821b0f861f2c3e387c50f2a22443c28459204e1e042ef901907d20fac21b84c3110218a47ed4d4189ae1bd4200c4690eb200242004c1f8a0a05d42874881a05211544408c1f0bf21c14635c5050a1e30b60ba84fa910340a444085f9183f14bc70185b2910336646ce87050e2214142878fff09da06ac0f445df87e601446be807b084a038c22544598822103c12e821b0f86135c427864d08b231ac234445984ba086c3e18781084a35f428d87cb0f32002422c901f1b2a406c27484311b0e10043ac84d989aa1aac266445984ba086c3e587990a360fac21784391b3e40cc27484c10eb210040738fdc880302a40c1850f0ee213520a3cfbd205a1e6c20787c3084a1e046be9023085e40da026c3af07f2021420c90491f7a1934104879b0f86213c02685df0bc2178c7e881471fee040c3bf805120460fac259840108d1051e8248fbd0f361f2444d87c30f9e410412e82090c9a36e46da83af08aa0b3422c804f1a961dfc17d814705c60d0c1a084fb09b21afc35e94ac89b319ec382850488b33f2418482e304e20922026c79b0f92203c44d87cb0f321f0c4159041041219346dc8db5010a0ebc43f85790aee15ec81183e9084a101c26b845909b613643bf804d0096141428387050306362c803835f0cf602a40fd876926891e6e12e8e1e8b3f155c29b83af1e7a3cb479f820904ba193444087c30f921f1c79c889b1122167c799857b10fe176c3cd459f87d20fac259859f1e6a10bc79b459f884a213c415864d04120ebc2ed887f0b3e135c203800908d1167e28287050bf2167c33d46798a72155c29b802b001e00341d78c1f1a8219e479e8f2d1e7e082432688810f861f243c0884f1136235c7978c2d1e6a176c43f857b1e660fac259846109ae362c79c4c2d8822103c26b842508c235f425983eb1e65220612e821c8cf3))) (q (ReplayFast.packedGroup 6 0x1f1aaddd22307e2492a6cfc5871b3d44be89383f1225d56e63fe8306ab6f49ec7d18417246956d63f687c5043556ce0f895b186b2230aad7c44901e15606434881483831b9cac0419790ce50c20cac1950382065a5b1c74b0e862d8a0c8c1c7032156b61c481630dda5632ad5c7ff2a3156a61f480db054d569eacc805f0c3a507a284c4fb0a11569625984d2ab471354269848f098d568602d8246ab3f43441fa909eab3b127c1e2559b864a134a7a6d09f1e9a105c85c5567aace4332accc05f0489560e02d9582a9fb1da40fb94fcab2f07dc7195575aaea425aacac05d09860faa3c8c02f0f21564e3149222ab231874224558fa06e18a481a558d8d42050c9a2558b81ce3d1aac4c7672b0f07e42945585909a22f2ac1c30f048d560636f8572aaf355e4860557f893e50f2abec4352af7017c1f44b978ffe2e5aabcc629217d55de1f890aeaaeb0fc4852557380a24ce2a7ed4e129fa0e72ab8c49113bd38ce1ce8e33102d55be0fb93f2aadb0784077520f87e60fd4907481fa7624c3440f53f38ede4fcc40f488d911a01eaab5c431259d55a635086c8aacf426c20a90b4aacb21d43508e32aac705cc1a5489f8eca1a8431786c9116e227aab0c0d3054d557e43b88a10c5d557637385d29e8b3d1484a84191e813d1620d84151e8949fe0e781db01dd3e9e91c927f082e3e9a3c8c04f28921e4403d555b840206d2aaac431264d554e32780ff05a9554610080eeaa9f03fc70c4535809e208441488230f9e1e5c3c285349aa714ec29b83091aa60064171472f84221cba9e9c48927a50b3e32c82ce9b1f00dc6c7549fa9f6527aa76d36729d953263a594c888af00dc22b4d778ac235da6d2c5591b49505e3b69416a57b07f495e5549806e086aaa3c03b043538262ae8e08853b0b0c14e5473819a51caa26c36b289950c60b69430a8a307eca2845258a261492aa2c76725a1249635b89248e9b31e43a64d4b84ae352a23bc6af08ed4c861ab9320aa2f1254a8b478786da1e1aa2bc1f128ad1fce10687f29147082445141cb8d42072a40fc76f103d4d0606a9340a3db146c8f65137a26e0a3c8844e238912388aaa1c0832a731774136552989c610426c3c3ad010a361c3bf55278b12162c3ac4d2584063492a8cc6a1060954261388dc2aa0714a4a58842c96d31dac2fa8b69296d536600f801101da06a405c54d782ea13daa2cc7510e9619b49d354418a8a14f42e5543580ba0f9aa0fc59107d14f0e02c81e8a77f030c2145249a77e49241f99220a77f492490353b986320c94121539781fe37829c9c57d045d49261fa83f124914e0e1fa83f121f94bde97b8078a703093c06453658a3e03540f4534783ee056a492c49329ad248e49189250aa94cee0f881fb03ee286a999d1d7082a47a298fc5ed0142140420853058c2a155295ec2bb01824af49e852ef813e13ac20852d98e861d2c3924f0d82ca3b2a776c1f303213b2e0f981929d7707c4a2c4ea98ece4d92740d3b1057e39b643e881d2609388e01d93d29c3f0eac3c0887f07fa35f270cc64f05a538363b381f926660ce2704c3ef278d381642784649bc300ec96c821a9bab21744594dc18ece53626ddc20911464d1c3f94d9d84e24c7a69cc8310f951446288851d0a3e36ea2d1c6bb270514468998d9d1c321444711864d006209742af851d0906086c3e4889b1cd914462ce85112772368a288d3930b46367470c803104ba157c17485111c12086c0ab87c301ee213c69c4d9d9b8236747114dc18a3a146c1db933b0a2237546f08483091611ec9c08ecb1b81378612e8e1f0f92226c327855f1e1937562ce8dd51b45370628e851f1c19350e2b883ca9a7319641698465172e1a949e145a3820203fc2d18e190cd614422d1c51d0a3603e408084811c311686244867e8a23147428f8e0487db16742d08e8107da507c6d143ed8af615f42d18e230b423a041f685790aee14ac298851d0a22146c0178dc125de1f0c3e587c9109e1e9444d8d391dda386269cc1010912119409384670cfe1a040a286bf0dd651022d1c5a11d02129475445a18af615f42d185a10906122c2438e231bc238622d0c57b0afa16843478e228b43168c01e85a11b81169601e83bf104203dc07f82d329c24e5a1f6c51d0a3e350c1f68d388b4314ac29885a08b4715ec2be852b0a6216746d18dc11baa4ee401f8e191c4612142d0c5a1277e0efc2d194348b4314ac29885a10b4a542272ed5070435381672e83ed1c09386628e851f1c320fb475d47918f9e1e42976c03f25d9370628e851f1b815406106828f0fe54ee636f93b8a95b1e5c41954ab809e538a9dcc51d0952132a6d1d3b91b4536b60d7851b0946141a6cec4931bc11616147858491b7013c46d44139b3a104c9ed486d806e21b26cecdad1b3a128c899548f86ae0b52a34c1b10a0d51262be804f04ae08ba6e0c57d0af636ee6e083ed1bb123461d7848511a136766ce84191b75504e24f85069b5b504c6d64ded8a3a147c6f64eed89223bb2a0fc4a722653b3e2ae83f504ba16da740c51d0a3e15f42bd8e0d9c1a0fb47404e238a3a147c71183ed1d9d504e76e9133094e105c74d54038a3a134a347d1330a3a1a3c26953ef8a36147c99a43db80aa161c1ed53d38c9a38a49704ef7a7723bda3a6c49f0e994ee63aa87450a3e18f422453938906) (q (ReplayFast.packedGroup 6 0x58be0ff962eac63339ca7e8c8eac5f07cc0fc8ac2ac0f59ac40f8ccaabeb179c13f5305ac6a2dfa30fc74b0e860dfc30f828516c61c9c109962f0d0e330400e9304aaf715b4b17556d840202d407754e58ed658c295bc59107c9337e0e8956c829f03440a780608473207cb34401b8036005c00682392572018230fc37f0c3e179c142486999de2e041ab8c9e8a9b07c40fb8ac905722afa084c75109a6135495b80ad0a9a185406a810910d258f421f84c708d61042434c1090a9a186495b80ad016602d426a84d310d21d5c0768cdf097e124c237846b092a4d940c08365050a37061a082f899bf277c3a884c72c0e0994b1794410a7e4aea084c54d0c2a4adc05680b3016a135426988690e960ecc21c843507c612eca4c84fb198258bc9e7856d0a7e00a4084837f0262599a084c74b0e860a14393827f0a160d2c08484b09983099418b965e8a9b4adc05680b3016a135426988690e961d4466f96710c3e1124b3782650a8214e42a685e72c7a52641109387050a55ec1a8957d29ca568c26392d909f211bca1394b304724c246e08cc0aafb017ca0f52b789aa134c434875101e20a1c2f3861f01aa10d421880ef03a2568c263849111a5370640f8c85163a53f467f4a0386fe1a1c9ca4869864257d405a80a3256e18e42e2957d2c7a18442fd875109a61354b3d84c70426084410a846b050a0c4c1a883651b82207c1c38a1113e6268450189b50ed21a844344dc1939a24fc4ec8dc1139159ee39884d2ac7b0744b1e47318ea2131c39883b7274d55f6afa92b70b8a184430680ad0c1e0ecca0f83e50036155426a962905be0b94a9952b7815a02cc269957d04ca084495b821109a60c3c4ef83b72cf54ade95b92bb2cf555f631f860f2af9167e2cf8286acfb2c440f68b7eabeb59cc07886390ea2134cb3e80ef03a257d4b3986390c1e55f4b3dc4d509a61d4439894e52cf6131ab3ec4d509a6183c308875103c2598c39894e5098e0edcb3dc4910ae64e9ab39c213050d187e30f96712ce559e66639669acd233f2b3bc7690eda340ab3acb8b05722d5a660ccc1199159ce2c98264ac6b58d45cc56718eae1d2c3aa87432a4e58bc29c861eac6b0ae45ad4cb382ca058c6594cdf8a8a58d2640cccb19be334ca1f8c80acbf1d5c3a587550e86597ab37c5e5081d33066668cc116f559b692b83f1245d59ae6968ce905723172b34c2b91889599e28584b0accb024c04881e8acc701641f456618b5e2f72b2fd37f049152660e79498acbb1794993565b85be58a2a72d4e509a559661b987f6acaf1d7429456558b3a0992b29c1210ec258c2b28c16525b94f369e68312998333049ff8cc4ac9f1d740f681212b2319dcb1f542983da50a2398c731098d200e30995908f2307e42928875116e1d9c0a1879110053b2e0f9852910ea21cc3ff87af060e071c765556385be558ab26c2df0cd93eee292869f1f7552e61098211042a52e2b25c21506255926426881aa0a3096482856478b12173ab22c01b07d1590e239866cac8320740fb839c852f1da414b4dc9828a1a7c0fb876906b2230c40b885f116e3722434c51928621bbc4344191824207dc1ac88c3102e206c3d487b3032158fe0a186a11c5956aead587b6ac7b078407a563b8ece07e42898525103e3c8443881870f1958e63cd8d392a3958de0e783a4831f04640c756358a96187a9e4d3c90a510d9e0b983672c670b5c1a553a3a7461b1ab18c1ed0a5221d443987a90f5e06460c8815a90d321a444c562f8b12172a982c6192609137626e842aac5b0b7c1a5562b82e636a214bc2972bb958a63a5875108da1a243365627808204eaafac3b70766131a3c8c7912ad142ae0fc85252bea21d242ed0ab07e2427214bc69f10ba0a5a398c46d09a91b2e10982112ac11b1e36587310d8d589634f86c8a40b49041fa9204ac471d842905621ac0218fab0fd4b128e5211ea18884728e5587627d81d9098d586e1908beeac3307e40a193caac2f0334a1fc149287d585640387b8a87f0f3c352943eac27123c27d560b89a6582c26a5611a70643dab07c1011bc155f6abe8264ac1b124426356078ea255f4124805b098d4426b039108ac1711ac4ef5109a17e093488456098fda1f12b03c25b04aa414282ac25f04a6096482a557ba49255ec13256058776108ab01c1210329501e28094069c5b38b436256018c22112aaffc44b0c7d4f2e9e58522abfb054c18955fb89f6123c287549b86e651b238cc1ed0eba526c38c55f9a522096c86155f7814e3e3aafac8b704be55a23c8c7911e412ef60a18145177957ce0fc81f514ad52b6028951d295a01ea44fc5a9113d57c67c883f51edd57be16b82f8a87f50fc21655ed84024d92af5c359103d57a60fc955eabbb0514aee55e785ae36a2af2c1c7254d578e12c909cabc3097caf0551982865462af0c259217d577e3b38bb6abbb0f3c34f84b8abb7050c0ad549d87fa5272ae1c5a92b8557662249248abaf0fd41f99092abab425c1fa90beaba716a4aaf55d18af6397aaafc76b2abe14a2ae7c6950ae5573608881e8a9a7534c26a55cb8b0e0f7aae4c17f02ee11faae3c49f2592124481f81012529571624f92569eaf00c43cd83f300a24be27a9cf5307e63d5aae1c76525a1570601f821aaa5754ac3e155bfa51e0fcc92555bda46a0fc492e47e98fd2) (ReplayFast.packedGroup 6 0x58bc09f8a25143657ac51a413f8ece18841258c33147655bc51e8a6305962a2453e9657071a1fac06681630dda21c496e80f7295e2014b54813f1c324c82b1ad50d050d30ce54a8a851492241e1a9956e91eb0424b1a96b511ea241cb5c94b72d7a0adca108c32ad7b508465056b9852e5acab5ac1091576291c54983592d855ace1b2828aad63128c26a461f8c3e5a9614b9696acab07dc1aa8e32a9535084b2b461f862e187aa40c805290128ee51d8a3d06ae29f230fc3210c3d50fe2fa94f88c3f595408492ab2a76242cb52835106ca0dfc30f95cd287e52a464f8c3d02c65aa43d694f4a87f0adc5ae80a7287d187e0fa82c30eca52a464080a70c3d5aa63fe880529c20a3ca23565582125a941a8837f13d20d94a9d96292556325448582971c6628f453e828704ce179c13f9447002e2024b2f957d916e5954ab44e338d4238cc2ce957cad4b0a5c145498b8d0e0be2485c90b131557fe57982b7162d2a8658896b9145d1836b4c8a8f15422ad453a8a8103ee1464350835529fe204cb4742978212183430882972bfd5a663b49698acf7030c0608c4cac7731f415b8c20ac6b5ad4559543b861e099251dc35506b228ea551d43b25a1183655181090c1a1d0c69296aeaafb50eca7e4e139c2655f466c562983ee07b451e55cd99020adc631557d856e314a533ca8b154e0ae45334c7b83fa149263bcc1b18ee51cc63d49bd83fe14a2306c3170c1a184414b810908965a744de826493d35a9454a460d86420424a9d89e9062e1832660c8ab0e251836084953b0c1a0a5c58a898a9217242c16196b2962b1d9ca1d8bb692fb573401448f597060adc5af460d82120c843068731962a28ca306c60d052e0c5c55180b7015e0c84b5e88f502124aac30885fb089625f4b4e87312afa0992551c109052e0f5c660490798ca0adc678460d82120c849558a6d1212241c5018611154603341908a930ede0e340fc860d0a261d2c18b8a79028658a4057840f0a5221c4422878d28e6057455784f909fe1352501c74b1406313c9d35629948e57ac55d4fbb8ece3eeab0ec2b91471572e08a847eab0b48941f8924c9217242c63f5563ad520a12a54cb8129170aec5aa461f8576187ca088c28a87f07d416182b718c62d7461883591d76522cb474c8199de0aec6204c598d4238ca30fc2bb0c3d313e1bf8b62984b0154ae549e980e65a024dec611042255f4b1a967a931729c4b588a7692170aec60d429786420a5a474c7612a0515360fe901e852f0a5c474854d0c1a17142c4874b2ac6153c4c582b7121624724c5c54f1216245214bc54d0c1a184447493270b8a16242ce81090e960c5cab183b707660a5c47d88f111ee23bc484961d0ed223fcab4958528e525f6a54897d056e32024bed4a9184a3124627943f18b10a5e47e88fb11ee242447c829711cd23a62a685c502121354269963b06a20b944749629131625f44958929274d25f64be807313d1262e485898b2d824e9a4c5c81f1235242e485897da74e01ccb5f490b80e626f415b897c91eb276415b898a91d30d44172837f2c5223d447493a711ee55bc47348f59202240c9d348e9921623a4af588f4ad872a4cb2dc81f156558ee2a684d309aa0424142965b076658ecb5f80732d83247415b8914ad7f25fc15b89bead7b2c54b5bc07313dd596e3068eaf04261714b2d93a6ac77183475780950426134c30885c52cf604f40ec81532cd20b7c9d3890311f623c447b88ef121223ac47380cd071658ea64ac7690eca2a422a6c2630b1259c4a2085cb0a7e32542a656b3856e308ab58c2b914bd325605780b70c2a0df41428eaf02e6325401484d301ba4aecb55c3e300c11536190859d2af61534b40810900e654ea2a6c3210a994c1e3a58743260d1536084854d2a75558e1be956305095a9653782b91571558e1098eaf2ac61552b40d6ab2d49187e2fa8c408a9b04249bd92ab062e187cb4096b3152229dc5228ab90a9a5ac2b59c2b90eca28f45388a9503da050cae19569051e22f445987ab0ffa20140ad9519288e046416696b314f95a065318a6b1472297c53796812d631a841ac8e32a6f72a1c9bd8a9aad5f5ac4b5782c32d6d5ac6b588ab0ad772c44b5cc2b715d95ad662e82b719d12c5658a82b715e15abe67382b718b54dee15c8a64a5575abc9558ced056e3182955d2ab26f55abeb578ab6aa775ad4a9d8a250572287ab5bc2bb18755ad65898a31056e2bbab59c36505f15ac653482b9151d5abe9558a92ad5b0a141d28095039e59a2b55c2c3057630dab54c09501710086009802101715a9e62282b715310f5e00683d6ad4b311c15b8cc8ad4702d4b4b56a186fa04b40da561d8e961d44b0e569f87de54f2b4ec5c50c7d5a6e1bf828aad331d746754731a5761cc2a6ac50309a9331666694d5198957363ab8755021a5732b4bc37d05155a563b6839cad270274afa5691aa3e1caaae9c5f52ba55a3e3b4839cad1b2dfc64e835719d50c060a1830096e30d545b84c5185723142b45d1f30c5247c2b44c417202959feb3f84faad0f17d49be568581aa10fab41c7670ed2339a719c7691c655a0615c81f703e22afab3fc4f908e2143ab35c0d100c159a63a58281069657d26d2c57b1b49599e02892fb80624beaacbc7692b2d4be601892f9042d58d602d965e992b1d2c1428c952be9))))) (q (q (q (ReplayFast.packedGroup 6 0xaaaadad3710b1a598c02f92d2858f56d4163574b8b1e091aba4c65d0cb61d62ba3c26327515d160968133276d0a7e066829e91ab0d6498e46a98eda2352353c6a90d4e15529a3c2c326350e860a2869f0ed20e8440b87a910be22dc9a3833909121b129f4d3e9262d5d0e39d863486f70dec3fb4e298ace21bc3278e28ae7f15bc9604e13ae7e2ec452c82b717b9299e7098a668b2b16543ac5681aa4e172a9bdd68126f55d061f89162ae7f5cfc16182b914955cfe5d482bb14a15cf66d782ad0c3a4adab9dcbdf14b60b0c60a42af84220aba9fcd3f901d11e8e8ea83f523ed048e01d821b0f46048ab9cc65f08f15cde2a185caac8b151cb2257358a86598ab99d15d2322122c7f0573187d601643eb572f87ea4572b96d15d230e121c7f056a183a6076c05a955b2d4204cca59572b808a0f12b94c5e908155c9e281872cae4b1d2c39f863c9bf31d946fc57238d1a5c861bf872cae3f170c2de932cae3b16fc2e2932ca82b1db4a0a839aae3717243bb86428f2715ac24381012a3504ae073879300f10496095800302495c66104824f009e383e7078216ae2f0964ad3554180a218a42ac825f0af60fccaa05715967a2d3415c8b42ae27040407f919eae231624a92570f86aa2d02b83c3b32e0d5c365e38b4506a62f4ab46cb4317c20d5c5e24ba186aa2e825bacb752d195af63b5876119dd4ff69fe96bcae17122ca1957099a02331c1ac8b889c4715a471152e58ac24b926bbc0351aed5b5e2b596d6a6c706bc9b156998ece5a62b14c1f52c515a0e3b29682a85b1824a1655a78aca5522a03c6f5280d56662cc9598aaab1794aaa4477829a11da026c4830099361e0168d869c3f15ec70f4db58eba36d26ccc51f1b3105060a181408b27164cad3541f886a507ab83c5910aa95c162f2840aa2134424b8256a9a0de50cc8ac4c47ad525c1c62382b119915c1e15a82bf186d5b360ec84f6a77b2e9c59e8353175143269d592369f733ee48648fbe9f7312142458fb8a317159c01e848b277a1a0a7efd6cd1fbe462a629c2b1057e314ab82d06f2302094486d570386ea1fdab80c63901e15bfe1bf9394adfb1d9473456e981a603ba889d6e904ba093c88956c786fe1d2c3a196c6ad87164c12153fdad860ac415f8c5aa1bf1dac9fe5055a0aa437ab5ed6bd17b55bee56e8ad505722b3a319c63326355be609c8046ad7f5afc5ee56f780ee2c4ab7ac2e906255bceb708c70a79707cc09093caadc3097483b5119adc2446412790d0adc30974b7056f183f24f2ab77c1ff03e62d0ab76c3f507e2497ab75c5af0b5a2cda319c8a70c655ba6865825720a55b9e1098284adcb2eb45eb82b917f550ce657856b007e50cab71d6df06514be612c92f8adc3415c12b90d0adbf0c2417c56dd890a4cfab6dc569232d5b662af92a4adaf158c2ae90d0adab157c2b2856b24695b4e860841521615b468cb848b1fc95b3e1288e5e9bff12546ff50c9890e43229b1c041093637fa86fd0df26c6412a86fc25d049e437aab9d06b2ae641a2b66d18b0912122c8ad56cb8c9a1a02b64d0991f621224850560dac1a4562b63ce070e4d50de0f99436ad8b0ad457356c399ce0ad461d56bf979a0d4c5a656bd981e0ae45d74e078d26381ab5dc9df09a55ae68c083f522b15ad6b1e949901ea4d94b3146c38d860fcc1fa9154ad532eac5e982b917d52d8e3a587430e4e2d8c34393a6abff0d4caff4e278ed6389ab52c615262a5a12b49d1f107ea474a994c439265125f610a897cacff00f4245933eacfb014402790d8ab9719acae5567b8aca086ab1dc563268543ee028804f21f558361f89166a9531a442b94cb9997252a2a1cc1f3287157fe0b18d8cab9b1354a58d60d09a552a6b17967ca927043c23d4df98a4e16a46fc535ba0761214808531d82ca3bb298dc76d07414c3e07f8b588c671db43194fdfa6363f7a452c8a50c6138661f88f7e9b67217c3d84ce383da524a65fc273015a0a1a65cd62f03ee07c45634b7599720d541ac8b74997332e41a98b9c996b135423784d2990309c40b9836b0699313e138836d050931360518282986b0b8c17c4c3384e20d941424ba3a862338a5bcc37f0e961d0c3938c4f0d0e4d9a5b0c1792cfd2d4e5a9835506b22de25a9cba306a632fa58ac38326392b963b38db31d51241e51d8a9491eb1d5c3aa85e704fe5a4c04c81e88fd757341618c808e4b13f4392429783fa0a5a30fc1f3261e511a084d6a502111836a588522852f029c9f64109852e5a6c1908108827f01541184109821204fcb5d8109027e183430f86112cf623d4b4c82972d6617ec0fa87eb193a2dfc667838902c61bb428c958d062e58ea3f5c1f52cf60e1c15b8b5b185e31341ac81630a32230c40d81cd02860c5c610413f852e23d408496b30ece58bc09f95ff0fd60adc561945515fd1fae55f8ae5284214a209fd62f11ea1d9c14b861f02125acc3f5813f2c5e241c2fd8317071a1d9c2898b1516de2d9437686a126b632d258ac7672cae21d445b8a892ad2167458a4a89a842319a483cb55295230a209fc5130c2233546518b85018632d41c4816310e21e340a18317027d1fae15b87eb2bd62d4c1aa956e8fd72d844838c348c1b33ac15b8c5e827f320c15b8c26821323d430f8611021217ecb5c813f145e0c5c306413fad7223d430f86110212) (ReplayFast.packedGroup 6 0x43948d0841923364b4c8a09749224254341a5836b06da143a7f5c41b009a467420c919b259e112422591210c42038c8a0828f2e921f743f682c9049a41ea7d6c6390862112270ec5430a76172a69bc04d083610648cd807f2242106c026914120f60a3c9a446ad8836013435691a292f313ac0cd85068d5b013420d84192336468472c8227233a163c1e3826309aa1ab402681c08df355ac14346ad8b9e18ec31c86f90bd217b4356824726de015c15546f98c7218ec2c78211076a1a9c2aa97850eb21be428243c78836013425191a0809b25e402683c72e55013602689791fea46a47f943c7878e12b42b791c492f301344bc92c91fde3eb47ab975901c635f4212844a92f3013420c89791a6e19e48dd82911fdd34de7f58291235525e68d982911fd919e64bc842f257e0034007938507d1013620c804d0cf2003c70e92bf093e34dc8dd4e1d809a127c70e4e6b8ac2193473596ca9c3b013470e84a523913876026848300a24204052907c8cf30134248907f0cf2387402646798cf201440268483094a127c8e480a5210119e60268679093e46aa33cc6790a724afc0068419009a15041f4842f093e46ca8d3c42f07d141fe026849f237519e6026849f0cf2013483ec491237d19e6026848308aa040483e84a50cf141f624f804c9c3b127c8df4d37a36625e48d540a582020ebc01a82091146363c05287c28cf310648d99081239246fc208864d1146135c70e404d809a00441e2404d9a6e046420c80a3009a469c8d4907d078634ec1e28679237241fc8d851a7809a34dc08c84190146469c83e859d078634ec1e28679237d013669b81190832028c83e91c1237e469c2ce804ca383046420c80a3235258e41e1857120fe46f424491b8a0ff14e44bc83c5001e019420791c1084a41fab1cd1b1009b0f0c69d804d078941f69b984bb20fa469cbd591b5235315bc74551a7a7b2471283ed373096641f4bd591a9210141f683e9639234d46a6b1c91aa9acb35943e5507fa0fe46a4bac8d7caf5f1e046be57ad8cbe5eae271847eaf5315b42b791a4a5af050c96b9518a9035e9c3d6948105095e9e0b1835703255e9630883e3088552460f985272922137abc2c7710c725e127abc25d1ead5e8ebd18a5d05862f82bd1c2bf05822a52ba4c28f2a851a3e3479748a8eb1474a3a48c58a8614ec2e8486b86aa207a425c66505c51386a2388c5287d07161fd86ef02da50c4270886b038a212c215574386ca0a0aa84c3652a1120663b28817103222dc45097430d915d6e1c581430f7558b606482531b89585e3b181651b1956e61fd84e18a52524427054c5882a45729fdc35327f6058ca6255a18e6e0cd2595ce0306462caaaa5c2570d91537637d962ca87f1d7ca1f461b81a6558415581e90c365682452c8a527a14f7e11194dc9d473a8c7ca53dbab96277a9dec1032eb53a8e912841b25253a5e910841b251d0e860fb83a09d23151c29f85ca9d07158c2ae8567254939be20d90c09cab14dc1f54e3b8a8214e42e542af84260aba6e7c56f27bd357e9d3863c8f071e0c1174227844e0a146af82f10115357e9ed8227844e357c1ca83912a1a3a0c20c8ea2844f3a8c1ca83912a1a3a0c1d68e3b0192028c1758dcf01163954126856504321f0c3e680f71cde3a5c01893631d2219641134e6f9c7603246e7824d050239bc0518ea30aca08643e387ef01160104aa585390a8202541ca839104420e3c74b81af277a02e413280e30592188419285ca844f040c113975aa7e315f42da4ff78db64fc278ac1f703f628ba779c6092c2d070e3b385af044655a47fb88b3038656e276ec20d01061dfa74dc0e72a81079e0f3851f08923bca3a2c51d0a3e510a0f3c7451dba3a6c9e781e69dbb079c28d851f266a3b7420a8f1483cf079c0eb851f01de112c7794e5d8ad23974b6547458eaa1d1431e57a182021224bcfc64d08cd3fc6bcf8ff9090a3fc2bcfc48b090e470abcec043017105e60bc8116a8cf157c12e879b28ce351aa95d52b04355e6e3bd863caf33566406f95d6af2f07cca57530da7a24c349a35795872a186c3ac41bb840202d40dd578983e64fb2079d6a101e5510e2c683e482fb05f4bc448cf919e1c521cfd443073d10f621e97870fad5e4ebbf8442a9ef12846895359a9ee00ec07f9358af23197432f94d6af1f05fc380834aaf1b3c1c2438ea4af1715b434b4d378a760f0a67bcd3719ed5e260bc8028af0f076c21d84faa88b51141ce5785ae3e1d62bc1c37507495e0621e843f0ea25dfe0f084c6aefb076c27d577b8dea13eaa15c17f28551b86ab486e12a315de637c86fd0aa95dde06a8442a7af159c9eb577581aa03cabb9c58b0d5e1552bb8c4bb091e138ca94854908f15dbe021809701715db63cd8deeaed7129c6d5576989763b5abb3c01902755d9621d9662a7af12141df93d72ec7145428b864d08c15d869eb975f8a2a145c0808462aebb1e04a8e575b8cb20b4a116c56b04595d6641997578f9a1e6aad5c7110ac217e207dc0fd01f603fcad546ad87261ab43ac407f814201fabaac44701a64b4caebc05f2ea94abe9578248a24b44941f9912a90bb575c42e57558b320fa2a7ac5410a721742a50c163288e5284a7a550b8ad2542aba9d2cf2e9a103aba8d17508323d82331c6670cc61d62ba7c6af0eb2199c263574d81ae)) (q (ReplayFast.packedGroup 6 0x1ccc4ed883daf7a1e1c48e89bf089601dcb8d89528e670ecc1db86a10d3e265c4ef89c68c1b5ef43c3844b2911032e47b81fd2f7a270406180cb0e66183421540cb91ee5ef44e080c303fa032c41e841f0a5221c442297c1277d20f6bde83b1076a028ca8140cb907a21044228877019610aa0cbd7bd07620ed40cb950388964c620cbc8f703fa5ef43c38023002a02e40cb844b25e93206bde89c10896540a0cbd7bd13821d6c39f8529190221c40cb89acaa0723dc0118015076a423c4e58175128202e4afb51ed826e12c2474c27105051e1e4eb88f72f7a270430080c30762274422781fd0ed6540c3c389e10bea23a4be092228f0f5ef44e083b723da1e1c4e581c51359540e3b588f703fa18040618023076200544a080b9014e540c7b797c187e226faa7cc35729f15ef630e97bcaf7f26b4375942b13955ef61d983b501be1112bddc1d903a206e2bdbc54f004e0be418c82e2af6b0ec41d997b6af671354bd986db2f695ee61d983b50c221112bd9c3b32f665ee41f8925aaf671b9cbd957b987660edc24283f1249d5ede92d83f1246505d60ba94a4af6b0eecbd9c3b107665ec691797ad87e6482abd4c3b1076a234a956c0df255916f629b85430b7a357a0b7c16f025a06e2101c20306e606e2bc2c5f521bd3d368ed94a29e8b3d147a65759af320aaaba1ccd7057a2a92737ce6f1e8d5ceea239729a98656cab6bc2c317b55986179828aac7313b40c055fd97a60adc5d555af975e0adc5ed51bfa37e303aac9c2d70625524e25d84b0a923111c31f41c38d42070a943d039090e4a1aa30c35529f10cf61b6836b067a509428553e98836105c772538583e64df29a4c5eb067e09fa976c41b24f547060fc919ea37f295c15d8baea33f03343049502a33757ac51b5121959e0aec50e50e59d360e92840c1d103c251841d24fed9fda0b0415f8a24a0ff2f7c5e7835518313fbe55c82bd19dd346e1389742997b0afc5454ba186fa06f25c8cfef15b92dde5c88cd91a2a57ac68d486990d22e845bb835919792e861a98ba09feb528cb378ff4a0fb291415b8b5ca0f70df417c4ff5a59e0aa27f7ca31057a2c4a7f6ca1d15aa0b0c56e4feb8cbe11fa345d6d52dae427c2ac909c8d0b1a1434585549fd3564c9104f01ae763c0416082bf15253c0655b82bd19d92a9e5538f0117f53eb6a5192ce9e030af466c4e9785820b0c5eb4d9997660aec52d4d739d2e3e42629cc5318720ad466c4b6196c2142a463c8c71b3235ca74dc1d30559366615982b1152135ce53582bd1879033e06a80cf081d0b5632782d49a83184c0844b2b851602541424b0d96562c3269bc56b25d925e606982ac906335041e247e181aa184422387d68fbb0594a4847d18b5a1dac9f446f98ee64f0225bc69f028a1804061842b1e0212da2e1c5a92cc1120635b95fc88bf138cae5409b821e138c24794932f5612fc2a4809a889b01441d787810efe117ca8e404d89325eb200dc04d0836450422690e500361204436907a8903006c12a86290afa156420d804d233a10648cd87c30f8a1f6c3c087852e9216cc89086bb259e1734212919900aa56941ef444d8036106420d804d233646740529199078e45020a3c4110d5a051a1e3c02d1d35026e97781e88037013420d84192336467422690e52342468c1e3809b0b1e028c131801b002e028412286f90555006e20d804d2346113487284192336467413191a1044e3964240801b1f5a170c36986e38bd213a420845c3a9ea174c223840e8903106c02691a3078e113487284192336098c8d0858f04220ed405182450d5a138c32281790901029621795d68037013420d844d21ca468c131801b009a106c22690e5009210648cd91a1233a468c1e3858f04223fa41da82271cb2090c35684e309d2112c8cf84310812114c31d87590b861744bd4907b091202922e1c5c30d4d1ab603f93e30819006e026841b089a439402f8419233646848ce91a3078e026c2c783b5044e006c356840d082214e42f48d988d5b106c0268419233646848ce91a3089a43941138e5909d2112c21884530c760c443ac409b84220ed405181db03c2015c04d87e309c6045c240c0470051113620d804d23461ab48cc8055089a120489084192336468403f84e9233a10c42128587044e39648a0907b049a569c3e1878107be12cc36984d28903106c026919d0832466c2268431084a1ab48cc80550b0e0eac10583c71fd200d48d182271cb2468404184810c764504ba487e110621e2c1ef80f92e2612cc27189788903020c20d804d233a10648cd844d08621094356919900aa161c1d5820b078e3fa401a91a3044e39648d091412e920a3c3f087dd10621e2c3e883df01f25c4c6cf84b309c6092c24085d30dc6198a4bcc6630901113620d804d233a1ab48cc8979089a028cad74979809a106c20c919b259e448404180550756082c1e38fe9006a468c8ce82271cb2468431c91412e920a3c3f087dd0f161f44b898d9f09c6092c20597290da653d2356c04d0836467420c919b085e3faa1e3c41b009a468c35683c68fc7026c219840c878f013420d90e5233a089c72c91a10832466c69b84e91f5a1b4c20d804d234210648cd90e51a6e13a41e38979233a3fac212842f086646642c380551ae60f7c41987e30f9a3fb42e9824b2b4e41ea7f6c04d0836) (q (ReplayFast.packedGroup 6 0x19bc38d8723091a13ec08c8dda8cd31a4c39644db8b3a153218ec0cb12f60ed41db831d128227443b0890d09b61c4441e89bb185a13fc3a589c50cee17d429089db13ae21dc334837d0f3a254c8e889f9126a23dc06081fd056603a24fcc31d2d2e25024ddc90d0766257c4dd89c1268227e24ddc9cb019626ec4bd491d86fa533a41ec90d09b61c4418e894107620ed41be933289b7136c4e2883d2f6626fa41ec4db13a21d8441e87050196008c2a583b5076e247447b81fd0a5221cc455871506a21414a15953293f317d44eb491d926a136c4e88761107a1c1406580230a960ed41db8505285627e413f8873051222ac1a8871489b7243418e8941019625ec1da891d09fe272c2fa89d709b623dc3f089c11377587c4fc491d93a21d8418e8941107a032c4bd81752f52272c051893511ee07f495e852913ae21c4439884511561c541a8947313825ee44df81db03a65ed425481b8921b24344eb831d1282032c4bd83b3123a05d44e589f910e22114a3989c12682257e26d88f6923b1c1448e84d70a0a257c4dd89f9ac4627424ddc9d1121a275c3b0831d128220f4065897b10e221cc42288ab28e61c5c4e083512f72076c0e994ce92bf0c744a084db016a23da48ec9d10ec20c744a0883d076a0edc4e5942b09fe271448e852926fa21cc1a888ab0e2619bc33b89db051606bcbdb491d93a207e448e490d863a2504b4b89d1121a24d618e80b512812436065897b0c06188447b92b111e707f486f483d876a0edc37697be89b726fc039891c863b0ecc26d883d063a4d044eb483d93a207cc3b080cb12f60ed41db89c10a5221c443988450f5e22aca399471139650ac4d697a7083253e226dc9d103e61d840c1870500460ec400a83b5076e23dc05c88d30a52142c439942b0f5e4efc4d6431d93a207cc3b081830e0a032c4bd83b107660ed41db86030bea149caaf8873115626fca7c89ad2856142c92c83ef2461032e065831d09b60c0c4a089e1107a275c479890d135a1bb42fa938513a1243647984db01960c7418189e1107a275cbde89c112820ed41db942b27fe272a479c0cb063a136c18189e112820d5c61989ac907b0c7406584db060625044e893f504ce278430f93e71359136e065830309b5154e26684d9098d136e0658373135a0c744a089d103e65ef44e083b5076e148c43888672862272c37a84fb0aa6136c4eb4553863a25040f980cb06e626b4bde89c10a4621c4433943113960dfcb6386f50a360e543b993c1272a1d642ce866f0d9a1a649d289da89b71884224949886e75b1ca0d431d8196052610080b52dd1032e06581490aa60c741b9949b064224d4038890e86e70c744798373064226ea1b9c31d06e60c8c0a181f507160becbde801d0a8a0ecc1da83b72776320419087410e7e1d0c1238c2d21020ab426380bb107a144c2948871108a1e3426d807112cd136e038895712b6257c4b6940509b63832479c31d2f7a0c8c490892d125e1804495832112260b04479455381960c742a98315121926ee0388934921b0c84038894c8aa7154c48b48f38b5638422a9c31501950526065831d0aa605244798315135123ce4798371121a0c544d1490d83de52dc30f887304ce1ebc14488ff81465e9a479d487062a264a0a4c149290e0c740f797bd003a15141da83b705f60e2c0a1837111e623fc4d789b70a32030ca5b88710f1a05740b289b309f61cfc3a58321074a091c74d48ff83de5ef447f945313e923fe0b18143071607bc28c80c30f1a07343d6880b2f4e511c0518267050523ce0f789f91376285428c80c302c65d6c43e9589064628620a4c31d2f7a0524061892082930c740a4880d862a245a0a4d7bd101a521c0a481631231203628c89208293052443e8931296e24aa0a4c38b05f6521c0f7854f003a14f42a5854507660edc40687bb027a05241908247126224644919447098e099c3a882a88d4b060c285455381961dd41bc83a503a61a9496993c104c60c542a946a58306008c00a80b90d4923ae1d983b7028605143bcc9a313be27f2352d7bd07620ed42279318863b240c00e854507660edcafb88eb03e61a94482877b278216743bc890d06f251ac0e992d304c6091c4ef831d11fa3eec4844779a90e23cc30f826727ca0dc40e9946a8d4b57dc47581f32f7a23ec300876b0a524c2cb1b89090ef25ef447d851907660edca4388f3071223fc443869906e20c741d288f103a21a9426388fcac6f1dacafb88eb03e65ef447d85292616180428c83b3076e521c479838911fe221c350869f11e2277c47e48ff876a0edc37486ed0dde243447f877506f258dc27d55f7af7a23ec28c831511e20e2c19189090ece1a84a4d89050c025c6c43888832bee521c479571b8ece1482afbc3b5076e1ba43778c2d11fd540e47c83b1076611449244c819902284c3b58a1699031d943b38a0e907b258c038892a8f0f4a2c90f8733882a4992313c93b13be250a306c3b5076e189a213c3790515065e7d080e72321032e06586130f0d032e4e888f72f7a27042a7853d07620ecc1da83b703fa32040cb89cb285626b4065860d13c21d84376852910e61ebc4558733084e20f44ed93bf128213fc4e286970cee1c4c20a9210a77f029cbd3473391ee5ef44e081fd0c1a27843b0852910e20edc1da8197139650ac4d6851929fe) (ReplayFast.packedGroup 6 0x120c1d383b1076e24ec46f8137096213fc294899f10e620fc1768101005e04a43d086d70f4a213c41288ad08ca539c75496250af6382433a8e6b1c3e10721b0c6510ce21b12176c1f90ec214a4438886707660ed41db815b1e4a04f40e3899d2802131c1fd89990ea2266c039844501aa23c2117c7ff03f20ec41d983b7045e056c0a1893b026e403c80e83f1133108be0fc87610a26120c1d383b1076e046401784b10a5221c443e822f01fa04a43d080f706c20bb40b6816b06de237c3bf806913310dbe350951905aa1b121b0c3a7076a0edca1584ff127a237449d81691dfa5382117c867005e120c1da83b727aa0bb4a1584ff127a189c49d94ff0d925464bad94e1053215dc07f804b04ae08bc09487a50fa90bb61d883b3076e267cab489e707e60fd4904414589060ec41d983b7126228640fc8767028a14a443a87a90ffe22dc1b084d313be26a44f895192ad20dbc176815b1c520fcc904436f828a1d9c0fc956905da056c017855b27a50d8649881f914321d9c2948875116e1ffc24183b107660edc1b0811b09a612cc4ef89a913e25464ab485a705da193c1f983f50d02482470288a886c307e43b3852910ea1ea40ad814587660edc0a2814306dd080e3378203126228640fc87670a5221d445b82ed8ece0ecc1db86c51d521a841b742038cde080c25082ed019607fc1b095eb0c4e36d21b0c3b5076e25241ac89430dd21bac2798a0885db0bb410184a10ec219bc1da83b711fa13cc1b080272c5e4ec443a887310fa22dc455881d0e322524504835912a51c66ad8871886c30edc1da84f30ec219bc28983610ef623bc4978927121e245449686eb27420e34301887111061a8440648ef8ef60edc1da84f30ec207e42948873115623bc5048a170dd617d438948ef83f214a443a88b70ef61b1c36286a1062a26942d489988e6f0ecc1db897113be260a1b0c66f06c21d844a281f90a5221d445b87370cde0d844a283510ec2061c9a7832102ae23bc476894b01820e3496e48ef91f601c447748fb871a07e42948875116e19bc0ab92dd01760304066890911f61b1cbdc85ab120925161a88761121e24549d081f303160c849a788771226239c3ce894491fb1d8433786e90e7e250c1a888fd121e24549d081f306b2062c43b80270f3a0c849a7891311ce251615980c101d123f633786e912860d4439f876103f214a443a88b70e6e0d6401388fd06424d3c9c848fd8ec219bc0fc852910ea22dc362866f0d3e1a84363859d06424ed488983b3076e256c4ef894c8e6f252438cc6c50c4f0ecc1db869f0d42189a1b0c3b1076a0edc4a186e90dda1bac27989b314122514493836126661c62101c2ed0cde12840ba81190ec20df40de939f014623f449388e70dd607f4a57852910e621dc455879d0e261cdc0dc820303a6009ca288355122a513448c48fd8ec207e4294887d103a21dc3ce8873115621d445b811906fa06f4051939f02ea265c0dc820311fa074c0138a091212254ca288355131a51344dc49978ec207e42948873115605d40b98997138123f60fc837d037a028c9cf97bb0ec20ecc1db81b90406074c013968f15ca1b141aa8699098e26c447e944d28a2260a4cbc1f902324e7c1d883b526661cde2fa8173039e05d439b8a07136651ac4cb473782ba1d84294887110ce5004385817303b6073c1d895b9082a487c22997b928d6265c4d742ed89420bb409b873693f727ec4ef899e93f33304439473787620ed432bd0112052105482042ed8cde120c1db84a90e6e0d44176903b1fe6040c4a186eb1af6195a4a1d797295e07e44874737a0061d8433783b1076a250c80890290e6e243c4a281f90dd614a443988ab082a1c4a39bc3b520520ec480887610cde07cc294887510e622dc45584150e261cdc37586c51411250e3b083b3076a0edca1594a509e607643a484c714020d5c487894913f2250a500c761137224644d889f98d3e05140fc8e2c93c31dd4bc149db8ebe50424ebc7af1d7527464a38ebb136d272e1d983b5138f112422989c581aa11124e0c7130dda1bac4d949bf870e0e3406589869377180430189ad93ea5ef44c3499786aa009a4bdc0a72579257e1fd933092a71bac3b187149283077c3ac49358ad65702486c5170a2a11a242dc209006e0214a2d4849841215942ed8afd25cd20f6310842508a112363b093ec885b032c4bf43cf8ace4ce209fc587027d0dbe4d489df14010c761c5838d12e1009e4e88027128207cc4af831d13c2032c4bd83b3076a148c4388845079e272ca39836f13810f3e18e89e10196008c2a583b5076e50ac13f837f0509009e1d9895f004e27041da831d13c20dbe06a96c70889009e1da831d13c2501c4e5895f0402009c065897b084a10b44d686f706de05cc0dd84490a060f3ca3980b5272a2714424885b091910b6065897b076a0c744f09407108e272a0ddc36f02e606ea1e7c9bf063a0f3c4f04027937e257c18e89e107620ecc1da96851382009c4a0940713960fec8479213079f140c1dd89c4804f27444df83b312be0ed4b4289c1019625ec06686090a260c744f0838d0a9e009c00e83b10a8a0edc0f9852310e221142169473079e272c4e3942b0c1a13f441e89df05c627140ae8249132e0eec3c690f105fa467247bd77f088920f61da83b72ef5123624183b5076e)))) (q (q (ReplayFast.packedGroup 6 0x1bc5098175131a032c49781f9002a4fcc1b9839700de00540b3938a831f5b1c4bc417580de00540ba8a09076651fc013876f137a21c4422818f0572285c9a0947313ed063e00a947f1c2a009a0b4c0a32d3503ee3b996c70c7901be0dd95a5002a05d4382848307660ed41db84d313be063c1b0806f2b1221c4422886701f6038c3f0828907a6562443a88b70ffe1d9c1d883b3076e1a84ab495190d8a169c1f983f50c9e1a0490488a9109e544207dd58910ea22dc3ff887d03f21dcc1d983b713be1d9c2898705090610ac0a18bb705da082c027802f08965464ab483b3076e277c28e83a72f7a5ee4308837b063a02ec0f287590d325d6c36280fb0c9e156c34088a901ee1dfc0b4836e8857266403988f087a7267c4cd947328621cdc9f3899280df00540ba81bb031e0f4c473806f123e10b448984db085510b62d7854c885700540ba81bb031e0d841e9891f11ce112cbde83b107661b0c19096c087a7249c3b383b50fc224842908871108a219ca399431122a4f9c48c4361802a063c1d984d3076a0edcbc0877313be06ec3b395a502ea0d842ce83d32b1221d443888b7108a55a44cf899b28e64bd439b43d38ece245cab2852086c318fc0c74289923e0d84ac4418f87660edc26989df0376569400a8175076a51041449781031e038c3b3852107620ecc924836190e2211443a88b70ece247c4cc89e302861a845db956905da552c0178791295a50b20c7c7670a260ec41d983612a06492443881fd123e27b44f3818f1332278c42281430d421804061878d09ba220a1e8c3750e510dee1d983b5076e1d243a588f686c3562463d88e685db07e47904289802a5b1c4e541bbab4a00541d983b713fa277c4d1892b051206ec1d9801507625b1c4f59441040657620ddc1bb03da07dc4a3837b004d06ee1da87e113ea050c0ba8a050a2a26fc17687fd29c208849d98987019a1e340b2816d128e26dc28181ba85db204c17689b706c2059c4a34361ae06009c1a9968e85db1bdc34996fe851324ac481807313d5080e1d983b5138905d627e860c82cf140c1d883b70d2647b2037c54f0a7a152c2a283b3076e1a7c350892313be245a011c5ad262d00560378015128e008c50284ff02e9008e00a806f128e04dc50a8a131256120c1018a0f05120df44a3892b004602d4031d27f2ab5008e4a382ed0cde145450a88eb137e238c1d38903004601c44b182f9062e0b344d1951925ae20040b3816b0f5620440ad802f00c622541b042ed83ee07d4013965912050a26375851505121d744df86c5116622d444188ab0e261c542fb85f306a20bb40f581f728d6009a176c2890d8a22cc3fe88bd10c6251c47588e309060ec41d983b5076e38b401782ed13fa277c4d189eb2a3201cc03b80ff1206378405a8f4485db0e9c19c84b908ba116c2bf82ec840701bc101428987660edc34f86a10ef1080e50989eb137628541d983b70bea227c26989df1345063e1c3838d085905161d883b3076a481200ac06f002a2852011c0c3018226b200ac06f002a009c1ac876303e2060c1ce881b102620543d988051156008c4db89d1027b4f74a23402387620ed41db942b06ca142c502933329690056509875d125607b40c183b7076a04f4285942b136e008c1cb80cb0a9609fc1b882890306008c00a80a3017250443fb85f5141d04f61cb80cb130e008c00a83712f5202e43fb8a0f0bea0c848c782b512c501be1d883b5076e080c0a2806f0306063c1e9942b0a1612c408c813d07a10f4e0c7814500de0f4caf5802687a70dc43b081f30a5221cc3d788750ffe0f4c4dc8397019625d418a83211326253c11194e087a70d5c8e897a687a31d840f9852910ea1ea41d983b702b63c940a189fa845f0d5c9d7413d8ec207cc29488730f5e4c741a888d5004e21d43d4813d045e576c0398998845f1d840f9852910e61ebc46a8315004d04f63b0852910ea1ea409e83152bb623c209ec7610a5221d43d483b3076e4d3c3a0831502b63c9409e8143098e26720c7c14500de080c497876103e614a443987af03060ec41da83b7045e239c9df80a7123250ac493850b02ca063c258422f83e60ecc11789212f7a4d0448a891f125a180cae9422f8ec207cc294887311561ebc4388867108a20141da83b712be249ca15891906ae5e9ca2394f9287e099c20c892d28e24fd448a406f828a1d8410183b1076e01bc4878137096213fc49386eb045e24842908871108a219ca399431122a30cc48c422faf7a24541c6892f0a260ecc1da83b709a6277c290891710e221dc350879d110617ec22280bb03b6074c0f080d5098e239c3a081fd045e03a469296c0845f028c48e406f828a1d8410183b107660ed41db81f9045e252409b84b109fe14a4504887510e21bac3ff88452b4a27fc4ef89a713de01dc4b6806f13ee5ef41e897b9088a285c2fd81092f090f4606a8073121101be03b814311ca07e41d395b928e60fec0e4816702d610a421583d107a61cec183806f0f0508be0fc81450ec24f240a2820307660edcb5d822e86c304a4970816727a90bb69f08128845f07e43b0852910ea22dc0fc87610a260e9c3ff822f06c20bb40a186a12a3255a4a70815b0d8a083c07f855b04ae15f4027802f25c21e843e780f710fe14a49c9836f10e2181ca7f42ed8ec208bc1b0885f03f2) (q (ReplayFast.packedGroup 6 0x147437384d2929b15a4796494b8c9a193c6f58dcd1b9525064a08b8c929300ecb67492b90ee1e744954511809e014428849478c9a193c74a8dcd1cb125161e283c3001a4baa4a1c1f71c6525065b88b7a927b36dc5608355158524ee463890291cb1dcc47240f386fa03ca472c8e50c8124e615b82bd175d24de080848708c924c624893d8925f0b8c1728dc2925b1b9c82a492b83fa03a2319c5f50c6501b6301806c924f01749e149238ed64e823cfc0a70f3d24860bf870106ca58ca1e8c7750d260f4248fc4110bd21caa48ec0dd005124661bf8668922f02dc057880c922b57249ba491382ca4f54ac095b2800300040038126921f040423344dd8a8e163c2c6806100510d16a4c86390c76073c26e85bf0b8a098c0208199020e024c0ed81d905e25b9c142802900c20f941a284c10fa90d1647e83450301242637a8726920b322c62c8d0c8d0b1d7c2fa94b48b77082470745b9870606f2295c5bb0a5616e22cac5910b2901562c38055051e0f7c9668d9e802b005434245bd802a16f2481c015294d240600a8b7891fb0054bbc48fb802a5dca47cc0151abd05f600a817c816300540584171802a05c247bc0152d4123c600a971c91df0054b8f46a7802a1a9a476c0152e8923ae00a897c91cf00545b148e5802a280a471c01528b1238600a949e91bf0054a5948dd802a53b246ac0152605231e00a9366917b0054a1348b5802a4e9a456c01525bd1cbe00a872e912b00549964889802a4ae2406c015257500a600a80288aab00542aa45b1902e204c3ff88050b61200696786ad2e0a5d323f3c21120a91f86327950a8c871d2c32147d583ba25023e8c53f0a8e17423dac1f329dd12360f9848c8f571d9c85547a18ec65182216c6a108591e461ac96168f0707e43e847258dea1c923bcc1ff261908b601f822c8eab15b4b884737812a59a238cd3812c591c5606e97a48e271dec97a46eb894a34ea36cc1ff1e291b3e0fd93468d3f1dbcb5e4635802a0a3417e93b68c570e2cac64141841e0502313d6a52eed18360f696568c0f56242bfc15b10e90f4e4d58163127d0e3624084d2866700c4b8c43278d42050c1c6851502da0734ac68801052a0c1a17ec57f0422084cab082fc85ff16ac31a42fd85fa15fc157860d089d0bf617f86070afe084410994fb054e1d0c0e982fd299a254217ec57f05fe53ec3a894b9042608443a587550e864bfc1ca853f05fa2654193968104c90bf62bf82fd05fe084c10892ff0642274c3b58211064a246c4ec95892afa21d217fc2ff05f90cc68a1832d223d0bfe10983d3103d0bf62bf82af13e6181c4b0860d1416180428c82150422084c36594fb054e24043a8874b0176076ca5c834f134226d417e832113990bf61c582150422084c161876d03f6450c88f90db06620ccc17e82ff26891836108821325fd181e2bf821104264bfc29f8547049608442e79108855f037c30e82ae8aff5b9c4c2857f06fe263a2bfc60d126e181c4bb836512e659cc0518ebb0f6a15fa010c60d004259ca306c37d2dcd181e1b896e68bef546463693208b63568418245a7a1da093c848457f83e621f4991454f9f5a55822a5c7672ad103ce00a80f282b71a840a187a90ffe22dc0ad95190d8a04649b445458c3a59ba29ec4bb1b5d137606a862a89b758946ea94e689731b3c36c8758889b06bc1ffc09728390ff62b5855d20e90ede0f981f103de2a3a1dac8c71c250ece27d84f50dea143a1d8cbf9168e2f5caf58bfe853f054c35b95a284073d748ab841b22f105165538e97197a2952036c76d1be5019e7f68b90804f43ac1f890e8803b0fc41f991d8802b00744f5801d002a24ac03b832512c5007600a802700da00743108e15028a0b0cbde88f908a2019a036c01d04063a040364203802a009c70a881f0762080cbde829e8407007415c898104060354b63899106b255b449c43b1884a0a7e00e86210a7a0ec42a283b3053e173caec8954874f159c1df401d803a0a7e1928014828b262470a406d802a009e191802680cf00541d883b30dce492200ec4db003a13742a28247002a0ecc36f86e7028a27b44aa891f13324ecc036806712fe088c14f90fd04be436214fc9ed276625fc1d9934113c613744cc822311c20ec41d383b521ee156c14f43b589ba266411180150d760edc2b3829f0972443a14fc223002a1aec2bd85b104be222414f87810fce2e5c1ee43a7802a1aec1d383b1076a0edc8819111223643e41fe83ff0af615742d88889089a21fa0a2c0150dce1b7c00e84dd0a8a091c1d883b3076e152c9a093b30a9e15fc489895712c625344a58ef312b613244ac83bb028a58641f990c88aff01dc48a8223122d051600a86e70766007426e8545048e0ec42a7820b0dbe1aec1d383b7028a482490692110c9a095c2be855b12ae52742d9454fac224e0c1f990ee8a9724b403b896689bb0c6400a44db89ba244c26d891e89bb137447c807112a9137603b807311d9136e03a88e689731934b6e445da2d20fc48ad445b8eee17249e0442b8eee4f021e9c35105090dee1fa913086e7180cbc2436f8dee0db49ca43618d421b1218ed18f298a45d2144c7490e5106eeb63864082eb3e9c9cd921b08323dda0b3c1f52c7d032e99991fc80df3dbc0378f8c802b005426a406f890a3e5200ac06f002a2424b5b892e802b) (ReplayFast.packedGroup 6 0x23ae4758029021e238a0a5c2d902950056b7380150e4d377e01892f69bb70a7c2694dd991120ca26eac5370a861a5a6e9c80d1112363a6e6d0f1082a43fa6e5cbd31c2a2fa26e3c571257d36fe00b82409b6f0d0c4e54db59212143a6d6cabd168655bc5a54da3a962234a6cad15107ea45226c9c1530d6e564a6c7c58b0d712b3649e8acc9af753749c44d63a0d60fc48344d0d9a52343465b884718b906ee3b981ba9abf15742ac91609a9f00f47d54d3b8aca5b6a3c8cb2316162b143c88b1a9a4b078432282ac9a3b28dc0398b449a2f296c66ac07317d927ee34789fa999f0964129905299834ea48b64cbd97961bb46094c8b8eca1b22640c7670eba34ba636c5670ad658ec86a4c2d812e11125dbd3cf01152e5e17282f1022d282e1f890228a230e44209851114152e4e2f788fa972304c401440b18e922e42055c0ab01612e462f786b0971b54bc2584b798ee618f20aac01702a92dc66208b17238233525b1c1d503ca03ba321c73f0c852bf60eb83ea95cb32d4553caa50e8a0602390c49f0a191c7638e8720954b03b407581e88247157c0914a1394260fd470c4a8b8a1e142c247942a94832f4c40f8be8943333548478ce4942f2f84570956f182528562d1824694273db41f98f74941f251c245939894171bec2aa4a09a8ea1acc2aa4a0794822a2c55295eb1551281626c84b1097a134a501cc75199653845854a01951e29c454995df144927fe0fc8a2493fb28bc559894314e927ee33184b093ef2e4c68b95eb1a3927d67c083f11eed27ce47e964293e3043c9b947218e42104a4f7d689205927b67988f3d082a3cd2368c1ab040d1ad635a901307e2408235ac3f507e64022358c6b50d62155217ec771051a0bf4368878b002917a62f4841293d732d408b49e7a8ea4e224f1d6311a59055600f815493a7043c25849d1898a134a4e5c6d50dca104a4e0ccc9190e340ca7e8b1e937f23c439549bdadce22544d249bb81ea0794b5a49b98e8e1d5c31e49b7a926134a4dad20f2b790dee89283f106f5265e65a8f1c803b00744cb91ce93674b3c98c49b1adce076c0e988ed036926be17d954e935b5b9c3b988e70c7926a6285850f11fa584a4d3c3b30a0d269634689a38ee21c9a0b8c24702e222240f4499f83b6074c0dc499d8352067c0f4499b8d1e199417c499981f237824cbc3f523c926561fa908c93270c5c6c24991861236124c7c5a304912636945862922fd24164828cce93132034263498791fa13ca4c2c7410ea219024c1ca6905622a3a36ec6dd0ba20ca42c596f48e9b132426387410e921d443a986410e9926062b4954692ff536ca86497d857e0ad462048b194ca2a1c1588a5289f323f427c47fb8ba253d4369839104fd1bf630896468cab18fc9e780f08297052c08b44df9cda562219acdc32b9509ee2c695948283102437e977d0889002e37781f30a4a21c443388b1075a059426f88730f5e201443a87ff07121d9c7868eed066e0cd432a8085023e046c0a0951125ba216400587fb29c24ef20bdc27b02f6512a46ac25911a925de02d805703d11e4e245803b0ad2086c3c98e5d0f861d7442784db12e525d61fa825d1a6d25ce326893692b3159c9e3486f891621bc9ab83a6929f0e9c411878526d614c499f494b8b265d64acc4947a6b6410a493c09d03d1235683c825d2329233e207840d0bd213da366c0ed0d99197615295f48cb71a5c467865b0cba18e431d8412919f5cdc34b484b8aca08620ebc1d7124d16560eb85948973075c25c47c183ae212a04dc1d70135186e0eb861a8f17075cbca475983ae5d3a3a6c1d72d011d160eb96648cc7075c331472f83ae4aba369c1d72a4d10060eb84008ccb075c33246cd83ae2352087c1d7021d1a960eb946e8b47075c9bf451f83ae1cba28ec1d70da5146e0eb86cc8a23075c98044cb83ae4b1a209c1d70eb107a60eb81e8880b058c37688ce87db075c49383e8830b03f40c2812883cf1a946f041df8a8614ec2e741d783ae077c6e984cb1dee37b46ec84051a9e37dc1e38dc683bf10140eb8d4f28061aec37386df1dee104c6fe83f5129659fa0ebc1d7280600c435d86e71dee0fb412e83f51cbd075e20281e703ae077c2098da31ac612b489941df8dce132c3a28d9283af10140f3851b03ae120c250849f091e358c7538ead26863a54974894702021f246c7889b1f15075e08c81e703ae077c28d85050a0e0e040da440583ce1d344a78ef707da10147478de5007e0fd412e8d371cbe120c2d144058a3e253c77b851107da079c3a6851d12ea25646d189770412157c3cd89730f861f2c3e6884f099a0eb40f384830942123c7568e95128e040423387c1080a1e2a4bbc1e70a36374c2ae83f512ee120c250848f0e7a37f46f58829104a252c08087a711361a047a7812892ef079c28e851b099e141435d86df0e0a462c6fe49759b5a079a3a2cf2b03cd147e9f781e70e9a147c7438ddf1da625cc77b874508963acc72180e300a20fc497c49738ad6144412e83f525f6038c2b5851f07da09743cd87c50f0a36fc22749718f8a1e14a9e496d8062397a339c031049e52aa29ac5670ce5095612a853492cf127c41844cb83ce127c28e86e70995258e1318d948a6b0fd429a873c92bf06cc285495b84b234da4acc033005e364a4abc58f0b9d255601b950a929f))) (q (ReplayFast.packedGroup 6 0x15242f580cb0946547c5b08c34819b0d4412183fb04c64ecc2df85c5108e4f3c373859d016602b405a80a3047632e426984d512522034178836505ca0bcc04585bd01a218dcb3588e3096213041f1850b120a23f428c84130eb605e45888ce9187633ac63e8b7f193a182406695ac82f3090c1fd826304761b9c4948847015a02cc269880d279e028c04585bd2cd6135405a8cb902f227222dec0ad0166134c40684d5016a22f44f581cf03b6246a0bcc84704864f3c05183fb011602b4059880d04c64ecc2df85c50dce167405a823b079a130425d88e30962142c47e8179082622f43ad863b0e2a0e74482881b0f66213475d893e87f7555c121c3fb2dce090c423863f29d226e4a4880b3015a0a1413295d7064a2b9426984d5101a131c5528493092a37021fdc84704860c941b28ae484870fec3fb96e7108e524405a823b12221ddc2de93c104862d9a4e9c9d32b6607c4a4643fb8476211c1fd828127ea524405a89110eee2e32563c177117927264e48ac694230b741a349cd8dce24424d0c8eb1516517a423c28b25fa0df4b3980f1088e337c93f8351173608ec1928365050e135413392cf134216742df85c504c626a49d984f911a6343442392bf2d3200349b894b10d321b24acb88b319d62dfca3e8c9c93431354b9294e904ca23acaeb8da2908f2c945768b03108e2cba494c929134227344a18a1097375a8c48886e70eee08ec9e080f1088e59cc5c6c5bd04861b9c1918b67a0aa06442648c0117d106466098adb17f22f6c0c88b4a940726a427687d493bb1d8ca2249d396b60ac45a549619a022e24663972912c127265b38943173526ae64889431a6125865c49447194924fea168c2e925b1cb448485068cab331c622892d17d10fee108905512c108ee1fd823b0caa23be2e4837f2dce23c474b465581f608ea1e9d5f5002e597a1a2c0a3176e26e211dc65507f6272405980ad07a65b9c192828509aa134c406893f135630cc13b8177068222f41a282f90d121a542aa85bf047609921a2c495068a53a447749ab87f6272432a832507a60a14b7380ad0166134c406893f03ba111c26a80ed01d61fdc05a962f15ca167413193cf0c7618e41a293b3135617ac3ea84c10a4659ac43a887102fa246c45b88670cde1b1c5d18b53103d24fe22392cf016a2a943a789b911d64f3c7888ed9082a089a32ac3fb139202d41e996e70c7e5264b4e86550b7e098c9d98285127e274c3c348ef91de131a4eccb8d05f1274e4d488eb0b7e190a276c4ed0a1527261e9828a935717142df96e71d5e1554a6e8345133524fe6bd950c91df3614132474d8e9a21d43ff8a028e9b207c4a0835908530d4c65543d3a5fa23bc1fd8c77016602b405a80a306a2135426982f105e60d941728ae50b7e171413193cf01160f4c214863b01d603b431c881f091a1d344068aa52cd6246e0be80290a16274a3a6c9ab287224fa246d37109760fb42608019096258e43ea44298b3a134c25984d5090658bcb1e949913d610a4b35874d0052534c40f89ab1236276449f800b139110a61e696450976238c258864113521d6c40f83f90a5221d443888b7108a1234bc49439039210a464c448d970655a45b243d386ca0d449a0844707c612ecaca9499172e00a440f89dd127e0f4c2464ae589a602cc05680b50c7e5244a7489b904ca03b410895d7101a131ca698ae498ef0fec66980f1088e0a1c967927f04c64ecc2e285bf0b9216741a8881f2ce60c84b4b83652c5e26a427c852310ea21c445b884510ce2e8c3b3956918ed334e47794e901e2111c66f83fb09aa099414395d7259e568c6d148ef864a0fee1fd8ea92dce23ba5d1cca11746334a736d6e71cd93aa61bf83fa91df51fc194837f0d1a03ec4779394981b354c17c4a0faf122dea4a3d399141e4eb44a34bf7821e22f2496c2b129290fee1fd8911a5fa0ca21fdd2fd07f6084449696e706a22444ab7895087f74bf41fd48ebabf6142a1fdc6e70eee4f0431e96c311ee0fec7544637901a12ec03043fbac5e148c43987af10e2201436f8777278218f44dc844720aa3bb405180ed01d602b405995551de60a14afa8a8b0c6e0fec0e088f911d60b7c00c82f911c61254b1343fbac5e148c439883f0d760ee41e28423083e132495b8ef7181a0fec5fb4ef79dee1c4495090cf28ce496a77bd1fb2116519c8f14ef386a20d9440f8be1178a5e9c5a14eed85160a1c1a8836504ce207c5f08bc5288e2d0a769c25921953aceaf58abc91ef55b41be88f693f31d844fc85289d5b487c1fa92889d531b9c31f4ea791e2104a74bc7731d2d282650484129d37582410b4e97ad224e521b4c77306d21bdc9ca872b05d21a4c6d4817f0a0d1ed61ab87b49d2b197c08b45118a220b8a747cddb11a53a1e24a89de9cdb23bc36d93949cd71d2c3954e59825a04cc0144e43a3e63da420d91d29c671da41cd4b938e922e4a716c4d30d6e573270fc7e925cd386627485048b4703242d14e11a86a3842709c4812b32277a708d59922da0f92424c3ad1091383e35895929c1b05f427a4e09a11609748fd4e058726222401481e902220c4a6f6cded231937f63ff946298032efc5d78c011de62fc26fbcbdb18222f2c5a58df38ed257fa602cc1915c22f845ff83a1180937b61f9916a93ef27dc66d4deb8d5e14426f2c6b30b35) (q (ReplayFast.packedGroup 6 0x46044ba91588c0f07e43034bd581422f52847c1af28394206528881f14ad40b65288a572336297206ec0dd2d5540865288a3706b2297280ec4ff00fd402e251850e97af2f5c70a8bf89bd70334010950d1bd64e224f3d50f13cd3fce0f78a2e9fdb07f40f98a1a9f735924a164fa78e8a02e27b1c0cd00422254b7f4f619ec228721a7c34f1ec53e2e33184789f03184c4a4427984f202e27b6c2770aa93d8eafe8a529ec32b5415b8ace8a3f04b428f45ef97be0adc5d94279812e09e42f74f5d801a0faa754d73128851fa63f4821a959b24f45668b1706a62c225a9cb531d513d6600c8f2a97cf2fbc9ff8be69e9b013ca954f35819a112a57ec58d15f9110e22180dd28113cb636985548d7351742aa45958826165435c4f2b802e06044bb4df1884a37c2792cb1f0b562c82341c10d05c519f6341852d0cf92e460fb931a827304e45c844ab8ae212aa5d1c1e9021e2e8a754cea919420d5c6784f218bea53e278acccb0b563322786c355178d32ae2f58caa9dfb0d94af74ef79f725b22779c56925493bb6a61940e9d532d4c5c14e9785b6262a74ac07f088106d60ec81b4834306ac0d081e89cdf4d8c7234615887e5ddc30a92ee9c5324440908aec9be7069c0ce81e881631d440584dcda7b6133a617c03d278927beb7d89ef15de0ac458943fb8052043608683fa93df0afcb62493f927e30ba4f6c9ed13de106420d900a881717a42054dc1aa521524bd54dad86b24e326d1c5e908212e968ae918f08363d82101cba50405366673790969af7448456e4d0d86c654322f4c5e50bd1334e1ed904a90f759bc43d447b89c611ea660c201299532d68ac906f230a5c2c7ee4cab8dee09fa64cc5eb0bce12e2640d4a31b1531de7af91730832460a629cbc505722e9a61ad4a3089124fe2d7893f19d930be49f8bdc9803582c1944bd59fea2ada5d2cba528ee3d8a5e8c287176f5acca86487b90f6104a5d2c415174924a67a694c6922324a448882bf2e292e9620c8f589747139c23f4b9b86822e36a9a82e296d7187c5e2490584ea24122e7c5410a72173a5b3cbd92bba2f52592ccc91a0a33f44358ca696070bc414549a585822692576cc532dc92b962248445156f01fcbc7950c925324a45c04a1997c20ae45da4a17ae1238545bd49d397ae2ffc1ac8b46939b0d6464b49a5857e2a3a4b6c9a512d9272615d8ba4934b269415a82c114d9269663082b3156d25b66cc8c14855b231c1564949a97a238249fc5ad0b522f7a494d71505622d72488d715056a2d52482c23f0aa9240e2af825b058d24061b88328836b07440da46cd81d61b3247dc25d12d921be3ae9590825709640954185807a21ba01ac03503090d863b4836091ef53ec48148e78d962402471c48b1c51237636588dc915b1b2c456417b8eca32020a0c6150281035e06b817a916300fc5b546cb8d960082377c4e3092e14e4208801f0a7611fa2d1c2210b450c9e377832690b70eb442d48478eca53aa30dc3950c3504ae018812a8fef0d5ca5047d1adce239a330c4932a7d19562be894881c303840f44447826e50721a7c8b105660af461b434b8cc23a52066c9050199090e12c825f2119033606682430696111c471834e8b7b18e431d87d4869f134c26a84812bae277c49284952dbd0d2e06688f7016602b412196e71112238c42394990c7e53244c2834b29ea24a4189856d05f20a14757865d297a238409884d4848723dc14093f5016a238c42380cd04860d8c2de834f0c7d16f6121820506c6033447b828127ea02b405980b511c6211c3e88889125214dc1a788e3108e03344c293cc848723dc14093f5016a238c42380cd048618fc1b2834e891b5a643b08cf0869f03b41c984d302a61204acc87f7069d090e47b80ad0166238c42380cd0fa2222449485370ada090c22386390c760dfc1b282f101da02cc0568889279e02d41c985bd09a6135400c848d069f582c5534243819a211c47188f7016602b43e88889279e53d414093f506a202d40519499299226141a783132b3223949a093270486376cb0588fa84871954b06957504b2090c50b48fb903e28648bf90bd04b2090a47bc0f1088e0a1c96780cd19be238c48894e90626575cb92967324fe03ec47b8e2d11f524a666085d0922303c4066828711c6211c48897010c760a2c26983930d6e12042099409002e4d22488c84701e24ecc9d4856f2eaa0334b8094bd0fee1354b7c88e091c7238c482c3190199224e44985f891f723ac46948ef9ebe456420d91828487090c6088b4b17b62f2c6f9816313a5238e62b8847019a0c249d988e305ae0b9414294f51d5d238e066830918ae02b410a80b3111202d40518847072618fc552815d25fa03ec16b82e5197241540688a171b5a50dca408bca86770a1c19d828a909b4b3c1434847862e03323fbc4d3196a277a27cc4fb092e13e237dc01926e118261bf89a48b0b0db413f446f8b16163426a84d3101a131c23784dc87f704440f443e39b9a442a121cdad103e50e45e2423b968a2fbc1ac8bd282f3013c2be858481a305e406840cd819a090c477823a8487273411dc0fb019905e6b46835906a62f42068cb512e1e2d0a066d2fd108e090c1fd80cd047602d42e285bf04c64ecc14296e7279e1b9c26984d501a209dc47d85550df61a24236964c81a313545ba8eaf2a1a) (ReplayFast.packedGroup 6 0x2504b96931ca0a3094c82851fdad1645328c6c2591e8945aeb699096822f5ce408b4bf78d960c2411e8bf70cd93db699691fc9da7457491786292461314e6298bcc92bb46348b58f5720e51f563618f6d15d9027e218809e89e3111404fc09f09e21f5240cc95d1da6206440f893ea4c348e41f8926098a3314466b5375819a11229b5d289248e3d5c85e53438e3e1c6c3ea4c6d98da4d0a9b3c21100be00a29b2d0d51eae49829add0cd24b23d5c94f5357a49643047ab928ea69f33249c68cfca68f34049a2d38d199913c6278841097132e249c68b7aa2232924263501b80fe0a1a7ddc3e718e53816b258e04948329049fe943712213b4e6e58ed3271a25ba72dc7410e92396ca3c4f1587e2406a572c10915c93bcea0f86c28b37166c2aa49b393660a1a769cbe90b5e33fa3c4d111083248622b3c5670f1138ce38889b497cf097c7694be38abe156c2ac90d497b334ec83b855920e92a167ce929f083249d24aec24b12ba38544b74a4194822a1440ccc1117b6303c71985a910312a16b77881f17b22f7c49f8fba92df24fc78a495d8b5e4d1454245af8b5e16ac67e4951843659ec779493383d2043404e491397c62fac5f38b448c2b4d9406a861521d211123f3c7e7126625444ae891312dd4d162d68cfe93ff22f407746d98db227fa999c6d9266607d45475341aaf234dc7f4533f981e17d46094ff383da3fca99dc27705090386010888901c20c4a999c6d913fe2c42998d4210c194cb612f95e287fb0ff4834855f22bd27fe0fe89fea63b457469b9072a61f458c7eb9141261e41a297cd33b1585342628985170a3234224d5c81f135537961598c3e88e3143c2388b609a8b35147ca4b9b8b4609222cdc7410b3509562ae825485074c9c14148cb86aa53f238bc4230e2e210446540078f2a001c03e417984a605e212ac03304a9027604e8b9a855b1b2c15640238ed6008a660c05725f1186630c8de4954f02d46604965804203344b2446f8a8e11ba0b8c21102e118de00686368dbb03b4553433f8ada1b7219ec33f06792e4e3a88b9289f323f427c41798c5205e232dc56d0cb509562be8254923f025c48f40158ee2005298bc5fd0bfe21fa986d48712d94c0e0738f72a60309747c84fed83f23fb295bc8c705550cc6198914ca2370aec53e4a859a5a38546764a498e82446a51dc273256d241e4838a3b150a0d4c52452ff87e6491a711ce2322f94bf6161948a88e3007c08b84710821462e8ed92ad231549967f183f31fb144d646382d911ed3fbebd18fef182d36ee93290bd226a4a346dd9032a26344c48c652f98546090297bc23511c144c6839946722d53a0e8988e832142156c84e52f188e22e5a976d15f1a6e41d2975c27325714b7e26184d2a2e35d048b852dd917a4b5e06e84d2a59b00c403c4d85915a36127accf59048938462408e10a58f478c13249e98fd627a2456d3e311590f9eb9e80db01be0f9a81ad00d07ea40d295ed72f231922b645695d70a6e56a2871d079049e438a0cdc0eb29a104ce099880d0335434eb5792ab2a763eb648596830c0d23567d6950c879f4be484b83cf2185116646a845921a54aee0738f7696832d44a1f8b40a1bf1ce486f52b98c6a0a9a95bc235005148169028fe0a56322b4acc4283a59e0a0a495d04b2866435a290c92b0a4127264e48bc0a55f45fc0738f8e8d8b1d9c362521385820acc62d520f92f62eca906cb4f014e296a904cccd1a0a0ae4625520581ce3ce28e8cb2914560b0c5864cf59886505c67a51c1a3a2470454d82bf150d31ce9f1807f25592a5e6618cf505862a5a5b6cc7319060d4c5b651fda0d209748af51ed98262f8460c84df15c1479e0cd90ae87f708840648213054608d413983faa3cb02bc05b80288a3f0884064851ea3c7264cacc51d194a62f4c1618bea923703b448d8aa4935726ac59a51cf897611f2070c977061e03828e0c2c1057a3322456d3e32bae22b4b9a82a6846708cc132519b84420322397c265063e1cba4e6d5e120de09748c04941a0e609748c64429928210a44e6832b06ae25028c5d59904825b0c02b8444923b05ec3b0876b1a65036606c891ca2f34a441fa92249d0f566474396dea2eb00c42b492e72a0e25322cdc7430b350a263a082889bcb0f846f250e9a5de43a20d2c6032829066e0d2819b03d145b60fa96fca2d3425c12790f0938715a44e192e6a26715f4a954f8b89763e2a5c8c819172144c674185690abe48da5f2d1d707ea47ea214c429199918c6318931a96332c645f28071152d449666b8b8f06b234626e1cdc32b960d241a386672b9144862d59316a15f0034bb348a7907e108a318c8a70c610f6e82c83db215d447e01c8f46a2371d243a8875314110cd619a952ea223105c976510f8342143a885d6ed24220fcc91b5109856e2cf227dc8fd09f5440e11d8a409edb0eecbd846b988121ac2352c6a51eda1ae21f6c43707d943fe595941ca1fb45741f8916aa1f3435c09f91549e670fc479950f7912a1c9a3e8c7730fa21902493d42317b1026604c89268d731a9435c50ef936a284c20d97b08fa70f941f385410fa526fe0668021137d23c647892f0a1db1ddc06690ebac4218f2874c43303d1436e52e8a5106aa293a06ec15101b943660398ad4a193474c8f3841523e542ae21788d2985b02446165091a0de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eec35684b3150a20644f288a7164a097c99f881f0b8505761bf836507821c0c9788948829f03cc480837106fe0d941728351016603ac07680ad029e15cc30b815d01e6134c14f95990901057607980cd02ba1ae43ea95990902133a35ccc472e661ae231bd5991c21057607680eb01e612c422a810f29a6057230bc2810d961fb4ab093f706222fdc463414f815a02cc079890106e20dfc1b282e506a218dca1e849f029d057636e87e71111053e05180f3019a4e1c29f8dd9154a05740a7959909024154520414f81e64e1c29f8dd9154a14e429b80eb019a230c30b817d029e0c449ba877d09e1185e07682fb019a4c5436e8f59138a03e42409055122637b406680e3147624fc30b935a91871d44ae6463785024f8c9ba4617819a185c56e8c15169a305c6e48c028c2f18a451d44dda2c60fd48ca43d3a3ba0fd490143cfa1ea5d2489440f3864a03ca1dec3f522c10cce2098311131d03ce0798b03077a03cc19984d5016a010412584831bfe128c94591ef251a42f494080310e2239721dec0f306660ef413180eb01da132cb738cc2877b03cc173833304ca03ac07684cb2dce010405680b5117a0a149b3813b00b608d42418ab701d6092c06680e303362b943a88bd92b9a1852199c2f101e703cc37383bd06660a2a1dec0f30666033414283d31c765b9c131831705f2185c1de94a31d5e0b7496e43bdac7a526417c8285016a02cc05680cd1c7638749e796e704964c9c46196711d5e0b7445e88df09ba018475489a10e0a5254b73804901c6135431b8483079e246c49983bd005e4032499c93312f210548608e5d252525e68588e5d24d524ce9128e5d212d230e619897905c61d2cb638b608c2f0be406696e701d603b4224810d25b90f4e0798333279e098c1e9963d01665b9c18b82f911860b7445e88df0c2e0182461c9d909a90f4e079833304c602d439680b3015a0f4c26a48a7914e207c6788ca10c3e2e0a453cce91a5a32dc6948eed2d291ba63a889c4864f0a4c193433386fe03cc19282e506420c5c13186e9019a38ec1a8836506fa0a1c46a87172946362c0078081002e0ccc25782028be31cec80f4333884a033412580e3021227142c695130b96155c2b788d31e8a27b40ba84d50976142c10c848309ae1f0c3e3882b109e1fbc96d87590be20b2c40f9305141a2cc4696963102360cca3accf9b2456105c93845f18bea17c48ba840723611c5e9ba80f08dd31d64172835106fa0a040798263279e03341928e3b1d221674ab080ad285e58f4a4c80a306420c9418b84d313d622f446f806101ba18dc1e68617264e23ac3748cb904960334453891b0e2e33bc6738ced19a230f43ae919e8e2f1c5c461491ba43a4a1420a9262918733c45c18ce90bea4e1238bd6990e2e2dc467547178bea1c5c81b90c10f264a4a453c0cd1356207c4ee88c30bea24ca3acc0f3064a098c1be80b3015a34fc1e9c0cd08924f3c74884d301d6246a11cce55257d03ce11c83d301e60b943968d3f09fa0c5c132963d0eb2575c8f18e951b0903ce1e98239114e0b9419292c701e202b410a80f3050a526407189c102125ddc96789a126d5229e07880a304ca08d4a0580d305ca08541908325062e033445e82dd05c223742b983b9136e2dd45a98869159a1a7c303958916da21cc2fa88a6936f03c4abf91ee8b2316449944617864a26dc69f447187e63de21e9c2f906a20c8419283170472092c071826506fa0dfc110847123c6185c2878483093e3a0c924861526820f4a30bc26508e2185a4e0d06f23023d5c8b3461781c6478c9b5447185f203c414080ad04ca0844b1e837f06fa5264a17828d046a1fb49fb93e30052185cb3784711b7524ce62d8fb91a1508e6190823881af035c01446158d864bb4ab98d371eae45522cbc21105ca04345f1828487a703344e0423987a602cc0768265019a112411c93e305020fec17c423984ca478c06683d3089202b40598325062e03b40758211049634fc2698483101a2a940ae823905ca24cc14242398b2e00640248211016602b4269880d0966109405a80a30442033417c835106fe0d9479584d729a605042638751149218542ab82391bda4d3c5c49347286e1d7c6c68cc6847303340718239141e08643e18781109e278c67a853107be4944326925e99eb118499649e384321f1c3f787c3109e033407183f31bbe33d431482cb103e278a67ad36524a64b6c8114a0fa1520fcc8654239ac0e08e4b3c9683141d165e10880b3015a134c40688bd0492165c4cb4be39266016c45e4a3ba542471481f90cb005e2d623f6c74b05024fda1e9c3d305151d661928d3f0e5a396cad143d387a609941728759014a09946d784b3050e0a341928cdf24fe084412580e31a7e27ac25d84831476011c24f8a8517c627943f69751198b18a416447ed8fda1f1410c90b508323d224f2d0cd25464a5c4f291c6964b2584592881f0c5233123acc3d3064a0334b4d877d050e034c1728cdf24fe09941528325042234fc26989eb0eb228ec46e83c1008d2e5e3318b9687a709948f18317050e0d94a8683d3138a4dd248dc80d01ba246a661c8bd18a3033496b844893e312fc4f84b8798a234521d9c4bd07651ae66618cf719ea2e1a058c6b9016122366da85068b6f22342db537f8e861d2c393532da49e4a547ab90c4a63b) (ReplayFast.packedGroup 6 0x128c09d80f905aa0cb4718950f0e4e14223f5c3ff2592089c17a87eb1ca2121473747eb81464b2402982f51ca2028c96482eb1c720ffc0d792c9044e00fc38c8e210f92226c4a687298e0a402a1ffce4b05e20ffc17a874f0e8e0e541c787291e3239e446d8ae50fd5236e17a92c90e320ffc73c80a305d63c643a3874f0e5203240298227045a1f0c2b583a9072a0e3c46d89e915cb1c4478848db816a399478c864f1cf21d1c3a787290192082c1c88393071e2dd45668cb910d2034434f8527262e0c9443a8b5302b6236cae98b6c87ff1d5c3a3863d2ab2092c06680a3279e089c02989350f861f6c1ff80cd01922b9420a8f111c9e423c04a95011c692b960648ee51db239048478081012a38bc147953887ff0ffca8781ad05092a16a91827e94830dfc1be8371170928ee24784d4941b55ec2b6865f1169263e4c7902493d70f9ca6349e5848e150c34149e3a90a23222d0c64d0b4126de34687711259262e4c582f90d2223724d5cefd0651268625b897292b30334aae49498916256233fc2631291194e2b695248b27010c0f144db850a0bec35d8900896f193408086d711365b2c093867f0eba136a234c02f089b097472e424d9a8e54f46be951d096e194a002d1bd228e11348739083049a47342b280050f8608b4aa391a525923fe2002c593236e268484191cd0aca1134873824d0fb61f3c4278d9f235e19e42e6842f234a448c01f85dd2a8609b47b3800500124cd4a9584d70fa614c425984690976470a2c9c9a1239a113487385931ece10548d293cf239626ac3e187cf289126ae8e68415234a47248418565089a439c126954705223fe24d0d1cd1342006c7b349a1889a439c1479123134246dc1408bd49343473420a89ab2349113622691cb228e268431491cc93434734841844d239626844b891ae9343278c4d089b7236d278e8419147089a472c12d855f234a24d43e28785082a5a7c8db91af014a46f24dbc4191ece26aeabf91c893130a348f1444d889a3d9c00d91cc8b2710648e6444d9312451c4d58593235e01448e6908304b2159497d80e3279e469469b8415090646dc8e481b3089a3c147f897ab0a9238022c9c593131126ae4c489ab235e164e13195992f32164c14082aa93570fc44d5498993120be24d5d3cf2349262613186e70ba603344c449a18cf246f24b8c55f04ba1e6c1f98970931f157c12e83f300a21ac21f6c4e300fd069e0d383ed1be5262628f891f85e243fa2e3c56d0db61284395978a836b5b9c48b81b48b73171c2ef8571094a16e244ac8c72be9171e1c1828b07065c9ca1e45c1a6fe2de2225c44b0706381c2e0972709a91706b7387710b82171c87b47d1a7465622225c44b2ab91cae38f871b0d1e3cb22dcc0b72581112e06685b908960e0c3e845b987060a2c4c485b90a064f6430883830146022c39593950a361352395c9890b72140c9ec80a3011606a40cf80af0c220e0cb7386f70de61b8c39581e9088a245c57e472b81be54ca2dcc6110ee62c541c196e70e5a1cac2dc856d112a247c2c6899f0889262617a83832a6e1cb23f4c5650fd125e62b793a892af0f0c1e285371eb925262b78956926727c40f44105820a2a92493c77b2781246e07988c3a33609923a0d051265506fe300863281df0c8c26a849509a6230c10282f102625b9c46f80ef037e0e943a084c702a222f2077c8c309aa04c417896e711be246c10280ef0606566496f96e709aa08141c7874518a204e248dc8c3040a0c8c26a82f102625b9c46f80f49187010490b4229a7d208a46b446ab8d562622453c56904321f2444d867f2a0a19348dc4819850e028498c47e78142362a3eac6930e491c5e20a923a8e071d0c73546e9819a1ba48768a5a8dd3033450e86e90c7a5e6c3b98a572b1221d43ff9081205a0d4486d92b5059a0b5ca8c8a4c8dd30334b1046dd819a580235cc58d234d1ac601894e28d5b3cd4224465b8db6196a30bc2b71895170e5748a27056e2c2a2cdcc731b7e10422cbc3291b6e0b8a267cbe915ae2fb45dd83c18ece181a1a0c64f13850c4e5438359153d0c464938bb885b72f7470a8c0e847f2d0c5b58be0813b027405a837d00c5053eb689160813b02740a7828a813b053c11f82db01d603b41888315074a02b4b7382f90ae60a140868597117a02745c681d7267653742cd4311829e03cc05996e7015a376419480ed01d60be4b6f830d18a2381216dc0f306060ca414580b32dce0be42b996df05b644d211fc14f05f208fc62b82f92dce03ac0769387050a043429c8eaf068222f4552815109a508fe07980cd06060ca4b6f8c3482bb09747a2414f847e05740a780f312020d9417284d30902478c143950d1d1d08fe0ae814f01e62404172828706ca543466f837106fe03343be844906220f1411f92be86230d94a86800d001e57d46c59349138a150420986b707d508fe29b85390782362c00b824509020c4c11c86e882bb053c079890106e20dfc1b282e5019a1b2c65f828724fe337c3be827502ba011c2b986b1062619744828b97129105760a78371019a0dfc3be8cdf24fe1b2c07989010e2e528c30e8311047e104c267850b0a1e057447e44cf89aa03cc480828704ea1c5ca51831106e203341bf877d0c3a104c11f82671972337c93f8cbf0d960d941728351090605742aa88fd0cc6)) (q (ReplayFast.packedGroup 6 0x176c1d6922f1f3a010ca1e92c90906124425295c7207e4a54950803b11461b0432687c3080621fc427877f08ca012425983d50472495a272d0cb022a1054272909c8d9b140c28095ca89cb045420c84152afe3d2c7454115822a3e243c492c9205604547c492750f12499c77090b712ce49bc24b8e8b09561ab4ace84cd0a6e14ec93e8425001a004425984bb08fe228c92092ad09ca1f0c02889f30f02114c1ef80f30b0e09148804115a4ce49d4770873f022a1b3493e84a106b61c6c35689f308a51b3693386d9243249d4395902b0fd647ac36690b68fd749d4933873f022a1cac8158ee1216e1ab422994e90c221c74466850b091e135c360926e8e471c8c1ad46cd995e1f2444d848b0e224b9433e926f0d7628ea08ac11524fa09bc93a41158db2486493a9267036647ac0c1873f0e5640ac01e85631dc23b7c771848b0e224f4c471926f236a123c08a866b08fe11f43669407097602ec5548b2d1a3249040fa852307e221c40ab8c2f01fa1e3239fc6d92432499c93a872b205603b407587eb016a1cfa3f5cee10906122c243927d24de197c3f58ba2919b2254287850709aa13643b8871d12112256250835b0e3e1c6c26c84128e7f499c36c92190ac649d4395917720561cfc1f89241216e096401e821b0f92226c3568435112a49f48158ee1013a1aec37289cb0b4249bc24784e51f152256703835a8e7f45dc4ad90b68e573b840208107835e4de4082c107020a3c1236cc0432b3a49d2366c1a913e22672360cd352f4115464e48f9087ff0ebc1ff4213842622521b7c55106dd1ac602986cc852f0e5c14b417782ee2842357c6d92665185e0f98ff28c0f091c2a182110a6e4adc12045c3942e2e22055c20101550d16029834486df150c3574367842624121a7c4fd0cd105ce14b8173019a311cb3c8cc90ed60d3c585831718ea0c943038cca869f0df414b834f06fe33321a7c29716f605cc066829719922c2c0f6835106ca325ca1f88cd2616149cb3c429782e6033414b92092cf25a8caf59674852f5a6c0b980cd06fe311c1a7829706ce0e440794367850a03347578e3b12350d3e349829709a90c4e05a85de852f05cc0668325188d05ce1a78325052e4dec0b987730d820c4c15b8a9f0e7e5a9c9b0876906a20d641aa8a3f14fe0d9c57e8a7286274dec0b987730e7e1b04b5393610ed22994625829706a2185c1ac8c2b16ae0d9c57e8c1c852f1b0440f96a682e70d3c36096a726c21da49bd8d4100420c4c15b817316ae18f42e18c4b06de30ac0b18353052d170e3608313056e05cc5ab96a706b2170a352c1c9052d05ce360837d06260adc9bd834f1a82008431e86b1185605cc35246b18d825a9c189937b0d62185c40f4313a6f60c4c53f872b11fe1ac454f48ff8d825a9c1aa85c28e570c4c53f86c12d4e07fc9b08769147e058c1a9872b153e1f8ea5b861f10e6099c3d788ff050d1caeb4d80a32f110c4e9bd834f1a8200841b2872b147e0c4c1b789ac86271b04b5383130b8755bc2e1472b86ca4dec1a78d41004205cc31e86a58b8a16fc352436f8b8a0e441b6836f137e4cec39546c1998e263c9b087670d822dec3f18c7506fa2bf2360c98f26c22a1c63d81fd26f60d3c0538b15164a325ca109439199a0d444d6859d0b8a16fc360866f1ec52c961a7898f26c21d9c1b2831715fa31d258ac34f131e4d84350831718e92b9657294b695fb181c2e14ae5a842325a4c7c325069d1f8e18b834e8d63112c07d46a7a17e0fcc8524599a9461ab22c2ca490d4d0f761458585050d0f1ea518599298d08c670084e30a921f8c23f94d9021d01ee81c8231202e41242b1807b1b7a106c20a8f3f205e410caaa80970dc629348128051078e0fc4823851d08a6174c071824b065e4ce21e3d0490462405c03d8fe7006618a4aa08df115c908c657e8fe70462263c79f4231a08e41241e3902508321ac481c407ba0923f9c03d8f3f07ba411c31f83c7046240921eec07b1e7e41241ee8afda352410a03dc07b1f7d293621786ac80f7293482480cd1b7a105481c902f00f60fd41f89047204a163435c85cd2b2a01641eb8df3050901ee6de8fe72092096420a902f012e40e482186e32aaa34dc03d90470c76104c24184d880f718844b8807b014a4092572c55d04be35f4965969e8d6319e4817416784ba014401886b104364beca33897103ea1f0c3b28e692eb901ee7e581671e7e01ec526d017131f010cace904282cf3f2c0b39039209208c611883dd8836405a118c679083240ba0b3c2570afa013c018821d0f861e04812898f07e6519c4b883dd22da3d5a03dc2570afa013c018821d0f861f3c11887c50f0a1f2c3ca855f07ea3b3c03d93f10ce61d940b3447188e23e424f9c6110801272620c9266929b2bcc15b8a3480af088406483d700ae016c4ce46a78d4e134a30bc3550c2d1abe35789f291b7172426a47eb8cbe27c2394c07314f9142691883f124b10ffe1078ec285d706bc39642d593922932116cb8125fa28f2029c3ff035e014c1bf900a80a70ffc9b180c90fd64b2411380a300a608b43e4889b0ad600fc1ff81af05d60bd416a8509000a39ec167832d1c6e543c79384151dd114262b584850e525b2a16ac0c90fd64b2411380a300a608b43e180f71cea028c96482eb1cc60bd478483ff035e1d3c3a381dd0082) (q (ReplayFast.packedGroup 6 0x3141c8838507260e541c7820b04521d741288ae715ee2bfc58782950d421bb428a8b0684a307540628395071e207c5504229818a0e541c7873084170324110822704ca16740ea824b071e0e54062817307220e141c9820b00e6291c5498a6d14f22abc65995b30526050c28a8cba8417014c1dc80c904161d741148251073a565c40b869b0d3a20d445b83f70d8e0eac09f86750f1d09461c9838f00e629c2114c0c907220e541c78c5900e629f4546832714c507960ea838f072a03140b983910726242ca9d92ab13d258a43508c590eba1b2411694df0e5107561138053019208840f281d504ca15bc70d4227844e03141c78395076a0d14029874f0eae1d1c31e82870ade12bc00786e70ff5089e38c8395071e0314029839103ca0754066956d16c6386c6298911014602b429c816304fe0a141a8943727f905ae0628053072a0e3c113816b076a50f45b1416b82d6230a113c9b902d74f6402940c58e3205ac06286bb019208841c9838f04ca0ca2062c0c51ca2089c029416b818a3944029816b044f0bcc2c9828a82d70324726857d1b8a157c1138d89018a39441748e39007608743e287850b661f0c3e780ff00a615c411081e503aa0e3ca7986df04ca386c6ab804f289225ac5ef8a5b1dba0a72062cdc5044e362401d805301920314726857d02d6391ca988e390c9e392c7278849024a39020b5c0c91b8a03147268251044e362401d821d0f961e943e1884f00a619342448e5d121e4b8438284d703061c8472540c59b8a089c6c48569007603242ce871913021f0c3e487cf109e226c0628e392a62391c3268101091239742d084652a361d7425b86e1027d03166e282271b121c644c087c911361f2c3d287c3109e03dc3e780c9009e16742b4803b1a7a03fc327954f0452391c2448e5d07fe243ca8892e10b42546c3ae816b096e07b437780c51b3d08a6064804f1b8a089c6c4871913021f0c029856f0ad200ec1c88395092254b49608d57001a216ca8a8e411c7e54341d58edd1c49089e9648053844e028c0294227844e0e441ca96350451022e02780330aba15f41fa85b680a7014c045460b894213343568435149a128425d84c30982182c4d3951f0db618acaf684b92e4a114a315c4a10e9e381c635460ba686307a2d1c71b0e3e168a2ecc4bb26b9169686192932522493431489708b0f3504bcd443f81b210fa2c0c0cd15b9031e25d80c68acf039c05445358dd22962043c5610c9e00bc2b389492cfe1c343838821010e208a047c3ad011e4d42183c6a30f621eb43ff88830b020c1a23dc0cd0ba6027214cc0510b0e094c6f34185891e08c2063c48f08f6007cbb84087830a14d40f680f72aa6058caa7864f01fe083c245803d0752031c19b85dd10fe021c37785770c55021e02580870efd031e350838b028603fc107803d0752202440588070ffe22dc0e688990b4a55a406385770c46176414c860a8e7f12dc232472b86de155225fc4bf0e560ad453487ab14bd1cae53b87ab156112fe90982b3058212fa377d75b117e55a2216c2b3187e306c2168c3a8db331045f082b3152919f636c867d14720ac451b46d996fe2d0c51e8b83085a2d9233ec2bd2211189607c80288acf159c1d345518ac2224c34041c7838e21cc3d78ce289cb00c40178fb6897f2ec461183d5ab1221d445b87672bbe1a84aa5435f913a072e3f287fd03950bfe3b282fe867b226c46b42d180920cf4168835f0cf24a2494186ef07850d7e92b812524a10cf6024883105a30b4433c95c485a3127c9444239929a2c5a092c6ef092e4b0400780111b8104562b282d0820f0124083883107863e643778f9c820f127c7ce4049822a105420c81071eea154402484e50bb604949648f3a824b127c74584ab2b3a20c435685390a763e9400780111f32109423f93731146135c25984bb0f863dfc95687811056014420383d9011e3d4c13f833d0515041e08380b3020e00ac2728565022a105411c922125ce1f1c4488125246e176c1af91d9110256aa1afc1150472105402481b3050244ac0478107005613942b292210082404c97387c711221f2444d87c31056049491b84bf09061caa092c115082a08e47b68239022a10542728049020e010480992210056159497385db09420f54092850f0e0a22043f441258f961e941af812487ab02cc083c115082a08e4083923704de01221afc48315e904960c1812901fe0ba48d14107822a105411c8ea124423a7402484e50bb6041c80983d50db2060c0d991d9269a1c443e587c90f8e1e9444d880f1122049446b867d06be56ac32586490eca2e4431288831166322a36cc115082a139402482392442041c80983d50cde089c45187c911361b64395850f0a0e1bd4304809c8e57139408a84150092159439546d9822a105411c81072026139445187c91136012491083d50aca1b64395c48f24521b04b6584d71cf91b6645187c3017202043e388911056159425fc5db0a1e141c38284d70bf220f420343d58aca176c24193ab07aa143c283870509ae139c45187c30f8e20ac44885f90c4212fc22780b9084a020420344bf844e2a9425f84cc87ab176c0d991d9269a1f1c44895ab0c4202d42294107822a105411c9221044e041c024400780762604a8d80070f9504160829626847355fc024c4e50aca082408a8419082a) (ReplayFast.packedGroup 6 0x36ac451894d88321f0c76d87810cf24f647608d7d1e1d24ce22a92c91d164f64092959d0a7600449b984bb12a225344994951883223fa4a6c519114610643e18ee32f5e3ac249cc0390012120c9648517127212246f493d911463c0c20c87c31dae1e0433c893faa3a3ae249cc8311b4d24ce20c8d9a807300e4752893309063c4c6fa85191d164f64ace88310a763c7c0088f0726e61e6c25d87c32f5e3b22499c0391d4a145c28989331d923c4c24f8d11106212ec783493392663c7c01c8ea51e26144c24f83f319e524ce01c8ea50ade3a2c789491b897610bc684403980723b2420b8a4d1dcd00e61f880390012105c9eb8ee71e0e3c4c28a851309c633ea482ceb1024a3b0247fcddd1bde04946f448f78a2e144c9eb976919f123a62488d6e919b124477748c789760eda461c93917b60acc61d48bf891625d2004cf291bf6002472948b38a32145c02883f107b1002677d80091d561054775856511322934766489d84b2086a004c0310aca22746bf93cf1e4609749798efb279e3c8c28c85150a2e1e04415884f1afa3b3433c8eeb287a176c203848300123c6c23184971e1522764598f2327b24b0c241807b113a5c5c72948b39df614643cd87c30f0235f420c8ecd0cf23baa44ec7c3109e5d7c78584971e35226601f85190a2e096402883f1043634e41ec4895aaee4282449c049251d026604c8286910707ec9fc487b8a3a53d242dcebf050d08e65768145051a08e241acd410c811db611c876d15d601dc6214239906a08e21b3c367065120d6069956d06fe26dc26a423984721db4069956d106a0e5c0668b770eda3a0411c483590b60e5c0668d15224a0afc287914f06ca20d23b6cd3f04722eb45fc80d32ada21ec56c81f7019a2fec3b6852710fa20741ce487b968e0e5c4e98353189e2f2242dc1ff03ee2c9a055c0ab2aa12126079883d8d221a1c46e48358eda5a5440d8815261622ac2938b8f1a323c84656461f819a03cc2e942399c0620d41918cd718725a8c5be82390c3a4f8ca0d8267193620f430f8cdc8473380c41a96a3047220f61bf89b68473380c41a83232d462df470188350646060c06686ad0472143c945483599b60c0c62a4823843a2542404c79b00623592118d3fd2b5e1ba2029c0530461201e02988948ffb014c466447b80a611ea0c2c05303091a0e02986828ff7014c4f241a780a6069a2e3c0530b8d03ce02980f28cb7014c32d459780a6165a199c05306650276029809c81c3014c070413380a604ca3f5c05323cd1f46029910e8f83014c874472f80a61cba3d8c0531339165602985948f5b014c6d1410d80a604320d0c053034102ae02980aa8f57014c64c478f80a621ea2f4c0530bd1102e029840a8f13014c504476780a6266a38ec0530e391d5e02989fa8ea7014c552474f80a628523a3c05312ed05c602981708973014c25c474580a61f0204dc05301351cce02987448cc7014c331468f80a61a3a369c0530da5100602984008ccb014c332410f80a6043a28dc0530a35132e02984ca8827014c20941e980a607a2398c05312651ca602987730dea1b4a390c00f1b15075e02981991cb2068c0eb4719840a1df2077c8c52f15018e1bb80b501de018a377c1f3296e4cbcbd34167a4ca3eac7ec8fe303ba059a04cc053013209fa36ed10b1c660072363c8c727ed1a8e4be8a188d3725bc49f8bd28ceb3f7c5eb451d80a61472082c053020918ae0f695da8be337e42d485f08c4b003c00f84fa8abb003c2ae4361aa324da41b0460d8abe44ca2f1c36b0b9b09c414245b786ca0a5209ec8730f5e21c4402813d2f4d16ce02989ca8b271a1c2bdc6910aa90a5606986cb0529147e28f96968abb007c97544fba5ee23da27cc57f0c1912de2d487d08887014c3b98ea70c790ffe3b990ea876f10bc3e94395891e5eaa1c9c1db086613ea1c7c73325150d1e30894c708850c9e1939005068a0e147fd4327a00640048038347200e0c9c7ff838f08323cba1c7c3452afe3fea193cfaf068a3fec33c8326868f18a47ea43459f5e014c1a390071faa2cac142825920020d147fe83f11a6e10542418fff20064b3c22986e313e50d1e7ea8285068e3fec7d790070ac6038c12c9001071e0e461f89666871f3ff420a85cd1ffd0d1e1a39005070b15bc9c3828a868f401c1a380e3200219e47fe8f571f5d0d1680383451ff619e41a3cfff08323cbcabf9002868b401c20a8a4d1ffd0c9e4b88ffc855715149fb429d8c9e1894169429584e20aac15382350e9623a4563834c84a319342448d58847333742fa8cd8845309c41a381db13c5089e02980431f4d082e11a92b883cb46042bd916683bb15942af919283ab1b74229416b80e62952064c7c911361682062c3251525023e2f1808e80a7089c02980c904420e441ca8265279e0a1ca86822701920884192805304ca4f3c2b7859d03aa00840b581dd050e0a2cb4d969704ce0d440f285bf09f20e3c0ea8053019208841138265279e5a5c114859d064a5a6c143826705160d440f285bf05e6315c2b78021072a03140b9816b0e9e0e4c3a984910cda15542eb820b047209440398a7b18b22aea128c35101920e441c28393072a0e3c6418ca314823394620814302c61454a0782932c2908e60628395071e08e2114c3b72c524be2105c0c90442089c132859d03aa)))) (q (q (ReplayFast.packedGroup 6 0x6ae00d81ab0011084600d8009042206ae148810503550a4600482ef1ccd08460048e9f1b6106ae1778e6080070a4428a85170136118c23080030a5a3ada04dc851105a22ca00dc1ab0d5a084400d81ab00120e54218880680370bdc5d0845f08e613fc28082f70356026c1dc801b0012144c20b841b1dce36e421784e31d925e3467983ef0cb63c7a239c09b001214542898cfb077653da22fc6ad03550e5600d809b082e106c77342f780120bdc14542118136006c20d8f128357006c04d841b1df1026e00486eb013500b601685668137026c74c41418982104a04dc09b1d4904ce2b6863b0a361b4c2e8409b81361ab4746409b80362534746800908621284a8f84b90e363862026c6590206243200dc00900360bd46a4401b9ae2006c25080088037006c6b8401f8dd6002200dc009003612ac6b0401b8036121c6b780090cbe35e420a8d6b009a138c6a8801f0a0a12f438f87ac8037006c6b08d79082a35ac6b680090a2a144c3568d1309d2547c21884b88073182c004401b8956002628c85150012006c01c8133013635240a093d91a9a35d43cd87c30f02213c6be8d67078a0f0c006853707d65e8425d8d6e8283006c099803911d2006c099809b1a92002428a8140826700e40d58039279e55fca1e84911dfe0024bb188590f9a5db4787409ba59200e604d8e990422026c01c8009090a3c4c77f8def269a1f0c3c088b3082a04ca108c09b042237bc0048f13269a1f0ca19884f07e23b04bb180391e263bfc20a88c71db5084604d8e9882673b6c48d8ec0813700240998ea5013608440d98e710e225b9c01c81051b22146428a85170a2638f405a80af016e0e546878d2b1a4613fc4068d190f62122406c84751d250e5628a85130a02112c9aa8aad19c217041618d26842304cc01c809b020a36440048ea50ac214541088dd1072a143c382845f0f861f1c42788912f423a4c0298e850bb617e431080b308a5117e09980091302096471e4395826600e404d81051b2200246e88515091e1b047494211826600e404d81051b22002428a8211091e3a4cbd088590f9a228c6e842118072143c38281330136002475285610a3214541088e850bb60e5404084071056223c05688810bf10e5601c850f0a0e04cc04d81051b22002428980b901da03aca3f8e3d065a122474984e70e6211cc266432d819a1db41468b86842300e404d95550ff904ce04d8039026604160d784a3020904ce04d803904220cb4526813307e2365a099c3f100722934004851502661b046eb432d813608440048515065a10546cd83f109163ac41ca8ed70d8237721cac5170a26123c25d8d10865b00e410886ad001214546dc83f107ea3b2478f8437086a1634aca87b10ffa123c78397a110b21f344518df4842300e400485170a2600cc9eb82110266293467c88f7097610547834211801200cc9eb803904220cb40c28da684230024108832d92920a464108781116508466dc84151b3504ce0048d971d723b242458133082a3ac204dc01b1ac2026c6a4801b1af2002424584151ad614540998d6f02831b046a641338a2a144c24784e31a25026e00d8d791a9a04cc6b7809b082a35aa04dc49b09c651a404d4133807e006c6bc8009090a04ca04dc01b1aba126c28a851309c60fb422f8d551b86356c1968cb08073006c0048d6d1de2026c0a08eef00723a3424593631b4106ae241943c82831214abf8e8c81373bc400d8d6d0012026c74681411dde5d8c42c87cd287a12b46d088a31bc50506778801b1ada026c7468043092e0f1204dcef100123be400d8d6d1bc6050477781ab013610547688e010a923c141ca41ab882a3b442719335018e189a0a0c03f0265026e0c181af03663684739871111c63984247845f082a3b4201cc009003635b402180391b420f1428a8de30d82233201cc4a710620844777401b80363bc400d8ef90072106c746403980723bbc09284191da100e620d8e8d12ce3bc200dc0390836002401c809b0356006c0a084911271084624e972a8283115428c8291024a125c47f8d9b27b20f0c1e288a31dc614ec00887c326e61e046be84bb1209006e0d5809b003600240a08ed72ec621643e68edb0522366c4518ddc828306ac04d801b0072002428a867912d61cd449f814104223bfc6f786c12ed5084628b851309fe13f44a841418d5a050449f82112ec621643e6849f094e37bc4518daa8423132475c895b1c2e08444b78f030ade163c52488fd0b96127c2de84f692df145ca8e493f8a2e4f64418893f1e051cd628a85170a26347c33c873492d720cc41787cd10aa5d8c47f8eff11460a446d3473593be14542898d1319f632342648d29165e01dc4b58735106620bc3e688552b4e5d8c6f4496b893e3b0239ac7350a2e256ca8e92d092a3348c5ca85f5014e34840668aaa835700246e880390036026c74281ab1d263a64051893387da0a1a0d5c03702670454bb1409b883200e200dc483001200e449989510d5a25ac00d8e930912364401c86ad129a10cc21884cd0ffa06c4b73809b014204ca04dc1b11899006e28a8513129a138c22f83ed08661414283801b2c5638ac04d8cb103560cb4738496b883600e24adc5190a2e30924a8c9330072106c74c494d8832106c74249398a3237bc4a692e89267120c00480390a324b2449c89331bde) (q (ReplayFast.packedGroup 6 0x26ca1fec34b25a50fbe18685c9106a1dec6a0898502e63494ad1430d8016236c25084a3061a583465a430d8016261446d84a1061a1dcc39292d508165252186c5bf0016236c18692d50ef61844aca94c9091e03341ca83ef10b601fca4a43ef819a123ca6495950c224b543bd850b072b13fc21e9787040e13ac0f4430d8b7e002caca80cd26e2598c18683d711dd0c363d881a10515065e00a8504818b26043e4889b0f961e943e1884f0ad204043268e5d08ca4b846e485a0801724c48d486eb27b2120c9e792c30b92092c0058197240a03144c087c3109e0c34080864d06775694232430da30e039c7cb40c59e92039c839400ba79e485c06286ad0c7218ec06693d90b8a17242df84af00224f3c01082870016199419d830d0aaa17ac209400ba79e0a1c1458483095e003c37591a912624b0cb4b836509a6098c25994a311aa002c9a484f2818b1bac8d493d9279e4b0c49880cd004223c4241824b2552033495780c507de2ad4145828704ce5a5c1b28a431502511c402881307290fbe9d8887d103a0e5681990bd25164a34940856502023974ad98de0818b18848bf90bd1d360b2a005c2f906a20c5c1b28395144a28f454780c5151a002c53e4395903e27f219dc33b0e890e0e41a86412cba52520a6c4d509065324125814d2c1a34dc8ac414d89a605340ec89df09661354241824b019a008431088350ef61dcc0b995bb10961f0c3e7884f0706025c967840f266a04e4467912f0bae152426b892f09fe13941ad87e92b0a229c3388461220a0a64922438383b2134c06680210f0e245c4754381a15a0fc484f4367822a54421a5c5c90b8a5d1a199cce9056e2aca189c6db060f0a1c2df856d174a4c444698d410c761a3c9c442fd8db61d5471d8e1d0b8d0bde97e961c85df17bc15e8de485d709641298fa885b3037435642ad89821652144c0c11105000e0018306810f000c043427980061752122c0032eb5073600194fe8373000c3de41af800622120cfc0030f6d05c600187b8828b000c0e6411780061e32070c0030f75015e0018886805300a46a79068805300fc01d8fd6802b00a40b8871b0e3e140c280814508960e0c189802126aa0a2c59580b7035e067c02b81b9002a14dc2a0854311f20ed417e878b1276376417486b3022d00560dc817107060a2c0cf81af016e0a1459580290e360c4c0109355002a37643d8824504ea038431a424582e24d540dc8313028a112c014871f21d60ed200ac7ab002906e6225805704c903861a5857a80af05c41c1828b0352067c05b8285165600a438d871f028a112c18985a300ae06e4151883d01c106e612283330e5e04220b8c44b07061c0c5bc814500520c4c9aa86870d220bd44cf8171055a09941da4171870600a417a899f050a112c3818b79028a0c4c9aa868d02e20ed4b5792ab2a760c5c7d641718d221a343438170828b0e0c0149355028a0a1498f807f0e061bd4bc884b90d220bd4174899f156e2f540b8c83d06cd0516225831307fe0c4c22985b9292904b69f18800805300a4a6a931280530c9401440e1854605c2014c5df016e00a41c0844b0b8100a61c0827905f24c4c36681a90a0600a418993550e0a060c2dc844b015e0a1463694a9025a05144d186f70d06517c66080e0828b4d541c0802904f20be498983130a060a142dc844b295204b463680af0d9a008438281831bb21ec4660905501c20ed433a40e1a0aa0084146827529461554227857501c205147e28ef709ca3d32096c543137a0ca2070d06f1fba388c8c2402985de0bac04881d303b60e041898021005206bc09682e711da0a2406c80e080530c6417782eb0122074c0ed83810626008417c81b905b21404281802900b23732177c2eb03a6076c1c0804103720c64a6a42eb8626008405780b7262622243d842af87fa1852148c2af101a3eea13cc1ad05d5069e3b595e5279506767c886291f25044e61686ac813723f4aca87b10a1501363d883d6807349e493692e32051007e2b6868f0aa9006e0ce81a6801313041db40038006002401c801a8013007c00486db2a3e3bc200dc01f000600242b6858d0db6172c06680210036044c31d86390d1e1554026898711fa1ae4a6b800d04f1013600f8003001215b42c686db0b96033428a851319f62cbc0398aac8007000c00f80090db6547c760401f8006006c004801f009a53cc73f404d8006007c7628eb50036002476084a1020a365c0268eb900a6026a0d5c4930bb1007e0d5801f1d1a00e474c41138072002432f84930976176448d84790032044c9f58dd507d506ae0d58ef5052236840268eef1de2031c76884151df10a4617a8008835700e4787800905ea00e436f81ab1dfe01346d541ab8012124c25d84d081373ac420a8ec8809b121cbb0873c800701340018de9003e3a4c724856b11310136004849309aa1b7c00440038036000c0218dc70011000e001800901363644254804c8137026c001975f10a220b44ad8e0b03560024108c56d0db65d1a0d5c5191afa3a8204dc0030906013404d81011d3206ac419882f005e1f3442a890d0a5a4b9c6e841ab8012145ca8e8ea10db6547a026c00303560134428882d0012145ca8e8e9f1d4106ae00482ef1cad026e00d80091a863642001c003090e120c0d5809b009906ae45988330f9a08440d5879b1b05) (ReplayFast.packedGroup 6 0x17242df8d4111a64c4431d86ad0696528c205404d801617142e485bf0496188446d84a3094231b40a6863b0c72015404d80791fae00c410d87c70fde01344f6840d1e61013603c800b11b6128c04d8055094201ec80a848f201e19342418031049631b4066814d04361f2444d88d71ff61f0c3e78fd70c421ab431c863b0b8a16fc010804d050206cc8048fcd27c60f5c2ee82990fd23f0c38282490a1623f4058841280f3015401d814d0c42092c00588db0906123c250809b0d5a18e463685c50b7e0334010829f247248b4080807902ea486c02685db088a1fa41c9870503cd01e604d800b11b6123c250829f245a04041d792390496120c0a680550c42172401d8c6d04360f6c3e1884f0f8e1fbc3e587950d5a082431c863b0b8a16fc0668021149a10cc90880510efe020437184130d3201e41f784d708120ff423340798076033431092bb1eee01e4165845702b20624b2d429f8496002c46d8483091e12840a68055013618842e4803b18da086c1ed87c3109e1f1c3f787cb0f4a18e431d85c50b7e0c341ff829f1ee2103607382c9051a102e2698deb050d0a7e0a686210496172400588db0906123c250805501361ab401d8c6d04361f2c3d287c3109e0c341ff8433245618e431d85c5019a008414f43ff8016026c46d848f245612840a68055049631b410d87c71122188435686390b8a16fc0668021242a176c20c87e92b563dc438291d5009a06cc22281db13510f6e3e587a50f86213c01d9163061a456a04dc0550496236c251814d0136120c69b83db149a282c1ff841b1e650ffe46d84a30136092c02a8483019a053469b83db149a282c3568433007e18e431d85c50b920084310829f812e1b8c209829f07dd0f6e46d84830496015400584a301360f6c02689ec87b734dc1ed841514150f6e1f890188137015446d84a10906002c1258d3701360f6c0ba804d24c210541f8924287b7236c241848f0942053402a803f049603340058d370d5a24d404d83db0f86213c31c863b0b8a17242df80210c4229342199261083627d404b86e308260fbc26b8409121e0ff6323855487df025c12584110bae1fa4382850b13a21ec21edd29d07e2105492a842f24e5026e02a824b0016236c241848f029a24d43e587a50f86213c356803f0c7218ec2e2830d07b610bc0268759082a106c7c2404d829a1ab421b85bf0c7218ec2e280cd0042026c02643db807e24d43e1884f0f961e941868d3707b60fc4929841524790f6e01f89350f86213c3e587a5061a1f1c4488d37019a008431083f124a6106c7bd80970dc6104c14f93150bae1fa4ad5870512be4782186c64d121e397497084d71e9d01560a6800b11b6128463684a309060154014906920ee0c341ecc41520d90c368348a4d0d5a358c8358425077e20843c0826319a501560a686390c76002c46d84a118da128c24185c50b9216fc2ce83ef149a1ab42128055061a3ecc028803307b10c362ce85bf0b92171400588db029a18ec31c83ef00aa1ab42128a4d094231b42478483007a0f6c18690a700a20f661f883bf10421e04ad283d8861b0ff418643db807a22541df88210f025d1c1ed43fd807a1ab45268c6d019a0084310885310aa213c448882511520efc44a838125ca106c1f890871e860a040d9809720be1b8c2ee84130bf21c14285829f8812161202ac6ad084a2934250848f0946120c12580cd1f624264850909f2126040402880551e82039c6bb83fd10b2214414f882d096a160c1ef43fdaf3e135c80d429f805e033431087970fe201e416595972cb5015652686ad0866092c26980970dc6104c849842509660a7c4f384c520ba4f8c3d8805507ae2e6c82743ef829a18e431d800b11b61284636848f0946120c2e285c90b7e033401086211e8a0fbc7d890992142427c84a864d0202176c26984b308ca214c44885f92b561c14842828103662e4c50143ef829a002c7a286390c76236c2508c6d091e128c24185c50b9216fc1f78415216642ec7da83fd09a5013602686ac87fb00bc35680cd004212cc4b98855104a0efc1f890a3086e026e26084130886026a1f7c14d0d5a002c7a288db094231b424784a3090616fc7de90c7007a04041f7885910aa1e9c3f88825077e0e04aca84370f620ff4039812687fb053435684370b7e565431c863b0b92092c06680210c420b2c1cb84d30982081c209844309da07a21f7c8db09463ef424790c7094243542e4830dab4a25ca026d595086e0134a89414d80160c3484b8031061a002c46d84a1244a002c46d84830946123c250830d18da05341e6900d0496086c3e1884f0f92167490e83458c9a040439f430d8b7e0534aca83cd0b920c3441a87730ef6350400594c911b61284636848f0946120c12580cd0b3a0ffc49a87c30f92213c205841508360ff41a284831d4649ac03d83ef0202135c27f846307ae103a1a2c89b079a167432688d7081a3cdc813834507de06cc26b83d708c2103e2599512881b00fc4d043fd891e498c1fe8f8c881700fc942903713424a4a1ffc5bf029a56542e4830d106a1dcc3bd8d410016532446d80cd21821054858848f1b320ff61f784ff07ae0e549b843ef812e142c206843b0f61054601d80c51181053600583ef2aea0c342e48d41130a236c24785bf09a6376cad1979303c205441fe8249029a))) (q (ReplayFast.packedGroup 6 0x341f584bb0982565421b84350113045401cc71d0fa10016375849f000a433c24f8005087a176c21990cb09224314326848320e618a401c908b0e22154201cc49f000a41cc85e86ad086a10dc21990cb00724e1c29b95950dd6006c0cf81cf044e0a0407180f320c2252c0bc9052800b00e49c385372b2a10cc24f84a70922120c375814d0d5a10dc21a80890036067c0e782270502038c079894b000a4a548c3913902f24432002c6eb09061244253849f086600e49c385372b2a053404486ad086e10d40cf82810036073c11380f31296038c2ab8005030e40fc7f08fcf02f23f1a0cfd59500361d4c0f484532f36081a0c3c03b02021934451950b0f861aec427833a800b19e403d92792542176c08082090f361f0c22b86590009022637584a705f21bac2418491094e127c2198039270e053435684350cf2155c0218443075e0b341048483079a112c03d92791e2e4a848ff81010076176c12e951b1bc24b9c0ac81570306061c3e187cf08ae1944025819f0ffe0c146a5911700be4cdc4c880f31e0a2382025c04b011216ea22bc84f075e21fc232857d096636bc88b444b875e0824326844b064e47a470491fb1cee04043cd85db08d21f0c3e4887f0e1a1c1c427889b0aee15e423281af10be546ca7385a08897235c45787cd2699110e94a903b253249b48fa825d0076176c38887e90c52461a0a6d281270e155c05183cd00624a24946903304ba086c234864d020237843e187c90e22546c0f6884f11365e8423285a102ca539c6d9819280af218c02b4039893e124401c81159f2e4a0420c867924d900e637583cd08660b44253849f0906045420c814d087a193424189550d76106424f84a709221e6c3e1884f2b4a00e221ed0bd0cf242d201cc03908ca19e40809032822b4aa479c8fa11e920404326811507fb0ff4a8544338ade16342578431001a1324a8944318ba200242e54417a3de1c4494544118086558a207c3270e224102206d2931f2a00dc94895f9043a18a43e387ef1a8a03c42d28cc50a6a102e14692c6866f058c0a2880b066d0e2e1c583870712319a204cabd143a2b843fb8ad2880730cc56643ff95c217d456e43fd9daa11921f7c2c905960a3414b43db8b1a0e4a1e7c55d1fe90e4e32980091fed04ce0048132834f04840d3438383b613c21a5c74f0fda09021a2c59b23150c4e245915e861b033401086890d2a22d2183c71b0e3e104a0b8d49702e10b66004863e853f230c4c18a56800f156c12e8006851300241324269848e41520d9c60720a906260c480cd01e655720c4c0cd0ea905d61b282df05f102c637390ec813710dc3d8407980be0b6202ac0cd004222d4288404d92020a1200fcc4505122a62005d6990d9100262e4800b009a01e4183801f001201e417482630146013446d928b00aa092c2418d3700f2124c49a87c3109e00fc05883a9009a002c0c485090d5a10bc88a91c724ee4a5c02780ff16e6100c2dd401f8496015400489350f86213c03c82e9009a002c2e485bf019a008420a809b11b6120c2498d3702ea18ec00f82f30d5a134c25981b32a220a7c21791b2836749b42f6828482eb4a048dd95a52a21026e2e487430c7218441c14009809a42f4005805504c601e402685bf0496033401086210c7618e400f9567012e17a42f6800920c242a41f8809a81630bd403c409ba0e63fd48298297053209a4aa6407980aa002c058804d0b9241cc6a090cd0b8a16fc06680210836559c85e8f490c7601e404d8555140a17a20a6d279149a4a32058c14d009a002c2e480b109621352058c055049605d469b804d0b9202c41f884d30976491a058c055049605d40588d37082a01342e285c90b7e0334010863b0c72198c2aa81b309a50a7e1f891aa836712ec25e85e9036505d62e4832e829b092c02a80b1082a172420d814d065e34da0a6c04d00aa053403c817483670fc491f417587e23df20a6c04d0b8a16fc03c8f8f1f0e18ec0a640b18016015402685c50b9216fc12580b120824a8c0ba9297090a34dc94585090c7601e4469814d8d720edc21780170299062602a804d001617142df8f3d0cae282c81b8097076e10bc31d814c82eb125426a40b18b9202c426a414d89821e3a058c0550496120c69b804d0016046425880b109761422058c5c909a50156026800b01622e94005818918da013405888d302ea0154125862121364c0caa387c30f8e1f6c3f782c9051a098c5db814c8313002c058804d062505d6026800b246102c6026800b246202c446d8493049616fc058817500aa00ec46d82e909061594aa387cb0f4a1f0c07b804d0016171406680210c4206241798689025215542eb87e9244e46848eb8659291d0626174971281630134005909b0162120c69f40b180aa092c0058c6d2a8e1f1c44887c90f86213c3e7803b04c606240268621036617cc05890f523ae0a7c14c828122510a7e026800b246631b42e4859d24160d1491381e78976134a002c2e5000906ce02a824b001631b4aa387c9113600ec13185c50b7e033401086210fd214cc2eb85db0bba1a042aa921b225a025c7fa828111aa0b7c55b4189809a002c8ae4175809a002c84d414da2ba0f3c7b940b1ab5648ca02ac00b00aa01e4026901081371d5c26a40798b92033426a82f11656111a02ac04d00162e94005804d0b8a) (q (ReplayFast.packedGroup 6 0x23ec3e187812a3a35f419c80c310c221943ce80e1006a03a208ac1152286040425d918120de044c2af889b2122124426886bb0dbe54148c24115820212ec23e84912121001e017810102261b5c8378115230a049c07f9143023e460484880070922473c8b3411f823e040401781130dae049c07f914301f204a456c866b042a1d042c7830905ca1554171936f04fa0cd2094c14d0201047e01781130dae045409380ff22864614080811f0976053423e411fa0de459c00391810ade4564b06970a800f0fcc003411582261b5c017812701fe0ba48a14113904a1f24080906f02264614249865f022a15c43cd91810db6078c2e9869700220e4c3948fea822b456439e88b1044e4602089d06f104a1f240178101130227343a086e712f245641d3853d2c1904060808115230a12942419091020204548c284a9094a3f741ed8112822b040408f906f022a129c7ee89810496048e4e687410dce25e208ac66f0202120c0948fdd022a424208fc7cb104e19bc080811f024604547ee8129894645fa091c19f0201047e080848323021cf40cf9158820345f408f91850c9a41bc018856902463f740808489041e1f0c3e587c9109e1e9444d890f02525b2c26b81830e0a14348bf420f82463f74837811f230a260412589cd0e821b9c4bc8114824741bc09191810f36048c8c0811f230a45f43e58827259223448ac41238dce135208fc21122fa0bd47ee802f090e04048ac857127b20bcc1e582e923023d7c08f914320de27343cd820f0246157c3e187cb059e1e6419583311b0e45cc967950d000a531a108c3050e8208444e6430586163f741e4830522b10c2e8be830522b20c2c9ec918086170c148ac906f0abe583c08f8c7922fd0c1683783b91a6e4244113c3db2c19067e24f917e832f0ee44774187a2b205f699280c722fd05e63889182829b123c8bf411f9ebe062c179914c8227583408a86db0ada4564089917c822b45648be84872306045408dd60d2d5104568ac859d079a046c125811482374614837864d22b2121c01e87932a1504568378487007a1d0499b8daf228612cc1b34113a0de121c69b824b27521d02086c58d086102ae54e8d030586332a04ec09d16520ae4586409d8eda4742047d14b229210548a940898a8214e421840698da610c2030c721257d012e373804b0dd6187c229404b870a15bc37384310c761b4cba392bf001e4f3c1438599269100e654f8a99150e57ac51f401baafe012c0218dc700364f3c002806901124e1ca1e86ad0a6e14fc248808f003603ac0ec800500864e1c29f804b02fa018429c8dc701e600e436a86e50632027c8c5408fa9b61ab402180f3019a028c1dc875309ea560c1fc809729462354444804d0d7644c420f884110ee0c8c65c852327f9022600d93cf000a0222034c0b50035012e0218dc7003603cc06693cf014600141dc8069011e4e1ca1e80390d5a14e4248831909920c8c6399315068a271482a92d9016a32e48818ded005a4ff448889ef0a461a7c5de88732de220fc08d811f141e0fcc20f924f1d7a496c1d6804b2ca21b02047c01b000a4f3c034808981c64daa034c49f032e504a01cc01b0086371c9e792c90139006e00d959b0071006e9e780392afe001400d806928760c7c7164069a87a024404b8095002e4f3c13280431b8e129c9c3853704920a349f284531b75006e9e780392afe092c0108043000a02e44068183287a120c24884a7098e4e1ca74855708a6006a01cd43d092255fc01080431b8e4f3c002803906fa5dbc78280b907ae383403490eb0c7e1d0c089406986a20084229843f139a5c8448992ff251100e69c38557287a1244241957f25924f3c00284112f7600e4a7490eb0eee573201cc18308a6273400d402d80924a7a00dd0bd2066583c940401385f2043418582e28003082401792e70f861f2c3bf87a500d20002002c0050026006cabf928a803700b400993870a6e56542ab943d090655fc0a692c9000a1bac33c86ad086e10d400d8039033e073c113828101e6252c044864d015643447de90b920c6415c080802f041a023a055c6eb000a053400992c9270e14dcaca957f287a120c2ab802d003600e43568437086a067c14081cf044e03cc4a580892232061c01890451fca3f440bc8fc88113446486a92a5232e44fc88e803102f100e695190cd0c9a00c404488231cba1f0c207884f02020ff200dc183003600e405590451f7a103c018844c815743340808de10113097494f4039a1aa4a9403d825d2c1d00b60448005002655fc94b4013829a4b240448005022a567424f800d078620c44a285371f36431c81e929b2b2a0fac3cd84c10f961e640098611015619e421b803924e247e4042818b005a4622055c6430801004e0028089022a127cace800d001e004c4188945078614e429b83eb060a037c30e928508a602ac3fe430587ba167c2874179809e0a3c306414d88664f6208ac089000a1bac7cf90cd25464a5c418864d0906129c2199041253e040408a84b308ca5d5c42c411582020ebc8668037041236bc88a9113009e26043e1884f1dba1dfcbd0913d010a135c03f9276811312ec2488956800b0014044943d05150226002943d106225141e18537078a00341f584bb0982565408a8f8d0832498cbb2843901110456002943d106225141e18537078a) (ReplayFast.packedGroup 6 0x125408584d51a7e0c8c37286e721d60362094c137035a5b9c057804109aa075c35540d9804218d406c83b5025108463b7848c841f0bc417984b084170cb4ba1420587e636920ffc009068d079e3b291208117095c04541e5801a082a0f1c6cb0d8d072e00480fa807f1bfc01f41c7806222720e1c0cd0e3106e629d836e83634af498e41ab80524c3a0d2c23917ad066e066819a833f0ae40d2409f8bd2027a0c3c2eb1f810526079832880d73044031c1b900d6018c02c818680d7052403581ab0362067c0d58a5b00d6052460a8063169e521c90741b1a61a3c020d5c06b02923054a3f8bdf03560ae46278bb2835751fc0cf406b80c62d3c0358bfd179e058c0a48c1503e6149c43987af035648346718ade835701ac5fe8bcf00c62d3ca3f8adf21e62f7a035cbcf029230540d58bdf28fe296c0318b4f12f62ecc491887110ce0c540358c0b281a50c41fc8bf52316528a0d5c063169e0d4c40f414995be033468b406b8dea13f41e8406380c62f7c0a4801500d62ecc0d8938c80d7018c5ef81ff029206ac60a801506e63062031c06314b607f40a481ab182a005460c8adf00e617d4bc29077114a17fc0358e5e829306ac0a480630373296c66a8ade829330545ef8f01057205245d941ab802a0334a4d8a5b17be06ac177881f036325a41a8907f0452513416e80db23ca26c20d5d49b033f38545ef4197a796071c2914187969e2f7c60c95eb182105f656e8adf0b522b5a0bdd6eb1e4905e656e8a5900e62faa0b5c137154d030e02580c282af15a42b29292829b17d44ed413f85022ada099c639026504ee878813f240d04a62288006824f114c003411f9de65ae208ed06907ea41d208dc5e70bd6147208aca4f178a0b0c5e6411380822c0a080c5ed263103be2b9872a807f09dc1a4403781de00fc01b8f6e81df447c84b40e981a60d4414a8849085103866078bdd2d7e207a064c763073e254a046c7432d59016606480e10ebe0164191808d19fe0c8418a830317d23214622835f2241023619180c901c2023402c80cd06420c5418185d301de17d407440ef80ee3042074c0e92b86227c110860320aa2eba074c077177d0386191808d00b251fc1028371074a3404698875b06420c541818c1319224f7c62f40c9811a0164a3f80cd064633f46968321062a0c0c0bd8c0f191e4f7c62d408d80b20334598832306420164a3f80cd0ba62ccc56d8b350bea16bc638405980b20c8ca3f80cd06e20c8418a8303051602d40468b21163e2c8c5628ad715f22ba4a5b81cb10e10236066808d166e2b2c59d8adf15e207cc2fa85ad0c06557a046c0cd2e3621d443b88b7114202342d488470a960ffc0118ae2811b03342c08afb03862bba02cd47f019a0c8c48e81f900b20dc41908315060602346838d0317da312430182b52f090236ac483c110ee2eec6438c1d1142448202cd47f019a0c8c046805906e20c84181828b0ba6028c06480771829032648e81f90a5221cc41f85f52c0a108c1dc959f00ee2ecc30189752bd101660469623019216a402c40c9819a0dc41908315078201dc5e0408da8fe0c8c03b8371064202341e08c18811b033419083150606324c5e18783184d017eb1180598bea211a02bc01b051501160648980806b15b4218402580be258a003c007004a4b0c080917f26c623ba012c035000e0bd41738024806b0404003917f008a123ca8b85432b2a545402c87ea800f3f74080917f011a0494003918518f231da003d06f005e001c125810108aa39142b489810f861f143c0878501864604132853d22ce00d41f98057101102367ee906f000e092c0809159011a24d43e5882701c246144a4817d2c190386003800922fe0bccb7382fc811b3f7407491852122038404640e9a2b2122c8484057aba254746be953d0c96192435f83390c02015a061c93102010116003810104ca0bd4173853d004b46148a1864f0069001e08080451262456400381010906011401280c3230a122c7ee80e90082065a074c00722b204042418045004a030c8c2917f09163f746ff936303620a2a061c6db072603bc7f587290ba500960808113000e120c02280c30022009408584771fba03a4044973f22b245fc2459185141a171a089c00709061344074c6e70089030e2c684bb2a2a0f9400c93730a76199c46286fd0a39011600380451fba030c0709185091600148ac40e1820206ac0088dc7030d030e02280071fba02368c0906f0abe08244e6916707e601441d5802f02021154722879b138220243e187cb0f8a07d408e81570f021e543c2877f049a02f404680850371011617a9185230241bc2af89cd0202001c72282f105ce45348a1879b0c9e1f2444d80350976011433d87110e1e1c2406180052d71030e3cd87c50f0a23ec29585770af209e2022c4832a4100d68c0906f0f361f143c287cb0f2a1f0c3c0855f006208244e6810108aa39148b381e513820eac1f98d471afa54f443f824d0d7a1afc30285db0bc209e2003c035139a001c7ee803521220114080849502160bd417891850276453400a817917fd00d60038fdd2586456408086e720de00d4b069432806b2314a8b4007820200d437381e7000e00d4373810102361244a96897901e21d040b58b18806b001c0ac815702021154722918120de044c08a86d722ce07941f9879b1382))))) (q (q (q (ReplayFast.packedGroup 6 0x8140038329212e0bec12c81c70f861f3c07b813b28120bf4184900d233a147c857849505dd0406102811b01464c6414381010fcd046e1259223212e1594003803104361f0c3e7823d240e3dbc08d8281224e0a6413190f08237092c91190970aca001c018821b0f92203c3e187cf047a002410282db23a60a145958263025204ec91282fb0e22046c13f832b06ba0e5c19290d2847b001c91092071fd225c484b4205847a425c146824b240e001c9118565038e1f0c3e287cf0f0a367c10290f104c6488214eca5121b22f4a11ec2f7201a044c9119207000e425c2b281c70f8a1e1410292210252489414682590f861f3c6cf90f101ee0b6c01083050dce0ca417d8309047a0bc48ce8b2b05390c169038007212e488c2b281c70f8a1e1410292210e261b9c2e9922085ef488c9038007212e15940e387c50f0a08149108129244a0a3412c87c30f9e367c87880f702321b9c61982fd05ee0ca217ec2fb0612553c8ce42f782521c4c1b88c0d27390bbe9de921c85b70b6c125909701c6001c0799223025215949108265038e3d5c3e392070fde262466242db819a001c84b825901aa25647f442cf825203ca149c1f70286520c1b0428382c606da139c1f30fc5026604c8c292236026464f424d971628fc1618b7a848b104414541e18a8a16420c5c5f5114903263c88b1b16162c8c0c580c8833f159470f419996b62d543548b5c805f00bc7d8413396860acc51e41298db61bac1ed83930112150c2a385890b8e04a4099977701e24c9c3c341338db604a41798393051602cc59580eb08dd04a617983930b12151c36d80890a86171c2c7858b07b615b412284530c761ab409980090706528c03482e90cc20a2c1428b2b0252517c0cc81d303c251ac0cf4245872616242a386db0112150c2e3858f0dd61e1c14282e917a9014e24c8052820304041434231a59e08b622787868403098caae81ed86fe01a20dece43262a43220b8c163066e4f740b841b7814e06b20cfce0f0651065e00d81bc832b2f9c4a0419397b6067c5d7417989a60014ab8410d8ade04320b6c36d119104460ed81cf0996044417c416b893e143a0b2c3c100c504d60b98bef17a62fa406f94191e1a207a097c3f107ea46b2070c6a12a321b14166866f20f503560bc80d500b22f7206ac12f01aa038448c8bfa81ab0e5c16d80e117f6303c09784fd181203545a6876f0b024ec40708bfb0d260dfc43c8bcd189e2ec40b288750ffe1ea443e81f7026a046417c82cd05ae2f041228293060104d62c0862b03264a9a097c0d5169a303c9d8887d103a56cc60b40d5802a05ac5e6896501c22fec06a8201016a04bc93f956d036e04d446f40d5982e1bb43b180e117f616040fb84ff181e30240b695b917e60354ab6416b81c205ac5fd40e1981e16040fb83972d462d3407081212bd6065cb0c8c170327028c5e0927f2bcd04563ae81ed09f103f61a88439087610bc1fc8007139a18fc08a930901e25dd465c80a305024fdc4f7823112220934abc852710e61ebc41f8193032a580c9b68421083e03f469b85650752000208ac42f139a001c1a88439087618fc141827306e20ed408a93e304ce0a04116969b2d2e5e8c2708a3684e710bc4e6863f04e50a0e1b19419076909ce1b88c0f06a2093640f8bdc845b039c0ce421196463404b0d83d5062a32220ffc4df1a01036e11682f720f902669598c31056e2a0a01ac00901b6026430986e71a4a022401a95b52ea624047168ddb0f0d00d606d80990dce184c6928009019a27aca5193e3298e11041e387150142373c0a3803529921c4c17884d50a7a0e5425840db8012036c3738089042218440ff84d316560a1445c827f1b260ca2108c6e709aa134c00380890506036c0348009019a0a2c5958285279e111c13f90c922d6139412c82170f92203c108877b06520b5c31b89251df908461958b2b019a0a2c2238641061a3bf4194839728da0d74545841725190266172800906e202640ff86e7071a0ca20ffc0092b3207fa04cc0cd06e20df4103836506a20024373832901320f5ca04838c813300240668007053e05cc357802111ca0ca404482110a52207c43a885f049a191404c424d89021d04126806a82170bc4085828a8377036c31d81bb0dce184c004828504e20b3c87297471aa609cc17c42cf8dce002416781132aae13540988f80859f036c142827103761b9c00486ad29463034ba3427385162cac066813981b2507206dc1bb0c260024a6480db13d6528c9f189290e2a09ccb6f80cd004204e420040dbab6a4bd4a2789850e2606ec3098d250dce002406d97471aa6265c17c81131f02555a06dd2d301b6076c2ae86132b6a53244c286e71a4a01a406680211fea0b3c4d8899723c90b3e475838f070a487a0ddc56d0c26349437380092e8e4b4c0e9946b067d01a67368009037602243b98015019a1ab4b4d836916560a14034941d1d5e15b417c8d53294501a61458285011201a4ba386f729463aba08dc11b01110ae6861840d000d0a5635d832e84fb1594b6c427989465b8a13bc1071f45095e053814c849b2d9c56a422787422d0a10ac7610d4a52fa0ebd19506263f8a0d9c24b036506b6ad983592919068e12f96e083334ab439b8444825325fc03f410b923e036609b84cd016a068c0cc81ad2dce245c0f480410252) (ReplayFast.packedGroup 6 0x27c09fc81f00b5027e011800b06065a8c06688691006506a011c09f2d46002c1818cb900b61ab430e941b004616742d696f30852188cbc293448047027c02d8e150045027e005830300b65a8c15f809f0c5216b43568ccd16f618743da941b192d027e15f80238046002c1818b1700ee3332011d6a300160c0c65c805b0bea557c39c85fb26fa506c49e80770851002e02d96a3013e008c02c8e810ed632e4294887510ee22dc450813f00160ad461f805f8b56017a005c13f00160dcc61f400b8b56002c39d82fe827f33c40f38c4080470c8c12580cd004627bc03b81728047016c04f876b2d460c8c65c852910fa207443b88a1263604fc5738023045504fe02d809f0ed65a8c1918cb90a5221f440e931b00ee30dc1b98ccc813f027c064c6e7002d027e02c80cd0496016cb51809f01920594af58b9f1222137a064ccef1a66318c15884de813f03345648b392bd62c4a02dc05900b6027c5ed80c91621027e02d809f18262cd403b8d00813f016c04f96a3019a04fc5a5835902924cfc0c9414980b65a8c09f8b4b2b6620544558359013e0524a848685180d05260b3805b027e5a8c5a5809f197a2f2c9fd826727c605220b3c05b2d4604fc5a595b31026201404f8cb9019a4ff46198bcb288e099c14380a3029904fe04f96a3197204fc15f81a30c6104fe2fa809e821f167400b40c980ee331a02dd6a30192016c5ce40c9813e016c0648325021d0326b518b7f197203345ad93050c0618ca02dc325021e003612596a31972003407180f30cde0bcc09482f505d25b9c145828504ca4b1c09f80ed031e22f402d87470336042447a82af02ce1b0c0bf81210191063e07982f305160a14174813f02524b1c13283170032597c0cd410f819a1df404f96a3001a0a3406986cb0b6e2dd407982f302520bd4145828504ca0c9c07682a5046a27fc087868f11ba1a54287876d26ee3b4a023c113008d027eb5180cd1a5e2e646738359013e03345988325062e34b44a18c8e813f033459880d500ee33f2045c2f301e5005e19296a30646063c00680cd002e415406a808b0dbe440c885809f136a1664351891127fa1c44139823c813f1b0c6e5408b813e0f3419280cd002e415406a83232d4632e40c786df0632022c351891127fa27bc3af85292bd621d45dc885f2c320c442648e28811741548818cb90d76003406680e3011613740c8869f0a52385443a8be115aa2d0c42f87112ca60c4426483b08323033499f409f802e415419296a30646063cab083e704ce09c426480d10322207c11f4017864a005c18c91da802f0c9400b80d30dbe1b9418c8c33013e07640e88cdf00b6186c1a586b10ff60be204fc017197e1ab418c86d50dca00348c5861d18e6027c2d987530dc613bc145820f0aa5005e19286e50daa0c649dc82412d86150400b805b1b161ab41c18752847b00741b28c528117464c870808b22c1063eb63823d031e0dfc2d98285165632aa11ec23d099236bc3b887d52d8e0334304969b138e1bcc98a423dad8e1dc434684d92e42005438e888c84572c8c5628b0b2bd62c720b2c0cd2dee33220a4ce1515b605945f8400d80b21bac00684d502f20522006c00d0dd603cc066822b01aa4b24002801b00b2012cb918ba122060a2c1a8823d0bea4cfc40f8be0847b4a7c1f99258801b0c6437580f300361ab4ace8e8b001a003c29b8539048e3202115c3190dd603cc02581952b3a3a2c006853704d108160d18c70837f16a42d6806a82bb05740d7c0492b6d05960fb81be8277006c3614123a592009208dc56f0861040e0e3800682030bd415c405d84b2001a027c24b0246009609d810107ce013c08d83db0976487402e892929460bec84b9225000e040408d803104b215a410d87c301ee0094912864d233a040c169405d820204ec027811b2b6a5572027c13b051a040408d858d000e092c004812904c6425c912933d21e2528c0e3804f0f861f3c427822b05f6059425983e9115a598c00c805d04e21b9c25d8e1d243a0b8c8ce95110906122480687eb243d059609d811b04c60404a5194428277425c08d859d02020f3416d800702524cf409d824b0012098c87881c70f861f3c373832102e654ec955807307ee325441b88bb2ad21b2434e94ba827704ec84b8007023604a499e8101038e1f1c3f7959922d243c49129223079a0b6caae816514a62eac0b980e7051e22e47b79127260e0a045f7871123a50596310859d00e60fdc0f68a5d059620e438887632c8104ee84b8007023604a499e8101038e1f2c3ca959921e2013c8b4859d079a19cc96683f70dce20dc035887718f62b6a08dc63f000e3fa40b2811b2442001c09d824b1ede0a3484b886d0f8e1fbc07382c882cb059414091d3212e046c1389221000e3fa409d824b244615641468e8904ca08cc01881c704420b1c3e387c507321fbc3c28cc5035e16d40398b0506a60d545648015167106be125852f0af215dc3f4870b06aa06bc5828dfd18dd059608088ad023504ee003825f01a9046e08d92c70201046e08080072b3241547f480d48203001c080811b244218fc7f480d504b6425a08dc00705b60814080811b076a0c8c2e9411b825248949118101040a001c373811b11724c1c09d890126de474c878871104a62b845e18165182504ee18a811b8dce04a499e92250202)) (q (ReplayFast.packedGroup 6 0x2d43f18a98815b0e5c8e08297004202b40648a7e815b346c05b80ac81932a6c00a8a9f0bea02d4376835513b902d61cb81f700b902ce1cb80ab022604648e08297004202b4059808b03f60b0c64380b5049a0d4c0b1968f10361ecc053818c816b046400a81371a0a01744378a968167008414b83972382044c05680ab14e629fc0598a3f002a2a7cb2a805c8167008414b83972382044c0568a7f01561a84b3b81f106a65a3c40b88130f5202cc27d813100ba2a5c0a19428816717ec0e688e7153d02b6138836502ee079406b409f86ca173414b408b992e0b0c6534063864205cc3098009062e0c9431e863f0df21abc3ad8c3302e61ab4a5193e30442099c031837d00da022c67f8c851a022c744658ca48117022c04f83c12ade31a41aa8c88813f32a44358d0681172c044358b2280db331c63a8ccb07822c2a031c9610e9a14a202ecb0b163e0b0c513405b8e22067a02cd179091640d2000c00b01e2002c0038001015a033402d828100ba2734abc80d5011657548b58059055605ca02ec0010016016c1408007015a03349e7916b217a1b8c155805d02e655d40f081290a3a187a02ec00b26120c8c04480ce80b7016c005800700b201740b993cf0002422405a828522d609c42a7820108510176005805b279e000405680b5019a55d42c689bb050a45ac85e807f03c21b8c3fe851d09fa134c0e1814080b7016400580012112001c05a89cd00b6006caea405b801652640b980e9013d0006005805d0016038c02d82810002022c012856b0722018c0368993059e0992036c00b00b6000404580250ad602d4036872301e5018e00588ad27ee4f8c925965d0e2d0006005805b000e0a04a4c80cd01c602cc9e78059004a15ac1c8800113de018c456924a8003033405985d30016016c02c8007279e009406483bb0ad60ea40ef80d505020d4405a80a301a64ff4488943729ca05840af800081a707040f140c9801602cc9e78025126a1f2c413856b019a035405a80a315ae2d1400681a717d102ce06680d50016016c00380b500360094b6a89350f96209c0598ad7168a003409082f12b1d02ce0058025019a03540038281015a0fd49248ead11264a3c45680fd2cde17d4acc87d3226e130438e8bb480b702b400580cd01c6016c05980d50192002c8fe40c9a3de4f3c2e985cf004a06f4864856b072213a48ef81e10a3902ce02d800b01c6022c0038025126a1f1c3f782cf2d2647f41f7405b80b602cc57a80f28167002c02d808b004a120c69b83f5016603cc250928881670b3c02d408ba9e603ca02dc05b00b2002ca4c80b5013e022c00d8285016a002c02c80cd01aa02cc06882710d4617d4aae928e8167033402c80b50016526404f8025077608e4142866909fa01fcaae8892813f05ccb868d9d0475022e1fa801b004901b600580e3217a0e4492340638016034c07a81eb019a035405a80a3157a0ffc56a8adb1b3a149c56989d710e5016e00580068047437c4fc40178d5a142c855400d80660efa005c00b1c0e002c1bf800d00161cb406496b108f50036079800b06fe0a2c14280eb0d5a5b1c094883d05d24b1c55b89c48017022c005828b019a1ab400b80eb064203cc19282f50efa003430e8022802f022c005828b01660a1407680eb0642033400b86ad2946187411a83fb0d620be4192877d00471d9c46e86951a7d005e00582cf0116002c14596a3050a099c1908cb90046016c06680f304ca0c9496382e904422adc293819b10e217ec08487e505360662005c063002e5a8c005806d157a018c191805b00461dac04f81892b0e506c43980d111562d0204fcb51197203344888373167901b604f859d00d9027e00b806280db018c191800b013e2f84b518cb9004601b461980d1027d01b65f08bb50d4601b204fc05b013e0d64a5b887711425a8c03183231972008c3b585f52d0e1ce4087862e813f002c031832300b6008c35685f50f6a2f1404f861d2835027e03183230016016c56a80231752180c08795e880c7022c02d80230ed6002cb518063013e052402c8cb916862f4c2fa95d30f6a17ec3018bc528362ea20a4cbe116a22b8418a81f32b1215fc5e1409f8016016c031808b00465a8c1cb809f15c247b4ab795890d46034443a82290f521ffc45b82d705262f0a04fc3970016016c031808b2d46033404f80d106b22af426f9589122221d411487a90ffe22dc16b8293167d027e005805b2d4655bc759408b86a25a8c1b88cb90116016c0118365013e53c40a4408b813e0d44005805b011655bc5704149829255bc5844149aade57ac560409f86e25a8c1b2835100b6008c005809f16de328c5e28b690cde03ca04fc3710292016c011876b162e027c678958910ea22dc0058be1199a16a4ab4831719050526b51837119720d4402d94f10045027e04f96a306e232e41b2800b00b60c945f08bc50fc62d0a04fc351027d008e02d8023013e0d4440f409f8046002c06680d50642016cb51809f10d2207a04fc00b019a035407982e902520c9414296a301c616dcbc792c7156e142c4ae8109138d008e02d80cd00160354190869f2d4632e46778b13170252dc43a87e3193e0d94192831719da056c63f400b80b65a8c066800b0606008c04f8cef16262e04a5b88750ffe09cc64f836504e208a4ab082cd05ae08841808c7e813f) (q (ReplayFast.packedGroup 6 0x3c1205cc0010171073600082068397000451541c3800228c20e0c00114c106f60008a4a8347000451b41a1800229420cfc001150506760008a7c8337000452741998002288a0c9c001147106460008a5e831f0004537418d8002298a0c4c00114d105e60008a2882ef000451a417380022a7a0b3c00114a505960008a9082c3000452b415f800228720a4c00114e905160008a1e82830004536413f800228ba09cc001144104de0008a32826b000452e413180022aea097c0011479048e0008a44822f000450d411180022ae2087c00114d5040e0008a248203000454740fd80022a4a07dc001089d03d60008ab481e7000454a40f1800228b2076c8ad011503ae000822c81d31844bcd40e5800202c422940e38002036c4f496af04e60262010c001004103860c085070d26044203dc06b180a19dc03d8121044e2d2206fc12905f1035e00f80aa80d303ec1ba806881a707b407d40cd825e468c1f9919880db0c54000806d150e007c5e98071161501b600f806d17d2000454c8071163901b601c8e14803f007c0e583251a0e01b401c81ff1645007e069806d0ec6033401c80d70146037c6198e150072007a06fc06d01a6037c01c80e306aa0382071c06d0ec60024125862100720e6c8a9803d20ce204c2ac884b0f8a1e142da85790aee0734070ce151949037e0e5806d072e00e41be85c281af072c036839700725a5c2e140d380da033401c835928ae57ac40d879f153101b60e5832101a62dec0668a87199a00e40368351042a331a036c321064a01b2069c321064a0df4036c31700d902ae055800b8016114a032d599124a3a1a029c17909a900f6900805323b247c420d803d1ed5014e90091fb2b3a3a2c03291f7024a012201ec3b92402012401e8a4d003900f60059151240247ec0248097211e0c9c01e856301a6014c90140d3ae164232029c05323ee121c1df88290f9a071c84640cfa7c60326356806e81674a1c242848b2061027624180b480df00d431f405b892e54b2027d5ab1d8e225a01bc0371f2a0274094863e806f02740278f470ad602cc1dc803700b625d47c8806f0f96209c00683f103da49a49888f79018e09ec2c68f8d2eca0684460900b1e6d01be0278f470ad6040a02dc04f09160bc479b40378cde02747c98621009e0ee401b8f471ed2016c05a85db0bba01bc7c18f5507da3e3a05ac21f00b61f24299833c813b02cc02783b9013a001c145931900020a1c686953a813b02740648006813b02d402783b90166001c1f384c90976027436f806e816b001c05a80c980723de41f8804e816b02d402783b90072174caf840b5915a013c1dc9319014202d41318ff4816b013c1dc95f1007102ce14580b5049659840598f95009e3d1c1dc931126320bc479b80c907e20fd47bc8793018e3e3205acf47016a04a498080070c7e067406a40b59f2602cc35d804f07723e5405a807707e257c40398f790112557430f858d04f607b452e87111f1e3da498c837125de5d9436881e881933e547a3804f2e163cda05acf47009e0ee4a199311263224cc03740b3809e00cc05981291f2a02d47c98f4705e20b9c7b48f650e220d0205ac0b302523e543738f47009e3cdc05a80772e1502d61dc806b01e6098c00483212632001c40c8ff5255502ce7a3804f00660ee47c895f1260202cc79b9661117e3e52059cf9102023e4c7a382f11ed21c4472f85311385013e0598f471f2a013c7b7856901923e3406992c31e6e260405a87c30f92213c44d825081933e5406780c881a73e54064cf91019202aa067c9311edd03262ce804f02463cdc4c087c3109e3dbc05a85690f92226c1288f8d04123e3c0928f831f260eb42ed84710a7a12ec7a8847d0afa51947b240b59ede127c7c740b38dd63dba056d66d07ea5eb2055c039000d027e04b81388117492401c40458ad20112031c56904f901764c692888073000402e806300721dec8754063821601740318039062a0c8c1b884cf242e022c034936f02524f3c17588d9013e00e41298259271e415c82c87110421027e2d3970b04a64132045c05d0072249c1b881ba807302cc02e806302e6022c04f8c33015a00e40558a5281670df402e817301160174031828b016e2cac0b98613004206ec31f842b0d5a376406f81350f620652045d48901161662056c05d00c62a645f482bd198d02ae02e806301560af45a29455178d02ae5728b7a813f01740318bef199a0af454f403980720af46638b7b192e5154666408b8c2608045bc405d811602ac05680b300ba2dec1be806c80bb022c05580ad00ba05cc6198c9701662a1c04f80b5199a0dfc03640b583ea095a059c0ab064a4702056c0ab062e4702055c3150646027c19080ab00d61d945dd8a5305762eaca438bc707122b5c0fa814317d20bb49e880e5023221d443887ff116e045c0708163168902ae190809f06460b042e98a9d20aa16ac110831514e6289caa28a98813f022c664832117d62a6c0388b1e81170e5c05682c3013e022c05991c1064a02ac02e83171286321a059c35506a6341400a8b8a815b0a5c0568c3314fd02b61cb80ad049a02d454d80c9014602cc0a68a9e81670e5c056824d02c60d4c02e80b51536470414b838706fe0c5c192969514e602cc40d81430b62051416680bb13150326064969b153d03261cb80ad049a) (ReplayFast.packedGroup 6 0x1a1c348823100b62adc9c4800b078d00863498d4305d21a1c348812901a6000c6d486f7122a5e3c1a4816d007e076414b807f0042095c8f181f50c320c1c075405b80161e1a006cb2b050a2a14132400386fa003406b800300b60034132828102760c5c6c2405b80060034004800080070dfc1b88002805303ec0124003800600ac00d800d05e20a041a8836505ca0bcc014800904c6038c9f182a7079e0aa40ed80eb0e9623aa014cc6d062e0c9412581e501460994110802927c64b1c0718109049218f42ba8d3f0eb6007c241837b10ba1ad44da80cd22164d643f0820d0bba551c07f864f0f862d6443f86a129fa273c765939680531ab401c8d852491000e1b280b9001a000c014831702aa0734399402987460c6c0aa8732800702e401482f3003600c4104800d049631b410d87c30f8a1e141b8801b18da003419280970126024414081e506a2028c172831719720e2c02d807b0102036c134809903c607cc0f080870eba1bb40b194112f4e10142fb8143035a17cc001864f13aa21fa040c62501021d443a5866d037211b4286408781b609a40a680988103157446e82630ae501ee04b80eb27c6038a02dc24b0c424f94004972505124b1ca1282490a1615d401680ad0b6900a600680b9012e024c00d956700520024b9288ea805302e404b801b2ace00a402d821f0e65016e01c800b098655d2014c01b01720e8c3998039001655d413d95d4801b0dfc1b880292aba01bc058807b001a033c140835101461ab401c93e3053e207c02d83651bb60ae421694390339016e1a8805b00d501ee0408028809b002c069807a80530a0401488ad001a0134067835106fe01ec037837103f501ee526800b0d5a2a2c05880e900d604f414f402980360034014804d05020d44924800b0d5a034c05893e301d201ac14f805b86ca04f2026c00d20aa033c14081e500360bcc2b992b12bc2002c35680b127c6376c120402980720036006804d005204ec0b38b4503de0d941b8837f178e2f4c1418bee8053003402d804d05e2006c067828106a2021c014933723b60bec179807b0355021e0f280a32d72047c526800b01a602c4bcd8a8b00d604f46fb402983ba00a410d87c30f9e0bcc03d8fd722be435c32a84db1a9501ee69b814f1fbe10540638fdb2e1645ea026c01b00b604a469d800d019e0bc4014821b0f86213c040804d22e25574069850f0a16120c24784d708ba2dccbd082e51fa50136040800d00b604a469d82f10052086c3e587950502079404386e701ee0134b3e807c809b120c02682e506e20dfc240807a810f04a469d802904361f2c41387c30f9e22c4373804d05f606ac4b190f881030a040f286e72a2a0134456951305ca384a02dc2f11f56016c9e7812920f241a483b808120de29341ec4081a0d2122c83b83511ac6020202dc2f11f56006c834811d010e122c02d4087a0d241dc1a882f3010241e2006c0ed001a016e1799078801b0bc40768fab20ee0a040f28351001a016c1759069023a122c040c087028d016e82a809103660c3c39983a303990036076907705e23eac140905b019e07940408127012e41b402d93cf0019016e02d841520d1049e07681e5019e0a0482d82f11f56020483b82eb20d200341ec8e010dc6179443d400da0d20ea43378127209641dc2b085dd041a3eac838864d001a1fe43df82252a9e051e1729064801b41a442b8827126e003420a84b31ac641bc1db906c8103167483b85dd044250244b1974b04c20a3483282fb0fb2553c40887f90fea215c3ef87f304da09ac836940d0102051cbd084e320e103b600d81e505e2033c179828101da09740eb80f7024f061c46c848b21c503dea0493e30d5a001a076c1e51a76093c9a587c301ee03b449594331eda3f5c8b189632e9626bc8a040ed83ca097403b80070d5a002c09393e301a6143c24780ed2812012410240ed849e061c07690e2824f01dc12786ad149a06149f1813b22e250240c380ed91824372067c28103ca0d4400d836505ca0bcc178837101da049c0f2801b019e0654667940927c6022499382592acd033e00d972100d600e417782f5027a033c14f413dac5e207c2928be1168604f45e242f581f64f8c0fd42ef80de5574756412786a20c748bf918f2e6646447f0915d228a021c87e86b9257903b637380b106e2006c140812703f64f8c22480ec824f03948bf40018002049a04fc001013d0a76000829c848b000412242ed8002558a099c00102650266000809885d70004bce4231800208c2085c00102150086010859281df008407742db8002347216bc00108110b5601091e485a70004223429f80020a7a167c0010665075600081d4858f000436c42bb800214d215cc0010cf90abe00084be8557000416a42a580022a8206dc00101b50a660008fee852f0084888428f80021aba13ec0010c2d09a600089e884bf00046bd425b800246fa12bc02114910946000902c849b00047f6424780023d8211fc001204108f600090da84770004483422d80022692115c00112d908a60108788844f00846e9421f80021b4210ac001140108460008a06840f00844c3420180025072033c00100cd07fe000976e83f700041da41f580425c1a0f9c001121507c60008a6683cf000464a41e580020f5a0f1c0012a75078600092aa83bf0004af941d18002)))) (q (q (ReplayFast.packedGroup 6 0x3504004801f0192012461680ad003e002400b8003003a26d4310848304de123c8858051017200ac05a885c80a302c400494e9012a134a024c2d9002e0324004842f086e012405b80af00a21ec427f8291258d01460c184830cae092c34582652ace26649b3404981920b6421780170162000c00f80090b0e034c016824b0c42012401580512ace032c10e87c70fde015414682c900e6100a02ac009258d014600480172e4a034c16c80b10b0e007c064842f009209946d7802b0006120c016824b0c42142ca12846b02fe09bc963828d00a2100c039823a80a3015419387a307a60544481404980060bb201dc3f522ad005e01d845b05b20a1c13a828b0012099411b80490df2032417984d32d2e315c077801718e50126002803b08b60a2c004837d0df253a4b9280c918e657340b594d32d9900ee016803b00920144002916f07e6035a028c051003e00b45e8803b00ba0fcc20c916480bb00140244051803e012401d802d07e600147ad404980760124064804585b200242178044809300ec10140458d86035a01dc3250012350431e875b16f2161c18b8265051e0884b4b82870516099c1a88365008a00ec1528529103e08545618b1728422bfa022c051103e011201dc0090b0e350431e875b16f2017401d8049042a53f40a4404987160a3c02480c118fa2dfc64e8ceb02861bb40b8405d851e14a440f887510e208543ff87e501820a8439d946316ca2a24641405198762b9c61f95df1835012640f82b7008b0a9461094fd00770b3c62e402d8076002431f802d0092011402881ff050e55ac045816a80a3002401d802d00920114028828b050a4074a1e405180065a5a022c0090c7e00ec01680490cf2188406b824b008a060c028803d0006041c6f690cb258a039c2b2821b0f961f1c3cc87ef01520b24041828d22760daca86405180760d449648196808b002431f803b005a012433c97250c42035c12581ff020e0b446f690cb0dd64b1402880e70aca086c95087c70fde04ac16482cb008a207c0ea809d080101161cb8009064a0c5c16781490ed22a8a01dc009005a0124b92863f0c42035c13280a510ba00ec001809f2aaa00f40108401090602d402e910a8077188406b80090c7e00b40248265014a1b0c42e868b2e4a092c50990ef083655240ea8401091e128c2509013246e48a43e3848301ce23043f7803b059500b600480d7005a01144da806f085e0322022c009253e127c0928831253500b6004927b01ae092c02289b52b7e497400d86eb00a2434413b802d00c60864042849f2b3a1ab474587c310620044212853b0f0220ac94d847f26e6135c25984070a5e0f7a022c009000a48d40d7806f253e182c08292a5208a0a241e6824b0a7a4344022929a81030c94040868d0b8200a40004081805239b4000407b82f605f202ac99500a901a6116808080b70424013403b80760312022c79300890166156841280af4a9c0e4852080ab015c8424027804e01a403d805900aa016c374824700e600e202dc05900f6009c0348055135a016c01482b104860814163871108b2547c0ca405585162cac14294e90ef65e6c18a860f011a57d417482dd05be15cc02a406980b600a40fd822b00d20ad415981c3062a0aba034c25f00b207ec12d802904560c541e082aa804f025c063805916560a2c1008059025200a406682f90516034c142807b00b6033c75781751dfa0d0c01c80b3072e1deca3581eb01c60acc03786390826363c260802701d603b4388806901ca03d2076c259112903ae03d82590701009e129802681c701ac07180e58b3a01bc80f86390d32104a071c16100e62b6a059c0cf025200a402c828501660a2a067c02901110336b6f936e8027004c0f440c780b200a404b828529365a5c06c8129011202ce4d58eae812f00a42e94095836a131a03dc05900ad017625080ac80b7017401c805b00ee051202ec05b00ea00e202dc039037a01cc567405980b6016403d8163012a06f40f7837106fe2ea40db805c812b0dc402c807b012e025415b837f058d01ee02d837106fa01ea02cc37100b60d9402c409786e20254014805b00d60adc56a9331053d025602d837106fa0dfc128405b86e20df41b2837f012a025c15e8b55058e016c6144097812a0dfc1be8193031e0634ad9881b261652dc0c4409586fa0ac409982b306fe0b1c14f836504e60672045c1ed16f101a607e8069026101ee59e8b43056e068a02ecbe1176a0adc09a4059978a2e9c15b819a805302c4014832303f500a603d969701b20df418c80b10646005414c86df0dce017401c86dd23b60f9ca519055186a13240d28059005101ee19180b1012a035403d8067012e002c373805d0162022cac78121047213241f3409782260bc4176828a812b1b9c02e90550632476c072808a80bb0174058955c80bb0c8c058800b0162024c02e82f10489017603395e101aa563c03d81210472127c02e409380365a5a048c07b01a9021e059802481035b5c0b0407b83460b0c5a1405ba8aa230a01fcb2317de01c40b9403386a203cc40f80f4805f0a8c46e400d8d261a342688015001900860198031005d003600182850042079434986870d2204a40698003012a084c01f871b0e3e0c1c11486b704ea17b4006850700b64d4c0e783b280b707ec000403f8d26350c069800305d2) (q (ReplayFast.packedGroup 6 0x8c024832100af0df4038402380462d7c029801f16aa4bf426f8abe809b012402e87e3012e0d9418b807907820192011c049014e1bbc011804d0586015c190805c80af012402b8321009230a41b28115062e01e202bcae700a70c84024404d808a00ee01d804906ca0c5c00983c1009d008e02680491b5a008c190805080471d84a5f883b017e02f405394c100ae07f49918873107e21d442f85f5031623cc011842308420fd439c85fd1292122c4108829129e1e04415884f0f2e19c4445840700fa539c49b87dc809b092c024404b83fa07e402a4049804e0002021c04900a6010cb9d804c8057012c373801b2352030c08d857501120434023824b25864aa4094808f0ade43ec015828d00c100ae01581572a56441a031c07500ee015201fc03f0052000201fc29d007e013403a8008807f018c01f803880c70a7403180fd00ea332a031c0630202331c0398b1080c7018c147808b0a52389c43a873b116e322a01fc29d00ea00fa038cc3f15ce01c41e08ba9062e306a02fc4c30016492202dc037000647ca02ac09f02ee015409f876b013a03c4005805b013211040bc8601038a313c0cc405b80b6040c09f80651c29016e005809f02ee017c08b827d00aa04fc2938871108a0274078832306f227840e98007050a01fc052814500b651cc3eb8178814b027404f817706f20a1403f800b00be045c13e8055027e149c438886701e2521c2208199286205e204fc05500be027438285f50a16027a04ec13f015202740bb80a500be045ca5b88710fca015412680ab03320d8c380817f069a099c4908139064201540a2860302be009c111829a815752dc43988ab0f5e21c440286ed06ae4c84117935f059a0464337837105f1029602f8117020601946d6409d813a072c05283230155029609f809d039602a40818065015602949c640ab852a04da054c0a902ee0dfca8481990156040c3ba8427001a2422055c05f022e09f409f80550a4e21cc3d781691d7502a609f805f049a045ca8487e30331017e02f801502ed017e0548323026e015409f832100be057a054c0550bea040c054887311561e840cc85e300aa05143018065027e0a3cbc240a980aa04fc1478526814b0d4404040a1801a0a2a04fc00b2515027627e8918813706fc04a409980fe04b2004c0090155025e0048098812b002406a407b801201ea048c00901b5023e004867e811b002470e408b80121a6a042c00904d1020e00481a480cf00240334079801207ca037c00903e101b600481e680cb00240f1406380125a0a02ec00903c10166004877c80ab00240e140538012067a028c0091879013e0048aee809b00240b240498012048a022c00918c1010e004811080830024087403b801230c201ac00918b5007e0048b5c8027002461140118012318a007c37f0906020401d800f0022010c02080b7069e19a434980450eb61dd40e6832904f23a5c77e8181002602ec051804720aa00d46fb8521003d00d601394a30069011e004955c808b002417c87270de61bdc37896df050a09fca5186ad000e557401a403b802a0bb201ac00901f64cd4012889304aa0f8a016c02d001200d45c082bd024500d616082bf025d00b60048090805742f401c804b000a283a005c009001500060048000802f3f7c12c8ef6801300ac00b80090c420a1c1458267005a00d4101815d004e00e415d86f904e20df403982d6806b00b400480c901d243b4022402d805a012c01a402d8252005c1438267051600ac004862104063d146368027007246340e3828d04e20df40f687c705ae1fbc6c0402b805a1844015803b0eee18f201dc02d005603a401d8009008b014c194403f834201dc081403b805a00ac01d842f01d2005c004832900da43bc6ed8328807718fc015c0350096005c145803b06fe00aa01dc017008d00ae01d8017006a0a2c004802d0dce2314044842f050e028403f822729a600fc3e083a3005500fe01a8017050e01fc01d87490d320a2c373804b0252167400494d706e20bc41078947174a08441d889f70a9a082a01dc017006a0a2c373863b005a10bc3088413050e028403f934909de349478e402d802e2132015c6d51801007e0d08e1502c1005e05884d5002e00ac31d8639279e02c409480d30012120c4628089005a009c00182851d5e042c17c80cd1dfa0b741a1841300b2363c25e8a050b2e51b4a35850b03d6135c00f80e3099d007e46c90e30012061c01d803f2866007a01dcd630d821172016c0030376005a015c035002d007e83b90670e2241e200bc63f0162002400b81d52f360ca40e681a90192006c26a95cf005a036400181d3039e134c142807f088a01e425d814b05a9005e31f80b109a61354004801f0652054c399800301920b4c00b802b0136376a015c0b7001251ec0158f8100ca037200bc003003618fc058800909a60ca403680d3007601140568be50976034400b81b0808b002405883290192034c6ed8a4d06b62a2cb7180d1011e528c026403b801206541ad96e320a900b626994d32c1610bc1f08206805705bc16a401f800651aa00bc0091866009a004c00901621352004c0170012036402082f105d9002600b801b002e0b640168009049618840158d5f008a000c00f86c3077a365452684a1007613742ed804f0239011601580c9008a0c72015c0170162) (ReplayFast.packedGroup 5 0x99c021402186a20084005805a803b00640059036800b0064000801d01ce3d5c00292588043039c02a815907f20d441258031042e1f1c3f783b906425a5cb4d828706ca099ca868043051a18b4162839d1036210c20e401d9f3e00661458019000200ac190827701ce5a5cb4d828706ca00cc13385f50085006619080010c525a5cb4d828706ca099c02180e7002f002c01b400f801e006c62b400f8032092c023801d0032092c0078017186654ba00bc01905d20b9c125801704b2008200cc00d062e0074619952f05ca0a2c013826329460ba4636832505ce023417180f900324dc40e881830d5a001c04380250072378478a402780520032010c021004d00a600e8c33003a0ba42b98265046a0b9c172828b16560a1432e802f05460b843b382d5001208cc19283211a7e01640e684d313b2017c27e80e103d1007600e8048801f0c240074027a8663db40064021808e1b0c99b800e803b0024192832f05d20b94166831706420c941738021004e4b1c361910b136a007401186290169009e2ce82cd062e0c8419280010047019402e80790dc201cc036401f8016009200ac06500f2017404880852c9e01ba009c24b007e0af415f969705160d94b4d8042801f4154006c015001e0034009809503be00040138039290e01cc16d813502c202ac0cd4015801e003400981df002a04d40b08167008e007c19180950be201aa00fc377012a1d7cac3802900d6026c25b803d0e22211a00ac01300e60022007c013007e00340fb800f012a149c43e881d007e1b3c98d881f004e08fc2f1823c801f02540348000801b005400f83750eea008c007800d1259008e213801f86fe0204009803f00d6005404a832901425a6c59580a30402003c77e8083003e137c0d3802c803f02540348df68027004c191806b00f6004c04a8adb00aa31ec43a88b70ed655a418a8ad08027019c0004011802600440298c3a80230044009c01f004500460c4801105860002008c013002200d400fc37f003d004e01a803b0025008e01d8041004500ee19280488047004c632401f8102007c011805306fe01c200fc397003e017470a401f8046007c3bc804e803f55bc3bc8015003e0d4c01d404180a6004c620808509be2bca011c1410026063c024831703220dfc1e080548027012c00980410bea0504293887d103a008c0c987b503820d94022831500aa04540c840458026063402694568047004c020852710ea1d841be814100920c5c02a815b0321004e0248321002630fc3bc80448027014c00980570045004e70a8049064201840328051009231ecab7887506a21ea43ff88b705260c5c00940618586))) (q (ReplayFast.packedGroup 3 0x55e2006d575000b003c0858005001a037c00589cc801b00040018371050e099c0094005800a003200ac063001900160858005025200540044005800a003c17c8003002e098c143836511aa002c98c4017802e002200ac019002a00141fa89b5251e182c94f4017801e0be40018019000a0fd40058d72802b042c0058017064a005400e81292a3e4a2200ec00f0039005600a8018803b000c17c40178032106c00b4019800a007a00ac3f500110016085801b005600641458005253e127cb4b969b0a1d0016002801900020074010801701ce00ac1328317064a0c84005849f2d2e5a6c00a8237046a11041f49356804b) (q (ReplayFast.packedGroup 2 0x3c1318317000e00e4006800305f20b3400f801700221bec171400f801600140158018800b0c8418b8265000200e40058013000a003c00d809308163614b4d801d002e0092004c009064a005200fc28d0045001600286a6803b0014ac54019800a3662008d4a30021005e619801080270014aea400f800a) (ReplayFast.packedGroup 0 0x18001002a00e2001c10b000a04a40058009000a0234015859d0642)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37391 : (runProg 6 (evenMask 217) (s37391,get4 s37391 0) p37391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 45] [30] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h38 h40 h46 h76 h82 h86 h88 h90 h92 h100 h102 h108 h112 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R Z7121 u40 40),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4692,(R Z7730 u118 118),(R u79 Z786 79)⟩,⟨(R u38 Z1879 38),(R Z5299 u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2814 63),(R Z6238 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3767,(R (R Z7223 u46 46) u82 82),Z194⟩,⟨(R u86 Z1110 86),(R Z4845 u112 112),(R (R Z7819 u40 40) u46 46),(R u86 Z1110 86)⟩,⟨Z2135,Z5606,Z2135,Z2135⟩,⟨(R Z2990 u26 26),Z6536,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4034 u112 112),Z7374,(R u1 Z415 1)⟩,⟨(R Z1362 u28 28),(R (R Z4992 u76 76) u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2384,(R (R Z5785 u100 100) u112 112),Z2384,Z2384⟩,⟨(R u127 Z3166 127),Z6662,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,Z4340,(R (R Z7549 u40 40) u88 88),Z669⟩,⟨(R u90 Z1545 90),Z5145,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2607 49),(R Z6102 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3318,Z7008,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z7142,(R u65 Z29 65)⟩,⟨Z917,(R Z4738 u76 76),(R Z7751 u40 40),Z917⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z5439 u112 112),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z2859,Z6290,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R Z7256 u82 82),(R u65 Z239 65)⟩,⟨Z1155,(R Z4879 u112 112),(R Z7850 u46 46),Z1155⟩,⟨(R u108 Z2174 108),Z5661,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3025 63),Z6559,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z472,(R Z4092 u76 76),Z7413,Z472⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5019 u76 76) u100 100),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5857 u112 112),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3219,Z6706,Z3219,Z3219⟩⟩,⟨⟨Z707,(R Z4454 u112 112),(R Z7593 u46 46),Z707⟩,⟨(R Z1631 u28 28),Z5191,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨Z2655,(R Z6143 u40 40),Z2655,Z2655⟩,⟨Z3412,(R Z7033 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R (R Z7168 u46 46) u118 118),(R u65 Z66 65)⟩,⟨Z964,Z4761,Z7773,Z964⟩,⟨Z2027,Z5463,Z2027,Z2027⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6370 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R (R (R Z7276 u40 40) u82 82) u118 118),(R u15 Z308 15)⟩,⟨Z1201,(R Z4909 u76 76),Z1201,Z1201⟩,⟨(R u108 Z2223 108),(R Z5709 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3092 u44 44),(R Z6587 u46 46),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4148,(R Z7491 u88 88),(R u15 Z517 15)⟩,⟨Z1490,Z5061,Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z5915,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R Z6907 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4524,Z7620,(R u15 Z726 15)⟩,⟨Z1758,Z5244,Z1758,Z1758⟩,⟨Z2682,(R Z6172 u82 82),Z2682,Z2682⟩,⟨Z3467,(R Z7054 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3721,(R (R Z7198 u46 46) u82 82),(R Z139 u68 68)⟩,⟨(R Z992 u28 28),Z4801,(R Z7796 u118 118),(R Z992 u28 28)⟩,⟨Z2104,Z5506,Z2104,Z2104⟩,⟨(R u113 Z2947 113),(R Z6423 u40 40),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,(R Z3934 u100 100),(R (R Z7318 u88 88) u118 118),Z349⟩,⟨(R u90 Z1271 90),(R Z4936 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2319 u46 46),(R Z5743 u112 112),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u108 Z3114 108),Z6618,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4238 u112 112),(R (R Z7529 u88 88) u118 118),(R u15 Z620 15)⟩,⟨(R u90 Z1527 90),Z5101,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2546 49),Z6063,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R (R Z6955 u46 46) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4552,Z7699,(R u79 Z751 79)⟩,⟨Z1808,Z5267,Z1808,Z1808⟩,⟨(R u49 Z2717 49),(R (R Z6206 u40 40) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3524,(R (R Z7091 u46 46) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z7128,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4704,Z7735,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,Z5304,Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6254,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3793,(R (R Z7241 u40 40) u82 82),(R u1 Z207 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z4851,(R (R Z7827 u40 40) u46 46),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2146,(R Z5616 u100 100),Z2146,Z2146⟩,⟨(R u90 Z3001 90),(R Z6541 u40 40),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4044,(R Z7380 u40 40),(R u65 Z440 65)⟩,⟨(R u92 Z1369 92),(R Z5001 u76 76),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2397 u112 112),(R Z5824 u112 112),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3184,Z6670,Z3184,Z3184⟩⟩,⟨⟨Z683,Z4360,(R (R Z7555 u88 88) u118 118),Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5153 u100 100) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6114 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,Z7013,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7148 u46 46),(R u65 Z34 65)⟩,⟨Z935,(R Z4743 u76 76),Z7756,Z935⟩,⟨(R Z1999 u40 40),Z5443,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2872,Z6310,Z2872,Z2872⟩⟩,⟨⟨(R Z268 u22 22),Z3842,(R (R Z7261 u46 46) u82 82),(R Z268 u22 22)⟩,⟨(R Z1177 u88 88),Z4888,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2178 108),(R Z5670 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3049 127),Z6566,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4106 u76 76) u112 112),(R Z7449 u46 46),(R Z484 u26 26)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z5039 u76 76),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5864 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3226,(R Z6711 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z712,Z4468,Z7599,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5211,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,(R Z6154 u46 46),Z2664,Z2664⟩,⟨Z3434,(R Z7037 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3683,(R Z7172 u118 118),Z88⟩,⟨Z969,Z4767,(R Z7779 u40 40),Z969⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5471 u100 100),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2914 49),(R Z6379 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3875,(R Z7282 u82 82),(R u15 Z317 15)⟩,⟨(R Z1205 u22 22),(R Z4918 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2271 108),(R Z5714 u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6595 u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4184,(R Z7512 u88 88),(R u15 Z531 15)⟩,⟨Z1495,Z5067,Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z6031,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),(R (R Z6913 u46 46) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4534,(R Z7629 u46 46),(R u15 Z732 15)⟩,⟨(R Z1762 u100 100),Z5251,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2691,(R Z6182 u82 82),Z2691,Z2691⟩,⟨Z3493,(R Z7066 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3735,(R (R Z7205 u82 82) u88 88),(R u4 Z150 4)⟩,⟨Z1038,(R Z4809 u112 112),(R (R Z7801 u40 40) u118 118),Z1038⟩,⟨Z2109,(R Z5588 u100 100),Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z6438,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z377 u40 40),Z3978,Z7343,(R Z377 u40 40)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z4956 u76 76) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2329,(R Z5748 u112 112),Z2329,Z2329⟩,⟨Z3124,Z6626,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z632 15),Z4246,(R Z7533 u88 88),(R u15 Z632 15)⟩,⟨(R u90 Z1533 90),Z5124,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2550 49),Z6070,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),(R Z6985 u40 40),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4574 u100 100) u112 112),(R Z7708 u46 46),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),(R (R Z5273 u100 100) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6211 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,Z7097,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z7133 u46 46),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4714 u112 112),Z7740,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5308 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),Z6262,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7247 u82 82),(R u65 Z221 65)⟩,⟨Z1132,Z4856,(R Z7831 u40 40),Z1132⟩,⟨(R u108 Z2164 108),(R Z5649 u112 112),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u90 Z3009 90),Z6546,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4054 u76 76),Z7387,(R u65 Z449 65)⟩,⟨(R u92 Z1376 92),(R (R Z5008 u76 76) u112 112),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2401,(R Z5839 u112 112),Z2401,Z2401⟩,⟨Z3195,(R (R Z6694 u46 46) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R Z694 u46 46),Z4368,(R (R Z7563 u46 46) u88 88),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5175,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6131,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3351,(R Z7019 u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3649,(R Z7152 u40 40),(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R Z4748 u76 76),(R (R Z7764 u46 46) u118 118),Z941⟩,⟨Z2006,Z5451,Z2006,Z2006⟩,⟨(R Z2882 u40 40),Z6326,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z284,Z3854,(R (R Z7265 u40 40) u82 82),Z284⟩,⟨Z1187,(R Z4898 u112 112),Z1187,Z1187⟩,⟨Z2187,(R Z5698 u112 112),Z2187,Z2187⟩,⟨(R u127 Z3057 127),Z6571,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4120 u76 76),Z7458,(R u90 Z495 90)⟩,⟨Z1464,(R (R Z5051 u76 76) u112 112),Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R Z5871 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),Z6891,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,Z4492,Z7606,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5219,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2668,Z6159,Z2668,Z2668⟩,⟨Z3454,(R Z7043 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3699,(R (R Z7181 u40 40) u82 82),(R u4 (R u1 Z92 1) 4)⟩,⟨Z974,Z4773,Z7784,Z974⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5490 u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u49 Z2926 49),(R Z6398 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R (R Z7290 u82 82) u118 118),(R u79 Z331 79)⟩,⟨(R Z1256 u26 26),(R Z4924 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5729,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u92 Z3101 92),(R Z6603 u40 40),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u79 Z556 79),Z4210,(R Z7519 u88 88),(R u79 Z556 79)⟩,⟨Z1500,Z5072,Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z6038,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),(R Z6925 u40 40),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4540 u112 112),Z7689,(R u79 Z743 79)⟩,⟨Z1771,Z5257,Z1771,Z1771⟩,⟨(R Z2697 u100 100),(R Z6195 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3500,(R Z7080 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3758,(R (R Z7209 u82 82) u88 88),(R u4 Z158 4)⟩,⟨(R u86 Z1051 86),Z4827,(R Z7806 u118 118),(R u86 Z1051 86)⟩,⟨Z2116,Z5596,Z2116,Z2116⟩,⟨Z2966,Z6495,Z2966,Z2966⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4000,(R Z7355 u40 40),(R (R Z402 u68 68) u88 88)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z4964 u76 76),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2341,Z5752,Z2341,Z2341⟩,⟨(R u127 Z3151 127),(R (R Z6639 u40 40) u46 46),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4320,(R Z7538 u88 88),(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5128 u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2575 113),(R Z6087 u46 46),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),Z6995,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4588 u100 100),(R Z7715 u40 40),(R u15 Z761 15)⟩,⟨(R u4 Z1822 4),(R Z5288 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u38 Z2756 38),(R Z6222 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3551,Z7101,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z7137,(R u65 Z25 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4732,Z7745,(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1934 38),Z5312,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),Z6272,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3820,(R Z7251 u82 82),(R u65 Z232 65)⟩,⟨Z1148,(R (R Z4864 u100 100) u112 112),(R Z7839 u46 46),Z1148⟩,⟨Z2168,Z5655,Z2168,Z2168⟩,⟨Z3018,(R Z6555 u46 46),Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4076 u76 76),(R Z7395 u118 118),Z459⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5014 u76 76) u100 100),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5849 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3203 u46 46),(R Z6698 u46 46),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z702,(R Z4432 u100 100),Z7588,Z702⟩,⟨Z1621,(R Z5187 u112 112),Z1621,Z1621⟩,⟨(R u113 Z2636 113),Z6138,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,Z7024,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3660,(R Z7157 u40 40),(R u1 Z42 1)⟩,⟨Z951,Z4753,(R Z7768 u118 118),Z951⟩,⟨Z2015,Z5457,Z2015,Z2015⟩,⟨Z2891,(R Z6350 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R Z295 u102 102),Z3861,(R (R Z7270 u82 82) u118 118),(R Z295 u102 102)⟩,⟨Z1191,Z4902,Z1191,Z1191⟩,⟨(R Z2214 u44 44),(R Z5704 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,Z6579,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z505 90),Z4132,(R Z7475 u46 46),(R u90 Z505 90)⟩,⟨Z1473,(R Z5055 u76 76),Z1473,Z1473⟩,⟨(R u113 Z2526 113),Z5890,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),(R Z6897 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z720,Z4508,(R Z7612 u40 40),Z720⟩,⟨Z1712,Z5236,Z1712,Z1712⟩,⟨Z2672,(R Z6163 u118 118),Z2672,Z2672⟩,⟨Z3462,(R Z7047 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,(R Z7187 u82 82),(R u65 Z127 65)⟩,⟨(R u4 Z982 4),Z4781,(R (R Z7792 u46 46) u118 118),(R u4 Z982 4)⟩,⟨Z2090,Z5497,Z2090,Z2090⟩,⟨(R u49 Z2932 49),Z6412,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R Z7311 u88 88),(R u79 Z341 79)⟩,⟨(R u90 Z1264 90),(R Z4930 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2312,Z5735,Z2312,Z2312⟩,⟨(R u108 Z3109 108),(R Z6614 u46 46),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u4 Z576 4),Z4228,(R (R Z7524 u40 40) u88 88),(R u4 Z576 4)⟩,⟨Z1516,Z5095,Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6050,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),(R Z6949 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4546,Z7694,(R u79 Z747 79)⟩,⟨Z1787,Z5262,Z1787,Z1787⟩,⟨(R u49 Z2701 49),(R Z6200 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3514,(R Z7086 u88 88),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3762,(R (R Z7214 u82 82) u88 88),(R u4 Z162 4)⟩,⟨(R u86 Z1059 86),Z4836,(R Z7814 u46 46),(R u86 Z1059 86)⟩,⟨Z2130,Z5601,Z2130,Z2130⟩,⟨Z2986,(R Z6518 u46 46),Z2986,Z2986⟩⟩,⟨⟨Z406,(R Z4012 u100 100),Z7361,Z406⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z4981 u76 76) u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2345,(R (R Z5775 u100 100) u112 112),Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R (R Z6647 u40 40) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4327,(R (R Z7544 u88 88) u118 118),(R u79 Z657 79)⟩,⟨(R u86 Z1541 86),Z5136,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2596 49),(R Z6095 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3297 127),(R Z7002 u40 40),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4648,(R Z7721 u118 118),(R u15 Z765 15)⟩,⟨Z1871,(R Z5294 u112 112),Z1871,Z1871⟩,⟨(R Z2775 u22 22),(R Z6230 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3560,Z7106,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7124 u46 46),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R Z4694 u112 112),Z7731,(R u79 Z787 79)⟩,⟨(R u38 Z1880 38),Z5300,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2815 63),Z6242,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3771,(R Z7226 u82 82),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4846,(R Z7820 u40 40),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2136,Z5607,Z2136,Z2136⟩,⟨(R Z2991 u26 26),Z6538,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4036 u112 112),Z7376,(R u1 Z426 1)⟩,⟨(R Z1363 u28 28),(R (R Z4998 u76 76) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2393,(R Z5786 u100 100),Z2393,Z2393⟩,⟨Z3175,Z6663,Z3175,Z3175⟩⟩,⟨⟨Z671,Z4348,(R (R (R Z7550 u40 40) u88 88) u118 118),Z671⟩,⟨(R u86 Z1546 86),Z5146,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2608 49),(R Z6103 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3319,(R Z7009 u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7143 u118 118),(R u65 Z30 65)⟩,⟨Z922,(R Z4739 u76 76),(R (R Z7752 u40 40) u118 118),Z922⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z5440,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z2860,Z6292,Z2860,Z2860⟩⟩,⟨⟨Z247,Z3830,(R Z7257 u82 82),Z247⟩,⟨Z1167,Z4881,(R (R Z7851 u46 46) u118 118),Z1167⟩,⟨(R u108 Z2175 108),Z5662,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3036 63),(R Z6562 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4098 u76 76),Z7422,(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z5020 u76 76) u100 100),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z5859 u112 112),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3222,Z6707,Z3222,Z3222⟩⟩,⟨⟨Z708,(R Z4456 u112 112),Z7594,Z708⟩,⟨(R u92 Z1644 92),Z5192,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2656,(R Z6144 u40 40),Z2656,Z2656⟩,⟨Z3417,(R Z7034 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R Z7169 u46 46),(R u65 Z68 65)⟩,⟨Z965,(R Z4764 u112 112),Z7775,Z965⟩,⟨Z2028,(R Z5466 u100 100),Z2028,Z2028⟩,⟨(R Z2910 u88 88),(R Z6372 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R (R Z7277 u40 40) u82 82),(R u15 Z309 15)⟩,⟨Z1202,(R Z4910 u76 76),Z1202,Z1202⟩,⟨(R u108 Z2224 108),(R Z5710 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3093 u28 28),Z6590,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z518 15),Z4168,(R (R Z7494 u40 40) u88 88),(R u15 Z518 15)⟩,⟨Z1491,Z5062,Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z5918,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),(R Z6908 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4527,Z7622,(R u15 Z727 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5246,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2684,(R Z6174 u82 82),Z2684,Z2684⟩,⟨Z3488,Z7058,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3722,(R (R Z7200 u82 82) u118 118),(R u4 Z146 4)⟩,⟨(R u92 Z1005 92),Z4802,(R Z7797 u40 40),(R u92 Z1005 92)⟩,⟨Z2105,Z5507,Z2105,Z2105⟩,⟨(R u113 Z2952 113),Z6426,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,(R Z3958 u112 112),(R Z7319 u88 88),Z353⟩,⟨Z1287,(R Z4953 u76 76),Z1287,Z1287⟩,⟨Z2326,Z5745,Z2326,Z2326⟩,⟨(R u92 Z3115 92),Z6619,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4240 u112 112),(R Z7530 u88 88),(R u15 Z621 15)⟩,⟨(R u86 Z1528 86),Z5115,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2547 49),Z6064,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),(R (R Z6957 u88 88) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4560 u100 100),(R Z7701 u46 46),(R u79 Z752 79)⟩,⟨Z1809,(R Z5269 u100 100),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R (R Z6207 u40 40) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,(R Z7092 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7129,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4710 u112 112),(R Z7737 u46 46),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),Z5305,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2829,Z6255,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z211 1),Z3794,(R (R Z7244 u46 46) u82 82),(R u1 Z211 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z4852,(R (R (R Z7828 u40 40) u46 46) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2156,(R Z5628 u112 112),Z2156,Z2156⟩,⟨Z3002,(R Z6542 u40 40),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z441 65),Z4046,(R (R Z7381 u40 40) u118 118),(R u65 Z441 65)⟩,⟨(R u92 Z1370 92),(R (R Z5002 u76 76) u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5832 u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3186,Z6671,Z3186,Z3186⟩⟩,⟨⟨Z688,Z4362,(R Z7556 u88 88),Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5154 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6118,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,Z7015,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7149,Z35⟩,⟨Z938,(R Z4744 u76 76),(R Z7757 u118 118),Z938⟩,⟨(R Z2001 u40 40),(R Z5444 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2874,Z6311,Z2874,Z2874⟩⟩,⟨⟨Z275,Z3847,(R Z7262 u82 82),Z275⟩,⟨(R Z1179 u88 88),(R Z4890 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2179,(R Z5671 u100 100),Z2179,Z2179⟩,⟨(R u127 Z3050 127),Z6567,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4108 u76 76) u112 112),Z7450,(R Z485 u26 26)⟩,⟨Z1447,(R Z5040 u76 76),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R Z5865 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3227 u118 118),(R Z6712 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z713,Z4470,(R Z7601 u46 46),Z713⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5212 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,(R Z6155 u46 46),Z2665,Z2665⟩,⟨Z3437,(R (R Z7039 u82 82) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3684,(R (R Z7174 u82 82) u88 88),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z4769,(R (R Z7780 u40 40) u118 118),Z970⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5472 u100 100),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2917 49),(R (R Z6386 u46 46) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3877,(R (R Z7287 u46 46) u82 82),(R u15 Z318 15)⟩,⟨(R Z1208 u22 22),(R Z4919 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z5715 u100 100),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6598,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4196,(R Z7514 u88 88),(R u79 Z550 79)⟩,⟨Z1496,(R Z5069 u112 112),Z1496,Z1496⟩,⟨(R u113 Z2535 113),(R Z6034 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),(R Z6914 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4536,Z7631,(R u15 Z735 15)⟩,⟨(R Z1763 u102 102),(R Z5254 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2694 u100 100),(R Z6184 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3495,Z7067,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3738,(R (R Z7206 u82 82) u88 88),(R u4 Z152 4)⟩,⟨(R Z1045 u22 22),Z4810,(R Z7802 u40 40),(R Z1045 u22 22)⟩,⟨Z2110,Z5591,Z2110,Z2110⟩,⟨(R u113 Z2958 113),(R Z6442 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z383,Z3980,Z7344,Z383⟩,⟨(R u90 Z1320 90),(R Z4959 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2330,(R Z5749 u112 112),Z2330,Z2330⟩,⟨(R u63 Z3127 63),Z6627,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4247,(R (R Z7535 u46 46) u88 88),(R u15 Z633 15)⟩,⟨(R u86 Z1534 86),Z5125,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2551 49),Z6071,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),Z6989,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z758,(R (R Z4576 u100 100) u112 112),Z7709,Z758⟩,⟨(R Z1815 u100 100),(R Z5274 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6212 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3545,Z7098,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7134,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4716 u112 112),(R Z7741 u40 40),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5309 u112 112),Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R Z6266 u40 40),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3814,(R Z7248 u82 82),(R u65 Z225 65)⟩,⟨Z1135,Z4857,(R (R Z7832 u40 40) u118 118),Z1135⟩,⟨(R u108 Z2165 108),Z5651,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z3010 90),Z6547,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4056 u76 76),(R Z7392 u46 46),(R u65 Z450 65)⟩,⟨Z1393,(R Z5009 u76 76),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5843 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3198 u46 46),(R (R Z6695 u46 46) u118 118),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z695 u46 46),Z4424,(R (R Z7564 u88 88) u118 118),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5176,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6132,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3352,(R (R Z7020 u40 40) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R (R Z7154 u40 40) u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z948,(R Z4749 u76 76),(R Z7765 u46 46),Z948⟩,⟨Z2007,Z5452,Z2007,Z2007⟩,⟨(R Z2883 u40 40),(R Z6334 u46 46),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u86 Z285 86),Z3858,(R Z7266 u82 82),(R u86 Z285 86)⟩,⟨Z1188,(R Z4899 u112 112),Z1188,Z1188⟩,⟨Z2189,Z5700,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6572,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4122,Z7467,(R u90 Z502 90)⟩,⟨Z1465,(R (R Z5052 u76 76) u112 112),Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z5872,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),Z6892,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,Z4496,(R Z7608 u46 46),Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5220,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2669,Z6160,Z2669,Z2669⟩,⟨Z3456,(R Z7044 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,(R (R Z7184 u46 46) u82 82),(R u1 Z100 1)⟩,⟨(R u4 Z976 4),(R Z4774 u100 100),(R Z7785 u118 118),(R u4 Z976 4)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5491,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2927 49),(R Z6399 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,(R Z7291 u82 82),(R u79 Z334 79)⟩,⟨(R Z1259 u26 26),(R Z4925 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z5730,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u108 Z3105 108),(R Z6604 u40 40),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4212,(R (R Z7520 u88 88) u118 118),(R u79 Z557 79)⟩,⟨Z1503,Z5090,Z1503,Z1503⟩,⟨(R u113 Z2539 113),Z6042,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3259 127),Z6937,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4542,(R Z7690 u40 40),(R u79 Z744 79)⟩,⟨Z1772,(R Z5258 u100 100),Z1772,Z1772⟩,⟨(R Z2698 u100 100),(R Z6196 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3501,(R Z7082 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3759,(R (R (R Z7211 u46 46) u82 82) u88 88),(R u4 Z159 4)⟩,⟨(R u86 Z1052 86),(R Z4828 u100 100),Z7807,(R u86 Z1052 86)⟩,⟨Z2121,Z5597,Z2121,Z2121⟩,⟨Z2968,(R Z6507 u40 40),Z2968,Z2968⟩⟩,⟨⟨(R Z403 u88 88),Z4004,Z7356,(R Z403 u88 88)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4965 u76 76),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2342,(R (R Z5770 u100 100) u112 112),Z2342,Z2342⟩,⟨(R u127 Z3152 127),(R (R Z6640 u40 40) u46 46),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4322,(R (R Z7539 u40 40) u88 88),(R u79 Z647 79)⟩,⟨(R u90 Z1538 90),Z5131,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6090,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨(R u127 Z3292 127),(R Z6997 u46 46),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4634 u112 112),(R (R Z7716 u40 40) u118 118),(R u15 Z762 15)⟩,⟨(R u4 Z1828 4),Z5289,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u38 Z2761 38),(R (R Z6226 u82 82) u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3553,(R Z7103 u46 46),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R Z7138 u40 40),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R Z4733 u76 76),Z7747,(R Z887 u22 22)⟩,⟨(R u38 Z1943 38),Z5432,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2850 127),(R Z6278 u46 46),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R (R Z7253 u46 46) u82 82),(R u65 Z233 65)⟩,⟨Z1151,(R Z4865 u100 100),(R Z7840 u118 118),Z1151⟩,⟨Z2169,Z5656,Z2169,Z2169⟩,⟨(R u63 Z3019 63),(R Z6556 u46 46),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z460,(R Z4078 u76 76),Z7396,Z460⟩,⟨(R u92 Z1425 92),(R (R Z5016 u76 76) u100 100),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5851,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3209,(R Z6699 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z704,Z4440,Z7589,Z704⟩,⟨(R Z1628 u28 28),(R Z5188 u112 112),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨Z2645,Z6139,Z2645,Z2645⟩,⟨Z3392,(R Z7025 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R Z7159 u46 46),(R u1 Z43 1)⟩,⟨Z953,Z4756,(R Z7769 u40 40),Z953⟩,⟨Z2016,(R Z5460 u112 112),Z2016,Z2016⟩,⟨Z2902,(R Z6362 u88 88),Z2902,Z2902⟩⟩,⟨⟨Z300,Z3862,(R Z7271 u82 82),Z300⟩,⟨Z1192,Z4903,Z1192,Z1192⟩,⟨(R u108 Z2217 108),Z5705,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3071,Z6580,Z3071,Z3071⟩⟩,⟨⟨(R Z507 u76 76),Z4140,(R Z7483 u46 46),(R Z507 u76 76)⟩,⟨Z1478,(R Z5056 u76 76),Z1478,Z1478⟩,⟨(R u113 Z2527 113),Z5891,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),Z6898,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z721,Z4512,(R (R Z7614 u40 40) u46 46),Z721⟩,⟨(R u38 Z1723 38),(R Z5237 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2673,(R Z6164 u118 118),Z2673,Z2673⟩,⟨Z3463,(R Z7050 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R (R Z7188 u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z983,Z4782,(R Z7793 u46 46),Z983⟩,⟨Z2095,(R Z5503 u112 112),Z2095,Z2095⟩,⟨(R u113 Z2940 113),Z6414,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R (R Z7313 u40 40) u88 88),(R u79 Z343 79)⟩,⟨(R u90 Z1265 90),(R (R Z4933 u76 76) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2313,Z5736,Z2313,Z2313⟩,⟨(R u108 Z3111 108),(R Z6615 u46 46),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4232,(R Z7525 u88 88),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5098 u112 112),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),Z6051,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,(R Z6950 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),Z4548,(R Z7695 u118 118),(R u79 Z748 79)⟩,⟨Z1788,(R Z5264 u112 112),Z1788,Z1788⟩,⟨(R u49 Z2706 49),(R Z6202 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R Z7087 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),Z3763,(R Z7217 u82 82),(R u4 Z164 4)⟩,⟨Z1063,Z4837,(R Z7815 u118 118),Z1063⟩,⟨Z2131,Z5603,Z2131,Z2131⟩,⟨(R Z2987 u26 26),Z6530,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4020,(R Z7363 u40 40),(R u1 Z408 1)⟩,⟨Z1341,(R Z4988 u76 76),Z1341,Z1341⟩,⟨Z2347,(R (R Z5779 u100 100) u112 112),Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z6651 u40 40),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4328,(R Z7545 u88 88),(R u79 Z658 79)⟩,⟨Z1542,(R Z5138 u100 100),Z1542,Z1542⟩,⟨(R u49 Z2597 49),Z6097,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3299 127),Z7003,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4676,(R Z7727 u46 46),(R u15 Z766 15)⟩,⟨(R u38 Z1873 38),Z5295,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,(R Z6231 u82 82),Z2806,Z2806⟩,⟨Z3561,Z7118,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z7125,(R u1 Z8 1)⟩,⟨(R u79 Z792 79),(R Z4696 u112 112),Z7733,(R u79 Z792 79)⟩,⟨Z1891,Z5302,Z1891,Z1891⟩,⟨(R u63 Z2820 63),Z6244,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R Z7238 u82 82),(R u1 Z201 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z4848,(R (R Z7821 u40 40) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2144,(R (R Z5613 u100 100) u112 112),Z2144,Z2144⟩,⟨Z2992,Z6539,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),Z4040,(R Z7377 u40 40),(R u65 Z434 65)⟩,⟨(R Z1364 u28 28),(R Z4999 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5787 u100 100),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3177,(R Z6666 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z676,(R Z4354 u112 112),(R (R Z7551 u40 40) u88 88),Z676⟩,⟨Z1553,Z5147,Z1553,Z1553⟩,⟨(R u49 Z2609 49),Z6106,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,Z7010,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7144,(R u65 Z31 65)⟩,⟨Z926,(R Z4740 u76 76),(R Z7753 u40 40),Z926⟩,⟨Z1977,Z5441,Z1977,Z1977⟩,⟨Z2863,(R Z6294 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u38 Z256 38),Z3831,(R (R Z7258 u40 40) u82 82),(R u38 Z256 38)⟩,⟨Z1168,(R Z4885 u112 112),(R Z7852 u118 118),Z1168⟩,⟨(R u108 Z2176 108),(R (R Z5668 u100 100) u112 112),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3037 63),(R Z6563 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4100 u76 76),Z7444,(R Z482 u26 26)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z5032 u76 76) u112 112),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R (R Z2477 u44 44) u46 46),Z5862,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R Z3224 u118 118),Z6708,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z710,Z4460,Z7596,Z710⟩,⟨(R Z1656 u88 88),Z5209,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2657,Z6146,Z2657,Z2657⟩,⟨Z3418,Z7035,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7170 u118 118),(R u65 Z70 65)⟩,⟨Z966,Z4765,(R Z7776 u40 40),Z966⟩,⟨Z2029,(R (R Z5469 u100 100) u112 112),Z2029,Z2029⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6373 u40 40) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3873,(R (R Z7279 u46 46) u82 82),(R u15 Z314 15)⟩,⟨(R Z1203 u22 22),(R (R Z4911 u76 76) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u108 Z2225 108),(R Z5712 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6591,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4172,(R (R Z7497 u46 46) u88 88),(R u15 Z519 15)⟩,⟨Z1493,(R Z5063 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2532 113),Z5951,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),(R Z6909 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4528,(R Z7627 u46 46),(R u15 Z728 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5247,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2686,(R (R Z6178 u82 82) u88 88),Z2686,Z2686⟩,⟨Z3489,Z7062,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3724,(R (R Z7202 u82 82) u88 88),(R u4 Z148 4)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4803 u100 100),(R (R Z7799 u40 40) u46 46),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2107,Z5508,Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R Z6434 u46 46),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u4 Z359 4),Z3966,Z7322,(R u4 Z359 4)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z4954 u76 76),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2327,Z5746,Z2327,Z2327⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z6622 u118 118),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4242,(R Z7531 u88 88),(R u15 Z622 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5116,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2548 49),Z6066,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),(R Z6964 u40 40),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4561 u100 100),Z7702,(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),(R Z5270 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2738 113),(R (R Z6208 u40 40) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,(R (R Z7093 u88 88) u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7130 u40 40),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4711 u112 112),Z7738,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),Z5306,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),Z6256,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3799,(R Z7245 u82 82),(R u1 Z212 1)⟩,⟨Z1129,Z4854,(R (R Z7829 u40 40) u46 46),Z1129⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5643 u112 112),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u90 Z3004 90),(R Z6543 u40 40),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4048,(R Z7384 u46 46),(R u65 Z446 65)⟩,⟨(R u92 Z1371 92),(R Z5005 u76 76),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2399 u102 102),(R Z5833 u112 112),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3188,(R Z6690 u46 46),Z3188,Z3188⟩⟩,⟨⟨Z692,Z4364,(R (R Z7561 u46 46) u88 88),Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5156 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z6126,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3327,(R Z7016 u40 40),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,(R Z7150 u118 118),(R u4 (R u1 Z36 1) 4)⟩,⟨Z939,(R Z4746 u76 76),Z7758,Z939⟩,⟨(R Z2002 u40 40),Z5447,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2877,Z6314,Z2877,Z2877⟩⟩,⟨⟨(R u86 Z276 86),Z3848,(R (R Z7263 u82 82) u118 118),(R u86 Z276 86)⟩,⟨(R Z1180 u88 88),(R Z4894 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2180,(R Z5689 u112 112),Z2180,Z2180⟩,⟨(R u127 Z3051 127),Z6568,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4112 u76 76),Z7452,(R u90 Z491 90)⟩,⟨Z1452,(R Z5041 u76 76),Z1452,Z1452⟩,⟨(R u49 Z2511 49),(R Z5869 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3228 u118 118),(R Z6884 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z714,Z4472,Z7602,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5215,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2666,(R Z6156 u46 46),Z2666,Z2666⟩,⟨Z3451,(R Z7040 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3686,(R Z7177 u82 82),(R u4 (R u1 Z90 1) 4)⟩,⟨Z971,Z4771,(R Z7781 u40 40),Z971⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5484 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2920 49),(R Z6390 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R (R (R Z7288 u46 46) u82 82) u118 118),(R u15 Z320 15)⟩,⟨Z1235,(R Z4920 u76 76),Z1235,Z1235⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R Z5716 u100 100),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨Z3099,Z6599,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z551 79),Z4204,(R (R Z7515 u40 40) u88 88),(R u79 Z551 79)⟩,⟨Z1497,Z5070,Z1497,Z1497⟩,⟨(R u113 Z2536 113),(R Z6035 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3255 127),(R (R Z6915 u82 82) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4538 u112 112),(R Z7632 u118 118),(R u15 Z741 15)⟩,⟨Z1765,Z5255,Z1765,Z1765⟩,⟨Z2695,(R Z6190 u82 82),Z2695,Z2695⟩,⟨Z3496,Z7072,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3739,(R (R Z7207 u82 82) u88 88),(R u4 Z155 4)⟩,⟨(R Z1046 u22 22),Z4811,(R Z7804 u46 46),(R Z1046 u22 22)⟩,⟨Z2112,(R Z5594 u112 112),Z2112,Z2112⟩,⟨Z2961,Z6446,Z2961,Z2961⟩⟩,⟨⟨Z394,Z3984,Z7352,Z394⟩,⟨(R u90 Z1321 90),(R (R Z4962 u76 76) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2331,Z5750,Z2331,Z2331⟩,⟨(R u63 Z3128 63),Z6628,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4248,(R Z7536 u88 88),(R u15 Z634 15)⟩,⟨(R u86 Z1535 86),Z5126,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2569 113),(R Z6075 u40 40),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),Z6992,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4580 u100 100),(R Z7710 u118 118),(R u15 Z759 15)⟩,⟨Z1817,(R Z5275 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R (R Z6218 u46 46) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3546,Z7099,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7135 u118 118),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4720 u112 112),Z7742,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1930 38),Z5310,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2846 127),Z6270,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R Z7249 u82 82),(R u65 Z226 65)⟩,⟨Z1136,Z4858,(R Z7837 u46 46),Z1136⟩,⟨(R u108 Z2166 108),Z5652,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z3011 90),Z6548,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4064 u76 76),(R (R Z7393 u46 46) u118 118),(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5010 u76 76),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5847 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3200 u46 46),(R (R Z6696 u46 46) u118 118),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z696 u46 46),Z4426,(R Z7565 u88 88),(R Z696 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5179 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6134,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3357,(R Z7021 u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z7155 u40 40),(R u1 Z40 1)⟩,⟨Z949,(R Z4750 u76 76),(R Z7766 u118 118),Z949⟩,⟨Z2009,Z5453,Z2009,Z2009⟩,⟨(R Z2884 u40 40),(R Z6342 u118 118),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u86 Z287 86),Z3859,(R (R Z7268 u46 46) u82 82),(R u86 Z287 86)⟩,⟨Z1189,(R Z4900 u112 112),Z1189,Z1189⟩,⟨Z2203,(R Z5702 u112 112),Z2203,Z2203⟩,⟨(R u127 Z3062 127),(R Z6575 u40 40),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z503,Z4124,(R (R Z7470 u40 40) u46 46),Z503⟩,⟨Z1470,(R (R Z5053 u76 76) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2524 49),Z5883,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3235 63),Z6893,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z718,(R Z4498 u112 112),Z7609,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5221,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2670,(R Z6161 u118 118),Z2670,Z2670⟩,⟨Z3458,(R Z7045 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R Z7185 u82 82),(R u1 Z104 1)⟩,⟨Z977,Z4777,Z7786,Z977⟩,⟨Z2083,Z5492,Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z6410,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R (R Z7292 u82 82) u118 118),(R u79 Z335 79)⟩,⟨(R Z1260 u26 26),(R Z4926 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),Z5731,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6606,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4216 u100 100),(R Z7522 u88 88),(R Z562 u76 76)⟩,⟨Z1504,Z5091,Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z6043,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),(R Z6939 u40 40),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4543,Z7691,(R u79 Z745 79)⟩,⟨Z1785,Z5260,Z1785,Z1785⟩,⟨(R Z2699 u100 100),(R Z6198 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3505,(R Z7084 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3760,(R (R Z7212 u82 82) u88 88),(R u4 Z160 4)⟩,⟨(R u86 Z1053 86),(R Z4834 u112 112),(R Z7812 u46 46),(R u86 Z1053 86)⟩,⟨Z2122,(R Z5598 u100 100),Z2122,Z2122⟩,⟨Z2976,Z6510,Z2976,Z2976⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4006,(R Z7358 u46 46),(R (R Z404 u68 68) u88 88)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4979 u76 76),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2343,(R Z5771 u100 100),Z2343,Z2343⟩,⟨(R u127 Z3153 127),(R Z6643 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4324,(R (R Z7542 u46 46) u88 88),(R u79 Z648 79)⟩,⟨(R u90 Z1539 90),(R Z5134 u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2594,Z6091,Z2594,Z2594⟩,⟨(R u127 Z3294 127),Z6998,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4636 u112 112),(R Z7719 u46 46),(R u15 Z763 15)⟩,⟨(R u4 Z1834 4),Z5290,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u38 Z2767 38),(R (R Z6227 u82 82) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3557,Z7104,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z7139,(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R Z4734 u76 76),(R Z7748 u40 40),(R Z888 u26 26)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z5433 u100 100),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u127 Z2852 127),Z6282,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R Z7254 u82 82),(R u65 Z237 65)⟩,⟨Z1153,(R Z4866 u100 100),(R Z7842 u118 118),Z1153⟩,⟨Z2171,(R Z5659 u112 112),Z2171,Z2171⟩,⟨(R u63 Z3023 63),Z6557,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z463,(R Z4080 u76 76),(R Z7397 u118 118),Z463⟩,⟨(R u92 Z1427 92),(R (R (R Z5017 u76 76) u100 100) u112 112),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5852,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3213,(R Z6702 u118 118),Z3213,Z3213⟩⟩,⟨⟨Z705,Z4448,(R Z7590 u40 40),Z705⟩,⟨(R Z1629 u28 28),(R Z5189 u112 112),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2647,Z6140,Z2647,Z2647⟩,⟨Z3395,(R Z7031 u46 46),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7161 u118 118),(R u1 Z44 1)⟩,⟨Z960,Z4757,Z7770,Z960⟩,⟨Z2024,Z5461,Z2024,Z2024⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6363 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3863,(R (R (R Z7274 u40 40) u46 46) u82 82),(R u15 Z302 15)⟩,⟨Z1199,(R Z4904 u76 76),Z1199,Z1199⟩,⟨(R u108 Z2218 108),Z5706,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3073,(R Z6585 u46 46),Z3073,Z3073⟩⟩,⟨⟨Z512,Z4144,(R (R Z7484 u46 46) u118 118),Z512⟩,⟨Z1481,Z5058,Z1481,Z1481⟩,⟨(R u113 Z2528 113),(R Z5899 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),(R Z6899 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,(R Z4514 u100 100),(R Z7617 u40 40),Z722⟩,⟨(R u38 Z1725 38),Z5241,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2678,Z6166,Z2678,Z2678⟩,⟨Z3464,(R (R Z7051 u82 82) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7192 u82 82),(R u65 Z129 65)⟩,⟨(R u4 Z986 4),Z4783,(R Z7794 u118 118),(R u4 Z986 4)⟩,⟨Z2096,(R Z5504 u112 112),Z2096,Z2096⟩,⟨(R u113 Z2943 113),Z6416,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3902,(R Z7314 u88 88),(R u79 Z344 79)⟩,⟨(R u90 Z1267 90),(R Z4934 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2315,Z5737,Z2315,Z2315⟩,⟨(R u92 Z3112 92),(R Z6616 u46 46),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z618,Z4234,(R (R Z7527 u46 46) u88 88),Z618⟩,⟨(R (R Z1522 u22 22) u26 26),Z5099,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),Z6059,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),(R Z6951 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4550,Z7696,(R u79 Z749 79)⟩,⟨Z1789,Z5265,Z1789,Z1789⟩,⟨(R u49 Z2707 49),(R Z6203 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3519,(R (R Z7088 u40 40) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3764,(R Z7219 u82 82),(R u4 Z165 4)⟩,⟨Z1064,Z4838,Z7816,Z1064⟩,⟨Z2133,(R Z5604 u112 112),Z2133,Z2133⟩,⟨(R Z2988 u26 26),Z6534,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),Z4028,Z7367,(R u1 Z411 1)⟩,⟨Z1355,(R Z4990 u76 76),Z1355,Z1355⟩,⟨Z2380,(R (R Z5783 u100 100) u112 112),Z2380,Z2380⟩,⟨(R u127 Z3164 127),(R Z6658 u46 46),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4330 u100 100),(R (R Z7546 u40 40) u88 88),(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5141,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2598 49),Z6098,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R Z3316 u112 112),(R Z7005 u46 46),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4680 u112 112),(R (R Z7728 u46 46) u118 118),(R u15 Z767 15)⟩,⟨(R u38 Z1874 38),Z5296,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2808 63),(R Z6232 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3572,Z7119,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z7126 u118 118),(R u1 Z9 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4700,(R Z7734 u40 40),(R (R Z810 u76 76) u112 112)⟩,⟨Z1897,(R Z5303 u112 112),Z1897,Z1897⟩,⟨(R u63 Z2821 63),Z6250,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R Z7239 u82 82),(R u1 Z206 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4849 u100 100),(R Z7822 u40 40),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2145,(R Z5614 u100 100),Z2145,Z2145⟩,⟨(R u90 Z2998 90),Z6540,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4042,(R (R Z7379 u40 40) u46 46),(R u65 Z437 65)⟩,⟨(R Z1366 u28 28),(R Z5000 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5788 u100 100),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3182,(R Z6667 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z677,(R Z4356 u112 112),(R (R Z7553 u46 46) u88 88),Z677⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5150 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6110,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,(R Z7012 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7145 u40 40),(R u65 Z32 65)⟩,⟨Z934,(R (R Z4741 u76 76) u100 100),(R Z7755 u46 46),Z934⟩,⟨Z1989,Z5442,Z1989,Z1989⟩,⟨Z2870,Z6298,Z2870,Z2870⟩⟩,⟨⟨(R u38 Z262 38),Z3832,(R Z7259 u82 82),(R u38 Z262 38)⟩,⟨(R Z1176 u88 88),Z4886,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2177 108),(R Z5669 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3045 127),(R Z6564 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4104 u76 76),(R Z7446 u40 40),(R Z483 u26 26)⟩,⟨(R u92 Z1438 92),(R (R Z5038 u76 76) u112 112),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5863 u112 112),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R Z3225 u118 118),(R Z6710 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z711,Z4464,Z7597,Z711⟩,⟨Z1659,Z5210,Z1659,Z1659⟩,⟨Z2661,Z6147,Z2661,Z2661⟩,⟨Z3420,(R Z7036 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3682,Z7171,(R (R Z87 u68 68) u82 82)⟩,⟨Z967,Z4766,(R (R Z7778 u40 40) u46 46),Z967⟩,⟨Z2066,(R Z5470 u100 100),Z2066,Z2066⟩,⟨Z2912,(R Z6378 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),Z3874,(R (R Z7281 u82 82) u118 118),(R u15 Z315 15)⟩,⟨(R Z1204 u22 22),(R (R Z4917 u76 76) u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2241,(R (R Z5713 u100 100) u112 112),Z2241,Z2241⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6594 u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4176 u112 112),(R Z7500 u88 88),(R u15 Z524 15)⟩,⟨Z1494,Z5066,Z1494,Z1494⟩,⟨(R u113 Z2533 113),Z6030,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),(R (R Z6910 u40 40) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4532,(R (R Z7628 u46 46) u118 118),(R u15 Z731 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5248 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2688,(R (R Z6180 u82 82) u88 88),Z2688,Z2688⟩,⟨Z3491,(R Z7064 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3733,(R (R Z7204 u82 82) u88 88),(R u4 Z149 4)⟩,⟨Z1023,Z4806,(R Z7800 u40 40),Z1023⟩,⟨Z2108,Z5587,Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R Z6435 u46 46),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u4 Z365 4),(R Z3976 u76 76),Z7331,(R u4 Z365 4)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z4955 u76 76),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2328,(R Z5747 u112 112),Z2328,Z2328⟩,⟨(R u108 (R u92 Z3117 92) 108),(R Z6623 u118 118),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u15 Z631 15),Z4244,(R (R Z7532 u40 40) u88 88),(R u15 Z631 15)⟩,⟨(R u90 Z1532 90),(R Z5123 u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2549 49),Z6067,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),Z6970,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4572 u100 100),(R Z7705 u40 40),(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),(R Z5272 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6210 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3539,(R Z7094 u88 88),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,Z7131,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4712 u112 112),(R Z7739 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5307 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),Z6258,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R (R Z7246 u82 82) u118 118),(R u1 Z213 1)⟩,⟨Z1130,(R Z4855 u112 112),(R (R Z7830 u40 40) u118 118),Z1130⟩,⟨(R u108 Z2163 108),(R Z5647 u112 112),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u90 Z3007 90),(R Z6544 u40 40),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4052 u76 76),Z7385,(R u65 Z447 65)⟩,⟨(R u92 Z1375 92),(R Z5007 u76 76),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z5834 u112 112),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3190,(R Z6691 u46 46),Z3190,Z3190⟩⟩,⟨⟨(R Z693 u46 46),Z4366,(R (R (R Z7562 u46 46) u88 88) u118 118),(R Z693 u46 46)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5174 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z6130,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3328,(R (R Z7018 u40 40) u46 46),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,Z7151,(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R Z4747 u76 76) u112 112),(R Z7763 u46 46),Z940⟩,⟨Z2004,(R Z5450 u112 112),Z2004,Z2004⟩,⟨(R Z2880 u40 40),Z6318,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u86 Z281 86),Z3849,(R Z7264 u82 82),(R u86 Z281 86)⟩,⟨Z1181,Z4896,Z1181,Z1181⟩,⟨Z2182,Z5692,Z2182,Z2182⟩,⟨(R u127 Z3056 127),Z6570,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z492,(R Z4116 u76 76),(R Z7454 u40 40),Z492⟩,⟨Z1454,(R (R Z5047 u76 76) u112 112),Z1454,Z1454⟩,⟨(R u49 Z2514 49),(R Z5870 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3229 u118 118),Z6890,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z715,Z4484,Z7604,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5218 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2667,Z6158,Z2667,Z2667⟩,⟨Z3452,(R Z7042 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3697,(R Z7178 u82 82),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),Z4772,(R Z7783 u46 46),(R u4 Z973 4)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5486,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u49 Z2921 49),(R (R Z6394 u88 88) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R (R Z7289 u46 46) u82 82),(R u79 Z328 79)⟩,⟨Z1248,(R Z4922 u76 76),Z1248,Z1248⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z5728 u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u108 Z3100 108),Z6600,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4208,(R (R Z7518 u46 46) u88 88),(R u79 Z555 79)⟩,⟨Z1499,Z5071,Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R Z6036 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),(R Z6916 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4539 u112 112),Z7688,(R u79 Z742 79)⟩,⟨Z1770,Z5256,Z1770,Z1770⟩,⟨(R Z2696 u100 100),(R Z6194 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3498,(R Z7078 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,(R (R (R Z7208 u40 40) u82 82) u88 88),(R u4 Z156 4)⟩,⟨(R Z1048 u22 22),Z4812,Z7805,(R Z1048 u22 22)⟩,⟨Z2113,Z5595,Z2113,Z2113⟩,⟨Z2965,Z6494,Z2965,Z2965⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3992,Z7353,(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1324 90),(R Z4963 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2338,Z5751,Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R Z6631 u40 40),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4250,(R (R Z7537 u88 88) u118 118),(R u79 Z645 79)⟩,⟨Z1536,Z5127,Z1536,Z1536⟩,⟨(R u113 Z2570 113),Z6079,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3274 63),(R Z6994 u40 40),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4584 u100 100),(R (R Z7714 u40 40) u46 46),(R u15 Z760 15)⟩,⟨Z1821,(R Z5276 u100 100),Z1821,Z1821⟩,⟨(R Z2750 u118 118),(R (R Z6219 u46 46) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3547,(R Z7100 u40 40),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,Z7136,(R u65 Z24 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4724,(R Z7744 u46 46),(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 Z1931 38),Z5311,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2847 127),Z6271,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R (R Z7250 u40 40) u82 82),(R u65 Z227 65)⟩,⟨Z1141,(R Z4861 u100 100),(R (R Z7838 u46 46) u118 118),Z1141⟩,⟨Z2167,(R Z5653 u100 100),Z2167,Z2167⟩,⟨Z3012,(R Z6554 u46 46),Z3012,Z3012⟩⟩,⟨⟨Z455,(R Z4072 u76 76),(R Z7394 u46 46),Z455⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5011 u76 76),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5848 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3201 u46 46),(R Z6697 u46 46),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z697 u46 46),Z4428,(R (R Z7566 u88 88) u118 118),(R Z697 u46 46)⟩,⟨Z1606,Z5181,Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6135,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3359,(R Z7023 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R (R Z7156 u40 40) u118 118),(R u1 Z41 1)⟩,⟨Z950,Z4751,Z7767,Z950⟩,⟨Z2010,(R Z5454 u100 100),Z2010,Z2010⟩,⟨(R Z2885 u40 40),Z6346,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u86 Z290 86),Z3860,(R Z7269 u82 82),(R u86 Z290 86)⟩,⟨Z1190,Z4901,Z1190,Z1190⟩,⟨(R Z2212 u44 44),(R Z5703 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),Z6578,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4130,(R Z7471 u40 40),(R u90 Z504 90)⟩,⟨Z1471,(R Z5054 u76 76),Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z5887 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R Z6894 u40 40),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z719,(R Z4500 u112 112),Z7611,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5235,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2671,(R Z6162 u118 118),Z2671,Z2671⟩,⟨Z3460,(R (R Z7046 u40 40) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R (R Z7186 u82 82) u118 118),(R u65 Z126 65)⟩,⟨(R u4 Z980 4),(R Z4780 u112 112),(R Z7791 u46 46),(R u4 Z980 4)⟩,⟨Z2089,Z5493,Z2089,Z2089⟩,⟨(R u49 Z2930 49),Z6411,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,(R Z7310 u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),(R (R Z4927 u76 76) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,(R Z5734 u112 112),Z2295,Z2295⟩,⟨Z3108,Z6607,Z3108,Z3108⟩⟩,⟨⟨(R u4 Z567 4),Z4224,(R Z7523 u88 88),(R u4 Z567 4)⟩,⟨Z1510,(R Z5092 u100 100),Z1510,Z1510⟩,⟨Z2541,(R Z6046 u88 88),Z2541,Z2541⟩,⟨(R u127 Z3261 127),Z6943,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4544,(R Z7693 u46 46),(R u79 Z746 79)⟩,⟨Z1786,Z5261,Z1786,Z1786⟩,⟨Z2700,(R Z6199 u82 82),Z2700,Z2700⟩,⟨Z3506,(R Z7085 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3761,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u4 Z161 4)⟩,⟨(R u86 Z1058 86),Z4835,(R (R Z7813 u46 46) u118 118),(R u86 Z1058 86)⟩,⟨Z2125,Z5600,Z2125,Z2125⟩,⟨Z2977,(R Z6517 u46 46),Z2977,Z2977⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4008,Z7359,(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1333 90),(R Z4980 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2344,(R Z5773 u100 100),Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R Z6644 u40 40),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4326,(R Z7543 u88 88),(R u79 Z656 79)⟩,⟨(R u86 Z1540 86),Z5135,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2595 49),(R Z6094 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3295 127),Z7000,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4644,Z7720,(R u15 Z764 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5291,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u38 Z2770 38),(R (R Z6228 u82 82) u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3559,(R Z7105 u118 118),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7141 u46 46),(R u65 Z28 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4736 u76 76),(R (R Z7750 u40 40) u46 46),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z5436,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨Z2855,(R Z6286 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),Z3828,(R (R Z7255 u82 82) u118 118),(R u65 Z238 65)⟩,⟨Z1154,(R Z4867 u100 100),(R (R Z7849 u46 46) u118 118),Z1154⟩,⟨(R u108 Z2173 108),Z5660,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3024 63),Z6558,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z470,(R (R Z4084 u76 76) u100 100),(R (R Z7404 u40 40) u88 88),Z470⟩,⟨(R u92 Z1429 92),(R (R Z5018 u76 76) u100 100),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5853 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3215,(R Z6703 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z706,Z4452,Z7591,Z706⟩,⟨Z1630,Z5190,Z1630,Z1630⟩,⟨Z2652,(R Z6142 u40 40),Z2652,Z2652⟩,⟨Z3397,(R (R Z7032 u46 46) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R Z7167 u46 46),(R u1 Z45 1)⟩,⟨Z961,(R Z4758 u100 100),(R Z7772 u46 46),Z961⟩,⟨Z2025,Z5462,Z2025,Z2025⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6366 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3864,(R (R Z7275 u40 40) u82 82),(R u15 Z305 15)⟩,⟨Z1200,(R Z4906 u76 76),Z1200,Z1200⟩,⟨(R u108 Z2219 108),Z5707,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3082,(R Z6586 u46 46),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z513 15),Z4146,(R Z7488 u118 118),(R u15 Z513 15)⟩,⟨Z1482,Z5060,Z1482,Z1482⟩,⟨(R u113 Z2529 113),Z5903,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),Z6900,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,(R Z4516 u100 100),(R Z7619 u46 46),Z723⟩,⟨Z1736,(R Z5243 u112 112),Z1736,Z1736⟩,⟨Z2680,(R Z6170 u82 82),Z2680,Z2680⟩,⟨Z3465,(R Z7052 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R Z7193 u82 82),(R u65 Z130 65)⟩,⟨(R u4 Z989 4),Z4800,Z7795,(R u4 Z989 4)⟩,⟨Z2099,(R Z5505 u112 112),Z2099,Z2099⟩,⟨(R u113 Z2946 113),Z6418,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3922,(R Z7317 u88 88),(R u79 Z346 79)⟩,⟨(R u90 Z1268 90),(R Z4935 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2318 u46 46),Z5741,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u108 (R u92 Z3113 92) 108),Z6617,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4236,(R Z7528 u88 88),(R u15 Z619 15)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5100,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2545 49),Z6062,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),(R (R Z6952 u40 40) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4551,(R Z7698 u40 40),(R u79 Z750 79)⟩,⟨Z1791,Z5266,Z1791,Z1791⟩,⟨(R u49 Z2712 49),(R Z6204 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3521,(R Z7089 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z167 4),Z3765,(R Z7221 u82 82),(R u4 Z167 4)⟩,⟨Z1075,(R Z4839 u100 100),(R Z7817 u118 118),Z1075⟩,⟨Z2134,Z5605,Z2134,Z2134⟩,⟨(R Z2989 u26 26),Z6535,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4032,(R Z7370 u40 40),(R u1 Z414 1)⟩,⟨Z1356,(R Z4991 u76 76),Z1356,Z1356⟩,⟨Z2381,(R (R Z5784 u100 100) u112 112),Z2381,Z2381⟩,⟨(R u127 Z3165 127),(R Z6659 u46 46),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4332 u100 100),(R (R (R Z7548 u40 40) u46 46) u88 88),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5144 u112 112),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2606 49),Z6099,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3317,Z7006,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z768 15),Z4688,(R Z7729 u46 46),(R u15 Z768 15)⟩,⟨(R u38 Z1875 38),Z5297,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2811 63),Z6234,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3575,Z7120,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37391 ok37391)
