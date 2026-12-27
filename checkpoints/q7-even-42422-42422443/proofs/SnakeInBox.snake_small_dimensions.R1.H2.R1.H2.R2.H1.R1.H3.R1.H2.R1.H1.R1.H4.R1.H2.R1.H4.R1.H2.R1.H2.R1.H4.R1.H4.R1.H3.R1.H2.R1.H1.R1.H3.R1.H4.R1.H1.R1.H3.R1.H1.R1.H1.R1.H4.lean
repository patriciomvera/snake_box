import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24351 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1116999922186387510) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 954863183003811894) (lf 57728185999397) (lf 57728185999397)) (node (lf 2031830) (lf 122610312069190) (lf 2031830) (lf 2031830)) (node (lf 1056887) (lf 1098992670234017842) (lf 1056887) (lf 1056887))) (node (node (lf 11476885643) (lf 783705504831881232) (lf 11476885643) (lf 11476885643)) (node (lf 16376103060) (lf 860290892316508172) (lf 16376103060) (lf 16376103060)) (node (lf 7047258149) (lf 76973061996556) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 114362766164042) (lf 3260709) (lf 3260709))) (node (node (lf 14295474325) (lf 1080963973643681816) (lf 14295474325) (lf 14295474325)) (node (lf 1441222253261226016) (lf 107758515421220) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16040943823) (lf 9002902902068126203924) (lf 16040943823) (lf 16040943823)) (lf 3391835)) (node (node (lf 10551960966120767406094) (lf 7895990182247599030312) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 16107839694) (lf 127556167467056) (lf 16107839694) (lf 16107839694)) (node (lf 8121147479) (lf 936852087726637094) (lf 8121147479) (lf 8121147479)) (lf 107214061027352))) (node (node (node (lf 1335443) (lf 138551552344136) (lf 1335443) (lf 1335443)) (node (lf 12684976269) (lf 954865382027067450) (lf 12684976269) (lf 12684976269)) (node (lf 9224371956933029609626) (lf 115462681124946) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 1044942872669356088) (lf 2023663) (lf 2023663))) (node (node (lf 3154255887) (lf 9150422809263519252496) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 120955675074572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040927463) (lf 76973062160396) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 1099005866386817128) (lf 3244337) (lf 3244337))) (node (node (lf 10330428900450345598996) (lf 1135023662652096536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 125357547602052) (lf 7248535588) (lf 125357547602052) (lf 125357547602052)) (node (lf 140753663541480) (lf 909818389160312868) (lf 140753663541480) (lf 140753663541480)) (lf 3211625)) (node (node (lf 2214830097) (lf 1080956277062434856) (lf 2214830097) (lf 2214830097)) (node (lf 120410819158163) (lf 105015977410616) (lf 120410819158163) (lf 120410819158163)) (node (lf 9150697582724241866934) (lf 1098971775352274986) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 136352529055768))) (node (node (node (lf 1105927) (lf 1080983770423492698) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 1135039055815114824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778319) (lf 1044950575089516626) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 127558113624120) (lf 17249050873) (lf 17249050873))) (node (node (lf 1225005489071464460) (lf 9298275985030361579536) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 11585104750433446215706) (lf 860290892853379092) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 132506789404841) (lf 1044956069225103372) (lf 132506789404841) (lf 132506789404841)) (lf 3408193)) (node (node (lf 8043618171440365453450) (lf 6715398554930970476572) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 180326886875206) (lf 120957419905062) (lf 180326886875206) (lf 180326886875206)) (node (lf 16443662515) (lf 14764408868) (lf 16443662515) (lf 16443662515)) (lf 3187075)) (node (node (lf 1400995) (lf 9297978763947629002798) (lf 1400995) (lf 1400995)) (node (lf 14295916741) (lf 1004410481660166204) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 114362497417264) (lf 2056315) (lf 2056315)) (lf 878304193193394216))) (node (node (node (lf 92368641507460) (lf 981863889643962384) (lf 92368641507460) (lf 92368641507460)) (node (lf 12550856883) (lf 860268902083624972) (lf 12550856883) (lf 12550856883)) (node (lf 1876163) (lf 127550597431391) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 1044949475913433156) (lf 3473689) (lf 3473689))) (node (node (lf 14161191059) (lf 1134999473395925016) (lf 14161191059) (lf 14161191059)) (node (lf 12685107357) (lf 1044940126843371540) (lf 12685107357) (lf 12685107357)) (node (lf 16040943787) (lf 7231925398996240449556) (lf 16040943787) (lf 16040943787)) (lf 3457353)) (node (node (lf 121508719763613) (lf 1080949679992668188) (lf 121508719763613) (lf 121508719763613)) (node (lf 7315431437) (lf 1044940128319766570) (lf 7315431437) (lf 7315431437)) (node (lf 13724936101522781798484) (lf 14765654052) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 878301992559493136)) (node (node (lf 127005875314855) (lf 9150539919346505515054) (lf 127005875314855) (lf 127005875314855)) (node (lf 9003002017000365523092) (lf 120959433957444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926889558125) (lf 882803388063350834) (lf 70926889558125) (lf 70926889558125)) (lf 107214061436974)))) (node (node (node (node (lf 1106053) (lf 963877535123947578) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 963870382258569270) (lf 1400875) (lf 1400875)) (node (lf 12765696389844703002650) (lf 122608834936902) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007727) (lf 1044956071775240242) (lf 1007727) (lf 1007727))) (node (node (lf 1946296333) (lf 783705506442493968) (lf 1946296333) (lf 1946296333)) (node (lf 30239992635415) (lf 1004410478438940684) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564549) (lf 882782497342357516) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 120959835930698) (lf 3211559) (lf 3211559))) (node (node (lf 1677910035) (lf 102261024309272) (lf 1677910035) (lf 1677910035)) (node (lf 614467) (lf 13960208420) (lf 614467) (lf 614467)) (node (lf 16040714415) (lf 1044949472692207636) (lf 16040714415) (lf 16040714415)) (lf 3375457)) (node (node (lf 1564833) (lf 9297942731852075089960) (lf 1564833) (lf 1564833)) (node (lf 16107839632) (lf 105015306289202) (lf 16107839632) (lf 16107839632)) (node (lf 7986798679) (lf 1044949473900167206) (lf 7986798679) (lf 7986798679)) (lf 10939334680))) (node (node (node (lf 1409392645) (lf 113262784675918) (lf 1409392645) (lf 1409392645)) (node (lf 1540236) (lf 1080966172667281466) (lf 1540236) (lf 1540236)) (node (lf 139103053766813) (lf 14765654111) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 120959567183928) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731956871) (lf 1116971880478736400) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136281) (lf 76973062479884) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 9002893890470824935436) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 1098993765584830546) (lf 3309875) (lf 3309875))) (node (node (lf 3959660571) (lf 131948912312344) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 860280998456541222) (lf 47834057990151) (lf 47834057990151)) (node (lf 140753663492304) (lf 3758489636) (lf 140753663492304) (lf 140753663492304)) (lf 3408241)) (node (node (lf 270361) (lf 963862685677174824) (lf 270361) (lf 270361)) (node (lf 8929206034056162730178) (lf 13960208440) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259515448) (lf 107756703383600) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878297595318222876))) (node (node (node (lf 4765048839) (lf 136350381572192) (lf 4765048839) (lf 4765048839)) (node (lf 3288719401) (lf 1135023662652194900) (lf 3288719401) (lf 3288719401)) (node (lf 193522637217886) (lf 122609640243282) (lf 193522637217886) (lf 193522637217886)) (node (lf 3162371) (lf 134148204101688) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 85766739034136) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 891817739512496148) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904835899561) (lf 9003056020057410568204) (lf 136904835899561) (lf 136904835899561)) (lf 3522881)) (node (node (lf 85835946946058649289785356) (lf 783712103512260636) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6107521035) (lf 122606687453222) (lf 6107521035) (lf 6107521035)) (node (lf 16846315699) (lf 909834881834975268) (lf 16846315699) (lf 16846315699)) (lf 3416479)) (node (node (lf 10773348921001831055364) (lf 8855274920576303972398) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 134705007206611) (lf 1044940129527726140) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599027) (lf 111057922768944) (lf 16980599027) (lf 16980599027)) (lf 1080971124227833896))) (node (node (node (lf 11275468934) (lf 1134986279256260624) (lf 11275468934) (lf 11275468934)) (node (lf 16308986035) (lf 76972189581324) (lf 16308986035) (lf 16308986035)) (node (lf 1892547) (lf 134155384815724) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 8560235113882099269700) (lf 3440925) (lf 3440925))) (node (node (lf 14161240211) (lf 927837185984806936) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021021) (lf 122605479493652) (lf 139100906021021) (lf 139100906021021)) (node (lf 7584194667) (lf 114359141859348) (lf 7584194667) (lf 7584194667)) (lf 3440975)) (node (node (lf 121508719730829) (lf 8855392004271011168284) (lf 121508719730829) (lf 121508719730829)) (node (lf 114912858300615) (lf 105015306240048) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980549875) (lf 1044950569250865188) (lf 16980549875) (lf 16980549875)) (lf 963877532305375248)) (node (node (lf 8486285992611741450374) (lf 1116988373153349678) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430134471) (lf 107764958199876) (lf 14430134471) (lf 14430134471)) (node (lf 14020102025499227619388) (lf 7453367409167124955186) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 1135002774548742190)))) (node (node (node (node (lf 1597573) (lf 1080966176089964602) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 1116992771199860790) (lf 12550791339) (lf 12550791339)) (node (lf 121510733373595) (lf 945866978798223434) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 882808885621522488) (lf 2105591) (lf 2105591))) (node (node (lf 10537246859) (lf 819734301850910736) (lf 10537246859) (lf 10537246859)) (node (lf 11437512781245968597014) (lf 909804096918732812) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 15638241477) (lf 76973062094860) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 1098989367538319434) (lf 3309867) (lf 3309867))) (node (node (lf 12282159251) (lf 131948912115736) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 115455096930340) (lf 1663171) (lf 1663171)) (node (lf 62129722695729) (lf 1044956069761974292) (lf 62129722695729) (lf 62129722695729)) (lf 3490145)) (node (node (lf 1564827) (lf 8855256902879259574312) (lf 1564827) (lf 1564827)) (node (lf 102158438020456222141603906) (lf 114362028539954) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 114360618188842) (lf 16712130791) (lf 16712130791)) (lf 117658683621400))) (node (node (node (lf 4630683653) (lf 116561319559252) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 1080977167783411784) (lf 25841409253391) (lf 25841409253391)) (node (lf 1135028616763703452) (lf 127558315802728) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067553) (lf 115462680231992) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745222791) (lf 8855391997673941401616) (lf 11745222791) (lf 11745222791)) (node (lf 66524279021593) (lf 1099000914021089292) (lf 66524279021593) (lf 66524279021593)) (node (lf 15503777959) (lf 8560199054298754662412) (lf 15503777959) (lf 15503777959)) (lf 3506487)) (node (node (lf 10537361547) (lf 1135039055815114776) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768159698950) (lf 882810541465698342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852679251) (lf 134148203610148) (lf 7852679251) (lf 7852679251)) (lf 3178869)) (node (node (lf 794657) (lf 1134999473396383784) (lf 794657) (lf 794657)) (node (lf 8929206034056095482002) (lf 14765514808) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554793) (lf 127550328602672) (lf 136905775554793) (lf 136905775554793)) (lf 927848736091652124))) (node (node (node (lf 1630343) (lf 1135043458626453624) (lf 1630343) (lf 1630343)) (node (lf 3288670225) (lf 1080981565830070358) (lf 3288670225) (lf 3288670225)) (node (lf 843877) (lf 127558113624159) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 990902981312987196) (lf 3293443) (lf 3293443))) (node (node (lf 936836693155233932) (lf 1116978477548142616) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9224227824150619963546) (lf 114359142178836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117020816129425576) (lf 120956211462164) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260741)) (node (node (lf 86322065875085) (lf 819740898920677404) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173398212802) (lf 105014769418282) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867123) (lf 1044942872669356068) (lf 68727597867123) (lf 68727597867123)) (lf 3506559)) (node (node (lf 88858040197222780681601030) (lf 95663954657326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16443482325) (lf 909834889686761540) (lf 16443482325) (lf 16443482325)) (node (lf 16846315739) (lf 13959528496) (lf 16846315739) (lf 16846315739)) (lf 837765199141748782))) (node (node (node (lf 5033271307) (lf 702640713149677584) (lf 5033271307) (lf 5033271307)) (node (lf 12685041813) (lf 765688908842614796) (lf 12685041813) (lf 12685041813)) (node (lf 1990851) (lf 9002677717688710758412) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 1098986069003436100) (lf 3408159) (lf 3408159))) (node (node (lf 15944596496389) (lf 1116988373152940056) (lf 15944596496389) (lf 15944596496389)) (node (lf 1564859) (lf 105014769303588) (lf 1564859) (lf 1564859)) (node (lf 1957999) (lf 1098959680723943444) (lf 1957999) (lf 1957999)) (lf 3277139)) (node (node (lf 8117414155484147122316) (lf 1080949679992864796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 131405532717255) (lf 107764957872176) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582645) (lf 134148204101668) (lf 16980582645) (lf 16980582645)) (lf 1080953530431176720)) (node (node (lf 26940786663461) (lf 9298276001523035996206) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430036119) (lf 1098986069003329604) (lf 14430036119) (lf 14430036119)) (node (lf 139105067049149) (lf 8560172053591711318066) (lf 139105067049149) (lf 139105067049149)) (lf 927848737836482614)))) (node (node (node (node (lf 1597575) (lf 131948912115747) (lf 1597575) (lf 1597575)) (node (lf 15772115115) (lf 1080966172667084858) (lf 15772115115) (lf 15772115115)) (node (lf 138003407790235) (lf 111063493083210) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 909834881834975288) (lf 2056439) (lf 2056439))) (node (node (lf 702640716170477700) (lf 9150404794865009737744) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855784546461073558) (lf 945860934504169484) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7449944167) (lf 882782497342423052) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 127558114476136) (lf 3457327) (lf 3457327))) (node (node (lf 14429905047) (lf 1117005965339246616) (lf 14429905047) (lf 14429905047)) (node (lf 4899512325) (lf 14967078948) (lf 4899512325) (lf 4899512325)) (node (lf 13577380161132323209264) (lf 1098959680724369428) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3260771)) (node (node (lf 1564815) (lf 837761896110571560) (lf 1564815) (lf 1564815)) (node (lf 102158438020456222074355730) (lf 122610311905330) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 114360618254378) (lf 16577880247) (lf 16577880247)) (lf 13087014936))) (node (node (node (lf 1613957) (lf 1080981571400237142) (lf 1613957) (lf 1613957)) (node (lf 11142328842320922066958) (lf 131948912312392) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1826911) (lf 134155385569396) (lf 1826911) (lf 1826911)) (node (lf 1056889) (lf 134154378182712) (lf 1056889) (lf 1056889))) (node (node (lf 1224996691971784716) (lf 1116971880478933008) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 67623924949035) (lf 860280997248581652) (lf 67623924949035) (lf 67623924949035)) (node (lf 108807751488355205487820840) (lf 1044949472155336716) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506491)) (node (node (lf 14698111123) (lf 756690504137375772) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 114360350138406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7718199347) (lf 107756703383588) (lf 7718199347) (lf 7718199347)) (lf 3252619)) (node (node (lf 319523) (lf 7822239238048180518958) (lf 319523) (lf 319523)) (node (lf 64327135158293) (lf 134153237332024) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018101) (lf 120959432949808) (lf 17249018101) (lf 17249018101)) (lf 107212853477404))) (node (node (node (lf 13355901063) (lf 837748699420622864) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 1135039055815114848) (lf 1466419) (lf 1466419)) (node (lf 106994141370981130044981282) (lf 134155184103540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 8560199085085080240196) (lf 3277077) (lf 3277077))) (node (node (lf 5570453523) (lf 954855485616750616) (lf 5570453523) (lf 5570453523)) (node (lf 8389107771) (lf 1004418175557320724) (lf 8389107771) (lf 8389107771)) (node (lf 7315742795) (lf 9002776801278559600660) (lf 7315742795) (lf 7315742795)) (lf 3211591)) (node (node (lf 88521223348365) (lf 837755297430192156) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058124478159274122) (lf 114362028474410) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434676557187077582389332) (lf 114362765885476) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 734172510832263184)) (node (node (lf 100617059377319) (lf 927837187193028654) (lf 100617059377319) (lf 100617059377319)) (node (lf 16443416725) (lf 122609506746436) (lf 16443416725) (lf 16443416725)) (node (lf 16846119099) (lf 127558113624112) (lf 16846119099) (lf 16846119099)) (lf 954870335063883822))) (node (node (node (lf 11476770955) (lf 756683907067609104) (lf 11476770955) (lf 11476770955)) (node (lf 12617924756) (lf 801717705861644300) (lf 12617924756) (lf 12617924756)) (node (lf 1876069) (lf 909804095509135372) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 1044956073117417542) (lf 3522847) (lf 3522847))) (node (node (lf 10182981046450943836164) (lf 927841584031383576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3825606689) (lf 122607492284452) (lf 3825606689) (lf 3825606689)) (node (lf 16175194347) (lf 8560172037099036901396) (lf 16175194347) (lf 16175194347)) (lf 3359063)) (node (node (lf 221207) (lf 9298275991627431346204) (lf 221207) (lf 221207)) (node (lf 8781650092566125297806) (lf 115461539381296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549845) (lf 7231925408891845099558) (lf 16980549845) (lf 16980549845)) (lf 1134996725959720976)) (node (node (lf 57727649128487) (lf 1080963973643829302) (lf 57727649128487) (lf 57727649128487)) (node (lf 16644751572) (lf 122609506762822) (lf 16644751572) (lf 16644751572)) (node (lf 1153060609606975676) (lf 990902980641898546) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 107214598307894))))) (node (node (node (node (node (lf 155655) (lf 1135014320695902262) (lf 155655) (lf 155655)) (node (lf 57728186064937) (lf 8855392018564662329398) (lf 57728186064937) (lf 57728186064937)) (node (lf 2031828) (lf 1044943972181205062) (lf 2031828) (lf 2031828)) (node (lf 1056879) (lf 990907378688475186) (lf 1056879) (lf 1056879))) (node (node (lf 13624369291) (lf 7822203192758487072784) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 846753702135431180) (lf 1499191) (lf 1499191)) (node (lf 7852630117) (lf 936839991353720844) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 1098992671844630602) (lf 3309861) (lf 3309861))) (node (node (lf 14295408773) (lf 1116992771199516696) (lf 14295408773) (lf 14295408773)) (node (lf 1597507) (lf 108864469516324) (lf 1597507) (lf 1597507)) (node (lf 16040943791) (lf 990902978628632596) (lf 16040943791) (lf 16040943791)) (lf 3473755)) (node (node (lf 1319067) (lf 783718700582027304) (lf 1319067) (lf 1319067)) (node (lf 14027440272) (lf 7248535600) (lf 14027440272) (lf 14027440272)) (node (lf 8121147447) (lf 936856485773213734) (lf 8121147447) (lf 8121147447)) (lf 100066497314840))) (node (node (node (lf 1597587) (lf 963883583041880142) (lf 1597587) (lf 1597587)) (node (lf 12617859212) (lf 9150539925943575281722) (lf 12617859212) (lf 12617859212)) (node (lf 9224371956382669815962) (lf 115462680338514) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 107759387836472) (lf 2023615) (lf 2023615))) (node (node (lf 5301739535) (lf 9297996761853464100880) (lf 5301739535) (lf 5301739535)) (node (lf 3825655849) (lf 122610311593996) (lf 3825655849) (lf 3825655849)) (node (lf 16577798375) (lf 936856484028383244) (lf 16577798375) (lf 16577798375)) (node (lf 3260721) (lf 134154378182764) (lf 3260721) (lf 3260721))) (node (node (lf 1261038684137005078) (lf 1117010363385823256) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1026937276495052932) (lf 134153237332004) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507124957392) (lf 114360349671460) (lf 132507124957392) (lf 132507124957392)) (lf 3244397)) (node (node (lf 270365) (lf 1116985074618269736) (lf 270365) (lf 270365)) (node (lf 133604958691475) (lf 107764957872184) (lf 133604958691475) (lf 133604958691475)) (node (lf 2039929) (lf 882803388063301680) (lf 2039929) (lf 2039929)) (lf 138551552344088))) (node (node (node (lf 4764852231) (lf 1117012567442522202) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260750) (lf 1135043453861691464) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827035) (lf 1044950569250971730) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 14764834872) (lf 17249050865) (lf 17249050865))) (node (node (lf 9731956877) (lf 756690501989793816) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648939) (lf 882810540257738772) (lf 103916399648939) (lf 103916399648939)) (node (lf 136904835915945) (lf 120955675181068) (lf 136904835915945) (lf 136904835915945)) (lf 3440961)) (node (node (lf 1286173) (lf 6862972507520915324956) (lf 1286173) (lf 1286173)) (node (lf 180326886875204) (lf 1044940128051331110) (lf 180326886875204) (lf 180326886875204)) (node (lf 16577880275) (lf 127550328602660) (lf 16577880275) (lf 16577880275)) (lf 3219847)) (node (node (lf 1466531) (lf 837765193034842158) (lf 1466531) (lf 1466531)) (node (lf 16443416787) (lf 114361826533436) (lf 16443416787) (lf 16443416787)) (node (lf 8389615707) (lf 120959567183920) (lf 8389615707) (lf 8389615707)) (lf 927848736896958504))) (node (node (node (lf 9664774276) (lf 79171279847440) (lf 9664774276) (lf 9664774276)) (node (lf 12282388627) (lf 666609717040283660) (lf 12282388627) (lf 12282388627)) (node (lf 1876131) (lf 1099005865245966440) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 114362363510852) (lf 3490073) (lf 3490073))) (node (node (lf 12013723795) (lf 819750793317302296) (lf 12013723795) (lf 12013723795)) (node (lf 16980091067) (lf 1044916484390510612) (lf 16980091067) (lf 16980091067)) (node (lf 16846250187) (lf 990889784488902676) (lf 16846250187) (lf 16846250187)) (lf 3490121)) (node (node (lf 103914386137229) (lf 1116978477548503068) (lf 103914386137229) (lf 103914386137229)) (node (lf 1695823) (lf 105014769844266) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566740) (lf 127557308317732) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 837759150552727568)) (node (node (lf 127005875364007) (lf 9298113871936450363438) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761367) (lf 120959433171012) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 114361155125298) (lf 68727329366077) (lf 68727329366077)) (lf 1080971124630487086)))) (node (node (node (node (lf 1138821) (lf 981891933633462330) (lf 1138821) (lf 1138821)) (node (lf 32438747488267) (lf 9150548930943806783542) (lf 32438747488267) (lf 32438747488267)) (node (lf 12765696389844702937114) (lf 1098987173548294214) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 974943) (lf 1098999267303784498) (lf 974943) (lf 974943))) (node (node (lf 1946263557) (lf 8855220860888101011472) (lf 1946263557) (lf 1946263557)) (node (lf 65424633258023) (lf 891817738975625228) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852564517) (lf 909804095509233676) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 1098999268914397258) (lf 3309863) (lf 3309863))) (node (node (lf 3691192343) (lf 1080966172666970136) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 13959421988) (lf 680003) (lf 680003)) (node (lf 8855513644349823500462) (lf 114359142285332) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408225)) (node (node (lf 1826977) (lf 819747495990444072) (lf 1826977) (lf 1826977)) (node (lf 1728595) (lf 882810542271004722) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 114360350244902) (lf 7986798647) (lf 7986798647)) (lf 13086818328))) (node (node (node (lf 2483134469) (lf 1080977173353726030) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 9150666026733141884986) (lf 1433647) (lf 1433647)) (node (lf 139103053717661) (lf 14967079120) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105473) (lf 114362765885496) (lf 2105473) (lf 2105473))) (node (node (lf 11745239183) (lf 1134986279256653840) (lf 11745239183) (lf 11745239183)) (node (lf 3825541145) (lf 122604942622732) (lf 3825541145) (lf 3825541145)) (node (lf 16040911015) (lf 936857583540027404) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 1099005867192123496) (lf 3326259) (lf 3326259))) (node (node (lf 6107144219) (lf 136347495694360) (lf 6107144219) (lf 6107144219)) (node (lf 56630687883271) (lf 860285396503117862) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990771) (lf 107756703318052) (lf 1990771) (lf 1990771)) (lf 3457393)) (node (node (lf 6509830169) (lf 8855401018067335692328) (lf 6509830169) (lf 6509830169)) (node (lf 8043744303020015894674) (lf 13959422008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872496543863466164280) (lf 108856349229104) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 878301993364799516))) (node (node (node (lf 1171591) (lf 136352529055840) (lf 1171591) (lf 1171591)) (node (lf 3288719377) (lf 9150666041026793046100) (lf 3288719377) (lf 3288719377)) (node (lf 1585337444088922144) (lf 1098993770618060882) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3187075) (lf 936856487249608764) (lf 3187075) (lf 3187075))) (node (node (lf 14026940557) (lf 954848888546885656) (lf 14026940557) (lf 14026940557)) (node (lf 7010609527555859234970) (lf 909808494965243924) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136905372803241) (lf 1098955282677858316) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)) (node (node (lf 10477894764999764770828) (lf 8855220867485170778140) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291233317385788735498) (lf 1098983323579875366) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 114362363183140) (lf 16309182643) (lf 16309182643)) (lf 3539325)) (node (node (lf 10773348921001831055364) (lf 9150422825756193669166) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121510330785941) (lf 1098983325056270396) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 115462680231984) (lf 16980599019) (lf 16980599019)) (lf 1116999921246863400))) (node (node (node (lf 11275468932) (lf 6420169578360718196752) (lf 11275468932) (lf 11275468932)) (node (lf 16308920467) (lf 860278797688422412) (lf 16308920467) (lf 16308920467)) (node (lf 1892515) (lf 666609714423037964) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 1044956072983199812) (lf 3490077) (lf 3490077))) (node (node (lf 14161436819) (lf 954858784151683096) (lf 14161436819) (lf 14161436819)) (node (lf 1548445) (lf 1098983322371915796) (lf 1548445) (lf 1548445)) (node (lf 8389501035) (lf 945837291111645204) (lf 8389501035) (lf 8389501035)) (lf 3457359)) (node (node (lf 6936696433977169445004) (lf 9150539909450900865052) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 131405666967755) (lf 122607492284464) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662549) (lf 127558113624100) (lf 16443662549) (lf 16443662549)) (lf 981891930814890000)) (node (node (lf 8486322021408760414342) (lf 1135002771931267118) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16577650899) (lf 107759388057668) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227553852) (lf 936856486578520114) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 1135014320159031342)))) (node (node (node (node (lf 1138823) (lf 1116999922454822970) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 9150666024534118629430) (lf 11745452171) (lf 11745452171)) (node (lf 138003542139035) (lf 120959835824202) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105583) (lf 909830483788398648) (lf 2105583) (lf 2105583))) (node (node (lf 9731940485) (lf 7822239221555506102288) (lf 9731940485) (lf 9731940485)) (node (lf 100617327796375) (lf 1004413776973873164) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443547845) (lf 801717703244398604) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 120960373620818) (lf 3326251) (lf 3326251))) (node (node (lf 14429642899) (lf 136347495497752) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 122609640030244) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323242088) (lf 120956212051988) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3514795)) (node (node (lf 1826971) (lf 9150404808059149271080) (lf 1826971) (lf 1826971)) (node (lf 102157552558725185994768402) (lf 114361155444786) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 7231925411090868355114) (lf 16712130775) (lf 16712130775)) (lf 117660831105048))) (node (node (node (lf 4630814725) (lf 1080980471888609364) (lf 4630814725) (lf 4630814725)) (node (lf 11142049619144025096206) (lf 116554675683400) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 138553297944732) (lf 13959528543) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056893) (lf 14765654072) (lf 1056893) (lf 1056893))) (node (node (lf 13892968591) (lf 963849491537641488) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 105013292859412) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 9002920912068589207564) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 12550643867) (lf 6420223628153316507676) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 891817740720455718) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679219) (lf 882803388063301668) (lf 7852679219) (lf 7852679219)) (lf 3277173)) (node (node (lf 10805813393) (lf 9150666016837537234984) (lf 10805813393) (lf 10805813393)) (node (lf 1744981) (lf 127556167467064) (lf 1744981) (lf 1744981)) (node (lf 16712130805) (lf 7248216112) (lf 16712130805) (lf 16712130805)) (lf 963877533110681628))) (node (node (node (lf 11208351879) (lf 702640708586242064) (lf 11208351879) (lf 11208351879)) (node (lf 7583703081) (lf 1135024762163822678) (lf 7583703081) (lf 7583703081)) (node (lf 942181) (lf 14765514860) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 936857587298123844) (lf 3457297) (lf 3457297))) (node (node (lf 1204243) (lf 783718697226534936) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 122609506353172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117024664621465768) (lf 1044916484390027284) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3293509)) (node (node (lf 103914386186389) (lf 7822239228152575868956) (lf 103914386186389) (lf 103914386186389)) (node (lf 981897982089117834) (lf 882810541734133802) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528306159701) (lf 107759387836452) (lf 66528306159701) (lf 66528306159701)) (lf 107214597963811)) (node (node (lf 88859811120685952419553314) (lf 1080959575597318190) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832803989) (lf 909834883244310596) (lf 14832803989) (lf 14832803989)) (node (lf 16846315707) (lf 134154378182704) (lf 16846315707) (lf 16846315707)) (lf 878304193596047406))) (node (node (node (lf 5033517067) (lf 8855139796094808195088) (lf 5033517067) (lf 5033517067)) (node (lf 16443220147) (lf 1004396184787566604) (lf 16443220147) (lf 16443220147)) (node (lf 1990819) (lf 747674506507878412) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 120960239321158) (lf 3440927) (lf 3440927))) (node (node (lf 46731190542357) (lf 1135002771930857496) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564855) (lf 12818186276) (lf 1564855) (lf 1564855)) (node (lf 7584211023) (lf 990895282047123476) (lf 7584211023) (lf 7584211023)) (lf 3293523)) (node (node (lf 8117414157133615890572) (lf 1116978477548699676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 113813078204559) (lf 122608700391472) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 91263223595046) (lf 16712114405) (lf 16712114405)) (lf 1080971122617221136)) (node (node (lf 31338833174565) (lf 837769591081353270) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211661586583) (lf 1099000917779185732) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 9002893911361545863218) (lf 141304224719069) (lf 141304224719069)) (lf 963877534855512118)))) (node (node (node (node (lf 1204363) (lf 131952334995528) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 1116994970222919738) (lf 15771984011) (lf 15771984011)) (node (lf 9224371956933029675210) (lf 111057922941002) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 114362363183160) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 837748700360425488) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161190) (lf 945832893937762316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047274567) (lf 909804095509299212) (lf 7047274567) (lf 7047274567)) (node (lf 3506479) (lf 14765654124) (lf 3506479) (lf 3506479))) (node (node (lf 963870385950048390) (lf 116554675683352) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115941660810297348) (lf 127556167467044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13577380161132188991536) (lf 91262686642212) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3309923)) (node (node (lf 1826959) (lf 8855274917277769089064) (lf 1826959) (lf 1826959)) (node (lf 120410953392339) (lf 1044940128856637490) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781975) (lf 936852087995072554) (lf 16577781975) (lf 16577781975)) (lf 131952334995480))) (node (node (node (lf 10000375941) (lf 1117010368419266646) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 136347495694408) (lf 96218744414351) (lf 96218744414351)) (node (lf 794719) (lf 120960373481554) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 120960372588600) (lf 8657969249) (lf 8657969249))) (node (node (lf 1225005488064806924) (lf 1134986279256850448) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11584825526706189451290) (lf 105013292957716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 108807456308923179341512744) (lf 114358605414412) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522875)) (node (node (lf 12550627467) (lf 756690505747988508) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575395639430) (lf 945860936248999974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577896691) (lf 108856349229092) (lf 16577896691) (lf 16577896691)) (lf 3424633)) (node (node (lf 352291) (lf 819750796135940142) (lf 352291) (lf 352291)) (node (lf 64327135043605) (lf 134155384815672) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114409) (lf 1044942872669356080) (lf 16712114409) (lf 16712114409)) (lf 1116999920441557020))) (node (node (node (lf 13356032135) (lf 79169669234704) (lf 13356032135) (lf 13356032135)) (node (lf 11289668611578869858322) (lf 1135043453861691488) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1892581) (lf 134155183489119) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 9002920942854914785348) (lf 3293461) (lf 3293461))) (node (node (lf 10134659219) (lf 92365419511832) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 120959098060820) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 81367618945044) (lf 7315742763) (lf 7315742763)) (lf 3260743)) (node (node (lf 103914654638229) (lf 7822257242551085383708) (lf 103914654638229) (lf 103914654638229)) (node (lf 7315480645) (lf 945860936517435434) (lf 7315480645) (lf 7315480645)) (node (lf 13724936103172250681444) (lf 120959835652132) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878287698908119056)) (node (node (lf 96218610196615) (lf 9150512897748741242926) (lf 96218610196615) (lf 96218610196615)) (node (lf 134705007206597) (lf 945863686705791044) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298289549712696230074) (lf 14764834864) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 963877534318641198))) (node (node (node (lf 13624254603) (lf 7822176171160722800656) (lf 13624254603) (lf 13624254603)) (node (lf 16376103090) (lf 1004400582834143244) (lf 16376103090) (lf 16376103090)) (node (lf 7315726437) (lf 114358604824588) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 1098987168515063878) (lf 3178789) (lf 3178789))) (node (node (lf 10537312403) (lf 954863182198259736) (lf 10537312403) (lf 10537312403)) (node (lf 8657510449) (lf 12818251812) (lf 8657510449) (lf 8657510449)) (node (lf 16175194343) (lf 9002893894868871446548) (lf 16175194343) (lf 16175194343)) (lf 3424599)) (node (node (lf 221199) (lf 6715398561528040243240) (lf 221199) (lf 221199)) (node (lf 8781650092566125265038) (lf 122609640030256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443547861) (lf 9002812839971183280166) (lf 16443547861) (lf 16443547861)) (lf 1135014318145765392)) (node (node (lf 57728185999399) (lf 1116992771199664182) (lf 57728185999399) (lf 57728185999399)) (node (lf 1753300) (lf 945864786217418822) (lf 1753300) (lf 1753300)) (node (lf 1153060609606779068) (lf 9002920932959310135346) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 1080963977066709046))))) (node (node (node (node (node (lf 155659) (lf 107214866546746) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 9150539923744552026166) (lf 15637749927) (lf 15637749927)) (node (lf 1794139) (lf 108864469827654) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 8560235103986494619698) (lf 1056863) (lf 1056863))) (node (node (lf 13624500363) (lf 7895990169053459496976) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 882810539720867852) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315693637) (lf 8560036924712169029644) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 990907380299087946) (lf 3326245) (lf 3326245))) (node (node (lf 954848892909928580) (lf 102259413696536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 565315) (lf 111063492804644) (lf 565315) (lf 565315)) (node (lf 16040911055) (lf 9002920916466635718676) (lf 16040911055) (lf 16040911055)) (lf 3539291)) (node (node (lf 1319063) (lf 8855220874082240544808) (lf 1319063) (lf 1319063)) (node (lf 131955422773392) (lf 134153237332016) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986896983) (lf 8560172046994641551398) (lf 7986896983) (lf 7986896983)) (lf 107214597963800))) (node (node (node (lf 7158066364012550996100) (lf 981897981551394894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1540266) (lf 9298113878533520130106) (lf 1540266) (lf 1540266)) (node (lf 139103053766869) (lf 122609641062482) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 1098986069003108408) (lf 1958111) (lf 1958111))) (node (node (lf 5301985295) (lf 79171280240656) (lf 5301985295) (lf 5301985295)) (node (lf 3825655833) (lf 1044940126306500620) (lf 3825655833) (lf 3825655833)) (node (lf 15638257863) (lf 990899679556829196) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 1044956073922723922) (lf 3162419) (lf 3162419))) (node (node (lf 1261038684137005076) (lf 119853210615832) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1630279) (lf 134148203995172) (lf 1630279) (lf 1630279)) (node (lf 140753663541456) (lf 1044926379994693668) (lf 140753663541456) (lf 140753663541456)) (lf 3309933)) (node (node (lf 6509830173) (lf 927833888658145320) (lf 6509830173) (lf 6509830173)) (node (lf 133605092909203) (lf 108858027065400) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 114361155076144) (lf 66528306077753) (lf 66528306077753)) (lf 878294296783290396))) (node (node (node (lf 2617434119) (lf 131952334995552) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664227982) (lf 981901273442500692) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827031) (lf 115461539594322) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 134155183489080) (lf 17249018097) (lf 17249018097))) (node (node (lf 114908697059469) (lf 783712100156669976) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916399583387) (lf 882786897200971796) (lf 103916399583387) (lf 103916399583387)) (node (lf 136905372803301) (lf 1098999264753647628) (lf 136905372803301) (lf 136905372803301)) (lf 3473729)) (node (node (lf 15944730714125) (lf 783712101901647900) (lf 15944730714125) (lf 15944730714125)) (node (lf 6107553867) (lf 1044926379995160614) (lf 6107553867) (lf 6107553867)) (node (lf 16577880243) (lf 7248216100) (lf 16577880243) (lf 16577880243)) (lf 3375485)) (node (node (lf 1315073083908046852) (lf 7822257252446690033710) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14295916693) (lf 120959098388540) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 114362765885488) (lf 8389615675) (lf 8389615675)) (lf 981891932425502760))) (node (node (node (lf 92368641507460) (lf 1080943082922508304) (lf 92368641507460) (lf 92368641507460)) (node (lf 16308953267) (lf 1004384090159480844) (lf 16308953267) (lf 16308953267)) (node (lf 1925351) (lf 134153237332076) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 1098992671441977412) (lf 3522841) (lf 3522841))) (node (node (lf 14161207443) (lf 837765192095219736) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 105013293449236) (lf 12685107357) (lf 12685107357)) (node (lf 16846250155) (lf 9002812830075578630164) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 121506572181645) (lf 1134992876326420508) (lf 121506572181645) (lf 121506572181645)) (node (lf 12322920488879339945998) (lf 122606955888682) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028083) (lf 13959528484) (lf 139104933028083) (lf 139104933028083)) (lf 878304191582781456)) (node (node (lf 6715398561535624495238) (lf 8855401021365870575662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12618104422856248672278) (lf 122610312052804) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619436) (lf 936852088531943474) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 1116988376039227438)))) (node (node (node (node (lf 1204357) (lf 102265520914490) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 981884780768084022) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733439179) (lf 114362766057546) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889000144529899614) (lf 9003056040948131495986) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 86321394720907) (lf 9150368766067990708240) (lf 86321394720907) (lf 86321394720907)) (node (lf 11437233557518980268054) (lf 1004411577950584844) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 6778560549) (lf 114358604922892) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 1044946171472969802) (lf 3162411) (lf 3162411))) (node (node (lf 5838675991) (lf 1116994970222805016) (lf 5838675991) (lf 5838675991)) (node (lf 1614019) (lf 14966980644) (lf 1614019) (lf 1614019)) (node (lf 1974385) (lf 1098992668220751892) (lf 1974385) (lf 1974385)) (lf 3440993)) (node (node (lf 1269911) (lf 7822239234749645635624) (lf 1269911) (lf 1269911)) (node (lf 50033618231379) (lf 1004410480989077554) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 1098992669428711462) (lf 7986667575) (lf 7986667575)) (lf 113262784528408))) (node (node (node (lf 4630618117) (lf 1117005970372755534) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349415) (lf 9298239979323086733370) (lf 26941189349415) (lf 26941189349415)) (node (lf 138553297944788) (lf 127557309030504) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658067577) (lf 120959835652152) (lf 8658067577) (lf 8658067577))) (node (node (lf 13892722831) (lf 927820694518611984) (lf 13892722831) (lf 13892722831)) (node (lf 8120639529) (lf 1098983321835044876) (lf 8120639529) (lf 8120639529)) (node (lf 16577781959) (lf 936859782563315724) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 134155183489132) (lf 3359031) (lf 3359031))) (node (node (lf 6107389979) (lf 138546787385368) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 105014500982822) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986913395) (lf 13959036964) (lf 7986913395) (lf 7986913395)) (lf 3482023)) (node (node (lf 270353) (lf 1080956277062631464) (lf 270353) (lf 270353)) (node (lf 8929188018558074372242) (lf 115461539381304) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259417144) (lf 111055640920112) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 878304192388087836))) (node (node (node (lf 1237127) (lf 138551552344160) (lf 1237127) (lf 1237127)) (node (lf 7583703087) (lf 9298239993616737894484) (lf 7583703087) (lf 7583703087)) (node (lf 1585337444088922144) (lf 1098993765584724050) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3219847) (lf 990899682778054716) (lf 3219847) (lf 3219847))) (node (node (lf 114909770817677) (lf 85768349646872) (lf 114909770817677) (lf 114909770817677)) (node (lf 9224227824150620029098) (lf 1004413777510744084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117024664621465828) (lf 882786895388770324) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178821)) (node (node (lf 10478020867438799962132) (lf 9150368772665060474908) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 129207314800843) (lf 105014769352746) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 945863679390810148) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3359103)) (node (node (lf 1315106069256880132) (lf 9297996778346138517550) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 134704470319253) (lf 891820491177246788) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599003) (lf 14765654064) (lf 16980599003) (lf 16980599003)) (lf 1135014319756378152))) (node (node (node (lf 1138699) (lf 6862891436130552741904) (lf 1138699) (lf 1138699)) (node (lf 133603213598867) (lf 1004393985764278284) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990891) (lf 936830095748923404) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 120959433277508) (lf 3522845) (lf 3522845))) (node (node (lf 7748434236364146507923) (lf 95663954444312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2072765) (lf 1099000914557960212) (lf 2072765) (lf 2072765)) (node (lf 8389533805) (lf 120956211626004) (lf 8389533805) (lf 8389533805)) (lf 3162451)) (node (node (lf 8117414157133615939732) (lf 9298113862040845713436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 114912858300559) (lf 12818251824) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028069) (lf 14764834852) (lf 139104933028069) (lf 139104933028069)) (lf 89619862126608)) (node (node (lf 8486322024707295297670) (lf 9150666020136072118318) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134423) (lf 122608700719172) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025498824900668) (lf 7748515314347014651954) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 878304194132918326)))) (node (node (node (node (lf 1204359) (lf 119859854393416) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 9298239977124063477814) (lf 15772016811) (lf 15772016811)) (node (lf 138003407855819) (lf 122610312101962) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 114361826246712) (lf 2105567) (lf 2105567))) (node (node (lf 10537279629) (lf 819734303461523472) (lf 10537279629) (lf 10537279629)) (node (lf 135801968418983) (lf 114362028228620) (lf 135801968418983) (lf 135801968418983)) (node (lf 134155989721284) (lf 936846588423585804) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359023) (lf 1044950576230367314) (lf 3359023) (lf 3359023))) (node (node (lf 12282159239) (lf 138546787188760) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 14765514788) (lf 1613893) (lf 1613893)) (node (lf 13577312605488510992432) (lf 1098999265290518548) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539297)) (node (node (lf 1237135) (lf 9297978760649094119464) (lf 1237135) (lf 1237135)) (node (lf 102158438002440724053245970) (lf 945860937054306354) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 990889785965297706) (lf 16712130743) (lf 16712130743)) (lf 119859854393368))) (node (node (node (lf 1155205) (lf 981902379597906006) (lf 1155205) (lf 1155205)) (node (lf 11142328842871013457934) (lf 119853210615880) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1135028616763703452) (lf 134154378797172) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 127557308317752) (lf 8658034801) (lf 8658034801))) (node (node (lf 1187857) (lf 8855401004873196158992) (lf 1187857) (lf 1187857)) (node (lf 33539064487979) (lf 860278798225293332) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642313) (lf 945870280353005580) (lf 66528037642313) (lf 66528037642313)) (lf 3391803)) (node (node (lf 14698127515) (lf 6715371533333206204444) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442498) (lf 909832139229970470) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7986896979) (lf 120958224842788) (lf 7986896979) (lf 7986896979)) (lf 3309941)) (node (node (lf 10805805200) (lf 9298239969427482083368) (lf 10805805200) (lf 10805805200)) (node (lf 64327135158341) (lf 12818677816) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130793) (lf 909834881834975280) (lf 16712130793) (lf 16712130793)) (lf 981891931620196380))) (node (node (node (lf 13355835527) (lf 783705503086870544) (lf 13355835527) (lf 13355835527)) (node (lf 7583703057) (lf 1117012562409160794) (lf 7583703057) (lf 7583703057)) (node (lf 942183) (lf 14764834911) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 936859786321412164) (lf 3490065) (lf 3490065))) (node (node (lf 3422724115) (lf 819747494782369816) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 945860935041040404) (lf 1548349) (lf 1548349)) (node (lf 1117024664621449384) (lf 1098959680723779604) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3342661)) (node (node (lf 121506572230805) (lf 8855256896282189807644) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053955576127045770) (lf 882798991828877354) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867109) (lf 1098986069003108388) (lf 68727597867109) (lf 68727597867109)) (lf 13087014947)) (node (node (lf 88859811084653856798556166) (lf 1116988373153153070) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16443416773) (lf 114362364190788) (lf 16443416773) (lf 16443416773)) (node (lf 16846250203) (lf 120960372588592) (lf 16846250203) (lf 16846250203)) (lf 107214061240366))) (node (node (node (lf 9597722763) (lf 9150287701274697891856) (lf 9597722763) (lf 9597722763)) (node (lf 16443138197) (lf 105012756086796) (lf 16443138197) (lf 16443138197)) (node (lf 1597603) (lf 76969572335628) (lf 1597603) (lf 1597603)) (node (lf 3473695) (lf 114362497728582) (lf 3473695) (lf 3473695))) (node (node (lf 10182728842672787832836) (lf 837769590141796376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564847) (lf 105015306240036) (lf 1564847) (lf 1564847)) (node (lf 7584210991) (lf 936856484565254164) (lf 7584210991) (lf 7584210991)) (lf 3342675)) (node (node (lf 270351) (lf 9150666010240467468316) (lf 270351) (lf 270351)) (node (lf 8781650092566125297862) (lf 111063492804656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114389) (lf 114360349753382) (lf 16712114389) (lf 16712114389)) (lf 1116982327450206224)) (node (node (lf 57727112241189) (lf 7822257256844736544822) (lf 57727112241189) (lf 57727112241189)) (node (lf 9076798001593970114710) (lf 909835989198389318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224522429) (lf 990900781618610226) (lf 141304224522429) (lf 141304224522429)) (lf 981891933365026870)))) (node (node (node (node (lf 1335435) (lf 131948912115779) (lf 1335435) (lf 1335435)) (node (lf 102816082649227) (lf 1135009369000837178) (lf 102816082649227) (lf 102816082649227)) (node (lf 8191345281055680184474) (lf 122609103372362) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 945863679390810168) (lf 2056415) (lf 2056415))) (node (node (lf 1140973579) (lf 837748701971038224) (lf 1140973579) (lf 1140973579)) (node (lf 1107989974220161174) (lf 1004418175020449804) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7047274535) (lf 114358604988428) (lf 7047274535) (lf 7047274535)) (node (lf 3178801) (lf 134155184242804) (lf 3178801) (lf 3178801))) (node (node (lf 10330428900450345598996) (lf 1080980466318344216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 125358554259650) (lf 127550328922148) (lf 125358554259650) (lf 125358554259650)) (node (lf 132507192074449) (lf 91263223513124) (lf 132507192074449) (lf 132507192074449)) (lf 3342691)) (node (node (lf 8191210140627507527822) (lf 9297996775047603634216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605092925651) (lf 1044932977064927282) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781943) (lf 114360618680362) (lf 16577781943) (lf 16577781943)) (lf 131954482479128))) (node (node (node (lf 13221601413) (lf 1135024766928781398) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 138546787385416) (lf 131403384971431) (lf 131403384971431)) (node (lf 778331) (lf 120960372695122) (lf 778331) (lf 778331)) (node (lf 1056881) (lf 1044950569250865208) (lf 1056881) (lf 1056881))) (node (node (lf 10035244966473436872716) (lf 9150666003643397701648) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 11585104750433446281258) (lf 860285395295158292) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 108807751456828358694338600) (lf 1098992667683880972) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3350935)) (node (node (lf 14698111115) (lf 8855193845887406506012) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 945847187588923430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846332147) (lf 13959102500) (lf 16846332147) (lf 16846332147)) (lf 3449251)) (node (node (lf 417827) (lf 8855256906177794457646) (lf 417827) (lf 417827)) (node (lf 1531287650685304852) (lf 882810542942093372) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17249018089) (lf 107759387836464) (lf 17249018089) (lf 17249018089)) (lf 878297596123529256))) (node (node (node (lf 11342585991) (lf 927820693310210064) (lf 11342585991) (lf 11342585991)) (node (lf 11289920813158002606098) (lf 9298276037806919712880) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1925349) (lf 134155385667700) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 945870284111102020) (lf 3375385) (lf 3375385))) (node (node (lf 10403094675) (lf 1080956277062172696) (lf 10403094675) (lf 10403094675)) (node (lf 8389107741) (lf 120956211945492) (lf 8389107741) (lf 8389107741)) (node (lf 7181262891) (lf 114359141793812) (lf 7181262891) (lf 7181262891)) (lf 3342663)) (node (node (lf 121506840682645) (lf 8855274910680699322396) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033730061) (lf 120959098241066) (lf 5033730061) (lf 5033730061)) (node (lf 13724936103172250681428) (lf 1044946171204288548) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 878297594512916496)) (node (node (lf 127005338443943) (lf 954858784957300782) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510330671253) (lf 945863680263340100) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 1099005860212703280) (lf 2072701) (lf 2072701)) (lf 981891932828155950))) (node (node (node (lf 11476787339) (lf 6715398548333900709904) (lf 11476787339) (lf 11476787339)) (node (lf 16376021140) (lf 105012756152332) (lf 16376021140) (lf 16376021140)) (node (lf 7852597349) (lf 120955674591244) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 120960239353930) (lf 3195173) (lf 3195173))) (node (node (lf 14295408787) (lf 981884780365135896) (lf 14295408787) (lf 14295408787)) (node (lf 1441222253529727008) (lf 105015977410596) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16175194319) (lf 936857584076898324) (lf 16175194319) (lf 16175194319)) (lf 3490135)) (node (node (lf 188431) (lf 783718698971414568) (lf 188431) (lf 188431)) (node (lf 8781650092016033906830) (lf 14765514800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513108) (lf 114360349818918) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107212852920344)) (node (node (lf 31339370061861) (lf 1135007169977581622) (lf 31339370061861) (lf 31339370061861)) (node (lf 16644751572) (lf 945864779774967878) (lf 16644751572) (lf 16644751572)) (node (lf 1139548161054572732) (lf 945870282903142450) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 1080971125167358006))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927848738104918074) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15570641062) (lf 9298113876334496874550) (lf 15570641062) (lf 15570641062)) (node (lf 67626072694859) (lf 108858899685446) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 9002956961756329164850) (lf 1007735) (lf 1007735))) (node (node (lf 1155085) (lf 8043564121643404345360) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 882782499154460684) (lf 31339772796951) (lf 31339772796951)) (node (lf 7315693605) (lf 76969572433932) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 1044956073385853002) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 954865381221548056) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 111057050353700) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 120960238911508) (lf 16040911023) (lf 16040911023)) (lf 3318163)) (node (node (lf 1319055) (lf 9150368779262130241576) (lf 1319055) (lf 1319055)) (node (lf 131955422773392) (lf 134155384815664) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986896951) (lf 8560199068592405823526) (lf 7986896951) (lf 7986896951)) (lf 107214866432024))) (node (node (node (lf 1089541) (lf 113260637192270) (lf 1089541) (lf 1089541)) (node (lf 1392780) (lf 981886979791339578) (lf 1392780) (lf 1392780)) (node (lf 121510733455517) (lf 14765654207) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 114362497417272) (lf 1958079) (lf 1958079))) (node (node (lf 9731956875) (lf 1080943082922901520) (lf 9731956875) (lf 9731956875)) (node (lf 8120639543) (lf 105012756578316) (lf 8120639543) (lf 8120639543)) (node (lf 15638257831) (lf 8560172032700990390284) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 120960372801618) (lf 3195187) (lf 3195187))) (node (node (lf 1269787) (lf 1117012562409111576) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 134155384815652) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153054011731804368) (lf 114360618139684) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3285391)) (node (node (lf 2214797329) (lf 954855486422417448) (lf 2214797329) (lf 2214797329)) (node (lf 133605361344659) (lf 111063492804664) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259515496) (lf 1098976173398310960) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 783715955829489692))) (node (node (node (lf 4764917767) (lf 131954482479200) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 1080980466318442580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827023) (lf 115455969452114) (lf 1827023) (lf 1827023)) (node (lf 141304157634800) (lf 127550597431352) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 14026940559) (lf 819740897712504856) (lf 14026940559) (lf 14026940559)) (node (lf 138001394393259) (lf 1004410478975811604) (lf 138001394393259) (lf 138001394393259)) (node (lf 132506789388457) (lf 1044912086612508684) (lf 132506789388457) (lf 132506789388457)) (lf 3506497)) (node (node (lf 33537050976269) (lf 7822203199355556839452) (lf 33537050976269) (lf 33537050976269)) (node (lf 7181393995) (lf 105014501408806) (lf 7181393995) (lf 7181393995)) (node (lf 16846315731) (lf 120958896013348) (lf 16846315731) (lf 16846315731)) (lf 3391869)) (node (node (lf 1315106069458231330) (lf 837765194645454894) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 121510330785989) (lf 122610311987260) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255135803) (lf 120959835652144) (lf 8255135803) (lf 8255135803)) (lf 107213658783784))) (node (node (node (lf 11275387012) (lf 1116971880478343184) (lf 11275387012) (lf 11275387012)) (node (lf 12550824083) (lf 105012755988492) (lf 12550824083) (lf 12550824083)) (node (lf 1990887) (lf 134148204101727) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 990907379896434756) (lf 3391773) (lf 3391773))) (node (node (lf 12013756563) (lf 95662343831576) (lf 12013756563) (lf 12013756563)) (node (lf 16980091067) (lf 81371108990996) (lf 16980091067) (lf 16980091067)) (node (lf 15772246187) (lf 882786895388934164) (lf 15772246187) (lf 15772246187)) (lf 3359055)) (node (node (lf 121508719730837) (lf 954848889352650780) (lf 121508719730837) (lf 121508719730837)) (node (lf 12322920488879339913230) (lf 1098983323848310826) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712114419) (lf 120960372588580) (lf 16712114419) (lf 16712114419)) (lf 927848735286345744)) (node (node (lf 8486322024707362447522) (lf 1080959575597514798) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12618104422856248573974) (lf 1044942878508122180) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419772) (lf 7305793456577180106802) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1116999921649516590)))) (node (node (node (node (lf 1335429) (lf 107214866743354) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 1080963973644025910) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003542139083) (lf 945866985240674378) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 1098976173398786098) (lf 2105595) (lf 2105595))) (node (node (lf 9731940491) (lf 9297942718657935556624) (lf 9731940491) (lf 9731940491)) (node (lf 11437512781245968695318) (lf 909832137485139980) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16443580645) (lf 120955674689548) (lf 16443580645) (lf 16443580645)) (node (lf 3195179) (lf 9003056054142271029322) (lf 3195179) (lf 3195179))) (node (node (lf 5838921751) (lf 6443040792) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 115461539381284) (lf 1630403) (lf 1630403)) (node (lf 62129856946225) (lf 990907376675209236) (lf 62129856946225) (lf 62129856946225)) (lf 3473761)) (node (node (lf 1269903) (lf 819747497601056808) (lf 1269903) (lf 1269903)) (node (lf 63227757764691) (lf 891817741525762098) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130803) (lf 1098969576329019430) (lf 16712130803) (lf 16712130803)) (lf 116553870237720))) (node (node (node (lf 2483200005) (lf 1135020368882270286) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349391) (lf 9298276008120105762874) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510666338460) (lf 127557308317791) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067569) (lf 111057922768952) (lf 8658067569) (lf 8658067569))) (node (node (lf 11745222795) (lf 9150512881256066826256) (lf 11745222795) (lf 11745222795)) (node (lf 8120639513) (lf 1098955282677751820) (lf 8120639513) (lf 8120639513)) (node (lf 16577781927) (lf 990902978091761676) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 1099005860212736104) (lf 3424567) (lf 3424567))) (node (node (lf 10537361555) (lf 1117024657037197336) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 860290894061338662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255348851) (lf 127550328537124) (lf 8255348851) (lf 8255348851)) (lf 3506545)) (node (node (lf 6509830161) (lf 1116985074618466344) (lf 6509830161) (lf 6509830161)) (node (lf 8929206032956583854226) (lf 122609640030264) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710125199416) (lf 13959102512) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 107212853280796))) (node (node (node (lf 1368199) (lf 1117024662070427760) (lf 1368199) (lf 1368199)) (node (lf 62125695688721) (lf 981902372954128470) (lf 62125695688721) (lf 62125695688721)) (node (lf 1585337444088922144) (lf 127558114336872) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3285391) (lf 936859785784541244) (lf 3285391) (lf 3285391))) (node (node (lf 14027071633) (lf 1080949679992307736) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150620029082) (lf 114362028294164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1080992019110461608) (lf 114359141695508) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195205)) (node (node (lf 10478020867438799962124) (lf 9297942725255005323292) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 120410416439435) (lf 860285396771553322) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007157) (lf 120959432949796) (lf 2007157) (lf 2007157)) (lf 3383707)) (node (node (lf 1368103) (lf 954858784151896110) (lf 1368103) (lf 1368103)) (node (lf 14832804037) (lf 891820484734795844) (lf 14832804037) (lf 14832804037)) (node (lf 16980598971) (lf 127557308317744) (lf 16980598971) (lf 16980598971)) (lf 878301994572759086))) (node (node (node (lf 2885787659) (lf 702640711539064848) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 860280996711710732) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925315) (lf 990873291277369356) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 1044942872938086468) (lf 3359007) (lf 3359007))) (node (node (lf 1220629) (lf 1080959575597105176) (lf 1220629) (lf 1220629)) (node (lf 16980091037) (lf 105014500835364) (lf 16980091037) (lf 16980091037)) (node (lf 13429788193594314408036) (lf 81371108671508) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195219)) (node (node (lf 8117414157133615939724) (lf 963856088607408156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 131405666967751) (lf 105015977410608) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028053) (lf 127550597431332) (lf 139104933028053) (lf 139104933028053)) (lf 107212048171024)) (node (node (lf 1384489) (lf 9298239972726016966702) (lf 1384489) (lf 1384489)) (node (lf 16577650887) (lf 1098986074036666436) (lf 16577650887) (lf 16577650887)) (node (lf 139105067245789) (lf 990899682106966066) (lf 139105067245789) (lf 139105067245789)) (lf 107214598111286)))) (node (node (node (node (lf 1335431) (lf 13087014984) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 102261024423994) (lf 12550758539) (lf 12550758539)) (node (lf 138003407855771) (lf 1044946177043005514) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 103361341259832) (lf 2105535) (lf 2105535))) (node (node (lf 10537246853) (lf 8855256889685120040976) (lf 10537246853) (lf 10537246853)) (node (lf 135801968320663) (lf 114358605307916) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892455) (lf 9002812825677532119052) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 115462680445010) (lf 3440943) (lf 3440943))) (node (node (lf 14429642887) (lf 113256140750872) (lf 14429642887) (lf 14429642887)) (node (lf 5704851525) (lf 14764728356) (lf 5704851525) (lf 5704851525)) (node (lf 13577380161132323242032) (lf 9003056024455457079316) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3162467)) (node (node (lf 1564823) (lf 837761894499958824) (lf 1564823) (lf 1564823)) (node (lf 102158438020455122562727954) (lf 120959098306610) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 9002812842170206535722) (lf 16577880279) (lf 16577880279)) (lf 10939531288))) (node (node (node (lf 1220741) (lf 117660831187030) (lf 1220741) (lf 1220741)) (node (lf 11142328842871013425166) (lf 1117012562409111624) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 138553297895580) (lf 134154378182751) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658034785) (lf 13959528504) (lf 8658034785) (lf 8658034785))) (node (node (lf 26939175854093) (lf 1080943082923098128) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439015923739) (lf 747678908379611156) (lf 32439015923739) (lf 32439015923739)) (node (lf 66527500509225) (lf 120960238845964) (lf 66527500509225) (lf 66527500509225)) (lf 3440955)) (node (node (lf 12550627475) (lf 6862945485923151052828) (lf 12550627475) (lf 12550627475)) (node (lf 963883583311200390) (lf 114362028441638) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255332403) (lf 1098976173398310948) (lf 8255332403) (lf 8255332403)) (lf 3342709)) (node (node (lf 303139) (lf 819750794525327406) (lf 303139) (lf 303139)) (node (lf 46734814781461) (lf 7248535608) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283625) (lf 114362363183152) (lf 141303956283625) (lf 141303956283625)) (lf 89620667432988))) (node (node (node (lf 11208417415) (lf 819734300642705424) (lf 11208417415) (lf 11208417415)) (node (lf 11216124826914795094032) (lf 1117024657037197408) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 942187) (lf 14967079020) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 990902981849858116) (lf 3178773) (lf 3178773))) (node (node (lf 5570207763) (lf 92363808899096) (lf 5570207763) (lf 5570207763)) (node (lf 4094124061) (lf 945837291984273428) (lf 4094124061) (lf 4094124061)) (node (lf 1925227) (lf 9002758786880050085908) (lf 1925227) (lf 1925227)) (lf 3162439)) (node (node (lf 121506572230797) (lf 9150404801462079504412) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173196812426) (lf 891817740988891178) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867093) (lf 114362497417252) (lf 68727597867093) (lf 68727597867093)) (lf 107212047581200)) (node (node (lf 88859811120682653817520134) (lf 1135002771931070510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295802005) (lf 114362363404356) (lf 14295802005) (lf 14295802005)) (node (lf 16846250171) (lf 1044950569250865200) (lf 16846250171) (lf 16846250171)) (lf 927848737299611694))) (node (node (node (lf 10403029131) (lf 9297861653864642740240) (lf 10403029131) (lf 10403029131)) (node (lf 16443220117) (lf 860285394758287372) (lf 16443220117) (lf 16443220117)) (node (lf 8929278100447367282850) (lf 882782497342259212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 1098992671576195142) (lf 3490079) (lf 3490079))) (node (node (lf 10182981044251920580612) (lf 100060390408216) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094107697) (lf 97862910623780) (lf 4094107697) (lf 4094107697)) (node (lf 7449731119) (lf 990899680093700116) (lf 7449731119) (lf 7449731119)) (lf 3424597)) (node (node (lf 778273) (lf 9298239962830412316700) (lf 778273) (lf 778273)) (node (lf 8191291231262545068174) (lf 13960208432) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549861) (lf 1044926379994775590) (lf 16980549861) (lf 16980549861)) (lf 1116999919636250640)) (node (node (lf 31339370061863) (lf 100062001168438) (lf 31339370061863) (lf 31339370061863)) (node (lf 16711868629) (lf 114362497622086) (lf 16711868629) (lf 16711868629)) (node (lf 139104664395965) (lf 9002902918560800620594) (lf 139104664395965) (lf 139104664395965)) (lf 100066497658934)))) (node (node (node (node (lf 1597579) (lf 131954482479176) (lf 1597579) (lf 1597579)) (node (lf 8633913991695749628042) (lf 927843784262795322) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956933029675162) (lf 1098989367538212938) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 120959432949816) (lf 2056383) (lf 2056383))) (node (node (lf 1140973575) (lf 8855274904083629555728) (lf 1140973575) (lf 1140973575)) (node (lf 1107989974220062870) (lf 120959097995276) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6912794663) (lf 1044912086343680012) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 127557308350568) (lf 3211569) (lf 3211569))) (node (node (lf 1261025489527685140) (lf 1117009263874179096) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 116561454579844) (lf 12818677796) (lf 116561454579844) (lf 116561454579844)) (node (lf 141303419314385) (lf 882796790993436708) (lf 141303419314385) (lf 141303419314385)) (lf 3178857)) (node (node (lf 2214830105) (lf 92365419773992) (lf 2214830105) (lf 2214830105)) (node (lf 118211795902611) (lf 105015306715186) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577650871) (lf 1098992669697146922) (lf 16577650871) (lf 16577650871)) (lf 136350381572120))) (node (node (node (lf 13221666949) (lf 119859854442586) (lf 13221666949) (lf 13221666949)) (node (lf 855780147877691534) (lf 1117024657037197384) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778327) (lf 122610312167506) (lf 778327) (lf 778327)) (node (lf 1056865) (lf 1098993765584617528) (lf 1056865) (lf 1056865))) (node (node (lf 1225005489071464462) (lf 9298239956233342550032) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 11585104750433446281242) (lf 105013293023252) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 136905372803303) (lf 990907376138338316) (lf 136905372803303) (lf 136905372803303)) (lf 3375425)) (node (node (lf 14698373275) (lf 9297915703657241051164) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 120959098208294) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443662547) (lf 115454224302116) (lf 16443662547) (lf 16443662547)) (lf 3506553)) (node (node (lf 1368227) (lf 9150404811357684154414) (lf 1368227) (lf 1368227)) (node (lf 14832804051) (lf 882808887433527356) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410315284712) (lf 1098986069003108400) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 878301994170105896))) (node (node (node (lf 11342585989) (lf 954842291477086224) (lf 11342585989) (lf 11342585989)) (node (lf 11289920815357025861650) (lf 105012756471820) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990885) (lf 127556167499880) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 120960239304772) (lf 3424537) (lf 3424537))) (node (node (lf 12013707411) (lf 1116985074618007576) (lf 12013707411) (lf 12013707411)) (node (lf 1548475) (lf 122610311659540) (lf 1548475) (lf 1548475)) (node (lf 16040943819) (lf 1098959680723877908) (lf 16040943819) (lf 16040943819)) (lf 3424585)) (node (node (lf 121506840682637) (lf 85768350007324) (lf 121506840682637) (lf 121506840682637)) (node (lf 7315480589) (lf 122610311839786) (lf 7315480589) (lf 7315480589)) (node (lf 13724918087124272316500) (lf 111057922768932) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 819744752043212816)) (node (node (lf 100616656707719) (lf 8855392014166615818286) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704470204565) (lf 1004418178778546244) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732019261) (lf 134148204101680) (lf 68727732019261) (lf 68727732019261)) (lf 95668451147822))) (node (node (node (lf 13624270987) (lf 6862972500923845558288) (lf 13624270987) (lf 13624270987)) (node (lf 134153036513428) (lf 76972189745164) (lf 134153036513428) (lf 134153036513428)) (node (lf 7047258181) (lf 1044912086343516172) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 1044949476316086346) (lf 3227941) (lf 3227941))) (node (node (lf 10537312389) (lf 100062001020952) (lf 10537312389) (lf 10537312389)) (node (lf 1441222253529661472) (lf 107764957872164) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16175194287) (lf 990900779605344276) (lf 16175194287) (lf 16175194287)) (lf 3359067)) (node (node (lf 778263) (lf 7822203205952626606120) (lf 778263) (lf 778263)) (node (lf 132505178595473) (lf 14967078960) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023543) (lf 1044926379994841126) (lf 2023543) (lf 2023543)) (lf 107213658325016)) (node (node (lf 57727649128485) (lf 9150512902146787754038) (lf 57727649128485) (lf 57727649128485)) (node (lf 16644751572) (lf 120959567388742) (lf 16644751572) (lf 16644751572)) (node (lf 1153060609204125884) (lf 120960239157298) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 1116992774085738550))))))
set_option maxRecDepth 524288 in
private def p24351 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116233bc71b08b1060633b81808ceb19d40c046738cf20602337c673030119463378180800f194400346498c92001a7c4c03f07ba3b32204c43d08110f9621f83e487cf10fc1f3436788820d9a1cbc30b072d112621d84489f0f06c47b64f5f85e23d7a7a3c1bf1e8d3d2e0e08f4a9e830bc47a04f4986263d227c2c4911aa53e0e0d7844c9e0318fc780407389ba01ca78bc3111e2d3c661888f189e37152c78d4f0986223c220e6c48703993c2e1888f0a865f0c1c197406b85ea01aa7c0c03d1d911a9e01f86a684830bd4120424785ea091a1bec44706f9106e221841a863f0c3418f431d861a0c721acc31106b10d4e188835286a30c441a84377888e0dda1bac44706e90dee223837a85370bcc14d429f85e60a7a150c2f305410ea618983a885a70bc416942cd85e20b32165c2f1059507ae0df81ea83cf06fc0f341ed837e07b21d8c31307610eae18983aa83cb06fc0f2433b861e0cea1fac44507e90a661798298853b0bcc14e426f838609ba10fc1c1043d0cf6187833c86730c3c19c4335861e0cd219bc30f066d0d56188835486af0c441ab43af86260eba211c4430845107e221841e883b110c20e442188861082711c3111c453b961798ee4864300f41904323807e0c8a7bfc1211efb1c3432fc73d0cbd018611f80b101560182338c67103013dee018831a8dfb1ac438986fc8d5f1cf4357405380a606727bcc4ff0a413dde10882ca9eeb157c18d86d30e693dce32d87349ee302c4057802486370c1418d4f6f88d200640f44f6d887618fc2254f3d85ae3d824c5cf3d11ae0a944c54f3d85563cf21d6c31307593dae17a80ab00d53da60d182d702520532734c3bb077239a27b3c0a703393d967ab8f63834a1c540a6866d8d9619b27b0c1b11e9d3d7e2e782cc9acf359c6a7444f8876113a7aec4a709a13d6e27d84f908ed3d66386873b8e7a1cea7abc43b034a112a46ac2ad055e0a9c46a4f55855a0abc3bf4cb3812a05c2481c35b06c232ca1d6c54b0759237e48188de9e9b3d343dd4f538c8617e21d6c0eb0759243616b890c9ea31f2c15587a09e9f10ec31f844b1e060bfa7a6c2d710253d2e18884e708ed0b3e17882ce9327136c0378459041a1c74349c6bd0d25240e15582a51325237e48182a311bd3d2607083ae87fb11141fe4f47809e07aa7a2c4af095618a212ec1bd04b93d0e18980e107593d062e782ce9acf33441db8d669dfb190c77e4f3f86260eb279ec2a311ed3cee3e182ab0f193ce601b80669e6f0a7c08a80669e6b0c3c25283389e6706fc25381e685a30bc41684f3185e2173c1684f2f83660254068424585ea0912796c47f0979330e1208caf8a0e140c23b4ca5995e32941ad8cc29e57275412588a8841f0d747364073837601cc10746d38e0e1b4a378c65901ed196e383865a8397122c0db86f10dda1c9c3a086810e62072c158855e9d7f12c475f4f29835e0284329c70f0e5a194c05f47298c5e170c27685eb0a2e1d1c3a487289e4f02ac0684f258c660bf2226c43b0c7611322ffc095012217fc02980249e47121c26d81bb00de0734106868d0cf53c862e486410c513c7e039820c8d4b1d043524f1d9e3a122c2438e709e3b354c2418d549e3703ac1d84f1980f60d4a78bc13502620d4a78ac445022e0094097819c8d2b1d3c34a4f13887611340a58f118e16199e3a486668b93172c2e4847683d306fc0f44f0b80f60d5275fc1bf1d7d3a066e8835b1b8939566568e631e163952656ccad06ba0d6c65d4cad9d020d846564f0f8b9a10a42fd4f0d8256102a785c35f06b6328a1bcc44701660de2784c07b06ad3c1e65b8e9b06c2397a782c43b03623c042268f038d8e1c4638987109e0306c41804eff8076036c0124efd89f218a20b9c44305e21764314417182e2060c0b94efb8776035407c4ef98902072a197c49f00920cba77bc08108d611a4232821f026e009277ac4ff0a493bce06580989de306dc33d81ca8df31be43a7865c9ddf192c3664eed83fe07220e6c1b700560732775c14301f13ba60db81cc8e471ce43914ee78bc61582772c59f02320a72771c0cb00c53b861dc80d701f13b7e24581cc9dbb069476dc181089619bc3a787089db303e432cc6810b6f1c9c32c45b18b6216dc3144ed7821a160476ac1230b5a3b4e33187130e7d3b4627e852480d713fc122406980d600240344eb58b6a16f4314452986223ad2291c5230c2614a275ac4e7010a0d5206dc0dd01b606721bcc50906f1090e17a82428e43111c284837c8bff05440ac8091033a036c39045fd8bfa183c2ff4721837e0264012815102b23ad2372c44706f11b5e3a086e48c97192c36b4323861a0c8a346c7410d19193e32786f08c9b193439046d98c9a1b62353c30d07ae0c7a344c6890e861a9a1efc7430d110c8e249832286430c34248832086470f7c191423f85ea08fa767c6890e861a3a766c30d06453b2e63b849118fd1a1e3a086869d930c341904ec78e1e3b163968652822f044c08b80249d87045408880249d83028412580be9d7f016c0f54ebd80ba017c0124e2f9c3e0d747164e23826204d41ab4e199c4638bc1b08e189c470d7c1ae8e229d7306fc00c846903d907260db81c88ee73ae43f1824b0ee53aee126825510fd3ae612682550eb93ade0298eb580ae0672759c24d04aa2232758c1b105f9) (q (ReplayFast.packedGroup 6 0xfa47a150a38a7203641ca50a189260f5418e509f863a2cc284ecee92137157c84cc71b0d01425e01c8ec8a12b14cc2af50938d963b1c839509185e60bd4847c04f03c93bc61bf8ef0a11b171438c508b8d5a1afa843c4670672421a844c1c1037e0902843c3a507e9152632284cb0a4115162a485448bd717142f5502b804a3dc48155085805e0712841c0890342053a840c4931f0141fe1218245042a077423b500d814a403283ec64f08b141ee30886210a4140d631890348153029c05480248cab19541805079825241de2e282bea0eb0d1473e5073835e113a838c58d021e0a42837c6850cf141b612c854f04fd3cde79b85ec8e970b6c3a5506b8b8a3d42834cff30d76113a833cec3004a098c14e506584ce0b3a77fc07903823bfa831c1a502563c4272bc2a91cad4186154810b0b060a42798c12905b61714798428d8d5e0a3282fc11907e941762e18f50a0b706ac0914e898b0216a272bc10b2095083e652820f1cae0d84744505981d203940ce5057821a412a4cdc99b136a3fcc49e505587361002829c03900cd41461be8380a09f04040b5504d8016004c033504b8c6e3f960d58fe4a093183c29250478a1202cc1bd4fe9821e3fa2822c12d05813ef635a86c09e631acc16044d58b8e3ef2269c4d308b6135276dcec7017919be0998f308cd306bc0a4cfdd017d047621d810d1db502de09481a10cd2052405b811d0cdd19a6334811d8cbe0472817c509205d0a8611f81950541410e0d28edea083170c2f5503f8246198c358503d806e018a81dc111053140e6375870ea06f06ac81ac44f1e6e17a24edc0a30142276a7a8c6311ea140ce7b88244a0630c4c188841ca05f02cc1224fe98b1a0a3a374cfe90dd140b609c819c8e9704a42e2874b029d40ae1098242a0531acc32882bf020e096414e440982561022813c1d9048208fc3108195053d3e460598f90a04b187c2fd500b85e2402a811c0371dfa0092810cf37089d407e01c831ea03b197c3618300a03704fc1674e819d0236da80cc6fb0e19405e380870a8dab0bfc0a7866b0d8d04c636a831a825f04bc0988ebc9e630844798501581de04827f8c12905b63fc2809c10b024504962278f7d02493f0e31982d91f8536f61ae8dbca023165c314500f868a403627b8364a017174c16785458a8a18a211ac4f704694026326867c9fef04cc7fb500780a2018a802c4e5043d400e2eb82d0a00304a416b814e9fff0b7431982fe9ffb1c3436f83409ff7068476f8fc985b63f227fcc0a1049602f27dfc2110c1e184c168818f1f7d3ca61278f289fef08447facfbf0c360b427f9c1291fe317141604fef8bd63fb638e86c09fd71b843874fe98df60f9a7f3c1af1fcb113c7be81229fc700f418f4fe182523f7e0a786670e163db236ac6850da93f76763844e9fb7171c1a2840a9fb30bf47cfcf9f02453f5e761829e9fab02941b34fd38bb2108a7e8c093011e00927e7c42308420e6c21b4fcd864e16347e5c10f07cd3f2609481a50e16199c044814e9f8f09547a74fc5807602627e1c2ff0caa02f27e0c0ab1f7f0844121474b8bd619b43a54fbd825a102a7ddc21f044d3ee610482269f6f02ac7974fb5809e07a27d9c4a703d13ec608681229f5f13cc1b24fa189620cea382c5c3081519967d085168c0703cc0a6451b8cca1c1228ac51b0c0614527d6c1a31f5718f417f46558caa1b1a7d4c0ab04853e4e0558f929f4f3c0c2274fa5891e13427d1c7270a313e6631f8f989e23053c788844e9f431cbc2274f9f8cc61b1a7cec32706813e6e77e80649f330aac7584f978b860e34204472f8e221cba7cac0ab04223e4e27f82429f231424121423789ee08da7c7c4a71e8d3e3625284d09f1708247bbc087044d3dd6248831c8da3193c3684f558b8610227a8c44f0bd63cde38e870a9e3f1c447c34f138da619da786c6930cf13bf6025804d03393bee00386769df306043064ef189fa0dea776c4891ee934c62e187329a5734ac2448d309dbf18c42274edd8d7218c4388844e9d8313fc12046bb8d761c52661c5e9090617aa2ffc03b0bfd264e2448ef091bf06ec4c948d588763b723a8c2f31e6d1d3e17a8cc28e9b0694789444b8c6e112a3a4c48b1dcd1d1e1788f76841f0d7c10747438b963bf23a0cf551ea11cf646a88de8e73137478f4733887a3c32396c02f1dbd1cae2458ee88e2706dc77c470780623bea371c4811dd9096e0de825a838b06dc0e2420d837608321a5c30906951b2e0d68ec0865b0c1c19641d78372075a0e9c1b903a507560dc81d483a306e40e841c7836e071a12fc1bd04bd0e56185839486630c1c198439186160e421ccc30b07310e4e1858392881710f4205436588820d92339c6cb0ce51b2636586c88d771b2c35d46658d9619920c0c713030119ae389866a8cab1c4c32a46bd8e261b8a331c7130cc51a1635e86848d571af435540078e0e001a379c7070de51c9e396872a8dd71cb437546e18e5a1b8234cc72d0d311bde39e86f68df71cf437d46df8e7a1b7a38ec7490e8d1c063a487008d6b1d2435a47198e9e1c62328c74f0ca11bfe3a786fe8dcf1d3c37346b38e9e1aca356c74f0d591c6e39387328d431ce4350469f8e861a7a38bc7410e2d19263a086488ddb1d04376460d8ea2183238cc74d0c19116638c84588e2f1c5c22c46798e3a) (ReplayFast.packedGroup 6 0x9bc06f81e503de42e459490cf071e2c0c5fd86791591433e58f8c4515ca19e60198713076e04c21c7c2f105e60bd40f6846704de037c00d849708ca07940f790b9071e2c3c55983b700620c6c367864d09761444579438f860a06dc01987130cf61a0c33e864b0da619341ad831b09762dd427483550cf21c5c1b1838f0659432659482f305ea2e2c5c78af5173e00cc02781e503de1c4c0f7849b0cfa193425d851116d1302e17882f305ea302c5f78b8b0a8209bc139801b002a07b42328f89843e0892605cb29067e2c0c5c78c0b180a0d6c1398b7518c73d0c1124ae185e20bcc5f38b1b18c6317c5cd803321721504137827518820034069801b15c20edc77486830cb603e41b08143154a02640658c2c8cb3196459f8be697eb01e410f4b3f98be189c30b852106c22a94616872381960e2232cc2f305ea3e245a38b3f17de2fa4848804f03de2dc45d181ed0a22116c2328467038e19ec33f867d0d4a1c8c32684b90b462fd41d983c307b22f6c561853901b200bc32c82a904b92fd65f4857d0bba432427784db16a52cfe59482f305ea00cc59f8c65180a4244027833f03de07b422d846508ce1c4c341867d0da6193418d90a50766168c2be90c917ea17dc11250c985e20bd410f82ed00f208a25fac61f0c2e0bb42fd4b3f80662d1c594835b16ea3d0c5fa84db21222d342888b57067e07bc59f8ee897eb0d6c5ba81bd0a5614e48644b7580662d1c5948bf521220cfc0f78b74a19319e484fc1ef212119e60198b4716520bcc17a804f03da116c23281c90cfe19f4391864d0cf214445bc836116fa12f453a4679897612e4277833f0b4617746058bfb078615f20dec033060a2d1c0de86790d0a42440f78712968f0bcc17a8497168d3e2659482f305ea2bfc5818b23163e0cfc848804f093607bc57981ed0a22119c25d871f1f120d6c5824f89860a06f47a18af109b61c5c29c8b0f05e60bd41b08b1514ce0f24206807b075e0d5c00a8f4988ca07b27a1c2f105ea3c162738085043d2dd60e4867d16ea193428884ba969703d484b82f505e6116c5a3c04f03d92d0e33d81c6967f402425d4b3b89b61c5a59bc1ed00123b2259ac46506a92cce233826e9663035c2988394965f18fc7824b2d888202940c04857854e215a32cc0d50cb12cae1cb86f30d052ca617982f515df12c402d81ec956b018c535c013013103d607a8b3e8ab71a1477440f581ea2cda1fcc03f07ba0c7a07ac0f5156a065c3118b2916862cbc5988b2b07a60fec1fa90b907f203d455a83d301c23d24535840d16690fe607a8ab5165e2cc45778033091a3ba41e986810e36187c311852b07f22d2c2a680e114d62cd4206842d0bba156c2d1840287f3065c311853f0b760fd41fc4b2b81ea2ad459583cb21912cae5948b430c3e06445958f3506d22cd42118b2c965703d455a8b2916862cbc59884a516762bbc019848d1dd219ec376861f0322004c599842321962cac1da8b4b04ee0892599cb2d166a0da41a94b2b85e20bcc1b48339066a004c00a83e306a60d54202846d072609bc06c8b2a965f12447c44b2d81ea2ad41e986a7085e2cc40b28b46965303d455a8aef0c3e06442408f4316760f4c3538b3100663ba433d86830cfa1a94369864d213e0ed45a5827704ea2cb45978b2b0402036429c825f04ba0ad41538b29214a2ccc8658423085a43362b88402a1970da4294509f95de00cc24084b301ea2ad418d833f166601441038f389e872bbc24080f5156a427c7c48b3100663ba433d864b079603847a18a6b166a10347a483ab08da0f8c1f4835116660d8c862c49b06593d0e07a8ab5067e2ccc7a18467219529ae07a8ab506ba29ac01d90bb82ca041284fc0f5156a0f2c313819908be3d242068b350d4e2cc47a1837d0706032c5a3c35d14d503d65a383b301ea2d2c1dd901f166112f62068f0881eb2cfc25e90bb213e2bbc01790c50d06196c07a81430aee2d1c1d98436a1970cfc59990c187d242ae028833a897b2cb4862867d0c9a2d1c1d980ef15de42ac598848d076e2cec29f90b904f217dc860857d1686168c10090a516660fa479f80150676125c18b84bca15742ac5a350b38766100a84fcb47076603bc59690a916620edc59f8b3b213e42e413c509f84e62cac15782a505562d1c07983b321760bcc86285f70cf619f484f86a50c9a2d0c8658539167642cc2b9831d1662429459990c987d20fea859c2eb12ad2d1e85d8aef005e2cfc86286830d02196c38d80f7168e42cc5a590cd165e17dc86450cda1764314577802f0d06196c07c82d7165a42ec59f90c50d021c6c577802f0d06196c07b8b4721662d2c17882f3054a0f444fa50cb84e62cb459582a504b942ce859855f055e2cb2864d0bb15de00bc59f90c50d06196c07c8143218f0f4421b4b47968e2bba862caef005e2d1c77450c380a23b8a5a3c487168d0f6e1ed831ca1830ecc24783b7167642fe2dd90bd8a7e15f284fc3b3091e16ec2be853f16760edc84f50b38a6642cc59550bb81ae035459d8b2b21730bc417990b781d6152c13750b58922425a859c2f105e614ac298826f01d62cea858c53301aa42b412e86a90d4a196c39890af81ee0abc2af50ad854e0a9407b8f730abd42ae1d9831c8cb303dc32c8712a153124c18e50a7805e03dc32c81c8a14b0cfc24d8f2c9e87))) (q (ReplayFast.packedGroup 6 0x9bc0698eeb15a92dbe01980f5037207c40f98b6f0e592fee019851b03912f9e1db85bb18952ef685c8bbd07660edc1dd8c4b1876123c2a0857d0bee31141ad8c63181d2ef65de854f15d62f2e1758280977b146c5abc03316ae2ee60e486830cb603e45d0c14315d700d455a4ad5801a006c04c451b8a3603d2560cabf158242e413980f503e62b540198aeb076a14c40e4867b0d021a34343871b0abe2aec07a81f301ea088455c8ae5045a136c10682a7170b00040e84b298cf200cc0de90b901ea02d45c281f316522b545308ba115d60ed429881c90d0219fc55d871b0d421584140822115722b941168ba789da095a5d0c27315832b0417b8aba965303d45c281f30cf200cc0e486830d02196c38d8ba1174e2ca25abc0d316ad2ca6594854121912ca6065803501ea073c17882f304de00540338207219216ec85c81970c46123c5dc84a516512ee6313861717712e9e06583bb21722e9c07b80d718412e9e1dd90b9055e157c2988c20974303d401981f303921a0438d867b0dda42e454c80d7076e2e845568531072a157c1f185a308012e861398228970b29f40658ba895032a040e44b6f95022de233cc1bd150a19e45614b3f83e22dc2540c5310772035c33d86830d021bb432d871b072a3b8407b855f0ac2067c3168ed68cf32dc433c8b5304422ef417b8ba28e930ee42988ee68cf303d45b881f1005e42e45ed81c90d021c6c341865b0cf61bb406b82090cf20ee42988ee10ac20e5c0a185dd080a10cc5f0467997de09cc11241bd80ca19642368271037a2a145648224837b03d401981bd0e6e1a140e4851b83e207cc5b641bd84e219642958275217206f454c8aad15020ed43a48aa6837b09c432c846d01be09d412c81c3007619e456481bd0a362cfc5ae451b81ea0bcc17a851b17422dbc116872b854e0abc471451b8b4600ec019847108be119c07a81b90e5619ec346851b045a0bdc39c8bb317622e9c268816500f63af404c451b80762cfc5be41bd8a3606f2564c2f105ea2fd233cd0b904ea037c33c86590a56157c62c803b167d19e601d83b317ce0ecc01d83b5217630ea28dcbcb05ee2e12032d0b901ea07d433c803300ca09d432c852b0e261a0438d851b15912b3e1da855e95932a645568ac914f9146e25986170c4616fc07a81cf040e146a564c3b5152b16942af451b85e601a4065873d1751019633c80f5096642e40e782f105e6146c56a8a61152a0ed4575854104de003400a8065159d2a5601a803301ea07d438986830da60c6c19f8acf21862b2228dc67900660c1407a849d03ea42e40dc87130cf61a0c340865b0da61c6c63283bb06360cfc54a851b18422fec399c0352185146e37680d70a623b8407b8717072a0e5c2af8561033e04341a385c30e66169428d8122952b1bb407a81b915322a5454580d70a62014438b8395072e0f8c1a3833706d22a3a632c0f50966073c17882f318ca2ab42a0826f001a00547714c65806603d40fa87130d06196c63290bf05e20bcc17a8079043e11b41378015001a12cc84f50bfa1720bc41798b5b16ce035c1db854101f209bc0a1800d003602640658b5898cb00cc07a81f518ca1c4a032c0cb040e0192632c0f5093a12cc17882f318ca42fc13750c9819630d285fc015001a427e07a81cf1dc7081c0334c658a56150418280f5037219ec38b84db18c919e607a81f5038e19f43268be90cf203d424e81f509723b8c5f78273177a2e8c17b8b709e2702d40314f0d845a2dc2771c5a5174529be5378f43151d12ee24d84ba98bf013c81e4c2d8a7e3cfa5dcc525099906f65dc8275171103d607a82f305ea06f41028f3298170a9415789fa980b0f645994be7820a059462c4bcd88da087a5e4c48717d12e3e2dd84cc96af035c5ab4b7587a2100a5abc2f105e642e4137854118952d2e13c827d091e17dc85f4b4781aa035c57a90b9161d2cfe0b283d302092cce2dd840289bb13747868072837b2d2c0de8b33090211fc57f4b3397ce123458d41bd969606f407a4b2987ea1002570c0351dc52a9613d81670209264e39b8685038d196617882f301be09ba1ffc3e307fd154e13b8b2289d310341d4438f806613a40e441bd871e06f45f38aff17d22ca45e6849b212207bc5b88ba30a22079e2d281c703cb402425c41bd871e2ca40f28533167e079c5818b29180a0d6c0de8b7509b63d0c5ab41e7967e079c58f8033212207bc5da81c90b4a13a633e864d2149079e59f833f03ce153c31386170c4614845798afb0b7e14442d28a3e83cf427c27441e5871e079c58d8c5f173600cc85c81e5188207bc29883b503921a0438d83610e920d6c5528bc9185a313c60b8035019601ec0b4809883cf0c1459481e716062e3c60281b7006642e40f28bfb03de14c41da81c90cf61a0438d8561168e13ae275871683cf0cfc86490b903ca07bc0f38b1f188a00cc1da8131826207220f3c1e503de42e419f849b060a0bc417982f509d22c3c29883b5009e07b4232846704de006c06f821f15662bc401881bb09b63c4c18d41e585e20bcc17a81e503ce005459944e9806606dc19f849b060a07244c986830cfa1b4c326831b214a12ec2a984e90e2d0e3e32c8ae11816013c86482f305ea07940f681ef092e0e3c57f8be9038e19f432684bb0cf314445b8438f85e20bcc17a81ed08ce) (q (ReplayFast.packedGroup 6 0x82e10b813b0595074e0f881c8837b0f7c33e404581ee019402281bd03a609fc10583d11789082e019848d1dd21a0c32d867b04b6082c1e88ada84171a941d980d501f20f441e18c3b0a720b5c12f41d3837a011407b806504fa123401981d30442082c55e860d1571082e118820b04b70f445cb4231891a2fea105c0d501ea19ec3528231050a082c12e423187a22ec2105c53907860f4461d41d381ea29dc5308a7d01aa0a140f981c90cf61a9412e853907862a620dec04501ee019407a8b8b1586082c07a8b3f01aa00bc21a8bef038a035433d86a504ba14e45ed83c917c1011607b806501ea06f40228b8b150a2b0c110802f01aa2d4c118825b1e1a074a21ac48b0a66072412e86a50cf5096e59f80f483a7096c33d81c908a6114412e868903a5096e34386a509dd08c60328b8b01ea082e1428ba2808b06f407b80650a3629840328a77086a035452f848d00660c1412d8a7d01ea06e417882f305ea0a140f989f51372072415b822d0462082c17582ed0d06001c4a98a07008a068c1a5cfff0ca21afa12dc0d5091a00cc1db83bb15322a7c556853f14fa03d414281f3039219ec34386a50dae097412d845708aa074c0eb820b0082012454583e9066e0ea41b18405081a0d2c547451b81ea073c313861705ea08842ac851b157a2d3c1db8b95172e2e245a58b9f16d207cc5cd85210ced146e2ac85e10b6e18341db83bb0a3631646278c3b091e14fc2dd82ed0af9146e2f0848d0066146c0e4867b0d4a09f41db80f5039e0bcc17a85f70d1608b43488bb3040e0a144bd469187760edc06a80f5091e2d2c5f38bad0afa0a14295825c8d172e045a58b788c1b123401980f51dd22afc5728abb0cf60a140f984db045a1a343438b85041916de2db8adb02d22afc07a849d03ea12340198285039219ec34381d7000618322dbc0f503ea123401980d5039219ec343860d02d203d424e8bb1050a16dc0e9460d81ea07d42468033039219ec352868701ea127425982d50c4e185c290860d0c4e185c259852101ea073c17a8bb516da19de103822d0a222612306c0f5039e0bcc142820704b6074c49a8991056e08b40d1863d0da9178611080f5039e189c30b82f315720edc5ad8b5d16962d445b08b63169a1484103828503e614444c845598442123401980f50c1a2d3c55c80d50ab207d40e486830cb603e40a1867716b115661108b4f01aa123401982d501ea3ba45b1867b0d061a04352865b0e3603e45ae85e10ab22d9a2f0c53304ba097c2b0855f050a0a2c7f985e10b5a1cec35b460d8c1a09f233bc0cb15d5154e06c85528cb312340198ee88c1b156407a82f305ea2e5c5d88285137216de1168b7c8ab305a42fb84368aa714e41cb4459965a183221aca6f079b0d6c55341bd80ca09e207bc06515fe2bec53380f708b206f458783b7076a154c55941bd88b20ecc57a80f5050a073c17982f5079a2c545a58b1b044206f21e6c3b30076058c0e8c0e1020906f60fd8af115e6081c116897a81ef06f457a80f5050a299c17882f301ee2acc0e883cd13ea0abc502843504ee15c457e82d9140d10d657a80f5050a00ec591827b0a66157c0b18731020a1a94069825c879b03dc55983d31629074655980f5050a074406c8b0f078a10d20e8cab314ce2c2406580f5050a299c0e88b0f0a72097435486a50de61cc41cb83cd16460f6421ac2f311f50f3620285610bba2c540b283d30869074607a828505e20bcc17a81d1164614cc12e86a50e6215841e289b9112627d4050824b035a3f0a0e8c2f3079a23ea07bcaf514ce03dc0e88b088a83129486041d194ce03d4142803501aa018c01a80f515e607dc018804100260144581849f03ae1a2c32d81d089df074c22a825c81ef032c584406580ca03dc591827309dd116622c8afc89df2bf457d845985ee2bca0e8c0f902863bca07bc06515fe03dc5788f4309dd03de0328b1f00ca42e458785310a82299c57f83b503a2196455982f105e609bc00680d30036005422c85610abe00c407a874915fa2c540b48afb01322bcc0fb80b5045a15642db82af01ed15663518ba689df2c141ad8b1e88b30ed4298830501ea06e4398871b0d1a1bb41ca839707c6101422c8f09160a29d439c445981ea06e426b846508b20cec24f8b0283a32c7c2368ac915e242e458783b50a6203d426d81d1000a2d1c559827115fa178c2b087310d1a29d410641d188da2b2457884db08be119c85c8b0f076a14c40e88ab304e22bf42f18a8109dd07462368ac915e209ac23890b9161e070c07a8afb15e608b42ac803503a115665648af109b614c4036820d15821a420e8c0f515922bc411681f700620ed4298802500822b0434590ad03a113be18280f503721c9439a867709de156424e850d0b46133458d4ac1876e2a063798397080a0d6c7848b0494eb08b457946798d0e07522a0c06515fe06f62428b1e80cb01942468bc880cb0bc41798065037a19e45948ac114ea15045564a758cf206f40328b291582298485c8a99076e035c019853114ea072454086830d02196c38d90ae94eb03d40f88a74958342e407a8ac116ae31045dc81f117012ee61db80d7177115062a0826f16df003400a806296af2ef42d18b6f0a3642e45f38b56977300cc5dc4b6f806642e417882f307762dbc0e486830d02196c38d855f0a56) (ReplayFast.packedGroup 6 0x16fa300c39d080516be0e081bf18f116ae2d786010b5543be877852289bb137411c5105884606341fa4367814a043c1b35103839e081a880c5c50579408681085eaa1ff0abc7864367864e16341b350fd877e108a87ac40121ea100a87dc10b0c623f9287cce351c4e0cfc70d50f781ae2cea879c3c107e936268798d88a1eb0e6c1ef4d899ac607c46c4473183561cc2879c1ff03f2348a878c04f00c543be27e8382a1db0e0c2914f7f9efe3db2875c2611dc9367e21183bf086d36366cf822d1b191cc681087309ec73d8c22750e984de09f2873ccb90b4a32f2869c95721a62812374cec501710d9e37483669de704dc77982ce94270abc1528a12a1cb042c8614b819702358a871c1b30f251be637c8122a1c30b745fd50df8b4a412a86ec1ab0a25436e1538ee6a1b307641034b7996f239925c0cb811a95435e085828ea1ab18ec22450d3862e03cc67b50d1896a144a867c583055216b2289c63b0a26113a864c6331fb1430e31f8fe49c33039c0ce4c9b815a326a650c63b1fc9326e03b807b0f263f0c1bb4c999c32328464c835b1935415682a8402a17f127c19850bb827e04dc1d750b9879e1a9c1e08d1101ae3a92769c1231da616a2857c22d1b1542b608c829e96872d0c354509f87820c7a845c03303912d0e3438b428cf319e433d41bd9c36422c01981bca13306bc763c44f1d8e02e2845cd7d1c4e1aa624f86a8998f3a34663835d1cdd421e0d1907f85ba3c92228c61b0c2611420a6c179029941e619c80b1047d417e1f18400a093100c20083bf07e940de073827ca05b27e41528910a05704dc75e500f858609f2692c20303ee3492800c6391fb13ffe71b85111c693fe602b81ea9fef237415289909fb306a47ec4ff3879e0c7a7f6c03900c5357e6a98c8106ba357a7f5c04d07e9353e6a78d6c9fb7016c0f44f418c7206a47a04fc797f624a27e1c05907e20cea7d3c5111cc53e8e13984949f4318dc7bdc1ab089d3dce1e78fe29db3002c76c4f41a0c2422c17e4f378c2618842b984c90b7d3cd67ce8f1b9fd6113a53bc2fd14ee1b0a786c1a91de13bce071819c97f73e1c7818bfa9de318fc7d38bfa9dd70dac2944ee39dc6113a773c5830b59353e6a7835b1ab53b8e386858314ed35260288f3498f302ac11f45138e1e1c9c2894c7798f235241af8c7698f30d841ad8c789db7352c1b08c7a9db3004c0314eb19ce23a441ae8cca9d1306cc0b54e77821a3f92728c051067117fe0df85fe839b00ac0e644dd86121372657d08920552a56657907e824b06ac09245598c36412208ec1ab023911f623e8a94828f00ac0a34483890615621c7c47f071d355e318903698cb069c809424f835e093a631c02b0391313e01781c8967f11fc59f4c4b814a403a622c2e51fed31060968fda986306b47fc4c0f835e3f1a225c43b08952f261028bc8970b04545c24c0985b641e2337c2e70cdd1cb60db872c97f718fc7584bf9815a3bc20c1c183031e03425f3c06f09b608325edc40d06ad2f2624785bb1eb92f1625084a30c510a3e2c1828e977b084429b4bb9889e40e41b34bb58c7613b479b90429767006c00680cd02be02625d6c6210c3615347ad4ba788d211842664b9f80b20cda5cdc0150226421a5cac4a906712e2602a819c970b077c14f4b81867e355a5bcce77067e3a820eac49d03a91e4e22380ad03391bf61f286fd1fd11e463c8879308ed2da60d181ad0352214a5b3ce4d06b639425b1c50108ed093e12780a11db63e0a5b0c08308220d5a5adc44320592d660958b5096af06940a64b51834a053a5a7c1a320012d3615382a512552d2e31b8e88968f14cc12e4b3f867e3dea59dc02f1db20722560c44715812cb6596844507f60f445f24b2d87aa2a9a218c16b0bf210c2594c36118112c8e01a80791de52c7e1dc855e963742640e44b158aea0fea098c03302612c3e1e9842e837706ec23d8b3a95bf14c42af4acd959a29ec7bb46e380561b8a566cadf159a2c261e98aa6960b059c2174b03867e2a645fc4af58b464292566cacd06be2ba256fcaf515bd2bf6027806695eb305455383d706ba2f92578c44508012b96397851695b708043894ac3954e11142ba84009583032c1c14abf98622af63128615088e14841c04abb86a22ae622e9096956711141e783fa955b0ecc553c44507f52a7e2df8400953311142238734863b0f3c18e4a8b87820c72540c4450886111c1a98351003611b41d84a7d949a09344f14a7b8886111c04284e706b129de39d85ac94eb3fb42f34a6f849a23ca533c44508861ce2530cf730ac108d6052823494bf113c3978518930b3e8c3624893845a07523a4c4450886034c06b80d5153a29ec2a583b08e730c4c78d473580a20cda398c6310bd914de2ec813f05a1097e29b85c504bd1c967ac844e8de706fc10346d780b63e8236ac2e31e811aa602481d48ab7156c37a46578dda195a2a9c5530de61aa235bc5cd0835051e0a38ed91dd11a8e27383568d230bbc114468b8a22095c1158689844e08a416f821e8cef100c2db86450c5118362168135086d17862168437026a108a2dbc4030b260fea2acc749028e1cd432d8ee0837b06f40e4451b9fe618cc7de82fc89df06dc37a86850e59073637881cc88af186430884518aee17e21efc59f20bd096e22e845b06d20ce4118c01306a9)))) (q (q (ReplayFast.packedGroup 6 0x249e1768228921b08a447cc2d517f5238e27e84b30a3a3b9c1a18e3711c623e41ad900c8ad713f430d892b11a223c448c81a50f4218fc22787090e2a1b9c3648c4b05fa249c16a890d027e085a23ac56b055e11d2300cee3011e44d223ac56b00ba029c27e8b9508ea44f44b984610c0125ce053856b08ea25cc29180cf13fd18063008a0985aa08a2300d0ff2002041c085810d0c0228224ffc22704520b5416f8a2b14b925ce0d48639227a017c259851d098e296c76b8229226a042c16a8f0d141111d602e84fd172a032c29184b3098e25cc20084750c02100c08386390352400409182d50cc644ec39f90db0f560b7440149738196148c26384fd01860324047805d172a017c77982d508023b8c800810b1e1a1fda2b5c05d21f6029c27e805f09e225cc103851d098e391c4fd856b226a0be415282fb13fd27ee15288008ad725cc02e90fb040e0c8406180c9011e391c2638ef305da15ac15289fa9c8f0a943ff456b8c4e186c31286211fa23d6c82c80db193e1534152856b086e434a4b9ce4712e5296e11482d51fb125ce78d913d00be25cc0678523098e44d420049739e363d5c16a82ed05be089c4b98a5d020e067c091865f0d862fec7928a5a9eaf3c6c1144f31a246451a78dc05d09fa2e5402f808f0192032c0618523098e391c77982d508023b8c78688489dc7045c3004e47909643944004217859e085c168420b85be098410542178386085c1338ebc9c5f15a4132827a993f189c31280e31c31029e81b80a714df0bac114497592ea391a52ec6270c4a456c2858f6692eb327c1b08e2092ab04ec81546bb9e621afa289c63d05f9142e040915a814f40dc113822904120b5417682df12ea144c0538639055e38bc467890b126204a42e282c10d763d5a053d03704520bb416a851312ea089c16f915b0102029c00f8f0509c244f430d86211f8e29bc068818514ba4004085895522160a74285850504e612548ae8e32994b40a435f4a5d8c3642d452e840094df189c31280cf033a28ae08390008a2728ac4ba903704520bb416a84f1055e38bc0d8851314dd28ae81b822704520b7c8ad80a71456020478282ed09c20174313861b0c4a184c7ff850b178a42d41bb833b14bb3f3c2198ca4945725d481b822704520b7c8ad8081014e0b543138625019e06740838a2b14af04642004a2b8c6a4004717914d22a606c425a8ee292eb40dc11482df05da0b54113820914ae25d40d890d11e3628ac52e82fb20d1142e8a0850b0956081a78dca57206e089c104822905aa0bb416f90d1036225d48ad8081014e007c782913d00ba3db406881851e3645b412c914a9e3718ec31084b3040a450414f837722aa0c941a0cf1b06813db652b863b229e189c31280cf0702113c0ce870d020e197c7b6811f22a203bc86e820700ae0a4c13e857b0ad6141286ec4f10966456486e827d04b244a42768a2ea1a3295c4ba916122c5417627690d0a06f032c82e808f00ba40dc8b4818d22d645b6310829d21f6081a8b5c1c301ce3af28b4c05f011e032c82e90370c4e030c31280c9033a1bcc1038ec300ad3bce1128ef303823af288fc63905f94176187911ea06f030c064808f0c4e189488b8ba722b2118c75e80db20ba40dc0ce505d82261002779c6270c3618941128ef322b5256616c8958942b13b482e43a18742108a507c4ed1ea1255650a895521c2283a88fc311223e459e056837694ef18e453b43a188420e8421b43a7874e15328b2c2a71201015e02b90faa2c7295c4ba90e114b9458612690e113e145568a682a522a9457e5c29066a29725d4894914aa2bb10dc21983c70845456e270821ea2b3123c88b515789520cd28a7d14f125d455612689b6a2a709344715151849a27828a7c24d11e1453612688e6a29709344e54e2fa29624a2652ce2f1949452e12688eca2930bb42b48f52a28f1004300c62107ea18041898f5aa27b07041134a39a27a28e28a2c961228709344a249d593aa093451f4975929a09344ba51418c4e186c3128613178a445c22e850a941738dc70d835b1c5527fe4fd89bf141627fc81c8a108747186c31084710a9a0e8c012511f88d2447a87dc6270c36189430990faa27f137c1aa4a5794ae09344f4513d849a274289dc61b0c263d4c1e885faa273189c312913780ee01d40ce405580aa0ce287dcf4503d91b5613086d512f3063414e497392f2255c87d8972a26b13ec27e8e510c423d6c5cd8601015206140685133831e0b4a898c62d089d44be15790e0a2470614891501b855e406a896c12b11a944ae026811aa2530694094844d0d760aea300c60107e90a860e081bf03860a82886c621170a3b9408c8b95221a0fd281cc327089e40e47ea501b821a18e416e8fd8829b03cc0d482dd1e4a1b0c363865f0cd60532134c2692035449e84686bea24b0a7414d811503d1448e0ca80d0a243041c1fa414b81de052a88fc46f0a153df67be844ea23b17146ab511b82660b8413082ce9eb306fc0e1829a8b573d642d5414d829a048288cc33907bd445e25084cc96c7153c1de45058a0a2d8a88ac269059d3db60798f6d22273df408f511182661b52887c1d9221d17b601d81048a271134385871d0c7613b428985a50bd9443e132829aa20f184c3109106a21b070c189854b08ed442e132829ca21300d403351078ace) (q (ReplayFast.packedGroup 6 0x3eda44acb4d14210e8609c83a0910b27ec3d0487594ee0a02436c2ef1e1d1c9631b87251695142e313862509c2087c285807d03391f9612a88e8817306bc05c4775834a3b747f845578aae40d2053c885014d02e60448f10814f02e449380a6823b04ac08e422f8092075a053c0a70fca274405387e510da08bc27e87750172366431081a712e60abc1258949138e276416e81290b8a110479286c70d7e0604085902913751f9605c8775014e366431b81b10fca2e1412588c511ca3f2422747e58eea02e40538d990fc921c60448ec68fcb0abc12587e521c2250c16c90fe8fcb253c3f289cc90db092c4f540a78eea08bc27e80a709e21884450887510c6222445d8871113a22b45b482af10da225409485c5088202946528f2490eb22843ba822f09fa029c3108637036221d4429885510b221a442e886d014a1714094843b1c22438243ac87510da43fa43bcf05044d21d645188770fcb0b5c87f4775814e22e443a87e50eea2284821824b1f92272a450c0b91b3121d605388b9045e13f405c8621111a22bc0528d99114223042e28875025218fc16e81b1087628ac708c44f10ae40a43844d9985be08a244bc3d3080508be1178885817229ba117c0b9124e029c48c822f112e029c45e80b904aa23a453581a7055e092c4a589c905ba3c9435f86b31b311aee35c866b02520b6c841422f8172249c0538919112e22fc05381a9117a18e4535886d0d7621cc445889f055e3c947de822e8d77029c45e82af0d7508be09485c509e218846048ff104b208bc772829d110a041c21f85811df11aee05c8a6b0352089c053886d04121aea6cccfb91fe124ae27685ea8d7709347928ebb0d7621aa44bc0a712560b5448c88bd112e327e08582a9200124ae05c8228912f24ac44b4b85849623ca52bce111c2e0d6c70948958c7222b445d8895113a06a4220858305b2423435f911e91331dbc12587e08173029c05c84fd113243b24b9c0a30142276245cc9731171248e01a809890db0b6416e886c8173029c05c88b69163095445848e9849627ba458c24b13bd1ba6458824d110513ee16f82d0889706bc22540b9970a13f449181af09f618dc043844f0e1e3b140d780b90dd2028c05082af11d11ba60d780b90dd2028c05088e89247029c44c84fb1246025c0488c9f14ae0c4c187875707be0abc6cc492391322e1427d80a7036a06c4379808714ae00d45358099003e44e449181071c4e0abc17b88531fc22162713d04b10d243844294d99a0ae1da211cc20904711ba631b844f20961c3c0be86e8970b22640538773170a025c0488c9f8de618848af8a56970b029c48c84fb113206d43108a57170a1bcc3b98ad5006a009489c81070c6e0abc7f24a57840e013c87d49db8e3a1792495c2551255015e64f802480a7189c312805700a607b2496c207006a43c23f2c24b129913ee05384fb125a219a27dc0a7117a13f404381ab09f61f9452b89db12461dd43188ec68eeb092c4f844fb8356029c45e84fb1132021c31087770eea248c4608207006a013c0f68a6b22be228404882d91fc221d2491c61b2292248c7ad4bf5849a21aa5dcc0eb075d2e6e1938e26921b24341124a7785be43a2535c61b0c420b7c4bcc26112f20b3a52ec583054e29da491c2ed08a1245e02490be9133226448b89230801245e0538917117a0abc48c4a5b806a018a48bc8990802245c491c4a1098e13e427e910c922f22642008ee504c2029c45b91410a022fd447c82249133029c49188bd12320abc05388b7123222f404389171131248e20084a1098e13f476c80351ca2018c00c80171dc5226605388bd123222dc72b88979246225a42bc899055e215a44cc867054a226252bc24b0fcd1f9612587e494572fec45c49ff84961e02495c24b1379248e126887c922f18dc7f3817d213122fe447824d117d180612a8600916b248c4534885922e22d444248b7925622da48bc24b122d24ae12a892a922f09544f248b7922e22da45ac24d1169274612588ec92e7092c4f4492d849623c2495c24b13cd248e1268880917b22f4759824b13d922f675988bc9233246412a824d10a92466432824b11dd245e1268888921b01e404c401d801e007404c490993a2092c45248e3801229aa300c24b13a5029e0538475812a29ba0b5c2eb01f605aa10bc61b0c4244120dece1b1afa34f424681bd045a36642948a0a814f029c10b84fd09f213ec300847489770cfc25d4601814e085c27e84f909f6180406780c7042e11842b588e314ae189c312819d058a297223ac4750c0344342004475898e148a10bc0a7042e017487d8207098e147423a84fd172a017c300878911c60b5416f88f5118e04a448482a711fd242631b81b1089e1c2c333814f010e44f479848c7854e231a47ac2a711e9238e114808f0192030c7794789854e1e12300c4fd09e21e7c49589130f4223c448c81b1014a0bec5dc83270c02248a2b5c0cb044d085e05384750ad6186c471878b121e1e2446486370362113c38a86c905fa0b5416b890512aa085a471c0a708ea15ac4718797119a1e64486852309fa245c22081a309e2032c47f85830c7208a449382d505be24b488f91271211243602e84fd00be188428e84c71eb610045cd8fd12269238e05384750ad618dc0d8844f0e1a1c2436f873b0dce238c29180cb1219) (ReplayFast.packedGroup 6 0x3d6c290414786522fa457f84870372089421c804500ca2e2c5a984db16e2051c07a8ba3050a071c33d82770d1a1a945f7820d000a2d1a21cc1b91eed0d9e1b48d4886532dc407a81f115fd06e60dc8a8505ea0bc47828bd106be2fa20dcc087008a2f845ea81651645051e07a822d16a505162dd8fa480e306a40d68862808f13dc1b34007800e2c62021c1b91c7d001e0038447070230aa003d16900862f9419080068087001c22184471e3230541ad8c56800f2a8c0038e1117c9001e00390b516fd001e221844722e22f940038abb1829001e8b88be5000e122c8508c5c800f2a8c8b88be5153230045668aad214231748b7802b03921a0438d86830cb619ec376868d00e20c1c0db8439088e45b40038147214e03e42b0909d0092011c0218bc7033e0514328867103021c2435a86b12262418421a8b991812299c0398c3f16be0e541618329143d45c65518e1186c2315a58dc48b163638428b6c0d701aa45b25bfcabf03fe2dfa8b7c5330a6245b65cc8a67187d45a631286150a41458e06b83b9072f14c41cb46798cf207228b0c1a5206945767c18f031aed06ce17a85070c5105be0d9809502dd3c460d28f10815302a4797515984e63b9209cc13d0271443e01a910e91fb0abc15388fc8de30f445224605a10a00bc06a86f0896f12dc30245d9827e17641675157988e0edc5f55155894a42aa8a9c9af11b6263c1548ed2a2a3123c2be514f82aa041209cc13900493fbe7f782fca29b0dd41bb8621032a0fd28a5c18f08453f4e09f8fd2a29317442ea84769dab02b41bd460585621812368c4890da1182e04183568c0b182c0bb817f0c0a3b528a3c0ad1e5d003e007802102090ea61f483bf081a2f6c23683a8a283014452d513b87ae2b7289cc015020944d601d8ad502091b461da831b0da2449e21e843f0a620e4232bc6571dc1444e0648792a21f01ec012510d80f20092862c441087e4312885c201189d406621e843f01ae0e4a070c0e10049097629c825c83a712340e943e7889a40641f3510585ba303a879c5650ada1412878c2f30b2a18a2351c0850d4543b61bf80ab00d6439602d90e4a1d3131425f84769d6f3adc0f650e589620ce286ec46508ba134284ec48b2139435e29490d306a9371e6ed8dc706be323a2a1c5470a8618a22cbc5970c52151c1fa50d3815e090a868c4a703d5433629e853b0c5142fe07d80ff1ee142b67de82bca133191477a4237814a08da4b9c2dd12e5346e2c8858f08ed0c06180817d0d86197c68d508385aa0a0280ec1ad054a40746324655835a195405f4d7784aa255a68dc1a7024529861578f0091630fcc02c833a8e0f1224383853314c11ba645886e882d705ac6bb820103f6346a45acbc50999180630088b49eff1b5c122850922ad3a2684480251ee2013c1224d7f83e207f46bf4247837e091a684c1ad05fd33f667e8d089a53119c266405588ce01520b5cdb11efe34a2054c187031e0254744816b01fe02a201fc03f063d41a621585fca0cb186c3078520a0af0bb42fe504b8982131c2e4503789961914293502b891a0edc06b90a694bf1294267493d8c76069452f49339266093449e502981ae03546f644a189422e3a49bc2d9126d33f667a833f19f93b5e0428f0520ca00926ecc23d1b7d2e1676b8b849b8737646e1833f1b7140061268986890700a42414d6f891a35ba709c1651c2516662cc910a9fd716648874fe18552435a134c5d904d13f5627b8fd49fbf121c6314fdb8b3e42b27e4c4b11fb53f1e0288fea9aef35dc0f98d2e8ea31d4414f803522453ee61b78b949eff07d46b94f6d9b6636a41b08c869ecf38dc64e83611c353d5e0d591129e63032c2914f1b801a00540334f0f80723fca786c0cb0451210641c8841071a20ca77dc4df06a13b9e6c48ee694ef003c00b806693a701445ca44a994ee094c12489d286e312a41b88e509b7f013c6df4ef387ea063420f4ee79a5a373c0fa8d749dc70bb47a94ae58c762b9486a4ca585da186c3098ca49daf092412989e6934718ec33248d793460abc46b4ec791ba09344694eb392f609344c84e6f84c23d7a723c1ab1efd38fe0248efa9c4f07041124ceb99ce33c41da8cea91a30a04468827a9c4b12047574d6f890a11fc6b74e1d8902121c2468e6e9b7f12ac0f44d599aca0d6c6ac41d1878a0742695cd2b091612346df4e179c2e0eec1db8e3e9c2f38941dc8e1c9c2700ec1e581d09c2314c42b04ca596d217e25dcc1a51fbd2e164d6824d13051f263e4825304921f8a3e4c7c9049a1ef25b4c57921992d5e1ef8400969b0fd41fd4a7792fa09344d044518c36184c2fc84510ad23d6a515c63b14bd28462808f0922cd015e0e1805693f700c41dd8eec93d7152c5dc45f784f217dc13e49d9890a3c724e8cdb71b820cfc6e749bb834a3f824c2c63d130a3eb2463c40321e61002451c8c71145240682c83aa918f0abc4634895854e0abc4804885969a225415788fe8f131e24442497382562d5a4abc63d06011e261578788929f15c414045178c7a145a4a4c29b02351cbe397851491d306a408f48d181be04123c1c2af054e1e0a466c5710b7d230630382c09177084c0478226917306c40d481a311990e7e201839f080122be10882e7044922b604382228813170c20448a392ae0a9446848a184220b7c112489d8702))) (q (q (ReplayFast.packedGroup 6 0xce42328fdb16a21cf417288b91de124060288067006e0a5c0fc8fc9067a26ac39a8fdb0e7a26bc46d898f0c7206a42c1810b1202454a4d5cb8512930dfc29149019fb2153c841433d852e3f24349433385b217aa162d00113650a5e0fc805121ba0cca0fcc051052e032c19e81f9094a297c1b390ab08ba12447868227041e019c8268b51058e0b9c17282c51f9e10ca46fc045028e1d461b0835d183107e60fc833d1d8e3c6c0288067052e3f245c287511fb630023a8c4ad0196031c0678a9900a20cec2328f0d16a2089c17882c5058625222b7c6410b7e15bc1fd44ad895a164c85542c789ca0b1c10f43e786c23a320fccfc903f20f9c59546938d26349446f43e7852e01441b4833908ca41341aa41f99f920a5c37c83e703f11be6028905287cf032c1ae83e703e224021f3cc8503fe31ca19ec051052e3ee41bf86451a92148214bc2970c8a2fbc292429780a20a5c52f845d0667019c8848d9916a10a5e19e914711722e147e48d8906660fdc14b43339d8e3f240288325067626ac256810d0ea23acc37c858d07ce3fda14bcfc900a2362419e80ad221203440c49147170a29dc54c830f07f616dc1998fdb182a26d414b85be982b19046c489b59d8e3acc4da810b054a328219ec0511f92352419e8b851dce3b1c3a88c019d66042c15290c297df13f44e949b5926626d487087511fed26d64c4824d1369293608582a920b5162e108858a948f0bac0b8496992d2291c8708a4c97cb183c2a64be18ae61252120d02f227e0902439c8730496252a37cc58d021a1be47e542418a5209022b6cf0505be3b5a23dce1d1ade354c23d8d508acb15942b6847697a33e9c7304bc7a05e14a24d5c9ab049a260219ec4ad0b260cf25d1c1c100a20c3c01a910c971b0924128888287430e8421941f9971a347c0fc8d50971b07fc0f88d8496572cac0ff81f11b0d2cae6ae81f91a4124060fc8c7e87ff0c3c0df84b107fe3afa46fc6931a3a07e46a1469383fe35fa347c4ff014d1046114807904490ffe2cc8476879307f4098c48d02610e5e0558244860f02b427e837f0dc90b3e7fe844c852f43cc2b68f2083d310344f541cda0b210341df8901177a0fb423681cc83770f245e3406b83760d846d181e91af201ac14b86e31a650a5e03581f90a22127423d8361037637ac1af8de90cf619f4346864b0c9a237c25c8d930b4614a486583631bce012482f833083d301ac23d835f06c206ec6f48deb1bde368c2888d331b461b8c0ff838b1bce126c33e864d0972168c6f085a516ea37ca0e6cb61033901ae0dd836106be37a46f582cf1af237c418384a7010e08140358013010a07a4595824280d7073403541eb89c6103c1ab406b86c206ec6f882cf1af20d7c6f48deb040a37bc18384a7010e07a40f581cb081e10440358147171a033c0ce8297165618a428f8eb509a50e2e1b490e4839b06ec1b082cf009e35e20e5c6a31f220d4a035c36103760d7c6f48def1bd637c403582cf1af2129c6708029171a1014206840f205237b41c1836b0712147c8788de109a22e8c69983b90a620e5c0e581cc860f0db40638382859f0d840dd8df1059e379c024868f17c2364c1af8de91bde1a8c2078deb06d60d8c24f8147171a368c69981f11fbe19ec325833107c63ad420042cf83760d846f5835f1bd20da4347406b86c206ec6f8830700d501fe03f836d06a501ae0dd83611af237ac0a38b8d1bde0d7c6f48be5081e2fbc75a8361037637bc1af8de91af22f94207838b17a237ac347836306d20db46f3849f00920ffc19886dd0d261a1403584d303de3f7c699406b83760d846bc8def06be37a40358da311be364c78282cf05ca0b9c21b468f86c206ec6f5835f1bd214a41c083831b26143405a8da3045a237c347869f04ae07c46994bef8a3a0dac1c04be988ce117c2664be583760d841af8de90d46364c5f0c3610376368c699822d1e450c1e1b081bb060e37c25e8c41102aa10ba595ceeb044d0e2e1b081bb07a637ba183c037009e081403341bb8376407c35383cf19c5096e12d83691d9200240058b35067106ee1af901f0716002c0dd8ec9079e2f446ff41bba03e0f3c80f81bb07aa382a0ddc38b06be37e40428d95060e407c84b84911a6a3824396849b0cf606ec2988b2a97ab0da419c438b9572407c1e7838b203e2cae1e08e028717407c1d9838b01ae3c3c1ea8b2a97a337e412d8df496570d7c6fc8d351c16380c1ab85310e5a10145954bc78a7e2ef620683ae9747123c2488df297330b5c7d6414f82520b6c0a74b51801600d47dd48df845a2f9a15dcfbd05751c0e22290108dd7119c22f84d08b8f0dfc294440b8a8a09ba0bac3450b8e04b4620840b0e0605d437583648b170b7c11145878d6617140948ff105b642342f58cc316a2161c2c588de925f0b7c5de40e1942624ba060c03701c102ee05d8175018119ce0858672971706341674b7f868a102e227901708152dc62e99114925718bc495472f8e5e3e0a5afce1719d52c6658c8cbc96a70bac0b7425d81b20972591c481038d2c6673283611d452bfe26184c908ed2b3630c82ce957711ac23184cc955b12342408e2095470d846b24a85855624ba4a4c9490339287e22d833a8e530b5439446b588ca117426642478382091a2b0c2f30222386421cc59505390ca62488f8c8373) (ReplayFast.packedGroup 6 0x97c3d08631034a113c385866702860c34188831302121d5c4bb80890f0e3f4c3ca84330256052c1f04109834a0c3c084878d12722fe43c0878b0f3a13d482e41098c620694227870b0e3a199c38486ff0dce1acc1888313190a1e547e9878705b6053c7f885eb125608241af879d201a3e4c3c040bd8aa618c412f830d062604243be810107c2109c3ca85c3017a1e3422487090dce1bfc6258c410f0222843c340bd92721e8421d830f06220c4c20083df08921e14384870f0b063b1438c84f106fa026c0c78187015a1d5c0d7817913fe02f20bcc087165504262a98631061e0c4c0d58109089e1c3432f905f10760f7c400810b03560a9409141098356154c3188f7d0aa6097c187831316ae1e240d5863108760ecc181830d061e0c4c2a883e1089e1c34384873b0dfe293409187ab0ea6041c0bc810d0212109c3f987f507ea170c3828f550afe1c641a385350b5216b424c83950aaa41f22a8c0ef0202048408587aa8a6b14d42a885a88aa71e8c0d588510c6e113c386865f061e0c4c20083df149a200a12fc54f04be1e8c42881ab0c6e113c386873b055e18dc18783130b522d2c2c18c0084bf097c1e886310a9e0c4418985df083606c47c3870d0e161c5439d871d0d92154c3dd88430e4b0b7463b45538e4a154c3be472585ba41fc63b82af0f29179618783130f9e0f7c3ed45df8a9e17042d385df05ba1df22efc54f0b82169c31881ab089e1c3439d82dd0f76154e2a982af0b51154e18783130b02160c3d9445989ee116212fc25f0a9e0f4409a80ef0c620bac0b88cb3010e177c3ca87570b8606bc81a844f0e161c3c38e8ec50bca154c0b6818718620b643c08c450f0d177e31881ab089e1c54364870f1d8a1c2c38e870d0e7603bc1758171010e32cc09a85df02da1c940c388430eee31dc61882d90fce311440945df8c6206ac227870b0e3a04d409985df1a3d1c960d582eb02e2021c65989290c620c3c189816d030e0abc88f87250b520b642bf83f510121da46228c310fb5177e0d580ef19660c341888b670aa704cc09a855305b2202a2a9c1270c62113c38486ff0e0a177c099818f061a2dfc1ad8e5f0712242c16c880684bf0f4412f81010aa5181e4ed870a8aa70c3418882b199ee340c1ad8d1284bf153c1d9831307b20ac416a82731a1e338c06c85a70b86154c12f45a7a2c240d40d5877c856333cc318854f061a0c443a58cf71a060ac43be87b50356170c227870b0e3a0d6c2f242b1861e33fc1888d03061a33dc318854f034a113c386870b0e761c741ad85e50c0e170c42185a90b4e0cfc3d682b10f291eb61868cf7026233423a5c31106263f4c16c82dd0f5918be317874a9a8b18fc319884c9a7f1f8412688469a6b1ee45a7880e9a670c3c1888d2587020e24690c0ad06f9347e2f28d1d8b8a170c4054ceb8c7a093428c4ce189e613d4666c82912721f82650c4f51345093e044824e990b0d146984c8190123f4c41a4c778b8618cc2f44c73832618a2567c29b0e811cde246908a8d571224299825d0d561cdc567429b8b2a0a6a62ec43f087a0e6262bc1b7090e13648378ee8987f18c48964c2b994a3ea25c5c26105360a6430c8b8a983324e43f3422f893e08ba60ac3df1075300640183df107905ae349816a85d31e0472b87ce82df0ba4099816e972b15e42fe4b858a9e0a02595c2eb209d2a8e0b28280953332947e04a5f92720e0252cc087029d28b63ca8fd30f0d28a61888313100a3f4c40a49b5861e0c4c085810d13571fe41ef88369337266c425863b109d266e31a8637108d26662768dd0932f3a6c72f897d86b639f23d9c7ab07be1eca35bc31106261ada4bbc089029d25c608083e092bb098413d42238422088a2f5c2db0bd524e6284830f062202cc1be4931861a0c4c70f8e3b076a3912494c18d030a05b2485c30f062213f41be4901899616fa09ac1352061233e30d837c8e4302cc390469f84c210e20dcc45b08ce12fc0dc467789da3a6a28dc4ed13450cf68078280857731dc6af41f983f235a41018d3e83f307fc0fe8e3c804f009c0fc82bb0a36439419e805100d243b44a4910906523d7433b8edb1f0a2a8c640469d98ea35141b08d388cef07f47b3402783f20aec5f780270a4a43b4034402783f20aec28d83ff17de0cf428682f504562a64028806900ce442405a90ed006e00e412b869d0d3e1bb433e802721ca183c4a48f5d091e071446783b30ced233e1f183e90c0633346aa8b311a99180e5518c7a8aaf0b642ab451b83f20aec7b58068882b3ef484343ff8dae40bc39a433d80d219148768ef485770cf40fc8d491f2240bc7c784a52156134c7728263174608a416a892714de0964875820909660c941ff825311720aec45c892914b228a44b882ab0a350aee20a8a2d126225dc09482bb1f31105620a88cf12ba3e642e290ac882b18c422787090e2a1acc3648ff11f32242a1ffc8b907fe26b44cd8f1f0d710ffe1ff82cf127244a44cb43ff91b626644d8893b1fe204a435c866b0c060fdc4d3433d83f201a40558f7f00a20cf475f811921ca3e44033803922123b9410a83ff1f4608a219ed02f172a0912162c629082a0b120fcc1f900d10b162a183ae852f092c4be41f9920207e419e805122120a5c11482d51356252476390ff058926ae028910900ce08a416a8fc90e6a)) (q (ReplayFast.packedGroup 6 0x92c11b42338116165436a869f020e02d418983111fa60c3c1ef8347107e1f8444c884d06961ee41708553020220c41c68516814b028415580a501160c3c188869f032a19ac04582610536073c34f818d020e165436a831306223f4c18783df068e06a43eb8825105e092c1a587b105c20b2c10482330d2e146e2a9865f01de047a1a5c12b0695145e04582610536073c34f818d0596082411986970aa609ec37b80ef16c5029604589390a2d028615581a9054a022c0508939014a028c3f885178f860764130829a814b029415287f9014a0a940d482ab01421d847ca87fd12721fc431e831306223f4c3fa817b089e1c2437f8517068a1c146e2880305ee0b8c72745179f2a297a052c2a503520aac050893902f60c4c1888fd30116165413086d50536076479d87cd0f8a18cc2e18b7f0f8d0286045862d0b2a028436a80a48143026c18783110142028c33587d6814b022c3168595061e0c4c1ef817b01360c447e9851b0a2e1914485865d0cca02943e184cb162a16fa332c08b0c8a1f743de85e509963e1c2df87090aea1bfc7cb87d88cbb1f8404d890b0cc9145e316809b061e0c4428b865d0eba1994335ca6b06f91976316865d0fc2199605288288cbb022c2ca831306223f4c2ef84f10c3620fc69f88470e5225e228dc7eb0ef6029432e882e8a2f18b428d85170fc60294415865d94d6177a28dc08b0b2a026c18783110ee61d747b080a505aa1d9c46789788a2f05ec18983111fa6146c3ee8f870e121bfc3828f870e1e1c9c50a834509da0bdc3eb851709e2177a28dc24d09ea146a316c3110f9e028405287610fe20c1c2ef87fd09e232946a287f9049a199427688028b4f1dec61f85a68b5b165414f45a786220c4c3b58fd30ec916061888313190115fe7b787c104c22b3a2abc5cf05ce3d4a2aac583054e16a20a5c3450295101e40389390fa50f86187831310120f7c3f64303994a1492174ceb11206396c1af8ca882f317140d88556823b328c08e8cb482df13cc27a830312721792045c08b080504761da8cbc811705bc17487770f42022c2c08843023a169c425863f080e20b4051907307c21f9c33781790f75101e0b7884b0c7e1e841748777034e24e43f3844f07c305bc17487771096022c08e85a70b9e0b54794884f0af23d4a08ec16f10960ba40b7840707c20472203c16f05d21ddc051884b023b05bc3d0808b0b02210c18783130c7e2fec3c483df0afe20ec08e87ba85d305bc42582e917f615543a042e982de0ba4427884b080e1f9c7ca85a685d305bc42584070fce1e840d5808b05d2094c3e585551de22a642d3c16f011615fc7a6455582de212c20387e701161e240ec84b5994a0e5a203c16f01161604421830f0c7e112438486e705d209344278bf9189620b2174c08b0c7e112438a86c902de1e840d582ff1e020b543c485790afe09ec1308f4c82f304ac0bc428f810e249a0d1c643194a14820b7c08b20be05bc187831308020f7c0d1828f080e3e843878ec51cae12d43b0838312721b2c17444b58b02395c3fa8fa10e121bfc3738311060e1fc46258c410bca3e543f64407811616040b781a309321e5431b8311060e1e3422487090dce1bfc6258c410f023e543c3428f8116068c187840106220c4c8a6864307be05bc31b905f0b020a3c25984071f421c34384873b0dce433c3fa87f118963bd42f244078c6e1e14224870d0e76436a147c52303470c3c189840107be05bc0458311174e0a3c8a68637089218dc21d858106220c4c38687090cbe169c0d187950aaa1e743c684b509e63a5473f84070e31068e2c08311149a1fd43fe81a30fe1169e3c58e570fdd126600c801100c50a3e0458ca51a65068e7d087090dce41d41a28faf07a239fc0be90df1d0505be82f808b061e0c4c24c883707be1fe43cc82a9034605bc4cd88470afe1ee414786630e7e16b425a8816851f1e640cf830f06260f7c80987f882df06a4188830710520aa40858581107e10f414786ad20c2073c7b587e1014a1944095812d0f72203c215816e851f1afc147880f0b4e15fc3dc45a785ae447a147c5cf0af23b8a0d1c799061e0c4c1ef87f90552042c2c0883f0ede069c0d1865d18c9068e3b781a3087a1ab432885a7051e04b412c9111101d177e18783111a41169e3dc876f0256068c3284581884a1ada2bfc42b061a0c4c2bc89708aab11c4230846f08d20c3c18985810b061e441ef87848aa70b7c13082788aa320bc49c87ea8a6b13dc81c4135861e24e45fc87c8817b109c09a408b817a022c3dc8101109a212c3cc853505d62e1229ac2af0c5a06a424c89b51da5126618783130b02160c4d543e18eee20b40508c18868f10fc21e883484bf1e340868822817b022c05e884c8347028c0508ccc817b022c05e414b86220c4c51640bd85ba18cc0d181430f32212c15782fd0d8e1afc360866b0d661c7405e880f1a6a04267c58ff0817b0c3418883131fa60b7c219883f16ce4102045c30d06220c4c12f8553017a050c084808b1fa610cc1f080ef029644bc421408b8212154c05e8631034a113c385871d0cce1c24359814307660b7487090ff102617140a78c091ed2169c661808b21610c0e18783130fe20f7c4114179834a113c38a843b061e0c4c46a8673021a3054400414b8c620694227870b0cce25ca084c553017a) (ReplayFast.packedGroup 6 0x16ec00f8023061a0044189810d01420ecc5af8aa5126102860458217099620cc039808b042e132c3fe83f71072043c050879c821b022c10b84cb00e61ff400f8259026a20cc1fb8839108e1e747f481ab0d62198c08641358116085c26585b50b76007c186830f06260ecc70b813507ea211c3ce81071c8d04d6189831100e6008c238826f1fa609643fe801f107221042c6810f0df9043600f9012814b007c5974073842e0c3c18983df00e61e7441c810d0143211c00f90c280e7022c187831307be165458a8072803f04d400f80190022018c05080cb0f3206c45048f4e8143029409a808b0b460c34187831313a216ec6e98d2d1b9636dc29880330141085e00c801100cd05be2ca8148826b126410b813505f60be4052801f08e211842378469061e0c4c3bf878d0f32080c15183410f0a0c9c0b74217814a007c11a89390f1a097c3ce80ab05f20bdc238846108de11a4187831106261e64226870d0e121b7c35982b3096608147ce8397047e1e446528217041208443d187951a3a41143c342b385f2007c11a825f0f3a029449c878d0f32113438686fb011611c4230846f08d243643c28fcd0f220fdc2c98149003e1e8c3ce8939113a0e0421b867684bf022c11bc64509963de211ac2fb05f2029400f808b08e211842378469061e0c4c3c0824d0f3a2fe4265878d040e3ae41ef87910a6a1e620b7c3df0f21029600f878a80e71914480401f8932022c15280730032004403380a5040e007c0b790d90ffa08ce3228f7882df06a4045801908d20c3c18981ed07be16542b78d45046a16fc30986450bbe207c41c882b0fc614d4423401f8a1a0294008801900ce12641528073003e11bc186830f046a05bc11988170ff2436410f8d3f0ad62742119c073011606a400f846f061e0c4c11983df0b2a43642b7821f046e08e616a8224846f3d3c12687d30fd617147a785111ea108ce03982a5046a18f40d48471004609bc3f6827b05aa0bb411988030a22408211ac08b061e0c4c2a78b690aea0fec1f183df07c21fe440182d9223905be31e850d0022006403381a9046a05bc3f790d9089e1f5438784f50e4e33aa0b7c43b0622113c38687090cbe1b7c37d8343046e08e42388023061e0c4c299852f0a5a14c4702871904de13c4279816f07be177c12f83e4846f0c4411b8d631aba032c1ae8c7e846f0c44019823704733a8474780cb06ba332211bc08b0b460c341878313213a0ecc73483fb0b6e448408f42358116168c186830f06261fe41ef90d907f634fc1d98dd71a5e36ec6ee853100664272052c0110032019c24c808b03520a94039847100460c3c18984b3099608142dd82350c7a029411b827b050209bc07783df0b5a041c08f86610cbe1b84393870d0472113c6708518846f02940d482d505da0bac11b83e1101e0b3c7a78327049a101a11bc2d50c7a06a42388023046e09bc3fc87ab04fa04a40778f62846f0b5404581a9061e0c4c1ef829b04b208dc426883d059e3d84193824d0aa108de31e81a9046e1ae435987110d7e0bfc35e82398352113c41b8d3f12723e744144237a202302410487b918f23d8412687a8814b18f40d4808b061e0c4c40287ef102e0f7c14d85ad089e029412c81070e1a1c2432f86b311d203bc14082d505da0afc2e28820846b0c3c189881f0ffa0f7c41c8847003e11bc31f8235043e24e479a882a846b0c3c1888c790fc614d4415856b22cd08ce03982a503521fb43fc880305b23d3a0a4c641119904b6696838f1b6d02f624f80d7008502960968129102a1ebc05e83fa81430ed484e4073854a0aac05080a50f7e01cc3b081490f9e1fe431f90928293022c49c81490ffa13fc1c1903682931d840d4863d04aa05243fc4073854a02943fc82a5014a0c4c1888fd30fea08cc3f882ab056602840398f950ffa13cc0d4844d0e121b9c1a2836480e71efc045801908d207b43e780730ffa132c103407384661fc40d487f9049a113438486950dce08dc11a8fd5201a08bc767807284670c4449c83070bbe1f3c3fe84f1194a1fe41268803025713b457240a5814a022c2ca80a106260c447e9830f0d3e1b54083818d030a06540958d4514d60df43b3838d104a20a489687b082570aac05080a50466022c130829b03b2165436a830f06260f7c0d483111fa60acc6a2812b0fba20fc2c08535145104ae0458261053607640e7869f031a041c2ca86d5056604ac3ae876f09ee169c7c3875b0e120b8434a8239059504ae04585950daa3514130829b03b2073c34f8185031a041c18983111fa60c3c1ef834703520acc1a588370fc21d5442684f70b860e343dc812b05ba1944338867508b21d1438086990b0a162466184dd1a610e3618983111fa60b8404a8b53209e10b21a5c08b0b2a1b546a2844901161a7c08381a90a361c32119c08b04c21a7c0c681070b2a1b5418983111fa60acc2bf87c50f9a18cc11987c6814b022c2ca80a10556029434f82610daa041c0c6829b03b21f343e3863306260c447e987c5046744b43d282e10e8d02960528313061e0f7c045859501420a9413086d50536073c11985e5107a0d2c319869b0e2241cc41b42338116098414d81cf0d3e041c2ca86d503520c4c1888fd31a8a08cc839870d0e121bdc34a834b0fba44b43d482e10aa609ec07781010a9e1f641c683bc8697))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec7fa45b1831e3c5c711850106f5169e298857e8b2f0064367864d1e5a1154776458582a2010a2b6c081008515861aa835309c6107a29ec23d22b514ee2be85610a7614f428e851f00d91586694857c800f001c2b6410f800e043a162c007058915160038eb48817001c20541cd800e07320d9c0070365150e003856089af001c2cb4485800e22d2241c007226d111e0038542888b001c8664443800e3ada1fec0071f350f9600390f087c3001c5e243c9800e15121c6c00707c90e1e003905886a3001c1f04305800e402a0cec0071df9066e00387428327001c7a2418b800e0e3206dc007070d02f600385b080df001c06d406d800e18a2021c19d000f001c0c58193157e2af45814007890611140c5800700862b4c1fe803118720eec55383bf184a14c420085a3213a2c32021c44703160c14312819b08862b0424183fd0b0a0f240218c1d15562ba46348a7b005a12245b2824315020d4403784cf1892135c5a485310179010e0c58ac109060ff42c283c906c2062c24283050c4a066c2218447156229943a48a93006229ec539824315020d4c26d84cf153a01b4536853100850f260c5835b1582062c1ae8aaa83272bc456185a30316001c22283fb07660f4c1df819315a62b645768ac10a6229940168eec8327062c18a80310b6627ec2988baf03260f242d345b383160c545dd819307922c9a2c2c18b088e35245608b29151914ce32586cd167d133e02782051f65062e0c58ab3000d062e59680070c3a110c2238bd91582120c1c0818b05d6170a241cb09000d10c6233845f099d064e2228443170e16cc29985310b09062e003818b079e0efc2418bf28317001c30e86150316064c221843089072f045638a8917da120c5ef45c39dc610ca2d9cb731dda2e1a1fec00707a20ff22d4c4651f69169e29885331626299c57c45858b0a2daa2c6c95912c9162619f813087fb16ec1fe45858e722dea2c1c6311fcd16062b98567068502a617580a88aff035c1db83948adf15d413e456d80b22e222b2c35709c617ea22bc2ed17290b8e171821908ae0d0a2a8c0970122045a29ac48b0402264c23e40a5898a029427b81408a5f17342fc452d8c42184c2df417185de05c2008c0110ad9146e0088564837300440dc4519802240ca060c0110181145e0088afe8a0b004488744f78022452209cc011027113760088e888957004482544a18022346a24cc011217d11de0088fd680af004402b445180221142238c01112a904be008812e88df00448af4469802245aa230c0110a0911660088bac88930044657442380222a52203c01120cd0f960088efe87c3004481143bd80223f421d1c0111eb50e5e008874e871b00442ff438780223c821b2c0111e290d2e00885c8868f004476141178022045a1a2c0111d79009600880248687004423b43338a52072c77d90d2864f08f411343138a664272188c1c3037e0a6a187c19118e50c360d2906a85f318cc17c42ff8c660cca17dc1b122b9074e01981d285c3123c2504289873a0a22169c481221501c60d88070857f06b46bb42b985c639ba15bc0110456026c7b842b388e60e8a150c6310e610a2e5088ed48513119c88c40538956014a143c2a51e81091e05686e482433e8415481210e1908e63c187ff054a0a9c3cf409b85c206fc0e08c7901360b8412382fb070d026e14582e10472070c0df81c10b5e4224760823f0c4213c430d87710136063c15082d30c7606c43b1875f08760acc14482ed0ef20a1c1758758850f17140d8843b0252410c3848bfb0d66194414382be8513070c0df81c11bca366c1448d8084730a2c0d782e1047209547a782e105160adc11c8255038607046d282b51b2108e60e082fb0472422431082a10ff62fec152879a856f0b8414582b7038606fc0e090891d8208fc30d913310210ade0d7825505663d3a145c2e1048e209c17d884509e611040e181bf038216bc844823f0eda188430d809b031e0a8416987f7101a070c0df81c104aa18f40d68da51b2235d4144c2b705720a241458ef885f706fc0e08ec085f30b6468442478166142412342e19c4e1f7c17082ed0fd10b8617087a705be1f4489e808704bf2d3c336825e803b0b8400e913c85c30bac71342b385aa389a12fc1a50e2a3b7a11ac1c303820b8c7af4077802202b417981190b3e0a743c9916b00ee0342119c19f1dba302210bcbc718f102a600880a88243160c085865f0d5e1cec0908fe10b5203bc836414b8a1244fa09ac4a7040a3d1a092c3e90dad043e2d985b90c51043603d8fc4814b00442e985d721d1010e24f804281430694438408b884610742e68436804704642cf9048803f322c6da83611b91004604580230142143469f8939014a007c18683810022043470d40a58116205a050c0230116007c3cc81a9136a3e7c4ab408b8932007c0528bfb05aa0284087893901161e32087c2d50046093418783110fae3c348b340a1803e2fec16a80a50142022e011863b003e022c18783131fca049408380ef050216cc2ba8b4c8143008c126878106c6008c28683811f6e007c188877d05ae052c71540738a62426c845401989120c6a008c08b07ee20dc00f801900220c3c188806322ce2e6c4144023842e008c04580730142081c1198eb8821b0c5c41840a180e61ff400f879d0216430c42340238116) (q (ReplayFast.packedGroup 6 0x156472890b50d3e1b3406780c70a521b841fa8623008604bc09c87308dc3063489e8a6f0cee083a366d12309091a7e2008403073e0e741a2821b84360d0a2acc4010806089c114913d040a3dac26384c1060e2fe41bf8f4b1e0a02141f883ef07d215640c182c3068a15341ec86e080273cc4291907b0d3e005c3798675019e031c0098f93042643b438c40138a46031c067801700be0174832869f129229bc1038229044e004c0f682df0a52119477b821f00861b347e787318866083a38cc785080116266a08e1f1c5216247204675802e13e626586f30cc911661528a00882727dc152890e85930bb433a4017802e0c0c493801788260b247b5876921a200542538f9304423e5400b86eb09a209bc247827a8593005c39e8017082602543b48459059213e41bf832121ba3c2c52b87910e52387c721835b1c5913e600b84130802100c30e91091f8e0efc719445988260b2416a8769002e025425988b917f6263c52e89ae85931da479984f90825011e0738042802f104c04a87690c8a12fc262801705ea13fc7b5876b0a4a43447fc87310e31005e32284130ed21314049808f0192032c06185250c4e005c71385bb08b201340ce82250592142a00bc7690b76005c2098769098a3ccc32280470196149404780930192030c31385bb09f20b5404a808708b20674093876d1772173646182a5126913e606585de808f104c04786450196149427c86270ed2030c06484c5012616ec0238e27044a116410f819d05930b2413d404788260b5432285cd01961da479980950bbe2fec023476b842a3e4a209c4130451171e3b588d88827171c209873c83ef03d40f981f715e50a8e15582a311f5104e32285cd0ed2131425f90b5227a04d47b582270a52083c72a851d0b6a104c3ca816711bd171e3b490b50b8e089a2f2c5e501e91e56036904d058d171e7b385c719311da679887970e7a25243ca908f0ed23d1c7c9821521ae116c84b8c988f2b25247b587948f33413478d8067080206747e3905502811e561138529209a1a2455c8c988f231e543c847979e6244f433246df8dbe238200bc01703863ce413e414d8eda05323cac2dd05ae26723c8c937127d1e3609b83bc84cf099c16547898f2e1fdc64f8848808f05341fb8047133d05364d888db134e053449d44138cee104c187465d8c663fba20aca3d12be10543c440138026119422e8b3680271a2400580130cba3b223c5c63314ea3c923c4c95f1fe2285a398c0a50e611d2e043874b0d3d104e209843288b3189c22c475b8eb63c123c3cbfb0b1b163416e82d714391e1602f8345022e0e1c1fa430381960c0a303cd9f086515263188607089d146e0ec8f6a8337132c37986430d3e41ec0dc85490336146a3c1d0e5094a3f6c19a4781899e3f6c8aa43a384ca0e8a3b3c0cf018e010a0bdc17b00d90c3632281b885b70b6c18645e596da07c457d408381060d4a2efc5e50bbe1d9a2edd0f50bb51d963b2820e8eff042c864477d81f603fc012477b8802167c4634779806e3c6c0824777881e10b20c9c0f503251dce1848c568ee30aac15689128c1704e4305476f83ca1c4a3b6c8db054a263a3b5c2a51319011e4c789831352011c4d2476989fe36fa22cc057004a0e1c22c47679a5a35d40f98dae8ecb008c200476388b6119c2be4359810604e41ac47619cea398c19f8e9e8947045c1a384a28ebf0d5472a4311862219923aecb2f133d199632281b920f614842df84f90b0116862498ec8800f001c33280428947128c2d0475b96e23d2a3accc0b12260a9c47b43038c860c0a3abc2051e611d5606480c300de0d123a9c489091a27646b8474f80f60df23a5c32100891d2615389b68e8f0304022838681fb03f4012456f82320a4c2b783fa8e8711c408b80428e83190c29046cd80261b3239fcaef1dca1b5a223c4471e7d1ce608b84008beb001c19d45f18be217d2398c0cd018a010a2cdc0130b351ca621b8433077e3f4a38cc4ff0456026c17a8645094201b2381c2a721c11b7e15289948ce31b7c756459b801219c20bdc7030b360d0a050c17b01411c162eb83428e033a8c2d28e9e8beb17d403646fd82c206d237dc91d054a280a210c13908411bde271806c8dcf3d5c7bd46e1873e03b236fc3bb1cd91b3e69c8d43067e34ea366c01b02351b2e037827c8d7b3b9420044ab895617ea35bcfdb08011ab64df82a511e11a7e30b86270a411a6e8738c9c8d3314a472a46978cea18640a445498a5a152234ace270c8611442904677886610dc27b90fc8117022c2174443839e03d40218347088519d62b886738c8217e2338c01509b919be0c7816d830e05b2336c6190c1e16fa335c15f02ae010a13fc445079209fa332c3f1066d198601c90068cbb116c0f64651a15e3742316c62d20c6228a316c8fd146d18a644882a71151189630e829e8313329406d40d183120664068441b89ee106a30ac01d068e0a7c30a861d8c22188429246158c2a013403140e19426459407046158b5a0a7c25184cc890b0fdc1fa86110c3218843118525090917fe15389f688d3070c234834501c6010a2f2cd3d1b5e07c46be45df83ee07f469145d59102092443c40a5802a005c00984bf0149105e20b830e827704ec09b80248b9b0dfc76845c9822203b22e1cfa11e0629822d9c34d0baa452c1be421d843a) (ReplayFast.packedGroup 6 0x21d4295909c82930fdc2c982a302920c5c3068e5e855b01a40339109009a01440658013006a2bf42d68693131614620b5c16300d2019c884804d00a2032c009803515fa3c6c0b584310b7616b443a416b93a216b40b5898b0eb9058e0b1832f00ce00d457e80690026134c884804d00a2032c3bd873d1ffe0ab2197c16300c301a403380950026134c88480510192032c01a8afd08023f6c39e90f9095211dc03086210f31058e03480672212013402880cb02c61dec39e8dae82c7019c884805100d2004c26980cb13a20cec01a8afd0802100c1f183b31b5236c46b98dab19b614cc197406180ce00d41088060801f389c0b1800e854716b4151437785e6011c81d4375805e1dca181c065008d038e012804781c6011a156cee708450a4e5ed846d1779099616e8f60849307e41ab42179b72376c1b08c8e803f0e8c00f42038c06352a0fcc4df0ded078e20683aa8367080c0fe8d62832b0c0c69e414d86ee0dd48238187032a142a09ad02f0d11019e09a803900ce013484b845d209a428437c90b50d12166c31086130b7e231a09ac417004e413403483110a0201a41888135042e40bc1c08e54826b06cc20b8f1b00d22bf419380371f8229bc493822905aa078c7a3813508ce164443a85750a9e009c0348fa90aaa082417a8f1b06220e0445c87210b72043c16285c104920a8c0fc814d206a1b7a124c02712ea12fc36781ff0761078e5378069082e0c9c7e08fa9004e155457e803705ea06cc78d904d14ee0c440f1829304ca1d9c0a082f50702106439041b3882e4134188822714de249c11482df03661a241248f0508ca326415d8fb50e7a0ab40fe8fdb09b906ce1138311082e009c2aa81b3205e0e020d9c417004e089c11482df0412249c537831109a63c6c8268a7715fa00dc2b7873d1e8e25d464c845b08ce12bc43a857d0c8e12fc1d981b30d9e07ac0ff85888adf089c11484d304ca45642004265892a09f413283288a031a2411384e709c2167c72a44dd849a261c46989812036262220cc4190a89105e82683410746007c2cc8f6d0b5201a40678f1b044e29bc49382291dd614a435184e71e860b7c344859b0482137479c84170a8a04d420c856f0f25105e78d8be10a02262c20b912b07ee10dc6e1450194ee15bc28045a986820e8c7b68227003e1cf435190cb21e9167e06390508b330da459a8e508ab3089c2aad0470d310f961f28ff68a37090422843a3874636f464843a386b60e8a124c24904a624ca1d1c35f191107e60fe8203074607e228ccfff21f22682137cbcd04dd105e78d904d00d242440278ebf1e8e37643b38f3908ce16440a088750b7215d420b8b4c8a0316b42cc83290b522d42194c2150651133e176869685270a4c0f1827c8847108c4d943479dca07a41ef42ad855a0d1c46e42ad855a2a120f1c21503c6160225fc787082911de8268f1b09ba12a2228c6a30bb23c12211c991135a395c46e44078c36153423041738c8e05ca1f2c24d12f60a9446943b197f6263c4d8877f11b50a8e15185c68747334c1db8d50873f256c16c896c872f119c1d8437f88c20dea1a3c2af13650cee3b888d6849324cc124894a8653078c1a14311802601a2183c6390aa90b1e8448518853b0eec383421d8326108a10dc193072d07de0fb85e4837314042d940af815e08720c9c5af0039061620683c708ba0d5c00d845f075d04660e7819282233d6420340e79c4e1142008c4e70c160042062cb8d10f6092c4bf40a584a2175202dc3d30ef1004e02d80130622029202dc0a50026165402d80e70126023c06240e7802606e40528645022206140c680e70a3a0f9408c82f3227a41341a8822704520b1c2b78f6a83730294009805b0871039e05280130b2a016c08c84bf21324492066c51d0a3e0c3a062c29d1eb20d1a052c0130d7a016e00982f30386016c2ca821b03720254049808f018a03341a3804301ce0ef418886450a3a029403641b98436016c009859505e60c4432281c303721474262806d07920d0c27282268437016c32281c30026148c29284c50745016e10d811917f2004c4a4837f0c3a0c1c7e48f910426016c0e1833b043604645fc894906fe0ca40138341991a36dc1b08dd08677024c2034307894a0a7c7ed81150675086e1838013011e070c049834705e6032c10d8624860f046400982f3060e0d0428e87830a3e437437582610d6e0a5403689270bb50b0e11382c304510d06183811900260bcc78d904d04c20d0414990e50ece29bc87a81408683004c08c907b04c2099482681c31ed60a7c23b8fdb16a22e7c01c846508ba089c7a58764860f004c891861d0a460a7c85a8d49099e3e4c29487648437070c06480c3009e086c021430383fe38d2144c401073e0f7a08cc0130232024c04780cb0eae187411ccf5908ed086e07383bc823344f400b805f00ba44f4009851b044e08a416f8f05060e10042018fdb0b3e04648ac8289099e0784872846f118e125410d401789961992009c0130606249c009c6750026389c11c82d50f1223e47134013802e004c1028f6b0ab2030c06480cb0cea100c20080951172024c0478087098e12cc08b8345073e12141928bef1a921494183862b0c2e1d0c5ad8f05044a0b5434f8885068218b234fc4331c65156600b8013098e130433a805d00be44f411384030802))) (q (ReplayFast.packedGroup 6 0x841358ed522aa045c256824703f204bc07d80ec83f303f42de805b00ba02b4064801b0042021c29b85a303f2187c0a380450a9a145c1a68b0f0b6107e602d805d0192008402f804303f2182a135c62100ae101a068c05b01fa132402e805f053e006c01085bb01a21184167826b05650b3e01084610c420fec1d2826b080d034602d80fd01a20a7c010801b048e0b3c23685450ba20d5a167c0d1048e145c2718544853f44f402d8345044e021472a41bd8a8e0a942aa41738b760fdc082887481fb06f402d8205002603f41c0902f019e031c0658abb17d2017402f8f0d044e0b3c14f836b010a1a8c7a1802516b6128c0b9429f9a42029c14f42cf81fa032c0de90b506ce326214fcdb3190e0d7c6d641bd80b6081400980fd070240bc06590b50d6a12cc11381bd053e0c943c08a6f059d0a7e8178d21003f029c00f41bd810a1a2207ed0b500b608140f780fd053e35240de8dae853f03f485a801315761ad402d820500ba017c81780ad053e45546d780a7048e182c7b38e33010e0ef408984e522250a7e1bd80a71b5d03f602d820500be12cc07e902f015a451c1bb916706f6188427880a7074208e414f807b22450e86009888501c224f4451437781fa451c02d8205205e12cc1928781059f004c45c8759110a0b3c07040fda16a004c55d86b500b6081402e8d4901fa153c1bb8699018603241de8221159215f21bbc01300b601741138225010e030c06483bd012a0b541bb88a3110a038416f82ed13762ed451790ff11e903f602d805d03de179411380c301923c2c11383bd011e025411282ed0bbe10dc1d080fd0c3e16b22f2c69900b6017406180c9077a0884564804704f5177e6a78e5f0e6e19ec343897d1cea36746c586510d5115f6037857c8bb712945ea431986320e02299c5bb0a6501661f880588bb3092c4eb45d780a240f22eac8e70496216a2e6c6370241171e16e88aa827b186c21987290c0e04f48ad45c18c222f922dfca1f1d91016602c811a8b73280c5258c9f123902be0578024893b144412b41739e0a1a8c173817283af12740eb437f88ba0dfa2d9cd591a9516c607a8bb1172e30ec62c82850d5516be2e786728b5b011c13e45a999d2386c1db8e30861f17cc2f7830e8b3f290c15389fc8b371d4c78e4593a20e3cdc23045918b76134a1fac17b07e9162635182268b0f088413c457d808e09e22b7c617204915b66938d23045a34b22b2c699044d158e7a18226866f0cdc1af8e588343067c0d0421984320892096cdcf025a37020d9c1d9205d06562b181b30329158e6e78d2d040236ba050c0a1017113ee21981390ced049e47184fa81bb037409343438bae0d0a186c46b0619157600e80131089155600e80130ff5151e00e80130f3514ee31885868a6f00843a34443837e110a299c48f0a750b8e03d8564846b08d4171439f83560e7a295c1d91fb505ee308817a8a37215c04488a28957066431386e4805312ac014802f18f512ae667802b18d911260ed84aa82b7076c224415382b6054c0ce450b8a160df2229c2dd2286114a28cc213056d140604d824d103513ee00e8ad50a09139644b804489c3009c4e9902f014d137e02a8aee89bb1f9445f40559f220154872845b20f105b6682835d18e10536782814c82ab0dec2d8816c81ff03fc08b8154897f2f1c78244af8c12268a15bc2b7047d12ae11e844884a7290412689d684a3247412a885e8437086c1288253114d0f9e0aa83e68317073c07a818a843721e412a89a080ab3e44872821b00aa08fa23bc1cf01e9117e0988d2c88a7290416e896087c32d841f0415582ba05540214431828e30d41da8c20859b351c0988e4c859714dc4f582cd0596151c85d43e7801244e205dc08901750cee0168c7a82f71864310862302f50cde1ae83e6860b17fc51d42a3860a0cec1514335869617e2073c64301ce149203ec07d0ad90a8e18282a284630cd419b84650461108e65a83b718d9106e009801d095510661528a04858b0fac16244178c8a004c1f2d0ef0a410f861b6804287b70b7c43b407580ea1d3a090c1ab02410ec6042851a875705947e243a387a610da0d0c1a110c50e7e0d781a510a50a5e1e983d10501029605282968687086427d433b84320d0a14bc29710f1062e07d818a865f0404140416b838205ac2c0431980260e0a179c4a50be90ab61f083428283106c0a042a3a0060d0a0b5c4e109ca02f20b1c06f0bd9040e2b184530ab903f608180fc8293124c1ed412787a6453a041c4ed0bd5019e1cf82dd05ae2892030c1390105016e03380690196016c17982f5002601840fb83e517510186033806901962ddc02dc14900ce01a40649109033a05443bc83d70292019c03480c9221206740a88779009a00d407781270196004c57e808700c2168c2ba85ad00b6177c0b1876d1fee18ec3a685cc82c70ecc69e8e1b1c720c641e2909d0a6238c202dc067006a2bf4884804d0b5a01a40a480c9033a0544065898b00b638ca030c06100ce44240348149019206740a880cb00b637320a4c06702c60524884804d006a2bf478d85ad1f02420422f88748293058c03380692212013401a8afd1e3605242dd85ad002610c443a414982d601a403381630b460324884819d009a0144065803515fa3c6c1568b810b5a43e467e802f02920fec1d9857516f2) (q (ReplayFast.packedGroup 6 0x21ba08ac115012202e41258611014a242400e82eb14de104404b846f0c522fea08ac6010122190c05c824b1156183c4848f2b0c720b5416e82d910de226c88d8121112102e630080910c86183c4848f2b0c7222044eb80b905aa045416e89c3128a446c09089b68173024430880a512123cac00e80b9128a0bac5378411012e11bc3a48bfa8173024430786110172270c16f813312f226da099c9090c02024432189d70e063caa05cc90911023cac31c81290171024605289091e5618e4300868f003a0a6c1258133128a14840d189d70122270c09482d70171068e14d824b026625144848f2b02f30b7414f413385d60a6c1258601014a1a3c00e852102f2270c099821882f3242414d824b0c02068c4eb80a50d1e1484537832105d63cac0f7811502f2273c14b82cc8537180414d889b05460b3c0d188aa859f242479582d9053d0a8e14d889b121206c4795863910de04a416b82a311560ace82182ad8eea1c2c104866714b2089a151c927010e3c4214dc601014a1a3c00e82df053621bc15180910d290a8e4848f2b0b8e0a7e87f85d485370b7c30080a50d1e007409985210433131c26082a28123131c17882e70aae106c10c8090824304842ea426f803a005a0d1c043034508c614b88d083a709f419e90b680ff12f4206846d00fe0ebc5d98386809334340e98cfb1a3201241b0872318e108b61b48e50841b0da418c404983a6012467d41d380720832024c013062a0124680805103a6296c63841d386c23462024ccd519f6012468b850d19be05b6019848103fe1c4c80484ba8093343402490b519f50126010816b03de081466a8cdf19ae33c40e9867b0d0e2dbc76c816d1a02012424f86a9045e224c1158283050a3364000833d04dd05b6010805106ce296c0b6420d9fe634520ccc1990c4e0df20fbca5b15d6012c026866a822b0b642ec40f7822a0a6207ac2a5140d01961e99134800b00140b2829b05da0e8a002cb7d0536021c35380f7044203d4353814703a619ec346803303ee021c032823118b22e5c5ae822d18a6136c5d8820d050a001421a429b84621a9c043806504f508c602d8c05046109b61ec840284d700ec0828b6f0042058a118d10301e9087e7a4821e83f300840fc876682c70324061816303f311dc09641f194b6013c09641eb87fe411a071c1c31e86021407141d58a622c7a073c0e70d2d06f62478b8e800338046d381f91af634dc0f88e0f090e000433d81d3189e37cc3538ce4800306f46fd81eb1a6e383c24381f91af607c434686870dda1aa46fb825b21960da46f98d970066136c5f3820d192e00040028f190cf21014118845507c60e641f48e06837b07ac69b8e0f03f235ec0f881bd192e0d6c6f98321007a3834135867b0cfe1a1c35081d5093a0104789426b9c1e0d6c6f98e0b1a6e121c0fc8d7b03e2313c1fc8ce483d7383c0f5806b192d07ae0fc8d7b045a365c0f58dfb04420ec20f5ce0f06b607ac6f941d1806e07420fcce0f009e38040358ae1192d07ae7b98e0a837b0d7c7074173840a016a0b8c6d71dca137a0b5c02100d1057e20686a282af123c2dd83d1012245420aac157085605520abc2ef172a055602184cf0805010e02182ef16d2039c834840281cf389c32084c309920cd205ec5ab1f4102ce0aa8f0a8087010c2c8869105de2a8c2fe40918be617bc22282ac8087004c021838305de039a021c2ef045205ac0b8842b1eea13f41778087008a010c7a980bd0805010e0b5817108563dd4043804502be055c04884fd05de389c2e785cb03d602cc021837d0aa20bca059c0b31f1105c627e864310da0bbc71385fd0bf605c4247834b05c61294337837c82d7190c00982ef02d615bc20d8229012e05640a883fc82d70594348413d806a032c1fe412d840e016a08dc1ef00b503f628483790d46090a039c25500e503b60ca812c81a318c42c1817d0cd102b63188e7680e7069c31c82af0602195202cc05d00b5008602d805f01fa132476480590ad6008202cc021019601640a38f4300df1d441e68a8e80b3070402d8205002600841c080fd0992130c02e805f00e60164310818900260e0481780cb041e29bc09e405980b6017c02e820501fa130c264802100260e0403981c1205e033c06380cb00de4554256878101b6083c27d8365025e006c02c879280e7176c775806f838234840b5808509ce3d2c25f86a3004a12842e9826d074d0086010856501fa16ec056805b01fa0814037808f01d901be02d805f03a2030c064805b00be021c0b981630766168c0f7807307ee030c06481630766016c02e806f01a2070c1de40739a56374c6968db700e6372a068c0c9018601bc02d805d071a168c0f7829b0236120c3aa809b0ada03446c641738b46051c07b8065186a2e4401981d108620c4a076c0c90186021c022846904f9034624581c70d021c6c2af90950a6237f2056c0c31e5d008607e85bb01a2021c07e805b00ba008405686270956011476a8505001e0fdc8aa40ad80b6017c07e80d10042081426180ed0536032464d805d004a07e423980ad09663cbc0b9915506f613c41358e33013609340de426b9c4e0b547b087b7130a15720fcce2708e605a443a83d30bd903b606480870386019464d8344804303440648087015a0c0c02d80ad00ba0344064801b010e14dc07e805f0992) (ReplayFast.packedGroup 6 0xcfc1ae86d11836311c62a840d146900365838b17001a2c4208ac3c1153504261e08c2281b7122c0fe8c6280330cfc00c80d19dde4312062c3bb15b902fe19f90c480ff319c592807f155e02fc1b08bf0817f3c3c62d407f98b601fc7b98bf080ff30dc065835b183e01ec62d83ab00fe01246268659076e19ec3769018817b08c474f40ab8b4a079456d409b8e42088a00bc4030136005c03386e90cca005c0338403018a132c374401780ce220c47581a70806026c05582a5055626e44bf8595002e277c05e84b30986132405f89e301b613c451589dc817f02f4259801713be019c44188eb01560aac4bf8403054a26e40c889c505f21b1439384ed0a2902f620188eb01560a944dc816f13c60aac4bf8191138a0b6400b89df00ce220c60789dc802f100c05588eb055625fc04d80168157019c20189dd110623ac06889e301563e0c4ef819b00d102ae0d3870d0e1e197c7628123012705f405f40838d1e1492033c05b017a020c16a8147015611d403382290126234407ac5770ad20872041c0bd00260c0c0c98475010630ac25a8209039e045445c806f0b72144c07a8bfb123503d607a8a0521fe280207ac10b193e288c0a7896a810711d405e83030026020c37d8968810702f423a88b903260c0c04181890c7a113c7b087090e16199c38e80f50f1e248447d88cb120e04cc28785ea81eb0a9407a8953021227d20c4c4591235020e23a88b9032618f428986c70d821c4438e844d12ce29240418a20817b27740c48403017a23ac0d48475128e3e1c5fd82a5137205bc0c889e3055a27120c4c0130312100c16a8475128e08a413582dd04f629f20c4c3070612100c16e8188861323ac0d4801313be3eac3638711089a27720c4c11513c502f64ee80bd13c60624870830788ea251a0c4c8eb03520abc15289e113723e1c23a8191128e04244e240bd91d6026c05e82af054a27844dc84c3099216540c440bd896623ac02182ed0452024c468854f0ae202f44f0430380424362119cc8306c2362a002c0050465094e002825280ff001403f41f7800a07da0a9c00502a501f6002807c827b001409e4157800a055a180c0050a6503fe00280fe85eb00141f34121800a0482179c00507c109260028248808f00140234189800a0622178c0050f0909fe002827e800f0014003410f800a043a177c0050815073600281cc85cb001488942e3800a135a16dc00508890b460028792859f00145ad42cd800a0f22164c005070d0b1e0028350833b00140ce40db800a036a036c00500d902fe0d380be858b41c435886631f610ade2e782c88543296c537400b80160a82148cfe120da0c1a11fc2e504730844112419385be051a0a7c1290d861afc35786b311820a42084c70b0cce1c243598109029d051e0558193028d015e00280ab047e076c7d485030a0e064c2c082271176024c1de80570d95084e0ec9027042608e2151c3891c290a8600d851884f70bb44a7415b82b60b1a0c8c2df0321088e782850a83c30efc5de4199800a09ea0cbc575065d06467138595171625744bc81e10ae6159c38241478422090c11f81db0c36088c3c682d0820b076c15b40df9b9e126c6e0406f80de0abc15388fa80df106448f4005820a01bc00280df0711001600281050cc201bc31386170ac6066485a8521070904160c8806f032e07e2037c06f000a0f3c613406fa03e00160378087000901be0a382f105ea21dc0374045806e0f4c5b78104800b0014022408b87a20fec18c836f041a0f441f483f107de0a840458b750b760a8c871810f20ca0e22151c3d10c3e2da42f042a1861e183208cc5ef0be6046214dc3e91859078e1f481e280ff0efc03f41e3877e078c00d83a885270f8c29c857e84df2a2c22d90c0830b14c423e400d830a0f1c766800b001a0a4a133c4870ab508c6118835b06be09bc6538f0f04cd09be118835b04de398414d8266853f0fb41fd429b828e09ee06581f684df3dcc133c267090e06dc118835f06b613641848e6b198200f47f186a707660f041ea90b91a223a94755802f0e5a0864298867b06921c5c3768649072a01041f1832b0b7e39e2133cd6b04620d6c6a8823106be0d6c7b98ecb063908c61188cb11d0e3c3c19b42319d0e08c460b81f684a708cc21b842f080616dc32085f10a5d08ce1e890c70be617bc2db806c8463032c73f410182022baa10cc4ef22c506960028754822b15c408a4137826e099a0d0c1a50341068e0ac80050b0905e60108614826710ec29d401183820042090c2c5088d037e002874a8173070419440a586be1352048c0910026037c12980a5017227541578a3908ea43848a240df924e024404982ed0266048406f82308267415c090c579080602e605c85710122004c05c84a9022b0bb407340df812a1a4205cc09100260484047809304a628e406f854f022a029428084a901720a845fd84ed20590486048801304a6045406f81330a9e28e4052822905be355c09085c5143104ce23a809081bf024400982531472045431980a501be0bac16f812114322584094823304b209f40778f6482430934276894505b6270a06fc091002612a4280827b0502037c114808f0689045604884750122004c22982528173165423740a591ce093448840918c02029413786010122190c4848f2b0172092c455811502f2)))) (q (q (ReplayFast.packedGroup 6 0x2dd45ff400f803600140078bab0e662e92007c005006a01fc021801b001a01ac5fb8b0b00a2003c56882d30cf61bb400c8c2307860fa414d873501ca03a41728062801f001402d800d07b240f4007826b011a069203fc01b000a300c3998c2e8087006c002800d21422f5c3998bce805b043481e401b801a006c01683c300fe0014006803501963b64021809880ff006c035c0050196022a016c01b005a00140cc8c3c8087010c180401b803600b40028bd7184601ac22e8c3306b6303425e8c2880d700b4611801b17ae01fc19f806b185d01fe05f864b0e3e00b4611801b17ae01ac617849b02363cb42d1800d078642f4619800d078614fc002835b00fd01ae00683c3000a16ec01090bd003a30cc021806a817f006c5eb800d028e02fc066407f981a01ec614840d00fe13a2016c005005a00f42d0800c811707c4002402d805a2f5c002819917c500b601683b70766034404586ef0db20312068c0d10cf6192c05f800501b2003406d82751739036e599800c805b110421e843f005a406404583930722000c22a83310dba1a14068c00501a20366568819915b90346006805b04ea07bc39b8af6805b1bbc36c802d018b02fc0a3800d018a16ec5e4826d156d03160028ae3185e2d140658c5e805b031437786d9028e003401680cd96722f24617402d818a1bbc36c86f50d0a00b458e805b091a07bc627402d800a0664006814717922d0200cc3b720310016066831901a20064066800d01b60dac002401981b2291c06e80ff084e10a406c80cd005a0c5400c800d08760d741b08c1b15ce0da42068c0722ae28cc19f830118c103fe016800d087a10ec51a83170de1037618c80cc81b70064016835d06c2306a06cc00d04ee08a2068c02d00320d8462a40cd803200b41b08c32805b00348508be317d600b418c8bd6805b00640918bd7001a0dac1e88b75021e17bc3bb4019801a0064531802d06462a1a045c53901b23172016c00d152e2aa4550808b06b62a4400c8a6307b210ec01683fb14fe0d1c18b841280332a8400c83d10019006600c8aa0803742840064019801a00640a48a86803300641db8a9b001a14fc554835b152206ec20684e9003610b403fc3eb0be6092200cc019150e01fc55440c5867e034459f407f86b62a44016ca97001a10f421d8319148a103c5ba836b021d00660a4800d8032407c006802d00320454006802d018a298c03f843d01fd00b600c810900323dcc0628add005a00647b98b16805b00b406580191fc60f047b9807f187a00bc5d080da818b1a9c00cc0cd17c6045c066807f01ba00641da80c5187a40f40e8810d809a012c0d1401981ba045c00e80cd18aa006456e835b182601ec086815102b203ec1634019819a3154016807f00620d6c609807b0b322ffc00c8c5102e62d040a386dd0d0a1cb458b40dd819a037208bc0cd005a032c06ec00d154103360668199005903360068a87019a298c0068aa900fe0eec1ad8a91087a037454d80ff843229a206ec43d08760efc2068a44819b00345548a6901ba2a6c066835b152103361e5840d160a033206ec033001a2aa403f83b501fd03360068a83079610f421d840d02be07a453882cb14f20ad4513402d801a01fc54b8c29019a0374611802d17ae0eec7098ad082130ecc7f140dd876a3dcc5eb40cd9852003454b807f019a2f5c06e8c23224e1bd43428fe307ba2b443968b0a81bb30a40068a97019a2f5c01e83c7063d0336614807f1866003454b8b0b01ba308c08480cd06b6303425e846d15aa0782084c35b181a103478c81e30515037601980fe819b050c0b2816915a22f0c2f1829d17260efc0f4835b181901ae1ad8c0d00f6049c06180c900b60b241a2402d80fe003454b803d0d4e2b4418f843d16160864084400d801a30cc1b08bd71e1e30a2006c02d06c204cc00683c1203d003609980dd00d601fc0068c11224e1bd43428c1307f22b2c3968b06801b04cc06e806b005a01fc21e825b001a054c80f8319069e033408b8c3d162e086489d4117887e10ec2138425029d033618c81b9203e033489386f50d0a0f3c1eb8b170e5a2b72066c3f717fa051c59e81bf022e310c24884a702f613dc26683cf019a107a08bc147167a06fc220843f09360cc4020803902723fb408b81f882a710f421f843b149e096c0a9400d8dba1b6c342864f224e003461e872d07f22b5a0a9c3df087a10ec5228a35141a0fdc52a8925096e05740a986dd0db61a143278fdf224e2c420aec3cf17fd054e154817702fe051c81f9060829f294c4b784ed0112294400988b2826701fc580802d00d603745e9813317ba2f8c043815f044d04ce01580ff84ce449a06ec35f005901ae1d9807f005a03740998319029e01ac5ee83b9158a00b418c812306da0dac1fd825302ce389c0a9808501fd054e0b388ac80d710f421d8123081a07a40af836d085a10bc035911116aa07345138161056a2efa0a7c3610059051e220843f122d04ce06e802d06c22f8a060c01d03a23b640a980c082470d7c1b08bd281bb0ecc80f402d805a2fac7878c5481b7195c893402d805a301c1ae820d183500b603f8bb7005a311c1da91270dea1a145c180db164100b60168c61004201fc62a83bf02460eec57381d1207a00dc06e815d0339048e21e843b06ba29142068c1a805b00b403f843d0876) (q (ReplayFast.packedGroup 6 0x1a0c32d86a5005e40ac07c825d033e0b1205fcaeb0196003c50540ab90ae020c07088a3049e2212046c389006101ae2738e5480cf006c034402b80ce00cc0158ca280cf0cec6a5406580d6016a031c52909ce0bca01fc0691fda013c10340038d4a1a1c14281fb168e000c0eb4031806242d401890a11ba634b4245803f19ba36bc01c8dcf05a61694340871b03aa427c6e54031807e33746db808d006100fe01f83d71b6e0ecc02d80630042373c0f78d2d0066019a01fc063004200c401f8db680c700dc0318dcd00970f4c0254031862a00c405f80ab017e0c540188dcd07a6058c03240bf862a0d02055c1651b9900c60ca803080cf12cc033803180623372033cdb708be12cc4e885d7096636dc0558dd307b209d40338d2d025a08ac098873f13a102ae2598db71b5e16942cb89d11a5a36bc2598713025a1a04092871b030a372a046c0ab011a016c6db8dd30912372c1db802103de34b487b814315d60d02046c021003a0232055c021003a02ac046c099011a3732055c11b1a5a36dc6d785411b8203bc39b80ab0cf6119c25386871aea03f41178da5050602fa055cdb71a5a36bc0688dd30e6e19ec37680ab1b82035c6e58687004203bc0b9805b16de35d407f822f0a960a0c43a40d78e6e0eec340871b0cf61a1c010848d21ee0754815814305522bac0b9822f046502ae8aa854107c6169c6e54031806234b46db87370d021c6c0558dd30cf6192c06b83b31b9a0edc6e590c10a7e37044e880df1d020d04274840d00f60f8c1a983630659035e6db87370cf61bb4246813113a243048558dcb07c6035c1c98b3b080a050c6e683d1085d02ae6e78daf1b6e34b424685a503aa03b48608dca8063373c6d78d2d1b6e1cdc340871b091a00c424b81011ba6169405583bb1332040a080c101021312c409641019b9e34b46db87370d061b4c07780ed1b82168c59f83b31b9a0edc3b18dcb0bee07a474040ff9a5a36946db81ef01fe1cdc6ba8683040a1b4c6e78101096203b46e085a30b4a2cfc6e983b31b9a04643b141019b9e34b46db87370cf61bb4027810901da16940808dd28213430436b82931b9504066e78d2d1b6e1cdc34186d31b822cfc1d98dcd076e372c29f8e81068213a4206807b068e072c0f640ff9b4a0a140e780d503de081c696802f086a374c85080fd850a36dc39b867b0d0e1a94117825d1b8215046e540e5854a224205bc3450186011a03bc077049a247203bc06704a1011605180e4807b119422e80ea801f003401e83210b421a9c80f8f0f1f020f0422e8463001e011403b80cb017a3a4c7398e7d1d36358474e8d070a62126c1ba4077801e00f455a4045824e3c2402d80cb00ee017409c400f801e0c842918045002641ec80f83c1016e1002007c0951f0211e480f83c107663c3c353806903de050c00740f7831612641224077883e107430d807b1daa1582007c3891ac2341c87b8e92801b3c3c137800d214235b47568ea7203e14c41d983d71a26035c07b83e309de0e52006d0a1212e407c3538f0f00a209bc07b866108b6117423183b306720f8c1f883f700ee040407e825b001e0d7c07f800d1a0600bc13340fd8d4e3c3c80f866100a2425c23190a104de03dc22e845b06720fc41fb810100ee0f8c1d980291ac23a7465b835f0a62099c07e410180b6014401c873305ca182c1bc8247014e373203bd01f04de3c3c080873300ed040665f8e9306be096c74240ff9ac2096c6ad40fd801a0e5412d80d71a0d003e63e8c6f198a035c017800e81ef425c22d90aa80ef3e0422d8fc308c6117401e83cf0782014402d90ab1ca20fdc33080c305ca032403b81390c1603f41238aef09c23752075c4d100361332074d04702990396094807f0d720b0206ec1ff09021dba06dcc6d19ea0d8468540d999da03647878ce681b333bc1b08c6b19d20664676400b80160902068c1bd00360512066c01b00b503060ef80f681071cac356404d8036148a025c04b009a0bd203ac327014d011627c8013003a199418c87330a3a01d4262830d0c8a004c00e85b5008a0df40c781870279011603684f7049100b60168aea8037006c30e8099040a131c26580131db22dbc022803502f2100c20080b7078a0e7443a40458996006c00982270c3a131c2018401008a020c0608e55044e026410284c709823d2c2e082c3097d03061df839b0d46083a041ca8b1f8e3fb2022c4cb010642d41a0401b80262dbc28e851f01320814265801b2282296c02684011fb60b8c43a81010805006e28e851f0132081426384cb0982004c53781b5080208a416f8a6f044e2dbc76c801d1fb6031413e801b008a0304163814106ce0b8c7a540c585860bba05fc0eb10e90266188809916660f4426081ef07b20f0c1d990a1002616ec2478229044a1044491814312522dbc5d180bf0a3e147413f8f4b0562353c01781c50d06196c07c80d71d4e399c1ad8e84817f121420040998026026476c82eb124502de7e38a5a81330c4459983d1214216ec11384c1091e085c783820f0d1e147c16d8f4a811b16ec17086b517d2055a045c25517e9001600280b680ff00140c0406b98be081a021cf910665006e026903c803332e42888cba801f14c41338394801b3a2c7428b311a0500160078019001a123c25285bb099a004c8a080048033006c007800d0b76) (ReplayFast.packedGroup 6 0x152010c011014e005618a8015006a032402d80c300b20254047802f004206fc01282c900a5008602d8021040d00be02d8021040e025402c8011037e00bc2d94015802200c40108315002a001c0598564802b008409686d707c6004487291470236016c05483710de60c5410182271e0e0214351815f068a101406980150766094a00ac7370cf61bb418a8393002a3a5a054c0111959029e0078054814312bc2a4409b85ce16ba040c08111e501862b8815505da018417682971729020615289c080fb245446490e1121d01b61188cc680bf1a9c02a405da00a01b202ac05f00aa00c401e802680ab148c0188bd100fa017c73080811946015410a83ff013607bc115805d003a00c470d852b1a9600ac10386e300a20774341867f0cb61a8412b80e1207a160467a81d3011239947708e5c813702dc02f40818062386c02f807d05ee392c110805480fb01f4114805f00ba450203ec07d07b6395203ec0870062017417682df05d61374024804b04be22da02fc05b009a017c018800b0151017e02d81ef0ab2352c1158e5300ba07c402f82051686360a02ec05d019200ac0188d4b00b607bc0108e610e2619fc35080b5044e398c72a806b010a1a2a02ec05b1a96017401080310306448c79382d10122001c872812c80bb0254010805d0de600ba02fc4871cc5007e0d4810b202a0a42008c56b038203ac02d805d00be031c067801f01c6021435184e70c16009416782c90226100403e8ff3081e0284351805b00ba031c02f808509ce0704305807d081e03ac0108495043a004203ec0c70382016c02f805d004a033c16781130592107c30780ec803f0c6407f81c100b6017402f80cb018e033c00f818d025e11c409c809b08660034107401f8026020469283190382016c010859300b60c6400980811a4a1c8400f80cb014e371a00fc0130102349430d83190e4201f407f805b00be032c7f985e101a20fdc00f40d18632070402d80210b261002040c1f9004204247e1407d838203ac02d805d00be031c067802100260b241a2808100fa03441f684010a5a19b4692842101f903fe065892681fb22c41f9839681a30efc06840ed81d6008430c8a9e81d703b4075840281db15c4850857500b6032c063807b08ea08a416f82271e0a10dc10740eb87a2008402d86f30aea4284065820f0632016c02e805f01d60d3c09c873903f103ae065858881d3258412a886e81af13b439740998132002a035c06b044d02fe0d78f7b01ae1b9a059d047012102a6003809080f308447df8f910632149a01ec01b001702a401a80210016123c01e802d01f9002e0b9800b015200d4010803d844a0bac55a400b815202fc01090b500f20884491800b007a00b40759117094a07dc05989968017016c01080a900f2248c05f8221216a130c07489970016139c711875a81d300840fb40a9817e42d40b582051caa089c34c808509ce04d2050c58f0a99022e5918659210a33e2025c08b10e5012675d89c90496227a003c00703e2089c11482df01d21a62020c85711460284442400780b60174379800701522e04103802f224608a42ac8049087209cc2968040809343ec020ced50ac9001e02d86f300ba02a45c08007005f030c06483bd059200ba00ace5d06c232d2003c4010806448c02d86f31e0e2dd41df8227092a01ac1fa40019ae2005408d804116320104738800100d2332c6ef80071cf60e24286801b02da3aba003c20d06ba3a42000c041199639c400080211d5e012402d80c7019e017c6ef86e30d0619f4369864d00960cfc73d82e9045a0da4232846b06b2001a025ce710066166c18d83b305d208342018af51cf5012658c804180022b847514001808201440278e7b1b1e127c0258049000203b472481f3216a166c627867b0d0e377c4498da101fb088414040ed8002012c024804f1b1e014473d8eaf01da07d462786830da63a8c0cc800f1ce219c459f40018236000473880159e1e3ab2000c04b0092013c6c780511cf6005418a848d1d5a3924627867b0d061a1c369822f050a000407e8b3f16323abc02d801b017d03f618a804907660edc754854b177a0ba207cc5a32165012e0258eac81db121c71240df855e28fa05dcfdd0175035e0be865281a30a7c0fc403b85be09842a9820b018200ec09d8acd022102fe01083888013002408240bd8786048205bc0270061027e1dc8724813b19ec04f809d0c9101ee2b3857304390186140803711a1015e1768e2f0daa0ae42ce8234808f13b4317402f80b600843798047005e023c0d2404780421bcc064805d0186011c1de402f811e161c02d80210de600d402e8025040e05c401780c90186150c144402f8196016c01780530042081c0b88057006a017400981ef03da116c24b8ec908f6071c33e864d03de00c405e80910ec2144444a84b880af016c01086f3040e032406580c300a60de487285870486188417880570801014e01a807b024e0084061805d0196032405b86f3040e00940d280530d4614a406882cf022607aa029c17100a6052c121405380a61194236844306fe0182029c02506aa182c76a85c900a500be02d80bf005e049a05bc0c9038602da068c22108a100be06480cb00ba030c010807b03de00d43798207004a02dc0d281cf01a60b240078e1b0b5238c46f180d9155a313c33d86ed2146))) (q (q (ReplayFast.packedGroup 6 0x642b8809b05aa014c0528b588087018c061802f0bba13b421980b2805f00c403b802f006e030c015802504c900be018804300ca01dc012802f016a3d82017c0f9005d01de03b8037125e014c061802b010a00c4031844d0e16199c1478b4e80ef00c40618077005624bc15980528187030c0aa80368187018c27680c30e161c7417f8053047e018c01a84f5004a04ac01840c380c6435401840b7802238da05ac2d5003102ce0088e9a8087109422b40019c6e000474b870103a9005635180428027004c00a403b802600ea04ac0130129012e009804a80fb004c03e402580260092036c01300d901a600980688163004c32340638026018a057c01311dd02ae00989e48153004c4f640278026009a053c0131391028e00989e6813b004c4a54097802626f2046c01313dd00460098010801b004c006401980b615c4073400b8032002a024c23b04390036006808c807f003401f403b801a012200ec01d0075025600680aa805b00340164091803a1df2047c00d1259012e006804a810b00340d0407f801a2dba03ec00d09b901e6006851a80ef00341cf4071803a145a036c00d116d01a600688bc80cf003476c4065801a217a031c00d10c90166006887e80a7003442c4051801a221a026c00d10d5011e006887c808b00344474041801a222201ec00d10b900de0068868806b003442a4033801a2232018c00d10c500be0068866805700344294027801a222a011c00d10c10076006801c80430034032401b801a07c200ac015002300441c44013802601a401080130036081c027903d03e208a416a81cf007e11ec1f2862b009a07bc013850d0802100c5ba86fd0766008c15d8c9900da0ba429a845503cd008e20183b3044e01c410680630d46008c083842700821a7406c8bfb05fa3f6436188ff0c0a0a32010c013003607c4113803f004241ec832804d004e083c20083690d4641547794027819a105a010c3190033004c03385228007000c65e80190132148a001c54f003203340014019803200840188025801a2462001cc9d18f632e434d80028043016c1158025195607bc0108c7b091a0c540158033006100960f780250b46008463d848d062a00ac00c803103920ffc1fb83e900ee00bc08e4025806208ac0108c7b091a0c5401580251956009c0f78033839219ec34386a9190600140108315040a001a013c021062a00142698006804b009c0108c7b091a0c54015801903de072433d86ed001a0ffc1f183e9196a0094103804f207a40ac6364025996a008418a8099197a047411485a7214631b41388c94803300641578c9c803332740128099197231ec1008021062a00ac23f81c90cfa19348528cab006631b464e8c7b0042026465c820108fe0c5401581c90cfa19348528cab0cf61bb4018812d024a1b5c65a83e30afe115400c80dc80670144006903c805f008464e8099197231ec100867d0c9a42946558051004204b40068125207a108a012c025005300f40b540259972327463d8003804232f4244831500662b6c100838f0cf61a04655871b004a04941f48c83000632541d683bf1e0d009665e8021062a32d408e8ade8043328c80f8ca3079e32da00ac0050061002609482d71e21001600680050042016a002c01d0122086c00481ad04aa00bc0148047006e290400286b30d7e3c94029821500b20052002c00904aa086c0488035000a014c11e8024800b0074048821b001209540028035005e00a4023803714820114029d027205901162e2820904423fc415e896104b203dc13c4035801200bc0148255006e29042e280470122011416082091f2228c4051809104360024017802904aa011c01b8a410b8a01140d6863305fa1b1c01a8014808b002412a802f0052011c094896105d60a8a01ac07f0582042c104902713f1001600482550122086c0d6802f0052011c01b8a410b8a29bc0748035008a27e402981290c66207440c81ef002a40b408582fd192631d400286c701aa4214078809d00fd01160ec81b3204e0a645188209020e011202cd02d01be43647f5851680a70224004403785da08a40aa8036808f0b6416b8a4102aa2582004c0910012228444d4009801203a402988a700b2021c03c8047115501e602c8009006f086c048803701ea02c452d403785da0a0401b890c80b3016449388aa80b30024074805305662292004c21b012200740048059113500262c58097001101660aa88ab05b2171445384ed002a014c10d809100b200dc07d815b0c42084c072865c80b3055445582d90b8a0bac00a88a70c7a014c10d8091179609e42a782590bce1e2c3a282a50d66224415e8209204d014e0d480148013084416f8137001202ba01ac25905ae04a435d9076805f0b7c11c80908053095450c40258016081a010c01b012213fc3a08091004213fc00d82df00f100860108091009a0c6481781db0541008600d809121b200940108305036200a42cf82b3114500a650d82a713e5008604890d9040e073c2c681f100fa089c1048415004227f41438a42804b08dc048402180421dd44b189511cae2322010c9051436395c4f940159222095442d400d8022005402a8021203e0f040088055212e124c23c901f076642d4012800d1d36004408d805f005235840e4867b036e3a4c74c8e9d1ce60c2c58d8531093613aa012c0111e1e) (ReplayFast.packedGroup 5 0x140358e551e0e29bc00180070d121d7c5ed80db1ece0d841b990d9000201ec03c4017844e14f424a827d018a0b3405c829500b9004e45c801300d90056140806d17960b7c17681b10027012c01d82b300f9002600a8013001223b200ac0130012007c00a8073008100564f4800980120052009c017005a00440098027002f006402d8017003a014409f82df068608a41348071011d007601581b1003e113438a86c90032016c15f8191003a250415288c4803b006402d8191003e00ac15b91050101005e01581b1003e1134385871d0cce1c2437f801900b60adc0c882df0062005c0118045009a007404f840880471c2c3338031003e18f412a8025003e095401580170e1e3b14386865f220a008c47940318056007c31e8575050203bc00e8255017e23cc88288c4803b01144b9804c803300ac00c801c8057010400f82550019009e00b831700aa017c8548bca804b250480e88c4803f007c04680a300330bb400c401f8146177400e801f00b600940c88096804b02bc319802702160a947f3401d803a01f4006401d804a0074018802b004d00c60d880250b8a00ca00ec0250b8a0074013803100670b64507401d8c7e0074012402d85d6065a00ec2d90b8a06bc76f870b0e3a17a42a78a6f005a2f2a00ac015003900ae7fd809c804b00944e5802b002a271a015c0250012271a012c02500c22732012c0a7138e18ec02c81af09da00ec01580a11286153c5e588e501de02fa00ec01f13e1006600c8009801201a40aa894d003a020c02b8f3d139500760048069165d00260aa8009003a2314004801d015e00947b082fb05ae1cac02b88e4803b43fc15782fb02aa027416b8036802b007c03e85c311e50026019801f008a055402680270c6a016c49380870012016400e804705da173400a401f803e00cc01384ed002a0abc05b401f803e02a401e805b05f6303c04182d91396098410585530182024200fc01f0086170c0574043803e06bc27680d7165e1694050401f84aa0094157844b21fe02b438682d505b202ac32f86af0e7600ec00f90eb012d00f601e894d013a09542e188c4807b022412f826504aa02a401bc0a700b60b7c114801d012e1734057402b8c6200aa01ac021050100c60d781ab002900be1158f04804300a4010402381e6008a015c1af0175008e0d38093023d0056021803700c600c431d802f00460044015801506f200f42798175115e014a015c043006e030c015808500c600c422687150d92009401a8b2f1732019404a805700a500d60318031018600ac0428035004a3282032c043006e030c015808500c600c4226870b0cce1c2437f802f0046)) (q (ReplayFast.packedGroup 3 0xc114892714de089c03a82df01620b6c863820f071600bc00c8015001215ec037800f00fe02f2003c03f00360a041768207009e000c03380b1044e081c006800300ea125414082df04fa005c166801c8007016c0058003000d002e0038013040a004418c800a80270bac16f806100260032003c03f0036001a00ec00904c60072009c22b002500260248008803b08ac10f40018002080a00cc0010d9d005686c8008802340bc004400f8002359a003c0010022080a001c099006900060108001001e000401c85a100520034113805b002a081c03f84488003046c014808b0d021c6c008805508f6016c033800d0036) (ReplayFast.packedGroup 0 0x2d80210052001c850800300360002001c01b040e001c850800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24351 : (runProg 6 (evenMask 217) (s24351,get4 s24351 0) p24351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h40 h46 h68 h76 h82 h86 h88 h90 h92 h100 h102 h108 h112 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s24351 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4464,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z985,(R Z5634 u112 112),Z985,Z985⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R Z6588 u46 46),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u63 Z3233 63),(R Z7617 u40 40),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4803 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z6058,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u49 Z2545 49),(R (R Z6915 u82 82) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R (R Z7801 u40 40) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u90 Z504 90),(R Z4988 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6195 u82 82),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u127 Z2846 127),Z7144,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5216,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6390 u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3024 63),(R Z7346 u40 40),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4588 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1110 86),(R Z5689 u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2345,(R Z6630 u40 40),Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R Z7649 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4847,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R Z6087 u46 46),Z1393,Z1393⟩,⟨(R u113 Z2621 113),(R (R Z6980 u92 92) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3547,(R Z7831 u40 40),Z3547,Z3547⟩⟩,⟨⟨(R Z588 u44 44),(R Z5041 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6227 u82 82) u118 118),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7180 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3794⟩,⟨⟨(R u15 Z760 15),(R Z5274 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2116,(R Z6450 u92 92),Z2116,Z2116⟩,⟨Z3068,(R Z7488 u118 118),Z3068,Z3068⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨Z88,Z4700,Z88,Z88⟩,⟨(R Z1177 u88 88),(R Z5787 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6662,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z7682 u46 46) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z379 u4 4) u40 40),Z4903,(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨(R Z1471 u31 31),Z6126,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2680,(R Z7031 u46 46),Z2680,Z2680⟩,Z3615⟩,⟨⟨Z669,Z5089,Z669,Z669⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),(R Z6279 u46 46),(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R u113 Z2947 113),(R (R (R Z7234 u46 46) u82 82) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5442,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z2164 108),Z6496,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3124,(R (R Z7532 u40 40) u88 88),Z3124,Z3124⟩,Z4208⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R Z4746 u76 76),(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨(R u90 Z1262 90),Z6030,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2528 113),(R Z6703 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3436,(R Z7751 u40 40),Z3436,Z3436⟩⟩,⟨⟨(R u65 Z441 65),(R Z4936 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1532 90),Z6158,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2739 113),Z7097,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3656⟩,⟨⟨Z713,(R Z5154 u100 100),Z713,Z713⟩,⟨(R u38 Z1943 38),Z6338,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2990 u26 26),(R (R (R Z7274 u40 40) u46 46) u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4000⟩,⟨⟨Z952,Z5492,Z952,Z952⟩,⟨Z2187,(R Z6554 u46 46),Z2187,Z2187⟩,⟨Z3188,(R Z7568 u92 92),Z3188,Z3188⟩,(R Z4356 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4492,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5639 u112 112),Z1023,Z1023⟩,⟨(R Z2318 u46 46),(R Z6596 u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3238 63),(R Z7627 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4809 u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1355,Z6064,Z1355,Z1355⟩,⟨(R u49 Z2549 49),(R Z6949 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,(R (R Z7813 u46 46) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4998 u76 76) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6206 u40 40) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2852 127),(R Z7155 u40 40),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3758⟩,⟨⟨(R u79 Z745 79),Z5221,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6402 u92 92),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3035 63),(R Z7380 u40 40),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4082 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4636 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5702 u112 112),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2384,(R (R Z6639 u40 40) u46 46),Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R (R Z7656 u46 46) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4866 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1404,(R Z6095 u118 118),Z1404,Z1404⟩,⟨(R u113 Z2632 113),Z7000,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,(R Z7842 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5051 u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,Z6234,Z1783,Z1783⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R (R Z7203 u82 82) u88 88) u92 92),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3827⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5299 u112 112),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2130,(R (R Z6466 u40 40) u92 92),Z2130,Z2130⟩,⟨(R Z3094 u44 44),(R (R Z7502 u88 88) u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4714 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1187 32),(R Z5849 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6668 u118 118),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3317,(R (R Z7687 u92 92) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z390 68),(R (R Z4911 u76 76) u100 100),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1490,Z6134,Z1490,Z1490⟩,⟨Z2688,Z7035,Z2688,Z2688⟩,Z3619⟩,⟨⟨Z692,(R Z5098 u112 112),Z692,Z692⟩,⟨(R u38 Z1880 38),(R Z6288 u118 118),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2956 113),(R Z7249 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩,⟨⟨(R Z887 u22 22),Z5451,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2168,Z6522,Z2168,Z2168⟩,⟨(R u127 Z3151 127),(R (R Z7544 u88 88) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4244⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),(R Z4750 u76 76),(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R u90 Z1268 90),(R Z6035 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2532 113),(R Z6712 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3454,Z7756,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z450 65),(R Z4958 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1536,(R Z6164 u118 118),Z1536,Z1536⟩,⟨(R u38 Z2756 38),(R (R Z7111 u40 40) u92 92),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3683⟩,⟨⟨Z717,Z5175,Z717,Z717⟩,⟨Z2004,(R Z6350 u88 88),Z2004,Z2004⟩,⟨(R u90 Z2998 90),(R Z7280 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4028⟩,⟨⟨Z966,(R Z5504 u112 112),Z966,Z966⟩,⟨(R u108 Z2217 108),(R Z6562 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3200 u46 46),Z7589,(R Z3200 u46 46),(R Z3200 u46 46)⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4502,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1051 86),(R Z5648 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2330,Z6607,Z2330,Z2330⟩,⟨(R u127 Z3249 127),(R Z7633 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4828 u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1366 u31 31),Z6071,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2570 113),(R (R Z6957 u88 88) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3524,(R Z7817 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5018 u76 76) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6211 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2872,(R Z7167 u46 46),Z2872,Z2872⟩,Z3762⟩,⟨⟨(R u79 Z749 79),Z5244,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2104,(R Z6422 u40 40),Z2104,Z2104⟩,⟨(R u127 Z3049 127),(R (R Z7404 u40 40) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4660 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1141,(R Z5765 u100 100),Z1141,Z1141⟩,⟨(R Z2397 u112 112),(R Z6644 u40 40),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3267 63),(R (R Z7667 u40 40) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4886,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1414,Z6100,Z1414,Z1414⟩,⟨(R u113 Z2636 113),Z7013,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3578⟩,⟨⟨(R u79 Z646 79),(R Z5055 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1791,Z6254,Z1791,Z1791⟩,⟨(R u49 Z2920 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3842⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5309 u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2135,(R (R Z6478 u46 46) u92 92),Z2135,Z2135⟩,⟨Z3099,(R (R Z7509 u88 88) u92 92),Z3099,Z3099⟩,Z4160⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4732,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1199 32),(R Z5857 u112 112),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u49 Z2509 49),(R Z6691 u46 46),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R Z7708 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R Z403 u88 88),(R Z4919 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1497,(R Z6143 u40 40),Z1497,Z1497⟩,⟨(R Z2697 u100 100),(R (R Z7049 u46 46) u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3637⟩,⟨⟨Z702,(R Z5117 u100 100),Z702,Z702⟩,⟨(R Z1918 u102 102),(R Z6302 u92 92),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2966,(R Z7254 u82 82),Z2966,Z2966⟩,Z3885⟩,⟨⟨Z938,(R (R Z5469 u100 100) u112 112),Z938,Z938⟩,⟨(R u108 Z2174 108),Z6538,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3162 127),(R (R (R Z7550 u40 40) u88 88) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4764 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1320 90),Z6043,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2537 113),Z6900,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,(R Z7768 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z470,(R Z4964 u76 76),Z470,Z470⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2806,(R Z7117 u92 92),Z2806,Z2806⟩,Z3703⟩,⟨⟨Z722,(R Z5187 u112 112),Z722,Z722⟩,⟨Z2015,(R Z6362 u88 88),Z2015,Z2015⟩,⟨(R u90 Z3004 90),(R (R Z7292 u82 82) u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4038⟩,⟨⟨Z971,Z5508,Z971,Z971⟩,⟨(R u108 Z2224 108),Z6567,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3213,Z7594,Z3213,Z3213⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4577 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1058 86),(R Z5669 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2341,(R Z6622 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3253 127),(R Z7644 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4836,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1388 u92 92),Z6078,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2595 49),(R Z6972 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3540,(R (R Z7827 u40 40) u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z557 79),(R Z5034 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z1725 38),(R (R Z6220 u46 46) u82 82),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R Z2884 u40 40),(R Z7172 u118 118),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3771⟩,⟨⟨(R u79 Z754 79),(R Z5254 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2109,(R Z6436 u46 46),Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R (R Z7427 u40 40) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4684,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1155 u31 31),(R (R Z5783 u100 100) u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2401,(R Z6652 u40 40),Z2401,Z2401⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7672 u40 40) u92 92),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4899 u112 112),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1465,Z6110,Z1465,Z1465⟩,⟨Z2669,(R Z7019 u40 40),Z2669,Z2669⟩,Z3595⟩,⟨⟨(R u79 Z657 79),(R Z5063 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1814 u100 100),(R Z6267 u40 40),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2932 49),(R (R Z7228 u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5436,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2146,(R Z6490 u92 92),Z2146,Z2146⟩,⟨(R u108 Z3109 108),(R (R Z7527 u46 46) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4739 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,(R Z5870 u112 112),Z1235,Z1235⟩,⟨(R u49 Z2524 49),(R Z6698 u46 46),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7745,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z426 1),(R Z4930 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1504 32),Z6148,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2706 49),Z7081,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3644⟩,⟨⟨Z708,(R Z5128 u100 100),Z708,Z708⟩,⟨Z1923,(R Z6322 u40 40),Z1923,Z1923⟩,⟨Z2986,(R (R Z7265 u40 40) u82 82),Z2986,Z2986⟩,Z3978⟩,⟨⟨Z948,(R Z5484 u112 112),Z948,Z948⟩,⟨(R u108 Z2178 108),(R Z6544 u40 40),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3166 127),(R (R Z7561 u46 46) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4774 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z6051,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2541,(R Z6909 u82 82),Z2541,Z2541⟩,⟨Z3467,(R Z7791 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R Z484 u26 26),(R Z4983 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u32 Z1623 32),(R Z6184 u82 82),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u127 Z2834 127),Z7134,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3716⟩,⟨⟨(R u15 Z731 15),Z5192,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2027,(R Z6378 u88 88),Z2027,Z2027⟩,⟨(R u90 Z3010 90),Z7322,(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z4046⟩,⟨⟨Z977,(R Z5614 u100 100),Z977,Z977⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z6576 u40 40),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R Z3225 u118 118),(R Z7608 u46 46),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R Z4456 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4468,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z988,Z5635,Z988,Z988⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),Z6591,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u63 Z3234 63),(R Z7619 u46 46),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4806,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,Z6059,Z1341,Z1341⟩,⟨(R u49 Z2546 49),(R Z6925 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R Z7802 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R u90 Z505 90),(R Z4989 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1659,(R Z6198 u82 82),Z1659,Z1659⟩,⟨(R u127 Z2847 127),(R Z7148 u46 46),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3738⟩,⟨⟨(R u79 Z742 79),(R Z5218 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z6395 u88 88) u118 118),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3025 63),(R Z7355 u40 40),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5691,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2347,(R Z6631 u40 40),Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R (R Z7650 u92 92) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4848,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1399 32),(R Z6088 u46 46),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2622 113),(R Z6994 u40 40),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3548,(R (R Z7832 u40 40) u118 118),Z3548,Z3548⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z5045 u76 76),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1762 u100 100),(R Z6230 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7181 u40 40) u82 82),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3813⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5275 u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2119,(R Z6454 u92 92),Z2119,Z2119⟩,⟨Z3071,(R Z7491 u88 88),Z3071,Z3071⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4704,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1179 u88 88),(R Z5788 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6663,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R (R (R Z7683 u46 46) u92 92) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4904 u76 76),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1478,Z6130,Z1478,Z1478⟩,⟨Z2682,(R (R Z7032 u46 46) u118 118),Z2682,Z2682⟩,Z3616⟩,⟨⟨Z671,Z5090,Z671,Z671⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),Z6282,(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨(R u113 Z2952 113),(R (R Z7235 u82 82) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5444 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2165 108),(R Z6507 u40 40),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3127 63),(R (R Z7535 u46 46) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4224⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R (R Z4747 u76 76) u112 112),(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R u90 Z1264 90),Z6031,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2529 113),Z6706,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,(R (R Z7752 u40 40) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z446 65),(R Z4953 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1533 90),Z6159,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2743 113),(R Z7103 u46 46),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3658⟩,⟨⟨Z714,(R Z5155 u100 100),Z714,Z714⟩,⟨Z1977,(R Z6342 u118 118),Z1977,Z1977⟩,⟨(R Z2991 u26 26),(R (R Z7275 u40 40) u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4002⟩,⟨⟨Z961,Z5493,Z961,Z961⟩,⟨Z2189,(R Z6555 u46 46),Z2189,Z2189⟩,⟨Z3195,(R (R Z7571 u40 40) u92 92),Z3195,Z3195⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4496,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1037,Z5641,Z1037,Z1037⟩,⟨(R Z2319 u46 46),Z6598,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3242 63),(R Z7629 u46 46),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u38 Z265 38),Z4810,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1356,Z6066,Z1356,Z1356⟩,⟨(R u49 Z2550 49),(R Z6951 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,(R Z7814 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z518 15),(R Z4999 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6207 u40 40) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2855,(R (R Z7156 u40 40) u118 118),Z2855,Z2855⟩,Z3759⟩,⟨⟨(R u79 Z746 79),(R Z5237 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨(R u63 Z3036 63),(R (R Z7381 u40 40) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4640,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z5705,Z1129,Z1129⟩,⟨Z2393,(R (R Z6640 u40 40) u46 46),Z2393,Z2393⟩,⟨Z3264,(R (R Z7660 u40 40) u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z334 79),(R Z4867 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1411 32),(R Z6096 u118 118),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2633 113),(R Z7002 u40 40),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,(R Z7850 u46 46),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5052 u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1785,Z6242,Z1785,Z1785⟩,⟨Z2912,(R (R Z7205 u82 82) u88 88),Z2912,Z2912⟩,Z3829⟩,⟨⟨(R u15 Z765 15),Z5300,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2131,(R (R Z6467 u40 40) u92 92),Z2131,Z2131⟩,⟨(R Z3095 u44 44),(R (R Z7503 u88 88) u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4140⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4716 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1190 32),Z5850,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z2477 u44 44) u46 46),Z6670,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3318,(R Z7690 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R u68 Z392 68),(R Z4914 u76 76),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1494,Z6139,Z1494,Z1494⟩,⟨Z2691,(R Z7036 u118 118),Z2691,Z2691⟩,Z3620⟩,⟨⟨(R Z693 u46 46),Z5099,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1897,Z6290,Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R (R Z7250 u40 40) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩,⟨⟨(R Z888 u26 26),Z5452,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2169,Z6530,Z2169,Z2169⟩,⟨(R u127 Z3152 127),(R (R Z7546 u40 40) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4248⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z4753,(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R u90 Z1271 90),Z6038,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2533 113),(R Z6889 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z7763 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z452 65),(R Z4959 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6166,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u38 Z2761 38),(R Z7112 u92 92),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3684⟩,⟨⟨Z718,Z5176,Z718,Z718⟩,⟨Z2006,(R Z6352 u88 88),Z2006,Z2006⟩,⟨(R u90 Z3001 90),(R (R Z7287 u46 46) u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4032⟩,⟨⟨Z967,(R Z5505 u112 112),Z967,Z967⟩,⟨(R u108 Z2218 108),(R Z6563 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3201 u46 46),(R Z7590 u40 40),(R Z3201 u46 46),(R Z3201 u46 46)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4508,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1052 86),Z5650,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2331,(R Z6615 u46 46),Z2331,Z2331⟩,⟨(R u127 Z3250 127),(R Z7635 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4831,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1381,Z6072,Z1381,Z1381⟩,⟨(R u113 Z2575 113),(R Z6959 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R (R Z7819 u40 40) u46 46),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5019 u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6212 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2880 u40 40),(R (R Z7168 u46 46) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3763⟩,⟨⟨(R u79 Z750 79),Z5245,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2105,(R Z6423 u40 40),Z2105,Z2105⟩,⟨(R u127 Z3050 127),Z7413,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4664,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1150 u31 31),(R (R Z5770 u100 100) u112 112),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6647 u40 40) u118 118),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R (R Z7669 u40 40) u46 46) u92 92),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4890 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,(R Z6102 u82 82),Z1447,Z1447⟩,⟨Z2647,Z7015,Z2647,Z2647⟩,Z3589⟩,⟨⟨(R u79 Z647 79),Z5058,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,Z6258,Z1808,Z1808⟩,⟨(R u49 Z2921 49),(R Z7217 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3847⟩,⟨⟨(R u79 Z786 79),Z5310,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2136,(R Z6482 u92 92),Z2136,Z2136⟩,⟨(R u108 Z3100 108),(R (R (R Z7510 u88 88) u92 92) u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4733 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1200 32),(R Z5859 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u49 Z2511 49),(R (R Z6694 u46 46) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R Z7734 u40 40),Z3395,Z3395⟩⟩,⟨⟨Z406,(R Z4922 u76 76),Z406,Z406⟩,⟨Z1499,(R Z6144 u40 40),Z1499,Z1499⟩,⟨(R Z2698 u100 100),(R Z7050 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3639⟩,⟨⟨Z703,Z5120,Z703,Z703⟩,⟨(R Z1919 u102 102),Z6310,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2968,(R (R Z7255 u82 82) u118 118),Z2968,Z2968⟩,Z3922⟩,⟨⟨Z939,(R Z5470 u100 100),Z939,Z939⟩,⟨(R u108 Z2175 108),Z6539,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3163 127),(R (R Z7551 u40 40) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4765,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1321 90),Z6044,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2538 113),(R Z6901 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,(R (R Z7778 u40 40) u46 46),Z3463,Z3463⟩⟩,⟨⟨Z472,(R Z4965 u76 76),Z472,Z472⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6178 u82 82) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2814 63),(R Z7124 u46 46),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3704⟩,⟨⟨Z723,(R Z5188 u112 112),Z723,Z723⟩,⟨Z2016,(R Z6364 u88 88),Z2016,Z2016⟩,⟨(R u90 Z3006 90),(R (R Z7308 u88 88) u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4040⟩,⟨⟨Z972,(R Z5588 u100 100),Z972,Z972⟩,⟨Z2230,Z6568,Z2230,Z2230⟩,⟨Z3215,Z7596,Z3215,Z3215⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4578 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1059 86),(R Z5670 u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2342,(R Z6623 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R (R Z7645 u40 40) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z300,(R Z4839 u100 100),Z300,Z300⟩,⟨(R Z1389 u92 92),Z6079,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2597 49),(R Z6974 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3542,(R (R (R Z7828 u40 40) u46 46) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5038 u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1736,(R Z6222 u82 82),Z1736,Z1736⟩,⟨(R Z2885 u40 40),(R (R Z7174 u82 82) u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3773⟩,⟨⟨(R u79 Z755 79),Z5255,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2110,Z6438,Z2110,Z2110⟩,⟨(R u127 Z3061 127),(R Z7437 u40 40),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,(R (R Z5784 u100 100) u112 112),Z1167,Z1167⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6658 u46 46),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7674 u46 46) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z376 u4 4) u40 40),(R Z4900 u112 112),(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨(R Z1468 u31 31),(R Z6114 u88 88),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2670,(R (R Z7020 u40 40) u118 118),Z2670,Z2670⟩,Z3596⟩,⟨⟨(R u79 Z658 79),(R Z5069 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1815 u100 100),Z6270,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2940 113),(R (R Z7229 u82 82) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5439 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2156,(R Z6492 u92 92),Z2156,Z2156⟩,⟨(R u108 Z3111 108),(R Z7528 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4741 u76 76) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1256 u26 26),(R Z5871 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2525 113),(R Z6699 u46 46),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z7747,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4933 u76 76) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1510,(R Z6154 u46 46),Z1510,Z1510⟩,⟨(R u49 Z2707 49),(R (R Z7083 u88 88) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3647⟩,⟨⟨Z709,Z5131,Z709,Z709⟩,⟨(R u38 Z1930 38),Z6326,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2987 u26 26),(R (R Z7268 u46 46) u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3980⟩,⟨⟨Z949,Z5486,Z949,Z949⟩,⟨Z2179,Z6546,Z2179,Z2179⟩,⟨Z3175,(R (R (R Z7562 u46 46) u88 88) u118 118),Z3175,Z3175⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4777,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z6052,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u49 Z2542 49),(R (R Z6910 u40 40) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,(R Z7796 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u90 Z491 90),(R Z4984 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u32 Z1624 32),(R (R Z6186 u82 82) u92 92),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u127 Z2837 127),Z7136,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3719⟩,⟨⟨(R u15 Z732 15),Z5209,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2028,(R Z6380 u88 88),Z2028,Z2028⟩,⟨(R u90 Z3011 90),Z7331,(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z4048⟩,⟨⟨Z979,(R Z5615 u100 100),Z979,Z979⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z6578,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R Z3227 u118 118),Z7611,(R Z3227 u118 118),(R Z3227 u118 118)⟩,Z4458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4476 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),Z5636,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2295,(R Z6594 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3235 63),Z7620,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4807,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,Z6062,Z1343,Z1343⟩,⟨(R u49 Z2547 49),Z6929,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R Z7804 u46 46),Z3496,Z3496⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4992 u76 76) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6202 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2849 127),Z7151,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3741⟩,⟨⟨(R u79 Z743 79),Z5219,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6398 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3030 63),Z7359,(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5692,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2380,(R Z6632 u40 40),Z2380,Z2380⟩,⟨(R u127 Z3260 127),(R Z7651 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4864 u100 100) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1400 32),Z6090,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2623 113),(R Z6997 u46 46),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,(R Z7837 u46 46),Z3553,Z3553⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z5047 u76 76) u112 112),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1765,(R Z6231 u82 82),Z1765,Z1765⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7185 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3816⟩,⟨⟨(R u15 Z762 15),(R Z5288 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2125,(R Z6459 u92 92),Z2125,Z2125⟩,⟨Z3086,(R (R Z7494 u40 40) u88 88),Z3086,Z3086⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4710 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1180 u88 88),(R Z5843 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6666 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R (R Z7684 u46 46) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z383,(R Z4906 u76 76),Z383,Z383⟩,⟨Z1481,Z6131,Z1481,Z1481⟩,⟨Z2684,(R Z7033 u46 46),Z2684,Z2684⟩,Z3617⟩,⟨⟨Z676,(R Z5092 u100 100),Z676,Z676⟩,⟨(R u38 Z1873 38),Z6283,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2953 113),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3873⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5447,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u108 Z2166 108),(R Z6518 u46 46),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3128 63),(R (R Z7539 u40 40) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4236⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R Z4748 u76 76),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R u90 Z1265 90),Z6032,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2530 113),(R Z6710 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3439,(R Z7753 u40 40),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z447 65),(R Z4954 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 Z1534 86),(R Z6162 u118 118),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2744 113),Z7106,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨Z715,(R Z5156 u100 100),Z715,Z715⟩,⟨(R Z2001 u40 40),(R Z6344 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2992,(R (R (R Z7276 u40 40) u82 82) u118 118),Z2992,Z2992⟩,Z4004⟩,⟨⟨Z964,Z5496,Z964,Z964⟩,⟨(R Z2212 u44 44),(R Z6556 u46 46),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3198 u46 46),(R Z7581 u40 40),(R Z3198 u46 46),(R Z3198 u46 46)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4498 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),(R Z5643 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2326,(R Z6603 u40 40),Z2326,Z2326⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7631,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z275,Z4811,Z275,Z275⟩,⟨(R Z1362 u31 31),Z6068,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u49 Z2551 49),(R (R Z6952 u40 40) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,(R Z7815 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z519 15),(R Z5000 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6208 u40 40) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2859,(R Z7157 u40 40),Z2859,Z2859⟩,Z3760⟩,⟨⟨(R u79 Z747 79),Z5240,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2084,Z6412,Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z7382 u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1130,Z5706,Z1130,Z1130⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6642 u40 40),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z7663 u46 46) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4879 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1412 32),Z6098,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2634 113),(R Z7009 u40 40),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R (R Z7851 u46 46) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5053 u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,(R Z6246 u92 92),Z1786,Z1786⟩,⟨(R u49 Z2914 49),(R (R (R Z7208 u40 40) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3830⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5307 u112 112),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2133,(R Z6470 u92 92),Z2133,Z2133⟩,⟨(R Z3096 u44 44),(R (R Z7504 u88 88) u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4144⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4720 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1191 32),Z5851,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2478 u40 40) u46 46),Z6671,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3320,(R Z7693 u46 46),Z3320,Z3320⟩⟩,⟨⟨Z394,(R (R Z4917 u76 76) u112 112),Z394,Z394⟩,⟨Z1495,Z6140,Z1495,Z1495⟩,⟨(R Z2694 u100 100),(R Z7043 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3632⟩,⟨⟨(R Z694 u46 46),Z5100,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1911,(R Z6294 u88 88),Z1911,Z1911⟩,⟨Z2961,(R Z7251 u82 82),Z2961,Z2961⟩,Z3880⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5453,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2172,Z6534,Z2172,Z2172⟩,⟨(R u127 Z3153 127),(R (R (R Z7548 u40 40) u46 46) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4252⟩⟩,⟨⟨⟨Z194,Z4756,Z194,Z194⟩,⟨Z1280,Z6040,Z1280,Z1280⟩,⟨(R u113 Z2534 113),(R Z6894 u40 40),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R (R Z7764 u46 46) u118 118),Z3458,Z3458⟩⟩,⟨⟨Z455,(R (R Z4962 u76 76) u112 112),Z455,Z455⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6168,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u38 Z2767 38),(R (R Z7114 u46 46) u92 92),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3697⟩,⟨⟨Z720,Z5177,Z720,Z720⟩,⟨Z2007,(R (R Z6354 u88 88) u92 92),Z2007,Z2007⟩,⟨Z3002,(R (R (R Z7288 u46 46) u82 82) u118 118),Z3002,Z3002⟩,(R Z4034 u112 112)⟩,⟨⟨Z969,Z5506,Z969,Z969⟩,⟨(R u108 Z2219 108),(R Z6564 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3203 u46 46),Z7591,(R Z3203 u46 46),(R Z3203 u46 46)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4572 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1053 86),Z5651,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2338,(R Z6616 u46 46),Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R (R Z7636 u40 40) u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4834 u112 112),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1382,(R Z6074 u40 40),Z1382,Z1382⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6964 u40 40),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3536,(R Z7820 u40 40),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5020 u76 76) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1712,(R (R Z6218 u46 46) u82 82),Z1712,Z1712⟩,⟨(R Z2882 u40 40),(R Z7169 u46 46),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3764⟩,⟨⟨(R u79 Z751 79),Z5246,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2107,Z6426,Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R Z7419 u46 46),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4676,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1153 u31 31),(R (R Z5779 u100 100) u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2399 u102 102),(R Z6650 u40 40),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3269 63),(R (R Z7670 u40 40) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z353,Z4891,Z353,Z353⟩,⟨Z1452,Z6106,Z1452,Z1452⟩,⟨Z2664,(R Z7016 u40 40),Z2664,Z2664⟩,Z3591⟩,⟨⟨(R u79 Z648 79),Z5060,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1812 u100 100),Z6262,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2926 49),(R (R Z7223 u46 46) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3848⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5311,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2144,(R (R Z6486 u92 92) u118 118),Z2144,Z2144⟩,⟨(R u108 Z3105 108),(R Z7523 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4736 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1202 32),(R Z5864 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u49 Z2515 49),(R (R Z6695 u46 46) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,(R Z7741 u40 40),Z3397,Z3397⟩⟩,⟨⟨(R u1 Z414 1),(R Z4924 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,Z6146,Z1500,Z1500⟩,⟨(R Z2699 u100 100),(R Z7052 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3641⟩,⟨⟨Z704,Z5124,Z704,Z704⟩,⟨(R Z1920 u102 102),Z6311,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2976,(R Z7256 u82 82),Z2976,Z2976⟩,(R Z3958 u112 112)⟩,⟨⟨Z940,(R Z5471 u100 100),Z940,Z940⟩,⟨(R u108 Z2176 108),(R Z6542 u40 40),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3164 127),(R (R Z7553 u46 46) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4766,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1324 90),(R Z6046 u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2539 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3464,(R (R Z7780 u40 40) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R Z480 u26 26),(R Z4979 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2815 63),(R Z7130 u40 40),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3706⟩,⟨⟨(R u15 Z728 15),Z5190,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2024,(R Z6370 u88 88),Z2024,Z2024⟩,⟨(R u90 Z3007 90),(R (R Z7313 u40 40) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z4042⟩,⟨⟨Z974,Z5591,Z974,Z974⟩,⟨Z2241,Z6570,Z2241,Z2241⟩,⟨Z3219,(R Z7601 u46 46),Z3219,Z3219⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4579 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1063,(R Z5671 u100 100),Z1063,Z1063⟩,⟨Z2343,(R Z6624 u118 118),Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R Z7646 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4845 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1390 u92 92),Z6080,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2598 49),(R (R Z6975 u40 40) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3545,(R (R Z7829 u40 40) u46 46),Z3545,Z3545⟩⟩,⟨⟨(R Z586 u4 4),(R Z5039 u76 76),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6223 u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2891,(R (R Z7176 u82 82) u92 92),Z2891,Z2891⟩,Z3774⟩,⟨⟨(R u79 Z757 79),Z5257,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2112,Z6439,Z2112,Z2112⟩,⟨(R u127 Z3062 127),(R (R Z7472 u40 40) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4692,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,(R (R Z5785 u100 100) u112 112),Z1168,Z1168⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6659 u46 46),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7675 u92 92),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R Z377 u40 40),Z4901,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1469 u31 31),Z6118,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2671,(R Z7021 u40 40),Z2671,Z2671⟩,Z3613⟩,⟨⟨(R u79 Z659 79),Z5070,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z6271,Z1817,Z1817⟩,⟨(R u113 Z2943 113),(R (R (R Z7231 u40 40) u82 82) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5440,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6494,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u108 Z3114 108),(R (R Z7529 u88 88) u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4196⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4743 u76 76),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1259 u26 26),Z5872,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2526 113),(R Z6700 u46 46),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,(R Z7748 u40 40),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z437 65),(R Z4934 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1516 32),(R Z6155 u46 46),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2719 49),(R (R Z7088 u40 40) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩,⟨⟨Z710,Z5135,Z710,Z710⟩,⟨(R u38 Z1931 38),(R Z6334 u46 46),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2988 u26 26),(R Z7269 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3992⟩,⟨⟨Z950,(R Z5490 u112 112),Z950,Z950⟩,⟨Z2180,Z6547,Z2180,Z2180⟩,⟨Z3177,(R Z7565 u88 88),Z3177,Z3177⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4800,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z6054 u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u49 Z2543 49),(R (R Z6913 u46 46) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3489,(R (R Z7799 u40 40) u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u90 Z495 90),(R Z4986 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6190 u82 82),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u127 Z2840 127),(R Z7138 u40 40),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3722⟩,⟨⟨(R u15 Z735 15),(R Z5212 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2029,(R (R Z6386 u46 46) u88 88),Z2029,Z2029⟩,⟨Z3012,(R (R Z7336 u40 40) u92 92),Z3012,Z3012⟩,(R Z4052 u76 76)⟩,⟨⟨Z981,(R Z5616 u100 100),Z981,Z981⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6579,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R Z3228 u118 118),(R Z7612 u40 40),(R Z3228 u118 118),(R Z3228 u118 118)⟩,Z4460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4484,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5637,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2312,(R Z6595 u118 118),Z2312,Z2312⟩,⟨(R u63 Z3237 63),Z7622,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z247,Z4808,Z247,Z247⟩,⟨Z1344,Z6063,Z1344,Z1344⟩,⟨(R u49 Z2548 49),(R (R Z6947 u88 88) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3498,(R Z7812 u46 46),Z3498,Z3498⟩⟩,⟨⟨Z512,(R Z4995 u76 76),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6203 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2850 127),(R (R Z7154 u40 40) u46 46),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3756⟩,⟨⟨(R u79 Z744 79),Z5220,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6400 u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3031 63),Z7374,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4634 u112 112),Z35,Z35⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5698 u112 112),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2381,(R (R Z6638 u40 40) u46 46),Z2381,Z2381⟩,⟨(R u127 Z3261 127),(R (R Z7653 u40 40) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4865 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1401 32),(R Z6094 u118 118),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2624 113),Z6998,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3555,(R (R Z7838 u46 46) u118 118),Z3555,Z3555⟩⟩,⟨⟨Z618,(R Z5049 u76 76),Z618,Z618⟩,⟨Z1770,(R Z6232 u82 82),Z1770,Z1770⟩,⟨(R Z2910 u88 88),(R (R Z7195 u40 40) u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3823⟩,⟨⟨(R u15 Z763 15),(R Z5294 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2128,(R Z6462 u92 92),Z2128,Z2128⟩,⟨(R Z3092 u44 44),(R Z7500 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4712 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1181,(R Z5847 u112 112),Z1181,Z1181⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6667 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7685 u92 92) u118 118),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u68 Z386 68),(R Z4908 u76 76),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1482,Z6132,Z1482,Z1482⟩,⟨Z2686,(R Z7034 u118 118),Z2686,Z2686⟩,Z3618⟩,⟨⟨Z688,Z5095,Z688,Z688⟩,⟨(R u38 Z1879 38),(R Z6286 u118 118),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2955 113),(R (R Z7244 u46 46) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5450 u112 112),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2167,(R Z6520 u46 46),Z2167,Z2167⟩,⟨(R u63 Z3140 63),(R (R Z7542 u46 46) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),(R Z4749 u76 76),(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R u90 Z1267 90),(R Z6034 u82 82),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2531 113),(R Z6711 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,(R Z7755 u46 46),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4956 u76 76) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1535 86),(R Z6163 u118 118),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2745 113),(R Z7108 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3680⟩,⟨⟨Z716,(R Z5174 u112 112),Z716,Z716⟩,⟨(R Z2002 u40 40),Z6346,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z2995 90),(R (R Z7279 u46 46) u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4020⟩,⟨⟨Z965,(R Z5503 u112 112),Z965,Z965⟩,⟨(R Z2214 u44 44),Z6558,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3199,Z7588,Z3199,Z3199⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4500 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),(R Z5647 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2329,Z6606,Z2329,Z2329⟩,⟨(R u127 Z3248 127),(R Z7632 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4812,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1364 u31 31),Z6070,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2569 113),(R (R Z6955 u46 46) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3519,Z7816,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5017 u76 76) u100 100) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6210 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2863,(R Z7159 u46 46),Z2863,Z2863⟩,Z3761⟩,⟨⟨(R u79 Z748 79),(R Z5243 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2086,Z6414,Z2086,Z2086⟩,⟨(R u127 Z3045 127),(R Z7397 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4095 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4648,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1132,Z5707,Z1132,Z1132⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6643 u40 40),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3266 63),(R (R Z7665 u92 92) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4881,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 Z1413 32),Z6099,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2635 113),(R Z7012 u46 46),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z7852 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z645 79),(R Z5054 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1789,Z6250,Z1789,Z1789⟩,⟨(R u49 Z2917 49),(R (R Z7212 u82 82) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3831⟩,⟨⟨(R u15 Z767 15),(R Z5308 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2134,(R Z6472 u92 92),Z2134,Z2134⟩,⟨(R Z3097 u44 44),(R (R (R Z7505 u40 40) u88 88) u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4724,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1192,(R Z5853 u112 112),Z1192,Z1192⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6690 u46 46),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3324,(R Z7705 u40 40),Z3324,Z3324⟩⟩,⟨⟨(R u68 Z397 68),(R Z4918 u76 76),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1496,(R Z6142 u40 40),Z1496,Z1496⟩,⟨(R Z2696 u100 100),(R (R Z7046 u40 40) u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3633⟩,⟨⟨(R Z695 u46 46),Z5101,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1912,Z6298,Z1912,Z1912⟩,⟨Z2965,(R (R Z7253 u46 46) u82 82),Z2965,Z2965⟩,Z3881⟩,⟨⟨Z917,(R Z5466 u100 100),Z917,Z917⟩,⟨(R u108 Z2173 108),Z6535,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3154 127),(R (R Z7549 u40 40) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4758 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,Z6042,Z1287,Z1287⟩,⟨(R u113 Z2535 113),(R Z6897 u46 46),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z7766 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z459,(R Z4963 u76 76),Z459,Z459⟩,⟨(R u86 Z1546 86),(R Z6170 u82 82),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2775 u22 22),(R (R Z7116 u92 92) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3699⟩,⟨⟨Z721,(R Z5179 u112 112),Z721,Z721⟩,⟨Z2009,(R Z6358 u88 88),Z2009,Z2009⟩,⟨Z3003,(R (R Z7290 u82 82) u118 118),Z3003,Z3003⟩,(R Z4036 u112 112)⟩,⟨⟨Z970,Z5507,Z970,Z970⟩,⟨(R u108 Z2223 108),Z6566,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3209,(R Z7593 u46 46),Z3209,Z3209⟩,(R Z4432 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4576 u100 100) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1057 86),(R (R Z5668 u100 100) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2340,Z6618,Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R (R Z7641 u92 92) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4835,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1387,(R Z6075 u40 40),Z1387,Z1387⟩,⟨Z2594,Z6970,Z2594,Z2594⟩,⟨Z3539,(R (R Z7821 u40 40) u118 118),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5032 u76 76) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 Z1723 38),(R (R Z6219 u46 46) u82 82),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2883 u40 40),Z7171,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3765⟩,⟨⟨(R u79 Z752 79),(R Z5248 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2108,(R Z6434 u46 46),Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z7422,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4680 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1154 u31 31),(R Z5781 u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6651 u40 40),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3270 63),(R (R (R Z7671 u40 40) u92 92) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z356,(R Z4898 u112 112),Z356,Z356⟩,⟨Z1464,Z6107,Z1464,Z1464⟩,⟨Z2667,(R (R Z7018 u40 40) u46 46),Z2667,Z2667⟩,Z3593⟩,⟨⟨(R u79 Z656 79),Z5061,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1813 u100 100),(R Z6266 u40 40),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2930 49),(R Z7226 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5433 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2145,(R (R Z6487 u92 92) u118 118),Z2145,Z2145⟩,⟨Z3108,(R (R Z7524 u40 40) u88 88),Z3108,Z3108⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4738 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1205 u22 22),(R Z5869 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u49 Z2518 49),(R (R Z6696 u46 46) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R Z7744 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4927 u76 76) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1503 32),Z6147,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2700,Z7067,Z2700,Z2700⟩,Z3642⟩,⟨⟨Z706,Z5125,Z706,Z706⟩,⟨(R Z1922 u102 102),Z6314,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2977,(R (R Z7258 u40 40) u82 82),Z2977,Z2977⟩,(R Z3976 u76 76)⟩,⟨⟨Z941,(R Z5472 u100 100),Z941,Z941⟩,⟨(R u108 Z2177 108),(R Z6543 u40 40),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3165 127),(R Z7554 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4767,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1333 90),Z6050,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2540 113),(R Z6907 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R Z7781 u40 40),Z3465,Z3465⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4981 u76 76) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u32 Z1617 32),(R Z6183 u82 82),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u63 Z2826 63),(R Z7133 u46 46),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3710⟩,⟨⟨(R u15 Z730 15),Z5191,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2025,(R (R Z6374 u40 40) u88 88),Z2025,Z2025⟩,⟨(R u90 Z3009 90),(R Z7317 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4044⟩,⟨⟨Z975,(R (R Z5613 u100 100) u112 112),Z975,Z975⟩,⟨(R u108 Z2271 108),(R Z6575 u40 40),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3222,Z7604,Z3222,Z3222⟩,(R Z4454 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4580 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1075,(R Z5683 u112 112),Z1075,Z1075⟩,⟨Z2344,Z6627,Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R (R Z7648 u46 46) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4846,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1392 u92 92),(R Z6086 u46 46),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2610 49),(R Z6979 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3546,(R (R Z7830 u40 40) u118 118),Z3546,Z3546⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z5040 u76 76),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6226 u82 82) u118 118),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2902,(R Z7178 u82 82),Z2902,Z2902⟩,Z3793⟩,⟨⟨(R u15 Z759 15),(R (R Z5273 u100 100) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2113,(R Z6442 u118 118),Z2113,Z2113⟩,⟨(R u127 Z3063 127),(R Z7473 u40 40),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4696 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1176 u88 88),(R Z5786 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6660 u46 46),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7677 u92 92),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R (R Z378 u4 4) u40 40),Z4902,(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨(R Z1470 u31 31),(R Z6122 u92 92),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2678,(R Z7023 u46 46),Z2678,Z2678⟩,Z3614⟩,⟨⟨(R u79 Z660 79),Z5072,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,(R Z6278 u46 46),Z1821,Z1821⟩,⟨(R u113 Z2946 113),(R (R Z7232 u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3863⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5441,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2163 108),Z6495,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3119 u92 92),(R Z7530 u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4204⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z4744 u76 76),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R Z1260 u26 26),Z5879,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2527 113),(R Z6702 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,(R (R Z7750 u40 40) u46 46),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z440 65),(R Z4935 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z6156 u46 46),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2738 113),(R Z7094 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3654⟩,⟨⟨Z712,(R (R Z5153 u100 100) u112 112),Z712,Z712⟩,⟨(R u38 Z1934 38),(R Z6336 u46 46),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2989 u26 26),(R (R Z7270 u82 82) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3998⟩,⟨⟨Z951,Z5491,Z951,Z951⟩,⟨Z2182,Z6548,Z2182,Z2182⟩,⟨Z3186,(R (R Z7566 u88 88) u118 118),Z3186,Z3186⟩,(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4801,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z6055 u92 92),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u49 Z2544 49),(R Z6914 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,(R Z7800 u40 40),Z3491,Z3491⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4987 u76 76) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6194 u82 82),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u127 Z2841 127),(R Z7141 u46 46),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3733⟩,⟨⟨(R u15 Z737 15),Z5215,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2066,(R (R Z6388 u46 46) u88 88),Z2066,Z2066⟩,⟨Z3018,(R Z7340 u92 92),Z3018,Z3018⟩,(R Z4056 u76 76)⟩,⟨⟨Z983,Z5630,Z983,Z983⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6587 u46 46),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R Z3229 u118 118),(R (R Z7614 u40 40) u46 46),(R Z3229 u118 118),(R Z3229 u118 118)⟩,Z4462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24351 ok24351)
