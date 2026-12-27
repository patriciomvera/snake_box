import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s35752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 9003074078436385194076) (lf 57349)) (node (lf 1269903) (lf 864791194952532022) (lf 1269903) (lf 1269903)) (node (lf 5973286981) (lf 1135012667535654956) (lf 5973286981) (lf 5973286981)) (node (lf 15369543845) (lf 134149814779916) (lf 15369543845) (lf 15369543845))) (node (node (lf 1677795333) (lf 3350935) (lf 1677795333) (lf 1677795333)) (node (lf 32438747504683) (lf 1080943082922508304) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970472097464516) (lf 864791189650931766) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135039063399366860) (lf 945837292588253204) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1171595) (lf 3457393) (lf 1171595) (lf 1171595)) (node (lf 6863008549520194945170) (lf 918820090991050776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713690646) (lf 12818939916) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1135043461982748852) (lf 1062939679261524004) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 963870385950048390) (lf 131954482479128) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 837755296490553372) (lf 516155) (lf 516155)) (node (lf 6241869909) (lf 120955406614536) (lf 6241869909) (lf 6241869909)) (node (lf 16980599021) (lf 129755928952906) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1204363) (lf 3473693) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 1080971125838446656) (lf 10805813393) (lf 10805813393)) (node (lf 110514207752328) (lf 131948912214060) (lf 110514207752328) (lf 110514207752328)) (node (lf 7047274569) (lf 945832894541742092) (lf 7047274569) (lf 7047274569))) (node (node (lf 2885787659) (lf 3227975) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 900799095143497744) (lf 59926403964941) (lf 59926403964941)) (node (lf 630801) (lf 9150485886046581620800) (lf 630801) (lf 630801)) (node (lf 7584211053) (lf 7231889378995314442276) (lf 7584211053) (lf 7584211053))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 864790088797028376) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401685) (lf 14765514844) (lf 5973401685) (lf 5973401685)) (node (lf 16577781943) (lf 945847188192903206) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 1080971123422527516) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 8855247889082935050268) (lf 614467) (lf 614467)) (node (lf 139103053766861) (lf 8117540244724680163336) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007727) (lf 134156257230956) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630814725) (lf 3424553) (lf 4630814725) (lf 4630814725)) (node (lf 6778429477) (lf 1135019269370642508) (lf 6778429477) (lf 6778429477)) (node (lf 15772246155) (lf 900815588623450158) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 8117306064141126238228) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740152582149) (lf 3359063) (lf 24740152582149) (lf 24740152582149)) (node (lf 16040452263) (lf 8043591143241168617488) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 1117002666804412488) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662547) (lf 115459727441956) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 783715955024183312) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 918839882200645656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901657) (lf 8707493781512778776584) (lf 8120901657) (lf 8120901657)) (node (lf 140754200477940) (lf 8117540263416377835562) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10478164982626875768844) (lf 117660831105068) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 112713432342661) (lf 9150503880653881835548) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 9002677717688710758412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 8707854102468317904964) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 1135026965952036954) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628109) (lf 7896107282434980642868) (lf 7315628109) (lf 7315628109)) (node (lf 110016382146554406048989228) (lf 120956211920916) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787525) (lf 3539297) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 8043699229632225706000) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 9150666036628746534988) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329169461) (lf 8707755005684329529380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733704834072708) (lf 10939105304) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953542837) (lf 1135019264605519896) (lf 12953542837) (lf 12953542837)) (node (lf 12765696388745191309338) (lf 8707601867903835865096) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250171) (lf 8707854092572713254962) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832345229) (lf 963877534318641198) (lf 14832345229) (lf 14832345229)) (node (lf 13490512007) (lf 1080962874132037676) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 7231889365801174908940) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 1062960569982451786) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 155659) (lf 155659)) (node (lf 1564815) (lf 963877534855512118) (lf 1564815) (lf 1564815)) (node (lf 48933166948361) (lf 981894675969933356) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 8117450174931155845132) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760533807327459983364) (lf 3473729) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 6641530507245635469328) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097415308) (lf 918834385179476022) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503521126143666995246) (lf 972858890352525332) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1187857) (lf 3178869) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 1134992876326060056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 882810541331480612) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 765703203097755686) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573015638421454868) (lf 89620667007004) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1564859) (lf 85767544471580) (lf 1564859) (lf 1564859)) (node (lf 68725718605909) (lf 7305793433487435923464) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 14093713490) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597587) (lf 3408159) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 1080973874818842696) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1117010363385823276) (lf 1663051) (lf 1663051)) (node (lf 7584161865) (lf 8707836057283482812428) (lf 7584161865) (lf 7584161865))) (node (node (lf 9597722763) (lf 3195211) (lf 9597722763) (lf 9597722763)) (node (lf 1351139264859291660) (lf 1080943082922672144) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 925713) (lf 981890277923520576) (lf 925713) (lf 925713)) (node (lf 13577380161132323242088) (lf 8117333094534983532580) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570256915) (lf 3506557) (lf 5570256915) (lf 5570256915)) (node (lf 16443154581) (lf 963869282075574296) (lf 16443154581) (lf 16443154581)) (node (lf 8120901719) (lf 1098986069003108415) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 107763548586026) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550627467) (lf 100066497314860) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 7379562406379015110684) (lf 1663171) (lf 1663171)) (node (lf 138553297944780) (lf 1062924286098735112) (lf 138553297944780) (lf 138553297944780)) (node (lf 2105591) (lf 7748542345840383574084) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 13221568645) (lf 13221568645)) (node (lf 125355399856260) (lf 119859854393428) (lf 125355399856260) (lf 125355399856260)) (node (lf 6241755211) (lf 1080959575597416494) (lf 6241755211) (lf 6241755211)) (node (lf 15772246187) (lf 91269397528596) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957888517) (lf 3359067) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384938639) (lf 7379517363785671557136) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076883) (lf 9298140907827865796680) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315731) (lf 129753378816036) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 878300893047848976) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 918844280247222296) (lf 1531963) (lf 1531963)) (node (lf 16644776150) (lf 81372987424776) (lf 16644776150) (lf 16644776150)) (node (lf 2056315) (lf 107764085456946) (lf 2056315) (lf 2056315))) (node (node (lf 10537361549) (lf 138549404860460) (lf 10537361549) (lf 10537361549)) (node (lf 918844288368394372) (lf 1134992876326518812) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876163) (lf 7305649320498383061004) (lf 1876163) (lf 1876163)) (node (lf 1056889) (lf 9003074065242245660740) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 702640708586242064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458639373) (lf 8855355988668131672116) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091627) (lf 7453367392674450538516) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918813498284261508) (lf 3342691) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031319406406334308386) (lf 963849490866536464) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045637) (lf 1080981565829988436) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676543674628493180980) (lf 9002920925262728740900) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 810733704834072708) (lf 107214463729688) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980074677) (lf 136347495596056) (lf 16980074677) (lf 16980074677)) (node (lf 138003542139083) (lf 8707610875103090622472) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 111063828348996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270351) (lf 1135002774548742190) (lf 270351) (lf 270351)) (node (lf 14430036103) (lf 900819985864507436) (lf 14430036103) (lf 14430036103)) (node (lf 7047258149) (lf 8117333081340843999244) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 9002984000946279481426) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 1138821) (lf 1138821)) (node (lf 4362346525) (lf 918841538850160698) (lf 4362346525) (lf 4362346525)) (node (lf 7047028745) (lf 112155823800364) (lf 7047028745) (lf 7047028745)) (node (lf 16040911047) (lf 891789699013197836) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 3178821) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 702640712344371216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040648847) (lf 8855337977568157040698) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 9003001981259928535060) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724190736521) (lf 3375481) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 112155286667288) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 12819185706) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 108862791794726) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 878301993364799516) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 1116978477548273692) (lf 175926223028256) (lf 175926223028256)) (node (lf 8389369941) (lf 7969885227341442498568) (lf 8389369941) (lf 8389369941)) (node (lf 16980549869) (lf 14496366680) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 112155823800355) (lf 417827) (lf 417827)) (node (lf 99740291233316286277107722) (lf 1135039055815114796) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255283307) (lf 1062926485121990668) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476787339) (lf 3244369) (lf 11476787339) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 783705505637187600) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63227757748243) (lf 918844280784126024) (lf 63227757748243) (lf 63227757748243)) (node (lf 1990771) (lf 7305712384087305895972) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 900819985864507416) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385289) (lf 6272523563778688778248) (lf 5973385289) (lf 5973385289)) (node (lf 13872528070710259515496) (lf 11409358890) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1286173) (lf 109964249595948) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 900805693018800156) (lf 55531042086981) (lf 55531042086981)) (node (lf 138553297830044) (lf 6272559594774731063308) (lf 138553297830044) (lf 138553297830044)) (node (lf 2056431) (lf 7969939303522319876164) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11074183301) (lf 3440941) (lf 11074183301) (lf 11074183301)) (node (lf 3691372583) (lf 136350381572180) (lf 3691372583) (lf 3691372583)) (node (lf 59928551710789) (lf 9150422829054728552500) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478765) (lf 97866467393556) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174669969) (lf 8855301925681393827856) (lf 16174669969) (lf 16174669969)) (node (lf 51132995625029) (lf 963882476215369804) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 7748515306650433257508) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 900827137522073616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957909018) (lf 1080973869248479256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 6272631650169745866760) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 11946229810) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813397) (lf 837765199141748782) (lf 10805813397) (lf 10805813397)) (node (lf 1630279) (lf 900815587817930796) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 8117306059743079727116) (lf 1892547) (lf 1892547)) (node (lf 1056833) (lf 1062958370959196230) (lf 1056833) (lf 1056833)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 11208351879) (lf 11208351879)) (node (lf 7046750245) (lf 819734300642705424) (lf 7046750245) (lf 7046750245)) (node (lf 112713566560397) (lf 1116991671688134708) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 8707745989688981749780) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 102816619602099) (lf 1134986279256752144) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400632900) (lf 1135026961187029076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028069) (lf 9002956954059747770404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691192343) (lf 109962102112280) (lf 3691192343) (lf 3691192343)) (node (lf 16980123805) (lf 1080983764853276696) (lf 16980123805) (lf 16980123805)) (node (lf 138003407855771) (lf 97865662087176) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227619436) (lf 13154189380) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 188431) (lf 107214463991860) (lf 188431) (lf 188431)) (node (lf 48933166964805) (lf 918836583665713196) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 107761535320076) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 1098993765584797778) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3326235) (lf 1138823) (lf 1138823)) (node (lf 270361) (lf 1080971125435793466) (lf 270361) (lf 270361)) (node (lf 119310502125705) (lf 1117004865827602476) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 8117477196528920117260) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960827576452) (lf 3293509) (lf 109960827576452) (lf 109960827576452)) (node (lf 1053944578863022218) (lf 810727101253910544) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15973531790) (lf 7527172407557188288576) (lf 15973531790) (lf 15973531790)) (node (lf 16040911023) (lf 91270471270436) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 3539321) (lf 9731940489) (lf 9731940489)) (node (lf 12148170917) (lf 136347495268376) (lf 12148170917) (lf 12148170917)) (node (lf 1108004270019068054) (lf 13289119814) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712130743) (lf 120957419880486) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 918820090991370268) (lf 6107389979) (lf 6107389979)) (node (lf 2105537) (lf 7084360458003596869660) (lf 2105537) (lf 2105537)) (node (lf 8389369885) (lf 8707773004689676255240) (lf 8389369885) (lf 8389369885)) (node (lf 1056891) (lf 129757136912476) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 1080976071694614604) (lf 1466531) (lf 1466531)) (node (lf 129207314784459) (lf 819750795330633774) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040960235) (lf 90169885884436) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3342675) (lf 13624500363) (lf 13624500363)) (node (lf 11745452199) (lf 7379508356586416799760) (lf 11745452199) (lf 11745452199)) (node (lf 133605361377491) (lf 9298077857433082495048) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 8707664933691781955620) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 10939293740) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 900822184887795736) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972287513) (lf 7453115184498247565320) (lf 48933972287513) (lf 48933972287513)) (node (lf 13872528070710125199448) (lf 8707755008982864412714) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10477894764999764770828) (lf 112163272884268) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 97926681079912863791333380) (lf 918820091528314908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 7748299120674179547148) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 8117540277710028996676) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1105927) (lf 3359023) (lf 1105927) (lf 1105927)) (node (lf 6912663591) (lf 1080981571400237142) (lf 6912663591) (lf 6912663591)) (node (lf 59928551710733) (lf 8855301945472603127860) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 108861583835156) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321394720907) (lf 3440993) (lf 86321394720907) (lf 86321394720907)) (node (lf 16107552912) (lf 8855337954478412857360) (lf 16107552912) (lf 16107552912)) (node (lf 46734814781461) (lf 1135019264605585484) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 8707745998485074772004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840616371454885892) (lf 981891930814890000) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16845856947) (lf 963882476215304216) (lf 16845856947) (lf 16845856947)) (node (lf 67626072694811) (lf 7453223270889304653832) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980598971) (lf 8117459203021131530290) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832378013) (lf 95668451049518) (lf 14832378013) (lf 14832378013)) (node (lf 12027736542807803314182) (lf 864790088797028396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 6272640659568023879692) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 8117513259410799607882) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13356032135) (lf 13356032135)) (node (lf 162734700544036) (lf 918813493921251344) (lf 162734700544036) (lf 162734700544036)) (node (lf 130306960629957) (lf 9150566944242804670516) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399416036) (lf 8707773011286746021908) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956871) (lf 3342701) (lf 9731956871) (lf 9731956871)) (node (lf 133603213615283) (lf 85764859985944) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 9298276037806919712880) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298276040563618513076) (lf 9002983975657512042532) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429642899) (lf 10939432984) (lf 14429642899) (lf 14429642899)) (node (lf 138551351525532) (lf 1135043453861691416) (lf 138551351525532) (lf 138551351525532)) (node (lf 1126020867820241050) (lf 108860778528776) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 14020102025498824900700) (lf 13288407110) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1319063) (lf 1116999922052169780) (lf 1319063) (lf 1319063)) (node (lf 4899528713) (lf 918839882200645676) (lf 4899528713) (lf 4899528713)) (node (lf 15906676933) (lf 118756651761676) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 9003002018643323879512) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 1099008059235991656) (lf 90117)) (node (lf 1564827) (lf 100066497560630) (lf 1564827) (lf 1564827)) (node (lf 7047028805) (lf 918844280247222316) (lf 7047028805) (lf 7047028805)) (node (lf 1099008066820014244) (lf 7453367388276404027404) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1677860873) (lf 3375425) (lf 1677860873) (lf 1677860873)) (node (lf 58827026571307) (lf 1116971880478343184) (lf 58827026571307) (lf 58827026571307)) (node (lf 990904631520952460) (lf 7527172402059630149686) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 8707809040083765051412) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3482023) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273753084066) (lf 85767544340504) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311441748167) (lf 105012756545548) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1098968476817358884) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 136350381572120) (lf 48929945346057) (lf 48929945346057)) (node (lf 516151) (lf 864776894657429532) (lf 516151) (lf 516151)) (node (lf 6241869901) (lf 9127657480) (lf 6241869901) (lf 6241869901)) (node (lf 16980599005) (lf 134153975529546) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1335435) (lf 3490077) (lf 1335435) (lf 1335435)) (node (lf 12953329821) (lf 918844286085726280) (lf 12953329821) (lf 12953329821)) (node (lf 972888033719779464) (lf 136347495596076) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121032805) (lf 9002956940865608237068) (lf 8121032805) (lf 8121032805))) (node (node (lf 5033271307) (lf 3260743) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 918813493921415184) (lf 59926403915789) (lf 59926403915789)) (node (lf 925769) (lf 9298059838636526469184) (lf 925769) (lf 925769)) (node (lf 7584211049) (lf 7305676355290286866468) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 900818886352863256) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882133) (lf 852031) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 9003001991155533185062) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 1135014318951071772) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 9150395794262824747036) (lf 680003) (lf 680003)) (node (lf 121510733389981) (lf 972852293282758664) (lf 121510733389981) (lf 121510733389981)) (node (lf 974959) (lf 7969885260326791331908) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 117658683621460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634058123378647646346) (lf 918829987132964910) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943787) (lf 738671709728833556) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 3408215) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452239) (lf 8855247882485865283600) (lf 16040452239) (lf 16040452239)) (node (lf 1089988771729391762) (lf 1135017065582329928) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 118758262374436) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496403) (lf 878297594512916496) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107989974220161174) (lf 105558753935384) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426767385) (lf 9002641686692668473352) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905708437720) (lf 8707836073776157229098) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 86322065875085) (lf 119857706909740) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 9298077833243826683932) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 6125057699778824273932) (lf 1892581) (lf 1892581)) (node (lf 1056893) (lf 9003002007648207601732) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4764852231) (lf 3326259) (lf 4764852231) (lf 4764852231)) (node (lf 127005338427527) (lf 1117024662070427760) (lf 127005338427527) (lf 127005338427527)) (node (lf 6241755149) (lf 8855337974269622157364) (lf 6241755149) (lf 6241755149)) (node (lf 110016824881924623630434348) (lf 9932963860) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 112710479126669) (lf 3162467) (lf 112710479126669) (lf 112710479126669)) (node (lf 32439284441139) (lf 8855355968876922372112) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610181) (lf 9298239989218691383372) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187077582389332) (lf 9002902910864219226148) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771907383428) (lf 13086588952) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953542813) (lf 117653516222488) (lf 12953542813) (lf 12953542813)) (node (lf 121510733439179) (lf 9002749773083725561864) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 9003001997752602951730) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117288054694580748428) (lf 981880387217866798) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023060679) (lf 1116991671687872556) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 7305676342096147333132) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 9003074068540780544074) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 3293461) (lf 548875) (lf 548875)) (node (lf 855771900466610318) (lf 1116992774085738550) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 57729259970569) (lf 1080973869248479276) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 882782499758440460) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 3506497) (lf 110510650499207) (lf 110510650499207)) (node (lf 90067113590792198824411146) (lf 7084252365015470014480) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040681671) (lf 1080963973643927606) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 8707836061681529323540) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957193) (lf 3277173) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 98959536521240) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 972882533879054372) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 97867675353126) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573011789929414664) (lf 107212853051420) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564855) (lf 963856087935975452) (lf 1564855) (lf 1564855)) (node (lf 51133398294557) (lf 7969876220142187741192) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050861) (lf 129756465823826) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 1117002669690388552) (lf 303139) (lf 303139)) (node (lf 50032947060747) (lf 1080983764853276716) (lf 50032947060747) (lf 50032947060747)) (node (lf 8121032777) (lf 9002983962463372509196) (lf 8121032777) (lf 8121032777))) (node (node (lf 10403029131) (lf 3244363) (lf 10403029131) (lf 10403029131)) (node (lf 1351139264859242508) (lf 1116971880478507024) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1513271052548505616) (lf 1080969471202066496) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16175194349) (lf 765702103586127908) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570453523) (lf 3539325) (lf 5570453523) (lf 5570453523)) (node (lf 134702322458773) (lf 1080962874132037656) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401625) (lf 118760074444888) (lf 5973401625) (lf 5973401625)) (node (lf 70926621122649) (lf 111062083518506) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14698111115) (lf 102265520603180) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 7527136358968959959068) (lf 1728707) (lf 1728707)) (node (lf 121510666272924) (lf 1098953083654569992) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105583) (lf 7969903274725300846660) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000375941) (lf 3326251) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682161262724) (lf 131948912214051) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7315497035) (lf 1116988373153251374) (lf 7315497035) (lf 7315497035)) (node (lf 9224444023324234301610) (lf 6567806583544469602324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 3391835) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 819734302656217104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 9150666034429723279432) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315699) (lf 134151425392676) (lf 16846315699) (lf 16846315699))) (node (node (lf 29138736029701) (lf 878301992559493136) (lf 29138736029701) (lf 29138736029701)) (node (lf 32439015923739) (lf 109956800512024) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354006221000) (lf 7748299118475156291592) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615731) (lf 115460666966066) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506572230797) (lf 810743601377476654) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412634141899923931268) (lf 8855419025868775440412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 7453223273088327909388) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 7748542346939895201862) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 79167790186512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 9150503893848021368884) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 7748515297854340235284) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918820095555379338) (lf 3211625) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 92487031301390908245950482) (lf 981863889644453904) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 1117010363385823316) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187076642734132) (lf 8117513238520078680100) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 98966516703364) (lf 100066497314840) (lf 98966516703364) (lf 98966516703364)) (node (lf 16980074653) (lf 138546787287064) (lf 16980074653) (lf 16980074653)) (node (lf 121510733373595) (lf 93467615510536) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558125) (lf 115461874925636) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 221207) (lf 1135014320159031342) (lf 221207) (lf 221207)) (node (lf 8486466154191170060422) (lf 918834384642424876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 97865930522636) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 8707854110164899299410) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 270365) (lf 107214866645050) (lf 270365) (lf 270365)) (node (lf 57730333745161) (lf 963882476215304236) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 8707754992490189996044) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3195205) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 8043483056850111528976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15973564614) (lf 918836584202731578) (lf 15973564614) (lf 15973564614)) (node (lf 1958123) (lf 9003074038853966594068) (lf 1958123) (lf 1958123))) (node (node (lf 9731956877) (lf 3424633) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 5637505048) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 891817740988891178) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130803) (lf 111061815083046) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 878304192388087836) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253865320480) (lf 1134992876326191132) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6241820701) (lf 891787499989942280) (lf 6241820701) (lf 6241820701)) (node (lf 16980549853) (lf 129756868477016) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 112161125466188) (lf 1351843) (lf 1351843)) (node (lf 14698520779) (lf 1135043453861691436) (lf 14698520779) (lf 14698520779)) (node (lf 7315742795) (lf 1098955282677825548) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3162451) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 6715425569931664982032) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 8043699260418551283784) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 7453286336677250744356) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 918834384642424856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901717) (lf 76974940848136) (lf 8120901717) (lf 8120901717)) (node (lf 13872528070710259515480) (lf 129753781469226) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 15944730714125) (lf 112155286667299) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128261) (lf 8043681221830785957916) (lf 46734412128261) (lf 46734412128261)) (node (lf 761945) (lf 81373255860236) (lf 761945) (lf 761945)) (node (lf 2056383) (lf 8117513256112264724548) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221666949) (lf 3457325) (lf 13221666949) (lf 13221666949)) (node (lf 3154436103) (lf 136352529055828) (lf 3154436103) (lf 3154436103)) (node (lf 42336231399437) (lf 7379562419573154644020) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930661) (lf 7231925398996240449556) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 81000834017453136398098442) (lf 3318163) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174817425) (lf 7527172381168909221904) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045651) (lf 981896874993287244) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867123) (lf 7969876235535350530084) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 83418980732527781374738436) (lf 918841536031588368) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957843482) (lf 1117002666804314136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398278219) (lf 6567779555349635563528) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 129754318340146) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506840682645) (lf 864786796906020910) (lf 121506840682645) (lf 121506840682645)) (node (lf 47833655336967) (lf 918829986595848236) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892515) (lf 738667311682322444) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 1098987168515031110) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 13355835527) (lf 13355835527)) (node (lf 7046750217) (lf 837748699420622864) (lf 7046750217) (lf 7046750217)) (node (lf 130306960629963) (lf 8855401024664405458996) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091597) (lf 9002893894868871446548) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3154255887) (lf 3244397) (lf 3154255887) (lf 3154255887)) (node (lf 100617462112403) (lf 9298140877041540218896) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632852) (lf 1117024657037197396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028021) (lf 8117540260117842952228) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838675991) (lf 109964249595928) (lf 5838675991) (lf 5838675991)) (node (lf 16980025501) (lf 1135026961187029016) (lf 16980025501) (lf 16980025501)) (node (lf 138003407790235) (lf 7969795155348894924808) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227619420) (lf 129755526299716) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 516111) (lf 1116991671687872547) (lf 516111) (lf 516111)) (node (lf 57729259987013) (lf 102260219002924) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 108861046964236) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 9003074072938827055186) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 1204359) (lf 1204359)) (node (lf 4362346513) (lf 1135014320964337722) (lf 4362346513) (lf 4362346513)) (node (lf 119310502109321) (lf 1135019264605519916) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108016365720617126) (lf 909804097522712588) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 819734300642869264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130855441318030) (lf 900825484228100160) (lf 130855441318030) (lf 130855441318030)) (node (lf 1958063) (lf 8707610890496253411364) (lf 1958063) (lf 1958063))) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 12148170901) (lf 138546786959384) (lf 12148170901) (lf 12148170901)) (node (lf 1108004270018969750) (lf 13557555274) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577880279) (lf 11140923430) (lf 16577880279) (lf 16577880279))) (node (node (lf 85232590957988797898440714) (lf 107212853379100) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1597507) (lf 7379508363183486566428) (lf 1597507) (lf 1597507)) (node (lf 68725718556749) (lf 9002920909869565952008) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056887) (lf 134155183489116) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 1080976068271767619) (lf 1351717) (lf 1351717)) (node (lf 120410282221707) (lf 837765193840148526) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846266603) (lf 7231862348601457147924) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 7527082309176361648144) (lf 11745452175) (lf 11745452175)) (node (lf 133605092909203) (lf 963880277192114248) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 107763145932836) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 107212047581200) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 918836583665713176) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426865689) (lf 7748263089678137262088) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775554777) (lf 9002920928561263624234) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127537679366701088780) (lf 10939433004) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115941660810297348) (lf 7896125283639350624284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 8117234002149041668108) (lf 876647) (lf 876647)) (node (lf 1153058960071049406) (lf 972885278631592004) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 1006706695) (lf 3408175) (lf 1006706695) (lf 1006706695)) (node (lf 56628540137479) (lf 1117010366271782998) (lf 56628540137479) (lf 56628540137479)) (node (lf 6241755205) (lf 9150449850652492824628) (lf 6241755205) (lf 6241755205)) (node (lf 62129722466349) (lf 111060607123476) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787531) (lf 3473761) (lf 112709673787531) (lf 112709673787531)) (node (lf 131954281660560) (lf 9150485859658302554128) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158293) (lf 9150548943038434689100) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867061) (lf 9002893903664964468772) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371656237060) (lf 1080971122617221136) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550758555) (lf 981896874993221656) (lf 12550758555) (lf 12550758555)) (node (lf 12765696388745191374922) (lf 7748371176069194350600) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16846315739) (lf 972875383026942002) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312397) (lf 95663149309998) (lf 10537312397) (lf 10537312397)) (node (lf 98531217821732469624815622) (lf 900818886352863276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 91268860657676) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 9002956974950468698186) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7305658333200028598407) (lf 3473723) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 162734700544008) (lf 79170474541072) (lf 162734700544008) (lf 162734700544008)) (node (lf 121509793800333) (lf 9150666023434607001652) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 9002920916466635718676) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11745239183) (lf 3211631) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 810733698323546136) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104419557713788998) (lf 9127321608) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1135043461982863540) (lf 990882084955062308) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12282159239) (lf 13086916632) (lf 12282159239) (lf 12282159239)) (node (lf 138550948823196) (lf 783712100156801052) (lf 138550948823196) (lf 138550948823196)) (node (lf 1126020867820175514) (lf 111059801817096) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139105067245805) (lf 118760812511306) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319055) (lf 1135014320561684532) (lf 1319055) (lf 1319055)) (node (lf 57730333745223) (lf 105558753935404) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 120955675049996) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 1062968266563846232) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 155653) (lf 155653)) (node (lf 1237135) (lf 107214598209590) (lf 1237135) (lf 1237135)) (node (lf 4899512329) (lf 109956800512044) (lf 4899512329) (lf 4899512329)) (node (lf 1892455) (lf 7748515293456293724172) (lf 1892455) (lf 1892455))) (node (node (lf 4899086345) (lf 3408193) (lf 4899086345) (lf 4899086345)) (node (lf 32438613270539) (lf 1134986279256260624) (lf 32438613270539) (lf 32438613270539)) (node (lf 1062962225558880396) (lf 900819986669961270) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210991) (lf 9002956945263654748180) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171591) (lf 3506545) (lf 1171591) (lf 1171591)) (node (lf 8929043885775664726162) (lf 981870486713761816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415315) (lf 11006369828) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147507) (lf 9003074047650059616292) (lf 8121147507) (lf 8121147507))) (node (node (lf 48929945329673) (lf 136352529055768) (lf 48929945329673) (lf 48929945329673)) (node (lf 516143) (lf 900805692213264412) (lf 516143) (lf 516143)) (node (lf 8389369947) (lf 129751499767816) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719085) (lf 118761349382226) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3522845) (lf 1597579) (lf 1597579)) (node (lf 12953329809) (lf 109956800512035) (lf 12953329809) (lf 12953329809)) (node (lf 118760746303624) (lf 138546787287084) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642313) (lf 8117540246923703418892) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885804043) (lf 3293511) (lf 2885804043) (lf 2885804043)) (node (lf 1351104630041640972) (lf 79170474704912) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 598033) (lf 918839882737614912) (lf 598033) (lf 598033)) (node (lf 7584194665) (lf 7748398213060121411620) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570207763) (lf 3441021) (lf 5570207763) (lf 5570207763)) (node (lf 12148056213) (lf 918833285130780696) (lf 12148056213) (lf 12148056213)) (node (lf 48934106603545) (lf 1564776) (lf 48934106603545) (lf 48934106603545)) (node (lf 9150697582724241866934) (lf 1062940778773151782) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 95668450738220) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 7527091322972686172188) (lf 1614019) (lf 1614019)) (node (lf 139103053766813) (lf 8707836055084459556872) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093889000144529899582) (lf 891820485338775620) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 10000343173) (lf 3522857) (lf 10000343173) (lf 10000343173)) (node (lf 98967120789636) (lf 117660831105108) (lf 98967120789636) (lf 98967120789636)) (node (lf 1679437) (lf 963865983540953134) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 8707601874500905631764) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143965709) (lf 3424599) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218744414351) (lf 9150395787665754980368) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 9150548940839411433544) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880275) (lf 120957285662756) (lf 16577880275) (lf 16577880275))) (node (node (lf 29138736029715) (lf 810727101253836816) (lf 29138736029715) (lf 29138736029715)) (node (lf 1107989974220062870) (lf 963875879145439256) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762043081) (lf 6051198663690790535176) (lf 136903762043081) (lf 136903762043081)) (node (lf 140754200477912) (lf 8707854088174666743850) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10537361557) (lf 131952334995500) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311429) (lf 981870486714220572) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 1062957271447568452) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764917767) (lf 3375413) (lf 4764917767) (lf 4764917767)) (node (lf 819750800901554310) (lf 1135039060579942512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315496973) (lf 9150485879449511854132) (lf 7315496973) (lf 7315496973)) (node (lf 110016824868412175078228012) (lf 129752305074196) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112710479093893) (lf 3260771) (lf 112710479093893) (lf 112710479093893)) (node (lf 32439150206995) (lf 9150503874056812068880) (lf 32439150206995) (lf 32439150206995)) (node (lf 48933972254741) (lf 9298276018015710412876) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676557187077582389300) (lf 7969903257133114802212) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 98966516703378) (lf 95668450738200) (lf 98966516703378) (lf 98966516703378)) (node (lf 16980123835) (lf 119852807913496) (lf 16980123835) (lf 16980123835)) (node (lf 138003542139091) (lf 91268592222216) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 1098976173398753330) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270363) (lf 1080959579020197934) (lf 270363) (lf 270363)) (node (lf 118210990497927) (lf 1135006070465789996) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 7748398199865981878284) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 8117540285406610391122) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 1135007172595253302) (lf 2214830105) (lf 2214830105)) (node (lf 7047159881) (lf 1117002666804314156) (lf 7047159881) (lf 7047159881)) (node (lf 7449927719) (lf 8707745985290935238668) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499205) (lf 3522881) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884478223274941366282) (lf 7379400270195359711248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13624729743) (lf 7527172404258653405242) (lf 13624729743) (lf 13624729743)) (node (lf 16175194343) (lf 9002983966861419020308) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 3309941) (lf 2214731789) (lf 2214731789)) (node (lf 29140480991253) (lf 105557411594264) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 11140587558) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896983) (lf 8117369124431514189862) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330573015638421454856) (lf 783715955829489692) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564847) (lf 981870486713892892) (lf 1564847) (lf 1564847)) (node (lf 68725718605853) (lf 882780300735184904) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 134154512400466) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1089541) (lf 3490079) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 1117002671837872200) (lf 319523) (lf 319523)) (node (lf 12175256454401242972170) (lf 1135026961187029036) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 108807751488355205487820872) (lf 8707854071681992327180) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476770955) (lf 3293515) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 1134986279256424464) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1116998268757901376) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 97867541135396) (lf 17248952557) (lf 17248952557))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 1116991671687872536) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106505241) (lf 5460866824533992112136) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528306077785) (lf 118758665027626) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698373275) (lf 105564055535660) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 864776895999770652) (lf 1613893) (lf 1613893)) (node (lf 138553297944732) (lf 9003074032256896827400) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 8117477227315245695044) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074117765) (lf 3375405) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682161262724) (lf 131948912214083) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5167996941) (lf 1135002771931168814) (lf 5167996941) (lf 5167996941)) (node (lf 1941613) (lf 93468420816916) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953444497) (lf 837748701165731856) (lf 12953444497) (lf 12953444497)) (node (lf 64327403610195) (lf 9298239987019668127816) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 7305793448880598712356) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801155093) (lf 878304191582781456) (lf 46732801155093) (lf 46732801155093)) (node (lf 11584834533905444192282) (lf 963880277192015896) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136354006221000) (lf 7969660047360073564168) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615707) (lf 118759201898546) (lf 8389615707) (lf 8389615707))) (node (node (lf 14832345243) (lf 819750800632234030) (lf 14832345243) (lf 14832345243)) (node (lf 1026930679425286276) (lf 9298140883638609985564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 7748371178268217606156) (lf 1925351) (lf 1925351)) (node (lf 1056881) (lf 972886378143219782) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 783705503086870544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 981883680853753908) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127639757) (lf 7969876226739257507860) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918820095354028164) (lf 3309929) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 92487031319405306755432466) (lf 1080943082922999824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 1135024762163740756) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 945846088681275428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 107214597963800) (lf 1237015) (lf 1237015)) (node (lf 12953493661) (lf 1080981565829988376) (lf 12953493661) (lf 12953493661)) (node (lf 138003407855819) (lf 7748398197666958622728) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 118760409858116) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 819754099167117364) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 100061195714604) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 7231925394598193938444) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 9003002015344788996178) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3473689) (lf 1335429) (lf 1335429)) (node (lf 2214797329) (lf 963877535123947578) (lf 2214797329) (lf 2214797329)) (node (lf 119310502125765) (lf 981896874993221676) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 9002902897670079692812) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960357789828) (lf 3227973) (lf 109960357789828) (lf 109960357789828)) (node (lf 1053944579064422562) (lf 8855139796094808195088) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13557612686) (lf 1080966172667183162) (lf 13557612686) (lf 13557612686)) (node (lf 16040943791) (lf 6272640672762163413028) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956873) (lf 3449251) (lf 9731956873) (lf 9731956873)) (node (lf 1387172460461703204) (lf 117653515894808) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1108004270019068102) (lf 13153894463) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130791) (lf 115459861659686) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 918820090991108124) (lf 6107144219) (lf 6107144219)) (node (lf 1441222253865320480) (lf 7527055294175667142684) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 8389369933) (lf 8707754990291166740488) (lf 8389369933) (lf 8389369933)) (node (lf 16980484317) (lf 134154915053656) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 112163272949836) (lf 1368227) (lf 1368227)) (node (lf 15772262603) (lf 810743596075876398) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 9003074034455920082956) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3277139) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 6862999522521609830416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 8855355999663247949896) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 7969795170742057713700) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 100061195714584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385241) (lf 7231754255613330292744) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466164312) (lf 134151828045866) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888187405) (lf 112161125400620) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115943860034904130) (lf 8855337961075482624028) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585337443753328672) (lf 7231790286609372577804) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2023663) (lf 8707809066472044118084) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221798021) (lf 3506477) (lf 13221798021) (lf 13221798021)) (node (lf 6912598055) (lf 138551552344148) (lf 6912598055) (lf 6912598055)) (node (lf 59929625469003) (lf 7527136372163099492404) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722662957) (lf 7969795161945964691476) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 81000834017453136196747268) (lf 3375457) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12886327440) (lf 900799095949033488) (lf 12886327440) (lf 12886327440)) (node (lf 51132995624981) (lf 1080976068271833164) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329415253) (lf 8117450188125295378468) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83418980840616371656237074) (lf 107212048072720) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12550824107) (lf 1135017065582231576) (lf 12550824107) (lf 12550824107)) (node (lf 67626206978131) (lf 90169080578056) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599019) (lf 134152364916786) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813389) (lf 918841538044854318) (lf 10805813389) (lf 10805813389)) (node (lf 12027736550504451858498) (lf 95663149137964) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990891) (lf 8707601870102859120652) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 9003074066341757288518) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 11208417415) (lf 11208417415)) (node (lf 7046733833) (lf 864770297587499024) (lf 7046733833) (lf 7046733833)) (node (lf 121509793849485) (lf 9150548929844295155764) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127590605) (lf 7969885233938512265236) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154239495) (lf 3260781) (lf 3154239495) (lf 3154239495)) (node (lf 133602945179827) (lf 9150666003643397701648) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400518164) (lf 1135039055815114836) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641205941) (lf 972867686445547556) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838921751) (lf 112161125400600) (lf 5838921751) (lf 5838921751)) (node (lf 105565599989916) (lf 1117024657037197336) (lf 105565599989916) (lf 105565599989916)) (node (lf 1126020867820241098) (lf 9002812823478508863496) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14020102025499227553884) (lf 134153572876356) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10551816850932691550222) (lf 1116991674574110772) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 40136939708425) (lf 1080966172666970156) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 111060070252556) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 990910672257384536) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 1335431) (lf 1335431)) (node (lf 270353) (lf 900827140743299136) (lf 270353) (lf 270353)) (node (lf 118760746303684) (lf 117653516222508) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584161895) (lf 9002920912068589207564) (lf 7584161895) (lf 7584161895))) (node (node (lf 1006739467) (lf 3162439) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 837748699420786704) (lf 24741897609229) (lf 24741897609229)) (node (lf 630857) (lf 7896107289032050409536) (lf 630857) (lf 630857)) (node (lf 1974385) (lf 6567806592340562624548) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 3219847) (lf 10805715081) (lf 10805715081)) (node (lf 16443154611) (lf 918829986595848216) (lf 16443154611) (lf 16443154611)) (node (lf 1108003719927611542) (lf 14496235583) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880247) (lf 129753513033766) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 963877533110681628) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 7527082315773431414812) (lf 565315) (lf 565315)) (node (lf 51132995575837) (lf 945830695518486536) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056879) (lf 15838576744) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 3557138469) (lf 1117004868713644108) (lf 3557138469) (lf 3557138469)) (node (lf 15772377291) (lf 864786791604420654) (lf 15772377291) (lf 15772377291)) (node (lf 15906726091) (lf 7748371182666264117268) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 810727103401459728) (lf 16040452267) (lf 16040452267)) (node (lf 133605361344659) (lf 981894675970031688) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577896691) (lf 108862657576996) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 878287698908119056) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 102260219002904) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901705) (lf 8117197971152999383048) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283609) (lf 945849387216158762) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10478164982626875818004) (lf 13086916652) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 97926681115943859833552900) (lf 8043699236229295472668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 666609717644263436) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 8707836088069808390212) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617319431) (lf 3440943) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 1135024766928781398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315497029) (lf 7527172400960118521908) (lf 7315497029) (lf 7315497029)) (node (lf 68726792233005) (lf 115458653700116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093899) (lf 3490145) (lf 112710479093899) (lf 112710479093899)) (node (lf 131954281660560) (lf 9298059812248247402512) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076869) (lf 8855419052257054507084) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306045013) (lf 8117459195324550135844) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 99516339626131) (lf 1116999919636250640) (lf 99516339626131) (lf 99516339626131)) (node (lf 16845856939) (lf 1080976068271767576) (lf 16845856939) (lf 16845856939)) (node (lf 12765561280206010400794) (lf 8117306057544056471560) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846315707) (lf 9002983983354093436978) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572181645) (lf 107214061338670) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430052551) (lf 918833285130780716) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 8707610877302113878028) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 9002983996548232970314) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 162734700527624) (lf 963849490866044944) (lf 162734700527624) (lf 162734700527624)) (node (lf 130305886822541) (lf 9298239976024551850036) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399416012) (lf 7969939277134040809492) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1187983) (lf 3285391) (lf 1187983) (lf 1187983)) (node (lf 133603213631667) (lf 864776894657298456) (lf 133603213631667) (lf 133603213631667)) (node (lf 12617969311018801217558) (lf 882810539452432392) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1117027414004498612) (lf 8707854084876131860516) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429642887) (lf 117658683621400) (lf 14429642887) (lf 14429642887)) (node (lf 138551351476380) (lf 810733698323677212) (lf 138551351476380) (lf 138551351476380)) (node (lf 1126020317460381850) (lf 115457848393736) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980599029) (lf 120959835799626) (lf 16980599029) (lf 16980599029))) (node (node (lf 1564833) (lf 837769597188259894) (lf 1564833) (lf 1564833)) (node (lf 48933166964745) (lf 1080969471201902636) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 9396092940) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 1098997064119681112) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 155655) (lf 155655)) (node (lf 1564823) (lf 963870386754863158) (lf 1564823) (lf 1564823)) (node (lf 57730333745221) (lf 963880277192015916) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 7969876222341210996748) (lf 7449944167) (lf 7449944167))) (node (node (lf 4899151881) (lf 3440961) (lf 4899151881) (lf 4899151881)) (node (lf 58827831877675) (lf 702640709660016656) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097464460) (lf 9298059833138968330294) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449960495) (lf 8117540251321749930004) (lf 7449960495) (lf 7449960495))) (node (node (lf 1433743) (lf 3539313) (lf 1433743) (lf 1433743)) (node (lf 8929061900174174208146) (lf 1080949679992307736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748119) (lf 12819136548) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 93469628776486) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330320810210796666888) (lf 138551552344088) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581247) (lf 918820090991181852) (lf 1581247) (lf 1581247)) (node (lf 6241869853) (lf 134149546344456) (lf 6241869853) (lf 6241869853)) (node (lf 17249050869) (lf 120960372670546) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1335443) (lf 3359007) (lf 1335443) (lf 1335443)) (node (lf 105563922071696) (lf 109962102210632) (lf 105563922071696) (lf 105563922071696)) (node (lf 118760746287240) (lf 1080981565829988396) (lf 118760746287240) (lf 118760746287240)) (node (lf 8121098345) (lf 972854492306014220) (lf 8121098345) (lf 8121098345))) (node (node (lf 5033517067) (lf 3162443) (lf 5033517067) (lf 5033517067)) (node (lf 1351139264859291684) (lf 963849490866208784) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 7583899665) (lf 963875879145603136) (lf 7583899665) (lf 7583899665)) (node (lf 8657969257) (lf 7969759141945038684196) (lf 8657969257) (lf 8657969257))) (node (node (lf 3422773267) (lf 3473789) (lf 3422773267) (lf 3422773267)) (node (lf 16443154597) (lf 98961684070424) (lf 16443154597) (lf 16443154597)) (node (lf 5973401673) (lf 107764958167108) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 97867943788586) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 98966985670700) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 7527109337371195686940) (lf 1630403) (lf 1630403)) (node (lf 139103053652125) (lf 9003001974662858768392) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105595) (lf 9002902928456405270596) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 11074084997) (lf 11074084997)) (node (lf 125356406513826) (lf 119857706909780) (lf 125356406513826) (lf 125356406513826)) (node (lf 5167996997) (lf 981880382318870574) (lf 5167996997) (lf 5167996997)) (node (lf 16846250155) (lf 9002749779680795328532) (lf 16846250155) (lf 16846250155))) (node (node (lf 42334217707533) (lf 3490135) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 9297969740255699828752) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 8855419050058031251528) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 11006705700) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 810727102260609040) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 1080969471201902616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376776) (lf 6567707497755597504520) (lf 14564376776) (lf 14564376776)) (node (lf 140754200461528) (lf 9003001993354556440618) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 121506572230805) (lf 136350381572140) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026932878649893058) (lf 1080949679992766492) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990885) (lf 7231862344203410636812) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 1098986069003403332) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652258) (lf 1135043458626453624) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625468997) (lf 918833285667848244) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623227781164) (lf 134150351650836) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 702640716170477700) (lf 3309923) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878454323) (lf 9298077826646756917264) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327403610133) (lf 981902372551442516) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434528969722038816768052) (lf 8707773020082839044132) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 98966046916740) (lf 107214061027352) (lf 98966046916740) (lf 98966046916740)) (node (lf 12550840477) (lf 131948912214040) (lf 12550840477) (lf 12550840477)) (node (lf 121510733439131) (lf 7748380183268449107976) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 108864805060676) (lf 2072701) (lf 2072701))) (node (node (lf 270359) (lf 1116988376039227438) (lf 270359) (lf 270359)) (node (lf 15503909063) (lf 864791188308672556) (lf 15503909063) (lf 15503909063)) (node (lf 7047258181) (lf 7969759128750899150860) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 8707836095766389784658) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 1106053) (lf 1106053)) (node (lf 2214830097) (lf 1135014320695902262) (lf 2214830097) (lf 2214830097)) (node (lf 5973286921) (lf 1135017065582231596) (lf 5973286921) (lf 5973286921)) (node (lf 6912794663) (lf 9002893890470824935436) (lf 6912794663) (lf 6912794663))) (node (node (lf 79174032212100) (lf 3547567) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532266470469812234) (lf 7526974222785304559632) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040681615) (lf 900822185693216826) (lf 16040681615) (lf 16040681615)) (node (lf 1974511) (lf 8707854076080038838292) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64324987412517) (lf 109955994976280) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 12819152934) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798679) (lf 107763280150566) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421438472) (lf 878297595318222876) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1581121) (lf 1080949679992438812) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 9002893888271801679880) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527069) (lf 120960775323736) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3522847) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 1135017068199903304) (lf 352291) (lf 352291)) (node (lf 12175328511995280900106) (lf 1117024657037197356) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449976939) (lf 9003001976861882023948) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3211601) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 6641611572038928285712) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033618231379) (lf 1135012667535818816) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541484) (lf 7231925407792333471780) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 864791188308672536) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 6051162634893771505672) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950943320) (lf 120957688315946) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8043618171440365453450) (lf 109962102112300) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412161093) (lf 7527172387765978988572) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135028616763637916) (lf 6051198665889813790732) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056439) (lf 9002920942854914785348) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 131954482479188) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 8855274923874838855732) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930667) (lf 9002776801278559600660) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174817455) (lf 7379562399781945344016) (lf 16174817455) (lf 16174817455)) (node (lf 48933972369429) (lf 9298276015816687157320) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056519836713138) (lf 7453367401470543560740) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 878307490117713936) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909034) (lf 981894675969933336) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16644776136) (lf 9002677715489687502856) (lf 16644776136) (lf 16644776136)) (node (lf 8389615675) (lf 120958225186866) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223348365) (lf 878301994572759086) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 9298239962830412316700) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 7969732107153134878732) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 9003002008747719229510) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 13355786375) (lf 13355786375)) (node (lf 2617548809) (lf 810727101253746704) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871749) (lf 1080962874132299828) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 8117450179329202356244) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918820095555379332) (lf 3178861) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 92487031319406406267060242) (lf 1116971880478834704) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327135043605) (lf 1080983764853276756) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320629) (lf 8707809048879858073636) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1677910023) (lf 107214866432024) (lf 1677910023) (lf 1677910023)) (node (lf 16980123829) (lf 1117010363385823256) (lf 16980123829) (lf 16980123829)) (node (lf 120410684874907) (lf 8707628889501600137224) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 120959433146436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 516123) (lf 878304193998700596) (lf 516123) (lf 516123)) (node (lf 4899528773) (lf 1080963973643681836) (lf 4899528773) (lf 4899528773)) (node (lf 7315693605) (lf 801717706465624076) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 1062964968028962898) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 4362346521) (lf 981891933633462330) (lf 4362346521) (lf 4362346521)) (node (lf 110514274869385) (lf 1080976068271767596) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 7748542315054057996300) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960827576454) (lf 3260741) (lf 109960827576454) (lf 109960827576454)) (node (lf 1053937981793255562) (lf 9150287701274697891856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15973564558) (lf 1135009369000935482) (lf 15973564558) (lf 15973564558)) (node (lf 1958119) (lf 6567788577942053109796) (lf 1958119) (lf 1958119))) (node (node (lf 88520417976457) (lf 3506553) (lf 88520417976457) (lf 88520417976457)) (node (lf 1387172460461703188) (lf 131948911886360) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 972895731106496662) (lf 13154902084) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712130775) (lf 118758396592166) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959644179) (lf 918823944650850332) (lf 3959644179) (lf 3959644179)) (node (lf 1581217) (lf 783712102706954268) (lf 1581217) (lf 1581217)) (node (lf 6241755165) (lf 9002902895471056437256) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131228) (lf 14764802140) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 981896882039767116) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 9150395804158429397038) (lf 13758980235) (lf 13758980235)) (node (lf 7181262891) (lf 6272631656766815633428) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3293523) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 7084360451406527102992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222074355730) (lf 9150503904843137646664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332435) (lf 801730900605157412) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 1080963973643681816) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426865737) (lf 7305541231908302716936) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872528070710259417176) (lf 8707746001783609655338) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 51129237020685) (lf 112155286855724) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926090784102505085681668) (lf 9298059818845317169180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 7453151215494289850380) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 9002956971651933814852) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7231862348606289805445) (lf 3522861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691307015) (lf 981902379597906006) (lf 3691307015) (lf 3691307015)) (node (lf 51132458688525) (lf 864790090139303988) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930637) (lf 107762072190996) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81000834017453136398098436) (lf 3408225) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16107700398) (lf 8043681215233716191248) (lf 16107700398) (lf 16107700398)) (node (lf 64327135158341) (lf 1117004865827668044) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867109) (lf 882795693897973796) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 83418980840614172431630340) (lf 963877532305375248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824091) (lf 112155823800344) (lf 12550824091) (lf 12550824091)) (node (lf 51133398278171) (lf 7305649318299359805448) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599003) (lf 9002893911361545863218) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682637) (lf 95663149137955) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027664485213765386246) (lf 963865983540641836) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925315) (lf 9002749775282748817420) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 7969939306820854759498) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 162730271342600) (lf 900799095143333904) (lf 162730271342600) (lf 162730271342600)) (node (lf 130305886871693) (lf 8855419039062914973748) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 7748542319452104507412) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731956875) (lf 3309933) (lf 9731956875) (lf 9731956875)) (node (lf 102816485367955) (lf 9298239956233342550032) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 9298239996915272777818) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 8707836070477622345764) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159251) (lf 112163272884248) (lf 12282159251) (lf 12282159251)) (node (lf 138551351525556) (lf 1135039055815114776) (lf 138551351525556) (lf 138551351525556)) (node (lf 990912328639266970) (lf 107761266884616) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 14020088513050675347548) (lf 118760544075846) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1319067) (lf 1116991671687995444) (lf 1319067) (lf 1319067)) (node (lf 7047028807) (lf 900825483422728236) (lf 7047028807) (lf 7047028807)) (node (lf 16443613413) (lf 115458116829196) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 8707854113463434182744) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 1597575) (lf 1597575)) (node (lf 532513) (lf 105564055699520) (lf 532513) (lf 532513)) (node (lf 972888033719779464) (lf 119852807913516) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121032807) (lf 8117513225325939146764) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812045835) (lf 3211591) (lf 1812045835) (lf 1812045835)) (node (lf 59926403964965) (lf 864770297587662864) (lf 59926403964965) (lf 59926403964965)) (node (lf 925773) (lf 8855337980866691924032) (lf 925773) (lf 925773)) (node (lf 62129856946281) (lf 93469494558756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 720655664502898824) (lf 3375485) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 99517816152213) (lf 95663149137944) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 14497079384) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 134151559610406) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 981891931620196380) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 810733700471226396) (lf 581699) (lf 581699)) (node (lf 68725718556701) (lf 8707809033486695284744) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 16375513192) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630683653) (lf 3375401) (lf 4630683653) (lf 4630683653)) (node (lf 3557072901) (lf 1135019267223158860) (lf 3557072901) (lf 3557072901)) (node (lf 14698504331) (lf 7527172397661583638574) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 7969732111551181389844) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740152582155) (lf 3490133) (lf 24740152582155) (lf 24740152582155)) (node (lf 11745419407) (lf 7896017190651223769104) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 1080973869248577608) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 111061680865316) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 89619861700624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 900825483422728216) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973286937) (lf 630578721601978376) (lf 5973286937) (lf 5973286937)) (node (lf 1153058410315284696) (lf 9002956957358282653738) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10478164982626875817996) (lf 117658683621420) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125907840344261) (lf 8855355975473992138780) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 8707529812508821061644) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 9002983993249698086980) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 1080983770423492698) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167947789) (lf 900818887158333492) (lf 5167947789) (lf 5167947789)) (node (lf 110016824881924623630630988) (lf 118757188632596) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (node (lf 16107700368) (lf 918813494458548240) (lf 16107700368) (lf 16107700368)) (node (lf 64327672078421) (lf 9298140910026889052236) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528305913909) (lf 891802893152731172) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99516339626117) (lf 1135014318145765392) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227823600260169882) (lf 1117004865827602456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388745191374874) (lf 738665112659066888) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250203) (lf 990889781536456754) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832345237) (lf 963865988708352046) (lf 14832345237) (lf 14832345237)) (node (lf 15503794375) (lf 98961684070444) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 93467883945996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157563659344281792) (lf 9003002010946742485066) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1677795335) (lf 3522875) (lf 1677795335) (lf 1677795335)) (node (lf 1400875) (lf 981863889643962384) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 9298276004821570879540) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598604) (lf 8117513229723985657876) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222795) (lf 3441009) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 900805692213133336) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104419557713788950) (lf 105012488110088) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1135041812513980596) (lf 9003001990056021557284) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429905047) (lf 117660831105048) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 819740897712635932) (lf 532543) (lf 532543)) (node (lf 1810525) (lf 118756383326216) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 13556842570) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269911) (lf 878304194132918326) (lf 1269911) (lf 1269911)) (node (lf 57729259986953) (lf 1116998268757737516) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 129751768203276) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 9003074076237361938520) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p35752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c1878e5f1e9a0114098802a8223044422290451f2a17242e290c910621f8c45990c5008601146fc8e5f08a611a42778f7b1f1e41cc22150c5a19220e43f78899217e3b0c020839d113a41147ca85e10b96172401590c51cbe13bc20183baa18b048441c87ef113220c43f188b3073a41147ca85e1026204cc7a68f850d6a135c25983bb09ee4312864c111088a42fc7618041045622742f0824321123cb414e8df91013010c08c80e8822342fc7618041073a08ac44e90451f2a044402180451bf2397c84188990fde20e483c829d2185044685f8ec3008222748228f950bc2172c2e4802b2196225c44c87eb0fde202441c81112187422479641118082430c0908d1f053a37e408881191cbe039c18984ef03620562861c22b048641e41878e5f02623d3285fc89d0b961724023802b0bf63e4c3008f6d208a3e542f090bf1bf211ac01d90c32196432412250cb873a420c1de8e5f09ae04cc7c250c9861618047b685fb1f2611ac2e585c9008e00ac0908f950bc2171444888950fc61fa443088f306323d3411886b505da0d2414c8f2d218f18d41508660a18b17242e183ed07e60fac7bb50c38bf643063528f92a17f227408c8047011d42ce18582448223045c0ed905f0222039a44ec5cb001e227485986011eda00fc81dd03b1cbd42ce44e8ec3007242cc6fc50b58bf617e476180411ed922762e585c51a3e42d4796889d1bf20a640358069001e045c854c35b041522760368f17215a3db48548ec30bf63e4c0378f7707e618241cf80590bc211ac1dc88910fc622741ec50bda12e3d3285dc8952173243c47950b580da3c5c8568f6d21523b0c2fd8f930c6a01bc7bb83f3045a0e7c2f090b5216637e423580a10772224444a87e30fd2211c3fd88f3051a034433082ad021242de34e82d8a16701ac034800f1a3e42ca08bc1d5022e039a85ac06b00d2003c68f82a11bf242ce08c80e7216307540e4820aa15b18041388ec2a157180476150a980da42a2853c4c31f0942862e585c5052d41162fb8f932142429c82285ff1d8617f47b68041045617dc7c985e10b9617242e18d1f2156090c185827104ea3c5c6bf806d211209ac1348f2d057e42bc72f830d1e9a0ce4858802b027242b410550b18c6a0e742f085cb0b8e004c02183071bf20d2423580a1051e0ee4846d08d108d42be2e585c9008a00ac82f90ad823a023a855d0450bfe3b0c2fb8f930b96171414f8f2d052e0ae4854c2711e2d429e2fe84031ed942262e585c304e24222822c5ff1d8617f47b68041073a17dc7c985e1214a411484883b8a08b17fc76185f71f26421c04d80190456172c2e188910fc6211c1388f1704d20ae415690451e594296228846b21473dec0578df8a14320e43f788990bfe3b0c2fe8f6d00820e742f090a108ba0ee2850c5fd21223db245ac8b509da136c84fcf8f0ac63e1245ac8b5121641cc374876d1f1d42763f5890b0dd1426e7c8822b0bc2172c2e485c70b86347c83c82431cbe09d4138830b00a604c46bf8f17060e0c14036833904d20d5c01580ff041607440b050998e4605fc1a150978b96171c18c8355060d4256150829d1f2617ec76150939f0a158c262509188063e42847c8a7211b246c448508b8d4a1982844cf17057209a281bc5f91f26180476190871f22178404d83a10d4a198481b842ea10f0a7c1518f2d015a37e2842c39d2106397c0108011076a0ee4274803b1f1e37e40ee8162a10717c401f84ef077942062ed85c720ff11ec1e7507d8d961d8c183507b89b604940ac50798be60c4c12150778e4605fc28c5075842607d42da8827125e2352839c5510ac63e141d186b3024a12d2838c83720df23f4404506d914e246c3fb506b809e0f2a834c1730e12063439b9067902e237c48b4667870605c438583370e6e21a4497891082d71d5c2bc416582d6004c0b24099815a039a04bc099001e025a331c6670b72198a832d05f02c1418e1938e66a0c302b415c8296a0bf04bc096820aa0bb144c392505b90c2246c48450598d36125a82bc69b09350f261d283c8a0ab01dc015501b84720c8c80d5053a056082a452c8d31149414615c82d8a09f246c453504d874a0f3a825c7e3113940d61d29034a093246c4235047861605a244fc89f1151411631a828ca08708cc81d50418fd622d281fc60907b140f623c83ce91d71f94475503b864a091244fc7e5113d40e61d283cc909322b44245037914e246c47750358bfa0f3a819c233048922b63f788ac849308cc1244e0b9c16374a41ec91b107940c6119824c9c171804705502f91b620064818800a05b088406f81e28d0305e40be802a8cfb1a042e2867ca05705ec0bb802aa0531d5c813c1a30af1409603c826aa04710cc24b41f383e607b43a783530eea408643a892f123d0e561bf83948e03030c08746fb8e02171c37d42c5846a0b14149501f8a6a14cc2908b6ea03b407426484dd1ed540767b684d11f09406e09886c30609406680c8f6f08a63df280cc45708d23da266dcb5f0a56336a80bc19f0346110a80ad0151f0211ac7b4501588b2114c7b9501389d213447c6501189522b4a56cc4a115b1403e03880750415401e0279006a01b012c0b4500b8996137473f5009a012402c01780331b5d402e8048d45007234b2804c031006e00f4697500788e20f3a802c21f0725) (ReplayFast.packedGroup 6 0x1b0c1af50e580764382871c22f014e0a3a126c233049943862f683bca11b11ac2f68635073a08bc050803b051e42341de489991a62262125c60100aa092a86fc5ff0df14376092803d0626136c83c9071a0e2055a405c8d3101509160268244849b013412650db8bee1e4437c50d98f261bea86bc39d08d206dc84187e921ab226c406c8811019434e3d887a721a317ec35750cf80aa0922866c5cd0b9e1d92862c5c50b8e1d92812c6192049430e0a781bca15b14cc2da43938f8a0e4a195c233065642b285fc39d08ba17b41dc48b5814222d285ec5ef0c6a08bc05090c9051a412441850b5982a1f4c3dd50b3830a139c0ab50af814e0a32430c91b10c142b6028824aa15703f408f50a79e1e09bc75d50a5a14a17cc2f78fc8a14b3b642f58edaa14704f4263433587060cd2148c035077202241488892a13f14842958b56a00b0dfc8025097806a0ee2134c23500f20b0413450958a4214ac5b550938d0200ac0ce820a90b324bc42c41fd83fa082408f508991ae2076491881c8ccf150433342b78e160ada60ac7550ea6177a077c587182903ae075801101dd421e11a8268a04b08d48124bd7954e0b345eb5073832a158282cc10720b1411e0578442a08b222c46ec8df11b940ee0268248856f0e0c1288685056e07c419b503787121d84479c68b0f7522761c487630f75211e366813d06091fce35e85df0e2a1bf23f7c5c1210e19923f4c31109de048c0ac47e38c1e019c1ed4291923a1fca017c02f1f21044608c808e805f04446bf9047022235fc3f4802f1ef60e8482285e10c0217ec7b68f93081611441dc88910fc6238c14887ef04e63c5c42388f31eee182444e908891e717242e18079084e0faa44ec5cb0b8a170c11782311e5a3d3415c829505e2099a423cf950b92171c35990cd214d1fbe0888d7f0c023db420587e9005e3dec1d085e10bf63e4c22883b911221f8c42387ef04e63c5a3f7c5cb048a003c2fd8f930c66172c2e1824504d2004c02682ad057240ec6fc8f2d014642541464291822235fc3008f6d08161fa40178f7b074217842fd8f9308a20ee444887e31166211c31990451f2a172c2e385c31a3e13dc3f788f3206e0c1c182834902fe1c8c28d834500f2425c79680a720762274148503786321fba479c121219a04f47c284d709651fbe0888d7f0c023db420587e9005e3dec1d085e10bf63e4c22883b911221f8c47190451f2a172c2e18d1f1e9a426411886b5211218243058f77204a3c5a3a3c7590f751d0e3a387a90e851fa601a803321563db2017c1111afe00bc1ce87e88fd71f543cb402f822235fc01787e9a1263db218fd0b9106900be01781111afe41147ca85e10b9617242e283ad08161fbc44a88970fd21fac479890b206e0c7c7c790730886111484f85fb1f2612243b686a5009a197c2df90b30dd1427e08890471afd41ce18f90451f2a40dc0888d7f08160eb48568f8f1f2a3e4c3b684270d4a330c65f87d50eae1e5a3f2c8c1125e203a18fd0451f2a40dc01781111afe102c3f788930fca22bc44887e311660eb484f85510ac641cc7c28e5f0d6612d4090812b1e9a0c7c2138cb108ba42ba18fc4730b46180c028831f02d1427e01781111afe17242e28443088a11cc23a8f931bf2042c842c6a5095540de27784e909ae397c7c78f85026640da3f7c5e10b9217141dc83bb088a13a426b909f088500be0888d7f208a3e542f08021015e37e401790a31eda0e7420590a5210a0eec3f790371f1d42960888d7f214a42be7c990ad8bf6411a852c8950fd21fec0888d7f015e37e405c8f2d212a026c45a50a3822235fc849c601208f09d476148b5805e119408580d0914f412c44847ef88d2113c85141118fde22d47c985f91eda229c08850378b92171c26b9092914f229c22f8df8914f111400880af02323dec077844f03c23e3a3f7c8b51f2617e47b6839d0222026c8228f950bc2424484288910fc6229c3f78df9015e02b47bd8f2d0c6e10ba3f7c5e1208a3e5408885f91eda424484288990fde20e444a87e90ff617ec76190b5003240dc7bd90c311221f8c42385fb1d8608ac04d80190b96170c14e863704e20a3444e8f16a06f08ac04d8021002202e4796829d01aa41e412181b1208e397a45ac111208a3e542f088b51d8618047b690a52122421444a87e9206e23cc7bd80b9015e3cb46fc908b8c6a0a84845503b845e08c485e8f2ca06f18cc08888b51d8618047b690a5073a026c81d87e3206d40ee3008f6d073a044400890451f2a172c4489083207540de453842e916b193408890450476180c81b88b4a1371704843c8ef1236238a81bc633089640da45ac64d208a08ec3018111210e3e542f08f7b015e37e401c82711e2e22d442387e31062426c864830f1e9922d60888f7b01723cb431a90870456026c00c85cb0b860a3444ec2ad04d104468228f95113a42fc76190c502223db445a90ad1e2d42261d086330b8122d68228f95113a172c2e490bf1d8643140888f6d009200ac86690af1cbe00f42fc8f93045617842e285c3211209a479682ad0c6a0a7c1218831106e1f8c3f5884712160a3486580a71f1e3dec23688b4a19b1acc35a8f85027a3d32865c76d09da1ba245ac8b5088542be85f8ec3113a172c2e18d1f04e23c5c13482bf215d432611580390546090a862c5cb0b92)) (q (ReplayFast.packedGroup 6 0x52471c50e18be2458a86ec9f713e60b341698c3718f62f8c3428659054e1de435482830bca1b9c30e88fb0b81435e1288e98a1971a3c35750bd87ba146a859c047206542be3e190ad8b3216d284bc8dd0b6941e643f88e0a0d304f4366830682d3003c00d8168a0c3204c0c6503f8ee617ac3ba4103871a040a49bc709227d24d611a911285230e7414849338a5e41a2498d14f224d24be01890b2925b1f2485649238bd6432a380c20f0e01248623590e491e700d487847558eaa23ca48ec23522590e4e1bf8392923708ac86e4915873a4382487c2a32179242e1ce9096920700fc86b48df8c6e42ba45ac2a11169234e1cf903e919f00f483c41178086045a3f4c03f0fd1223e11b9060856b0e1415a428d845e0a321eac39f07a90f6e1cf83da866f0e0c19b425d845a0972158c385056110be1d0842e86670e0c199434f87020d3a159c3850565090e115824285df08c417742ed84620bb2174c23105d10e461bf839087730e741dc43b5873a0ed21dec39d077912ce1d184b287af0e7c1eb43d9873e0f6225bc3a3096d209e4478826911b223c446487f911e21fa439c88f10e5215e4478856908b223c42241f591be07d245fc8df117d208e46f88229103237c467480391be200a40bc8df102d066e440819a801b2204006483b910220ea3ffc8810ffd1fd644087f490c7220443147ed91a61fb23fec8d30ff922de46988b69203240c480485f9206217a429c90310a5210e4818842917b245445e48c5922a231247ec9231241232e49188ca9177248c45d4877924621da433c92310cd213e491884e91c724bc47147f1925e1fc2464c92f1191230649788c090eb24bc43a4869925e21a247dc8fd121522c648788b09157243c45547fb921e1fea344c91d0d1122be48e88ae905f246c41747e192361f82459c91b11651e9649b87a491d324c43d248e7926a1e92472c9330f49238e49687a48d1323ec34445c191ca1702417c8e30b8120b647485c09057239c2e041f5905a07d2413c82f03e9206641581f48fe3209c0fa419b9032066a006c7f100191fb63f6800c8fcf1f9c00647e18fc200328c0c489088545fe029904c869b0e041a6435187020d421a9c38106a510b61d0842c88630e8421844b5874612d2805c4e52015456e11b915aa07b0e9481e5153843e454a1e6c3a50799443611a910ca0ff0e9483f43cf874a0f3a88ec2372239445e1d59116848b08cc12250e38fa24012864c63721c5428e36690a2a08f0ea48235083873a420a840c5ef219141f611c907c8fc70e7c3f1506b809e4202814c3a520d516962d2902885970e3416542478466091a149c23705250a5e11b8296852b08dc14a50078752401a1e5c3a507950f1e1d283c686830e2c1a0434587160d121a3c38b068d12fe1d584be86bf0e241af426b846a09aa133c23504cd09b611a826c853308dc14c42c581620b12180c23906010c1611c8304898f0eac26344c187561302132c23504c90fae1d383ea867f0e2c19f434387160d0a184c23906110c0e11c8302860f08e4183429b846e0a6a221c3a9088513161d584c4a2fb1a3c81150178752405a8bdc5fb207543ee11b90fa865717fc195424b8466092a423c239108d42661c59098a2f3014c81a5177924624843b95175829231c28b9c1df02c945c60c4916f91b2204e48a8812a2db164463842698c3209a2414c82903e945ae2958c74a2d316448225167807e0eea420c9151081231e46f88c690db2454436505ba0b60baa8b2c90d0dcd458e37391618776243644c890ca2bf048c890515d98f60b4c562515b857602c414b483f90b220fa8acc6170e8140f62fc903c859319a433785de82071eec164820a81ff040c07f802a87770e741dd5157802e172412451558ba2007c84351538fa216d28a8d1350d5d453e8a784cd09ce138c735514fa29e136c26b8e6ca29f39f42778fb0a29b0eac261514b8b2641128a4c233008e44342e18248a28f064c0de514589b63eca8a1c1ab228303dc105513f8f9244e425788c9119624bc49188d5118642b489ec1e709fd44ee3e485330b2644c410988e1037a20964478824a08b087c822513983321d4489bc4af0abd441e8838ed11c76135476a43cd80920f3289ac68d0d16177a899c8d91227245448951318426164c2da512f808a023a896c2b9052944ae228846b1c39433e30090cea253218444851279ce63efc2678fb6a24b3a447e184d91fd9448e3d487af0f2d44861ce803f02ae43541dd44c38d9a04f426150458fa216d48228394a23f0654257855ca23b0ea432485dea0ff013c83f511b808e4466036808e9097220442543cf80aa0f3a88bc1330989445600b801f011d444e885910ca22301140b1910f8036023a886c06d04d5442e30b86130f750bae11882eaa2130eac09984c2a20f441c71e84d11c81441e27584d91dd523ce3ea88f2a20b0eac26151038bf60922880c045012943fe05580ed005606bc87ec3ab07521d5c2d08574a1f7192405c8298a1f31efc36d8772a1ef43bc147428b845e028414550f58d321a542ef43b7873a0eda147c22f01420a3a7e6cad3175e030c6014fa39f9a3eec1ff8fa2a11b0a848464fcd88160fd47e650f39bf206146d950f18816179c1dd50efa0921fda876cd6b1c9a061479650eb8f5e1e9c3a250e98f821dca873c3890d7e) (q (ReplayFast.packedGroup 6 0x2e8c2cb84c3093a12846328ac505a61a3c07e849918b60f7486e904493e706642b048db91b631fc8b6918491b7130c63f89f5158a0b3c46d836322da2f8c61b8c5105021284635821d13e631c4797519b80da421a638c295052643ec33580dd090d27ce3a787c30b4631e4638819906a621f443a88dd1102247c2da855f099a1dca46dc4c317c627d45628ba318fe16641678c3701e608743e181c10e02200446d89f30b6931ee2fc83c693eb0b4c26147bd82e60632261d1bb05be46ec62d821f09861ef41ca888310b231ec3ef836b13ea466a8dec5fb048d43fe0d1857a98f7466c26187ab18f646ec5d184a9158a461407e8497086643fa8ddc3990985468e30c83eaa343080408f519d832a1634829c74d0ac12cb64408928898731ec8cd84c3165a0dc41b58c5b0f9e087c1ca888310b20b7c4facc7b17c631448d089f505ad27e605c848293eb0e3411080e3023e27e44fa84a318ca022c046869b20b2126487d8437059600ac812819d20a52cb65968ba32326461662d89f3208945ae219857aa1ff161c63c4b2d9746464c2618be306ca31440608c7b23362e8c2548ac5233a128c632821321fe2cb41668f991e5e19b414a4b2d89522b148c28b2ca1ff03f45d18c5103262f8c4fa864d053e0a8c0df881b10ea0d4c3a4875118f216842198495090e15ec1f080e1034e43fa261d19b0986468c62d8c7b18fe1f0410f8395110e204c4fc89f5094612a46328ac501c6088407e90ab00fa022c0468b2d06ee0b5c1c481a120b2082c21b816d212645ac0c651b9886e02ea8d1cc7b18fe130c1b18be3234631428dbc43320b1468e32c87c109522b141668c370d0a0a048b681f38e9e1dd40f9891f10b20ad2261cc7b234631ec8cd8c7f0f822f8c1bd837d0cb212a456280fd044a130c59651b5886646ce0d687630af5130e1c48ba313f246cc63c8433035a1d8c82c8497092a082c2be87b50d2e0f741f081370302130c8438340a367084c2cc81950e9a1dd449488dd110216d42b0852b085231d48d8c3dd092946be0a481bca35b0f7424c87b50a3527ce4f98b2ca33b0a048ce51a7842246228cdd19b18d546761668c36a3131f3c1ca41c181062cb2060c0c1233a31ac8d38673231207041b891ab85aa46a634886aea34f03040e0837105be462606081c106e2467463585a706d6314411080e32312469633990caa313316c10f8be30fa20e54441885918f6468408f82d72312468e2518c64a31302348c490330b663b0c20c869b0931468607880fb186e1a1414082b4a33f200c445519d818207041b88c5b17c60dac628919d050230dc8cf84a11589467e168919aa33b087c3e88395110a213c1528465054d466e24f8c7aa333416416c5191808e40c28bad089037d07065d1919317462cb48ba8ac5010631c40a485352296070462d5175965a2e8c8c8919322e9465e2518c7b22fb03f48be5175974645d40605177832606fa8bac53f042645d42da91530f9a45dc62d51758426235c470881d111a438c62d836518a2064c8ba81bca3232e8c63291912327164c6385191a3262cb406091912313465c62d90451d8a147c1259188a32f2f8c1b282cd18a230dc1409199232e19b433a8295048e3aa28ccc24501b60a4c7545197890e122487d824b1d51465605780eca3272cb45d180c10afe46148c8cc6b093e31ec07e868f05a6126462d83dd22d641128c2c57f0426168463c8c71032a052429a81bd208a207462d88d70b6a1f348bbc2d318f545764468906a1cb1f844484d2d8196196c15549f7903a2042060cc7f22da03023a5c8171115030659680c118fe1f0c10c853f0b6a2384446874b200a316a482c8dd12091d2e06084a3094a457236ac74d0abd03065968d2d0e9631941b18be318a203041258247206609144fb40c18e96030463f8b2d230a08648b686d48e972e8c63f80c118ca439412582130b32462436ac7c30e96147c2da8c7111ae1b548bb518f8b6a1dd48c6c8fd11ad41860b9906081832cb40608d2d9a5a316a8c5c0e303c534b663f916d0f8a085c1ca888b11ba34b28c4d033008e109a8c3c8991055460e2448485086616b286ed13f18e934b68a989f38a6a31c2060cc6518fe030412589f306c62f8c1239033048a31444fbc5fb008e0144596822318fe109c28f89f70afe16140f181a318f127de10c87c30e9e16d446b88fd0eea19648658c7a93e731945d1824b17c6091c81982450bf6011c02887c30b32084c213851f0b6a235c46d884f11fa240459689f7158a45d44f949f785a6437463d81490cb239924f9c083018634b2306c0b10172125a060d0e518fe2cb48c2916d0181094e034806b0415030628f836318a21d3c5f189f713e6460c562821501061f0c2da88d511ae236c42c887511fa200481f87750cb2194463d82cf186e03cc14082b50562043c1a9860d04a602fc06081970fdb1fb4415518385a6460c3e08c7aa30b2cb463f916d04321f0c1b18c510e9e2f8c8c18ac518e214d477985b503c2235446b8dcf10ea23f4063877518d60a842d18353033231e28c1c74f059a0b4c61b8c7b05021964153877510ae24aa89fc52118e1239e0fa88e68383084c5f180c3038220844008701095203cc63d82cf186d44b63478498a24f2f8c061870103da06fa889c04301ce43c600c808ea1cb2cb45d1816518e2) (ReplayFast.packedGroup 6 0x218c4165307923222341ca491588ce2452030c22d014a018400653058266058a981c5c52603175437b52bd86521bea67fccff25794bfe009802101d14bf631a8660a5f300640744d03877a42ec3304cffa5f2340c687826f023233fa97dc5c70baa19fa97cc2711a1d4b0e23b92c2a5ef154c21852f5863e1982968c0a725a14bce2129038a5e3180481d489f913e10ba977c6c122094bb62e6867ea5d7003c12452c5852a4b141494d0f9a1e4b24104838d070e44b416b52e98b9a19da973c5f70dee175433b52e58b86173433d52e3a0ce0622970c4210a954b7e2fb878f0ded457e277915ea5bb003c00d8166a5b71e4437f52d98142034296bc389071a4b5632480b905354b4e2258660a49f18d44174cdb99b6493c5ac52d18c6e10ba66dc4f70a52336a967c00f20994b362f283112599228e82088a2a59b1ad495852cb916e20e2964c38b071a4b1e30c807904d94b162e6801904d94b0e31e9046a58317e482652bf882e0f3295ec38d070e0b5295dc06f01294ae6418904f085d4ade393854ea56b01bc1f552b3814e18dc21852b18e5a139c37352af8bfa41fa956c6af05ad4aae23e904ca5531b0437b52a7827a1b3418452a58c7a19da951c04907954a86027904ca53f1fec068529d88fa0f2a94dc5ff04914a661c4838d224d4a5e3618302849b17ec1265295814203523fdc7fb106940360ee900ca5270e241c38376a52302b4149528f8bf211e41e3528d87fe182402f83daa51717f41e652898d7604ac25952878266059a942c5fd2507106c1e652818d6a1b9a818c0470bfe40c293fc38b071a49f60368264a4cb14bc932527b87021d3c471527990d2220a93bc4bb0a391b1e36586c6a4eb1c2c1718332a4e71d3c3ba50558416493482a5271835a1d8c2bc520b8f86482a937c0f701f200aa936c1930e9e0d42901d20308761d7c24384830bf219e2935c71102ea0cda934c281227d499e2cc81bea4cb05cc38484fea4c721b443c52618bea0eea179d02b00560bcc1a1525f9b0a0614732525d842606542c39175a2ea16d292dc1710e160cda922cf9d0e5a3e825b7d24516d214c45a945278a4e2dba92cd259185a161c5c952598b0a16645c645278a7e149a92bc6590ef149560bf851ca4a716145844cc5843206325b7cb6f198a15045a64b6f8a5214ac5a945278a7a149c5b752518e121cca927c54119b5493609d81370415492e32d86571865492692485950b322c02924cb610b2e2c22923c53f0a6a3302922c53d0a662d2a921c5950b2e163c5e452418e9a1624874523f8712068410551cb820a1a3c8e54439834610e42bd523d8b2214d4822523b8f9a19643a685850ee9477614b869323b948e634d8107093146e608091b8a46f074482f523580a6059a919c21f05021d440cc839106a621dc4425231815a48be31f829683d31a1414082a9109a214c42c8889056a07a48c4522d90ea0d4a4f9c75113e531962d08c64a45748ac57a849f15c948ae25084a919c148a60ca858b2185489e02180e6a44b20644098186a42b48540d38300a44717dc37c5221840a0d1a90ac847242a0c0a90fc647053148760f58352a437051c10681bca4331d343ba4817902e21c290bc30720fa1b342bc52158d9615e2909c177067d48362c88219241948460988300a41f05fc28d520d8a6a482e2da918d0ee5482643987a4a40f0a040f9520587560ea42bb5203887606ac2bd41b993ee06e2900c1a7041547fe2bd8201092d47f60e081be8987064c3a784c3037d47ee0e08772a3f3012c07351f7832a157a8fac2010af547ce01d83b923e303448f7c7ff113547b64758892a3d714d48a951e9a0be059a8f3c04504a600aa8f2c253011d478e8c685b4a3c301241e451df9026221c1ca51dd8c92125a8edc61507d547661f08494a377084c29a8149237644c28ebc6730d5d47568128424a3a701140b351d18b8a175437e51cf8bfe091a8e6d033048e004485051cb87c212628e4c3dd0839471e1ca81bf1046222a8e2cbe30775470e2149058833f037c849419d833a067c01551c182e206328dfc20b06720b2a8ddd16f031d46ae2fe86fca32f1ffc47c51938e361eea363c6c70f7546160289030906723ac419516d807603528b5c7b5059544fe0c9874f06a5449e31f8294a1bb17f481c4de78f8a31fe1ca877518f323f44424c7585020d4a638c8c50a0131ae3ff882c98cb1d5c62dc1a322d5314647588f0986f013c1e44be39076226a4fac3950e960632495d02b06891586410856091b71d8c2be48258e2205d428042ff8eba069417f835e9043232440d44c38eea0706412892a8183130c46d87d5018227d40e0837106d6208462d821f0722220c43a85a70ce61f542d991ab17c63144168822101c630dc6388489050203f408f8ac5083631948cb8c79174706643a88352958b379c1518f429043169c33987d523562f8c62882d101c630dc63882811bd20a8c7a241c1974631ac56291930426208462d83911116200c41181c1224d208610984c311b61f540608365059e2f8c6288c370186064c0798281037e206c410885910020ac4137810e98d72e8c8c984c305a646124fac4c311b631ac4fa837106d6316c10f8391110a213c24e8c6517c631442508ac505a21a3c07e8499186e0f741408c7518fe118423182a898ff44fc82249f598d6)))) (q (q (ReplayFast.packedGroup 6 0x5629adc5ff064e091a9acc5f70c7e4d2a9abc8c112214d562fb90db0f22175433c53538f92497282dc1230d6a416c9665351864e092a9a7d1030d5d4d361939030a6971e4433c41578546055a8fcc1db23f14d260238248a5e7136c37351638bfa4bca310c049264116f601f83bb1122218409182eb24b644822dbc5b70b7a188430f9162a68f225485c865ea32317fc1909190a68b11f433e5343815a0a5a9a0c63f111d4b6e2fb92daa67f076c0b24b298a521504594411180da010c088529d8bf2013c94e533d809e40e2927c22f0bc6493a8efc325048933de8ef8188979f33dc5e7533b809a4a6a99cc12b0d764c2299bc0210022058a99ac64f0c5947b68f683b8a66701448194cf78b0e33da998c12b05d94cbe1de80d5a3de0352976d2ed11254cb6205890aa0870144821532b8c7e0a62994c3ed0a8d4c9e02382df06da40ca992c5290c594c8e022932180da025298fc131060d4c7631f8678a5ef17a401c8242a5db23ac31643238d8604c41918306a5a717d498e52b98e5e244c47252ab80ce183c1ec48ab809e17e495547e78fce22ac11548d184321f242da91330e6d2336150929480c31ad440685f1073a0c443f481230dd21b9c10681950d720bb4175858d0abe05c446688d110da21fc413925b00c244fa958c173043214ac3e19253a2e216d28d1c5c5053116ae0f085aaa13b427444b51a18b864bb28c2c479214717e48bf507b88a60ef2838c3bd17c64c7245bc8b7113541be36183069ff700640734fe186aa0dd27e8c46907792dce0988166960b2c142c3859916e53d9636186fe9c631f3c8024e278266130270dc3ab2145384602391029c1717ec6ebc3252309370e3e1877897932f242c28bc498ff1f143a68c7e9a0717b468146b98d721d3c1764da580f2468a6ccc5910db224b48998732960b494c5824d958fb21d123a3c7d50e8d35be926910483ef07dc8d04d538146115c97b4d47853a35ba6a2cd47061e0c446a24d479a8e0c4c6a94d5f814618cc95c4d5d860e35662ea82989aaf0d5487d4d3f8f6215d269ec7b50d5d34e63ab85749a6f18fc33f4a318c7e19ea491c2b9245d246e2a08b56906f0a5c1e2c5cd210d0f0e3248442801b013c024805500a60eb42fe85f9078a0f0c006883709b6361c41b84db1d9620dc26d88cf84ea3e7a452c0a308b2034241bc8371cc5212e2a783d70fb21eea41bcd49101709d471c442b8b52068c2d843fd834615f21ebc54f0e2e151a0abc6330d4a4b4a006c157001a35241eb82751b5d0f5e1fe82751c890f4e1aa83068457028c31983d6801b171c2e285e10b8600b40098011001e049421586b31a7e00346b08d2f045622e4459880d109624241e9830b0622354c183834906aa246c6a843d39ac21acc83d86e9124606c43b385b11ab908ae1d184b3096a13dc2a883eb0886355c6ac8609014618cc22c8cb114620f4c3f6400d8d6604941d1822b062600346a0880b096612d427b855107d6110c69b8d390c1218cc2a985c11a7a23ec83786e920f61d9c0d885ae90170c4c11588b9208222cc41d8909119e1ba4373861f0ca21702006c31304561acc00688b91166203441d890920f6233c373862b019632c2006c80b0d66049425984b509ee15441f584431b2a366427c80a31b4a00341e9844d1961202e18986b3024a22948408831107220dc459880b11f612d483d86e92562248c2a881b10ece16bc6d04d3f896e09d41fe8ec8944b12d445188d2923718d4150828e896f09d46e2442f84e6370a215c42b1a8609d46eb442b88563c1413a8dac8857361c1fec465082232c21ebc459085d055e2e385c50b8600b40098011001e398c1eb8f9f024a178401686b302ae3fec77a8e271b4608ac15183131abe233c25a8839106e154440588fb20f61ba449181b10ece16bc7fa4157824a17142f085c3005a004400783fd1e0236a4718822b062610ac45c880d1076055c83d88cf01962892215c6b3024a00b4008800f096612d427b855107d6110c7e88fe100be028c00643fd8d6604942e285e10b86246c7058d3f062612dc0068d5f096612d427b855107d6110c7088e1b08560ff26afc313045622e4459880d107624240ab88cf0dd21974512c087196112de092805f1c220fac27b84b31172203403f8156801b0c4c11586b3024a0e8c3f0800d121222e425b491b914a3b1a45bc80d02ad2296359812504560a8c18988cf106220dc45988fb096f12cc37384f70e4e152a1fec3f919610f5e28f84ad07ae0fac27b9077114a12dc6d483fd200522967198d3f07fb06141fe44b7824a22940c28dab096e357a452c12507fa3c0c452907121012296185830d060a3d921fec1250d6612cc45c880d02ae0c2c1888313060a3ada1ebc3d71c223b7c7e88fd31b260a8c0c2891a87af049427c83d707fa36a46d58d5f1a7e12de359822b054612cc96588ce87af13e428f84ad144a32ec5a581851b5236ac6af8d3f05460f5c41c88ce87af13e428a85170f6a081445b88a509360f5c1ea8443000e16f42a884b6a4ab1c8c92a531d8082090a98dc02101d9445e2b19116a633343c1388d2699ff33fc6834259845a095c12c87eca38f08448e35317850a0a1c3f6530f8f224c3a98ac12b0d7612d2989c78f262317dc37f530f8bee11dc986c63d0cfd4c2e446891891eb23ec47a530985da) (ReplayFast.packedGroup 6 0x49caa38d263069943e636d87c921f141d62c3819520e951be1d5927114c1358e2cc8d6324cd513e32182948a7705cc384853b289d4b8e384817325c61cdaa15c7bf041a14ec0a486d9285551b60268098a8d7052489d54698a6a14c458749b1936226bc2ef4817902e49aaa33c25124d5205e40b8cc4a8c31f0ca30542b82e21c2ca15546586860d040bd9086a88b1f0c0a3859927dd4ff64838aac963351149fe8b18a8c705c4a1f54558f7e084ca2a533984624ce2861c1932185518610c8535029a1644929516fa2de16d2a2fc2191b31517631c8678a8b708d411c8340a8b3190c9a15457a2661cd29f7c20d0b6a236446b8813103a4fbc0c454558b321b6c87cd0f90b69514e31c867aa6e31a5c9b84e759d06132c7384d4d9cda39d41fa8d4ca8a3417c0b145398a6e303458c8539184514de29b85430a76301229bcb0f0a6e2c4aa26c2172899513e0a686df285551360a38cf6a897012c0b1544987560e9c28a544784720eac36685dea88b14cc9fe8b1292c725844b185de8397072c076544385ea0d0aa20c3111d6950fe29a8219029245c4898543da75e2c2c589814f15f11ce6340851a8e6b1ce43cd8734a87716842bd54398dc2053c27950f991b2235c48988fd0e661e7c87c540f8a36503c28a543781620a5a7d1c1711f451f963f28cc4a86b1b6436d8b26838307040de49f582e627d2a19c6e1018150c643b8828a85f1d3c1a751e3a3c649caa16c2191b321b643cf920c93ef235443a9268830f27dc0c3542ba5c61ccaa14c35505291de63e4865d0db616543bc5427818a2e12a12c2f12131508e0bf83469b87478c6e15421a84650845d05423828e05246375421829a2f1a9d7d421275e2df2a10c14702922f7aa0fc7ab0f6a1d026b1d0890b69063e0c78d62a83b0d84184832ca8370fbc76b541986ca0dbc183520987061c44904926aa82f1f0c2c885b4a82b12bc27f541384424de2a08c7e50319503e0bc84c4a81b39b473a83f31d11502e0658597042645daa04c57b0aea069c88241b9828e06e2a03c7090a0106e610681b9031147f68fe880ea80b21b419b54038a5633a2a00c04107794ffe82f8180a7fb14d42a08c22a7f704e41055015a02a37fc6f884511be94fe60d681a509894fde2a093f58f92419e0c690670e654fce0bf8344a7e3006c04853cd8a8230a28fec869066d35d609c93cc9a9f232c4424d45832a47f490c418f847635146a7830d1ae9062e0c781e703154fbe0f581bca7db12b427953eb862613bc83853e98afa16b29f3c35506f14f9603a826a87a70c741e949f5842e27d29f1c3111c6d4efe05593be9dcf3b646ea84531dcd4f8666a865919b14f7e32c865b19714f762d08796920f1664822485790ae241a9ead3d516ea14d467953db835a0d7a9ecc079210d358e6a28d62a4f31f2c10b9278a7af0e549858736a7ab15042998b66a7a71c2c6cc4d979b2e36ac1f98d8ea7a306b40d1837aa79f01dc28583eaa79b0d5c18352478a7e15046654b6fa48e2dba9e5c65b019636fa9e4c7bf0db61cca9e3c297278b004400c8094a7871c2c0b888e69ff7003c7fd53c18a522c52614cb190a5630a29dfc1c901cd4ef6228890aa767012c9d953bb815607240765279a4b649e41ca53b986b60a626f7c14d031136f67198dbd062237ba9dbc1e101d54ed65ef8c250db6308a9d9c1db02c24ec601080e6a75f05345c440d78e161cda069c0d70006034a767d187210523fe48988fe9b97372c76784591b8d372e23584511b954eb605680e898671b8436f8c32a7573f247f184531c694ea609a8304a74f100c85f53a58d6a048c17653a382464d829d0c019052d4ce61d193389abf112c6af539f8c8246029c3c71b270d3e8e29f8fa282af17bc0ab45b7808216da6ccc7bf1b31495e3e09256a4cf084c933520d8f86483249bc529126d24d693f893492ff084c4bf50718bea41c29b2c58726c94e7608c9226a69717dc9a5507b807641ea82dc31120b51d1e1c487469fa300ec7e852478a82491a9cdc2150721447e2c5911e8ccf1f2433353958bea4e529c5c2a1271549de38d92768873168c21c539984220e4a62dc5a318b524861ce892091e70e7447948df845e237a9cbc0fd22594e5602083b89d9b0fdc2018ecca7270ddc9c8c37d03420d7a996c5e726594e3e027847123294e362fa84eb20e14e2e050863505194e262b18442a70f17742ed868100560f9428d51eb8b0247aa9c2c437020212529c1c06f08324402907c723241d36662998d98866b1c2c19a4fa3810e33126c8cfa31b220fbc6c5538183fe07e40f1537f8b461312039c07304153e9625284a3093a2b8a6c9c22101f2082a6c4cfa51b12364c1fb8d8c9b1336247d2c4051f4936266c98d889f4b10441fc8fa49b27100c1f78d92a6fb343c1388d24a6f71b1c183537981fa082a9bbc21703114d8e11a83a70c3230524bfc5870b6925f64be897f0bbd315e108821b042e29a25ccc52926c5296e2958a5a96432e645908c57028e2d0a590c14f02922c825cccafd173205345d65375895e162c73f537385c60c5a9b8c6930bbd15ae05b856b088541c60209070a6df02b414c536d8f561ec43cb536b8fa61cfa9b4c22101c642aa9b2c19526c94d9e10981bca6cb084c0df53638f9249421e7c601079d4d8635a82eaa6bf13e4944535da1aa)) (q (ReplayFast.packedGroup 6 0x1c7410585a5030200842214d0ba72e0e9c1ef866f2ada305433485df0faa1a3c110867301fa125c80b83dd239655a42d28443208e0044010811f22061064685820b0f761c740c04d0b9a1e342c1388d2aaad34e5c1d383df0cde55b460a86690bbe1f5434786c52ad21eeaab6c68f272e19cc07e84970cd20f7401184430b4a17740139104aad708f41555569aace19bcab480fd0442047c708937da6fa341aab4c0bd207633faab3c68f2acb1f5435755638a2201dc1f555618e2e146aaafc6150f7555762fc9038aab7180481c5559846a0b2aaabd0fb059545ae8b58346aaab22649ca53018bee4c0433c555387520e942eb85c90cf21202aa8c6c1097d553e2e185cd0cf1553611e954b8c4e3b1aaa4c06f0125351610780c31a89551e02983c882b718ec33c41558f621e9c357400582b600140aa55458b2616045e54f679ece3dc41f78f78926f160449b54fb8bea53eaa6bc64d29ad2a2e10a8a8aa8871c74a2153f38e464fca9ecc61927b149de0bc927688731d7c21c5055874e4152984c231261146fe1c691beaa8705fc2a355418f220cb29e6c5b3203d4f06232844b1be930a661493cd278154fe1388f06aa7b3b2478e82711f3954e6a9c953b88ba11946f855399ee6117c6ff4dd98d1e3762a9bc2a31d3d54d63e485b4aa67197c85d83b4aa63112c7b4552f9d8654b678b82711f2154ae78f82711d95407e78c8f9704e23b12675c0130036025252dd01f28fe33aa4c1d52b14b6260aa95c5410a5225f2a3fc54128fd54a6589853f1809549e589852b18392c562908535162946562ef89630a5626fa750c475232937866f082a305423a826f0cde1053e371a13dc27b1082221aa92ca5914be12bc5275523802a007404a552187ba483aa8fc931229e13942658e84aa3b2eb42c38ca8aa3743ec2415519809240f2a8bc06d29ed53963d887b50a3a07fc2bc5403893e32c28b0c0b70ade06ba877c4db1c093d0e7a194e51c8d3d0e26b84ef1c793cae2f883b48dd717c401f84ef22c21baa6d4c0af08ee03b2528ca511b5135066a08d50885f10bc6b046138c26099a792cf2516ce14845b64f258a6a500a780d2550a913a9e31986351e55350674f82a11b8934c6299914a885f34bc6a0842f1a613a6e6028b130a5a3072714cd851e3a09cc7ce4d519d9237fc14e8f329a830a8c6a0442f854210ba697cd511a5d35061378d4094a3294475382a11b9d354615082a31aa136a67a18e29053a3bda6b4c8b521de4e2a6b0cd611e4a3c041378da89ac33a6c6b082711ad13a6e13a8e9aaa2b35fc2088f90aa27058c196551184e63e420c6c0870319543e27483bc9fa7102c1fa8fd2aa1b133c2708fecaa17139c26f84cd1cfd54260bf8548aa0f09bc78f54538bf2514aa82c0670fd910be2178dd29c833bac72084db1dfd53ae1d383a50841471696985f500824712781c5f11e053a6ea758e9aaa073dc478782731aed540672b8e6709ae3972890c12509b244825f1d2d317c64e52a77d4ef1b0553d6a7a94ffa9fa3a641398ec6a9fb09d41378f1aa9f717b42f38f00a9f317a42f785f51f8953de3099086a9eb360c6b294f384e23552a78c6130582421aa77c2711ac953b627786e8a9d709cc78054e9a9d213bc26c8f8ca9d33dd426d8f6aa9cf019c11680a70fd9539626c8ef0a637004c98d54e38d661ba2a70ced11c76136c76d4c6b8c4e31aaa6fcd7f1d8609bc78b54db8a9e536aa6ec6f30a9d536e5b7802e9d2b1a3c74a4a39893a128c51c4f098d26411ca4b4eab9e2e3e441398d7e9d2b0dbc6ecc69b05ad351e315862919c134c6698827304ea3a52698ceab04de3c22521d01f148534be698829f1a5d350614f8dd8958b35046a38d6094a30a7c5624a4394a214a452154d9807e13bc870413d8d9a04f2a6bc5ed214953566b5829f1aa9534e794829f1d7553461408f32a99f161c66954cd9bfe11347c054cb9f3a0a8c7634f6788060fdc7b354c999aa164c5df54c7977214d45804c6b8f9631ac1ca54c5802a008c07654c39cfe135c73754c1832a161c9b354bf866e52b415948ff91fe1aa2a5ec47f023d52ee379874099d733ac2958b68a97310cc24a515d8f9e1aa48ae9188a96f1504299947ea96b036c070902aa9670a7477954ab83f2081408f54a58f620694a52835e838307043ba487f8a3e52aa439ce5f1d860c347a647a587021c2c17187a510e621fc19ac33503d60d42985c6d90a6616449054c6ba6161cd2383d06924a91c16382870718d546be2cf91aea15b1efc2a090aca9631504a225473a8e644faa57c3dd0a3952b642f886ea9571ce42934a8b842e083454554a991fa1dbaa53c1d5044d04f609e84c4a7af1c2c9eb409180860242998c6b52661478e2cc91e2a94b1ee4a51c13527f552867ce8dfd08d63dc2515ca2b0a7e260a9fbc21927ed527e2fc8420a93b140c210549b87ba1522738c4531ce152663618304a92f03f424a53d78f964f5aa4ac21f0426086457e54938b0e164c65e5491a41e149aa47c021060d52363e693eea9171b7ca1a8b6a90cf219c4424739a8921ce2a44c0ab0152082aa43c13906ae0c02a42c643052d520e05a820aa9030c641af547f8a522d8aa3ec0270bba1312a3dc00f003203b2a3cc7bf0a8216542da54778b2e4112a3ac1490b3e1f0c29a93eea41b1d3c9065473a042) (q (ReplayFast.packedGroup 6 0x9942e693a083e70dc45b587c10d3a088c1c3897912f60d8c5898b3d0cb2522c58f81ed05021a145ab81f3095215fc53d80e30b0a2d940d1920326d203f40f1923723cd522e1669483895229ea931c36d16260dc45b58b27286a1c9c37d823d1d9640cc122824706c6004470085c50bf60a647d0879d85423cd20f6cb13163e0dc45b5865d06c60db459e8b270e9e0a0411e82a7109a214c42c8875124e0d4c1a781ed05c20b8c15882b5166a093c3ce83410ee21c64a458b6890bb1d3c140885d03da07c41a99263066d487614980b18162520a42ec2810e9e0ac442e885b10da21dc90e8336a95b52b419955fb8e321d12afcce6509b23dcaafbcdb309b237c2a80d4e92a0155662e685d5060e519271ad5591c6a117470755f5827a4952ad2c41b23c125de4bb89750055556e38c87230a954dce22283a526e64052706c46308c23832175c12b05d5556622f84651f9154163da95170689538e31e8442a7ff4ffc10554718bb2172c33f53fba7f637c42238df4a7f7117c2268f68a3df117c01d83b91f6b47bc0674f5788ba3ed2729c23b1ca63d5c1868e72a79317d42f48f709e0717b42f385f120051fee2f38f02819b00e412187fb01993e167b68f8509b2397a925c65b0cba33d267cd24b185e197467c53738bae172433b5319846e5562956c2a318053f9e90793d927e53cde1c5817727f6378638c83429a4f378479b8ed9053a383202ac0551a1318041e54cfd99fa4c646844cfd8f721eb41c683871a4e33f470892ac9a4f343c1398d269f6b117c22d8e2c9ceb39d47458fbd09b23f9a73ace7509ca133c7da52a58a8205ccab4527585c60944140947124e9199631a8664a3e32ee42cc8cd8a32f465c94a507b845e02843f04dc380aa556a432c22d2a09201e00c95a48f4b47c448544b589ae41ec48694e286a31f0c6e143358d6612d218ac5f92549065e171870b0e9e1efc36d833510ca244448f9373062a4f2439887730ee200f427085e32bea21e49368351069e065c31a829f0f4a1a7c2a08153100e42e42ca8660abeb1b6c3a787bf05c60cd438589110e62219418a886d04e20cca19ac86910ea0cd2af9c5990426482a8fbc58b23ed1e6e3cd8799095e13fc2af88cb118557c61c686990f7545d61099174834f06ac0d3559980865662af7c7910cfd573e2a7854907ba573aaf6d099027a41da803d007295557ae20a95daab9f573c24c55e98bee19daaf3c75b0bbe10f42bd55d587ba5752af2c6bf0d82409aaf1c04f07be40e285ec7170a8a42f2aded5bd083957862fb86aeabbf10842a755dd863a42628fdc59f23f646baaedc5fd078d576634b83e70931575e0e3816291630ea42fb88b0840f55fc36086bd040e1462ab6c7ab0f5255b2aded5bd2099069e0d3802aabab145c28a82050f6a1262ae9c2212155574624984950f6a573e102851ca3eb1d5c2be4d5f892612543d891f491b7357c840475f835a236a3adc75b0ebe177aae6c68f092d572e07e8498ab93014c81c55c78f6a122c28e55c587da153aae1c015004e058aae0c5030ac64e242ea84beab7f0ae49ec55bd80921092addc04d01cd56e6024904c916318f42ef48a191622282adbc6ab0f7556d602392ba915322bc45455b38d1e56c63ec86aeab5f1f64ad6c7170e7d56ae0578808ab2b01bcaca55a98036058aad3c049082e5522ad2c011011d36a60258da8ab4711dcad0c0af01d1567e0229304ab3b1e5433e559b99d6058aaccc0af0055565e05480af092d565620b8094ab27011c04a5591826600aaac7c46f209936a60ed8da885d71aec17544318c6610c2306c68f0c1a48ba96ad44f25aa125aac6c6ed0de24dc2ac5c38b0e321eeaac4c23d0cb23b22ac3c215010624ca1e1c0b90785561638b87409ca75614189830f1ca5509e06394268a371c7c28d521f86ba487aac2ce3b06223aba533d58514aa299c36f89faab0b50cc52986db13e150ce36c94328d8b1b2436287baab071c6c3dd86c90a3940868108352ab0322c444a557f8d7e1af43dd41bf841e030c0df557d8bfe1bfa68fc75906bd28963a685890edd1ade0ae815f01fd1a8e68f820a80bf1f4410f8395110e244c3848737281e05cc3a586250e121f4410f837f0d4641141ca88871106204c46288e326ee501c93286b70aaa049402f8a24aaf71c5438985deaaf31f4410e8cf6aaef18fc9b755758fb20b2438986ed0e8155ce384852f0e6d55c638b956d87ba42f41028498914b2294836822aaad3020c3a5ccc50e96438aa07c1730e121f2c1ca888710262314489937724ca136c399540782e614bca0353e385b64d3e083869b2aae4162983c74b2311405e3ab87530f5e15149b586f1281e0f8c60a4e9d8f924c1c5cc4d2b8fa61e5a68bc3dd24711d563ea868f23ae1d52685d3e31d391d5607e8d17272e1d540378d0b0d1e125c3ea86af0cd2405c88082210f2a078a68bc1190eab342c07e868f092e4e5c3ea8221023e4da406f8d17269e1a3c3aa80bd19fd345e3db86151a2e405c823820b2ac6169268bc7d50c7a1aba685c68f0faa342c35747558faa1d543dd8757208d342e9cb83df07ba472c1d3868f01fa125c3ea82210ce619a43378d0b0a3e55a408c84172ada177c60a8d2b0f7655bc66d8d0108be345aab7c6ed26d555a6685851f044203f408f88ab084d34ae80b87b70d8a) (ReplayFast.packedGroup 6 0x135c7eb5639842e4622b1bc38f05bd58d61d283ab229e3efc746ce8d09b23fa2a8fca0f24aa29728fac3a9075647d2510c51f2a3d129e25391fb1441129e2539633874e0ea4a4b51fb874e0ea4b0f49fb841a27ec53391fb13e158c62a383d70a3958be01280e8ac5b19ec80a537387524dcab15c86d24b558a649d893d287e2552b13c5930b0224f49028958933b264492a899ca89316642c8899a943b15144a7c7172891129e4a783a5074e445425384211439589634d83a70752041c24d5623874e0ea4347849aac433f947dc84d71ff148160d19204ac3f1a3c2494a538a8214acb0f8a530e2e2912b0cc3a7075605c40b99618ac3f147c29594491489415e0839056ac3b0bc46f0561b8a3e411225ac5f10969586650292551489585e8379069027205aab0ac71907160d0c1a0817b29e21eeab09c71906824564a3255af8a8a56bab08cc372a8e078ab07c173102623149bb84d509f93b9e2ca90449b97372c773560da6fe078ab05c5f70cf558263dd856d10d51e263c4877f0f75581e2398496ab03560425556059cc63dc426c8f88ac071bd43a156018f02553a8bac1930b2e032c8ba4bc58b06165c2c78bc4abff185438b92b4abf718e431d87ba9c0f116c2318e06998b15040b88cc49cab3a3471f830f1ca92a4e2548a92ab235084583814f165555f65e38cab120e33d2aacc7d30e8955362b185aca9f71bd430154f9912a42e433154ad8a4245a2a45c6c10989520e3da87ab0e89110608084409db353e4a7d8ed90bc63b5aa3fc6ed0de2177aa13c4a11585508e3ed95faa823150458b53659ce6137c7374e938d820c9c3c9957c9d174d9474584e31d254d9627284ef1ffd4d7605c8484a5ab117c01d83b8a4eb1c5c28c5263807e0ee225dc3a707c605e425d522d9f22138c7cf51c78be2179c7cf51a58d6a0bb225dc5190976177a7e8c45f1bf9351622f8dc49a5b3b1c3968eca968707b45a144418882125a685cdd3036e390a2dcc45f051b00ec05080d10fee1ffc824889b051a16e41dc4c71807e11a4275935d07712dae29781732822501a3f2c52902e61f94a034b698e2e1d12006c3c9001a0f1a5b1c0fd2b992cf62d38488966b2cd4042808714d52cd65508083161d2c0e391942292f3158c09e492787ba572a3cecfa10f3a380245dd4271541192605c8649052d21ae36284c490bb1b0442dc56309891c1e383909890af0a4c08092d490a317142ea86fe907f13a47e8425b90c208b435a8123105e1f8412d9360903748b440d48278d8e0c2233bc5c70ced1f1615f90868ac30d5c18444f581fa46b41ee94ab083e11c4a4b44c3808a56421e2c2b9078a223a199c38302e2209a155c5b509ea09f645d88d6841f1f140ca858d238d07b62b0827d14f62c4c0f68b0301860aac5b3833316d21f6c107897912f62dac3e185990d1e12845ab86af0c9a19c43358d45098655ec5b2889d16790cce19985618fae09f453d84a909422d9c8d28b56869f09cc39b433396d62c4c1558b6703da2c0c13e8a7b0186166425084a516ae2d2c3478333092610a42198b65032a1d342b09364866707b4581859916261efc13e8a7b0186083c1e883dd16c651fc38485b51ac623640f58c708557520c13ecb13059a09f458f8281167a0aac5b4836506c22dac37d943505562da41698b670c4e3e7a155c27d05560b3458f8b1305020d8459e42ab859a0aac5b58b1304fa2c7c140948a85572c4c41f86590f822c9c11e81ed1606216c3b3827d04fe08941bd82cd163e0d3c59a825105561dd490c879f0e922d949e8835f05c2211c199875f10d6213c696843316ad0aae32c8925124e21044298277055601f405e90aa869f1f6c0f687c11606216c1a7892911ba57ec28f82130b690d3e38c92570da21d0213ec34f04fa2dac42d82cd163e2c4c42887db0e320b4c5b387c10d0a19649038b3d06c22c9c11e82a710a61d0449386d124ad2146589827d16d6216c0f68b0316d21efc4288361167a44fc43a891f24e6196441f485184fa2dac5b487bf16260b3458f8b2705a62d9c3428659047a189c42b427d859a0d3c3eb8b1304fa0dbc38c8b27047a0d943988e9f26b61d02398c293052a0084aac434d87ba525a13ecb6905a62d9c589822503da2c0c1b2836f167a05945938193047a09f415280bd164e2c4c11290ab2166553213ecb13164e08f459e86270f8e2c7c3428851109a2104489885910ea09f415a8353069a01f4078879f05c242ac39892d5048a342a42bc2a710ae1aa21a7c34f107f0b4c5b3434f869e2dac58987d7166a0e1c42e836f164e08f4a5692630e061e8c3888b632bfe49d412882b3107e09e2affc97912f618a45a58545202e1eecac6873ea95b0dbc59382e329170d9459e5263966a498c93ac2cd163d498e3428251295a0aca42ecb6903da2c0c42e8b3d03260d3c5b58b13166a0b3458f927506de2c9a42ec34f06ca2daa1a7c34f1625216e0f6859916050d3e1698b670cb207b45818b35059a2c7c12886850566216c4278877054e44fc11e8b3d06c22c9a0f9c74f04a20a0442e834f0f4621ec42f82b283db498c5b4836d164e1f6c0f98b67059e2c4c58f81ed047a2d5c1b18b3d0502522c3358671052a091c74f548ba91657f69ad8d3d0e81522e58f8b13167a0a04593823d1d3e513c35753a18b86173c37f520384ce))))) (q (q (q (ReplayFast.packedGroup 6 0x25a41b4839a8daf22441dc4025876600a400f8025002e25da369c4af09fe07ac36a45af8dae1b4c7674553870a590a1cdc9370aa60e6c4a645538736154c2ed85c90dee00a41d28017075616bc4a984d11371254e014801707563fb427581631d0916be0148017075613a426b84ef02c639fa1cdc3b30b5e25641cd92050bb6172437b83a707520eac2c88fed23f6525cae895250952554c4a94959934629021cdc1bf12ba1b641cd8a1a8b5f154c4ae857f0b5e1b6427789868ee7204c0c445af8bb6172437b894f074e0ea41d585af0ee63fa22d7c5af076606fc1d483ab1315154e1d981bf07520eac4c78553131625744ac86d92c6647ec4af84a914c925662ed85c90dee0e941d58fb70b5f256425791fb074e0ea41d596332ba216bc4ab4959874e0ea41d5963323f657444ac85af895254922a9c98f0b5e176c2e486f707660e941d5920513820e6c7e18fb70aa628dc4d1d1fb2aa5263e2d785db0b921bdc4ae83a5074e0ea41d5894d137a27044e786d9134651bc2c5898f1f65273e1d283ab1f863edc2a9899f0b3e51ba4e0c5db0b921bdc0df895d074a286c50b86d90b123f0a4dec3a70752357a4a6c1bf07520eac2d6875f2c6647ec4a684a91431263e25795d114b916be2ed85c90dee25741d283a9075616bc7d48faf0db2134c26d8987929e261cb318219295245c24c5c5a30ebe28422d7c5db0b921bdc1d485af129e3f741d383a907561dceae885488dbb1c2ca2f45af9316176c2e486f712ba253c1d383a907561b6436e84e91f56135c2d78fcb0ee60fbc96a89870a92224427b92552cc6412c50788d90fc658aa4c5c029002e0ea41d5898b09ae13bc0b18e769317176c2e486f70052005c1d483ab1fb613640b18e7a8ee70ea41d584d71c2d0ece8fd83b28b5f0e941d483ab1f5a3f6426b8fde87fb1c2c39943b3876611142e485d7074a0ea4b1643b3929e58bc08c94df074e0e94aef43b1874e0eac50a925513fd0e6e1b38a66837f47d42ed85c90dee06fc1fe895d0f7e1dcc1cd83b114ce16542d7899b129e547c939918d22a50ec622283a5076216bc1d98fc88763111422383b10b5f19744de43b187520ecc7f1439b8ee60ff42ed85c923ea1bdc1a4895d0052007c01285d707360e942e883a707520eac36c859b0b5e0c24b12829b04da0ec43b9844523ea262c2d8460fa75644ac7d784591c1d0ece2e485d70cfd0ec67ef8fed1f863f3c7b18f471e461aec09583b10766183c31b94e68b5f1dcc1fe859b12ba1b642ed85c923ea1bdc01483a5002e0eac2d7898f240a26e60b19124931f0e9c1d592550ee60ff44ae86d9088a176c2e491f50dee16c42a4894f1c560774b1a45af8ee60ff42cd895d0db211142ed85c923ea1bdc2eb83a5075216bc7ef8fc308a219fc80045af8ee611148fa85af131747ec0f09372923f0d241bc4773923e06fc4ae83fd13361b64a2487bf0e9e262c985877303ca40824c5c1bf2c4a263c140898a923f270490283fd12ba253c4dc89cf1492161448f8a05032e4114a8f89f0939f25741fe85db0b9247d437b83a507520eac36c8591224a076c24149b9a40a0ff42ed85c923ea1bdc1a4895d004a175c51a8a372cba1b64b12829b13aa3d1c14089b8938327041fe895d146a1b64014801f004a005c90689769383168c531491f923e24deb1991fb12aa12a4527491f87fa257436c83a70756495419787bf0e9e24dc52b819913821dcc48f962510ea31d44e7493787fa257449b874f26160874b19895887fb27848fa81bf13460ea41d583fd0f620e9c24949e1a3ea29840df89a328d625744f08a5507021f242c0966311aa238cb1289fb13d5598e4968219130d51ae1d483ab0e921d441fe8a60837f06fc8fa895d14aa064ca35898693f71a148fd8a64837f06c4a2489fb137a590c0c9926910fa208c0df9661ac6625524fdc95d0f7e1d3c0d885db0b9247d437b8029002e1b643b9891f10ea49b417081632cc2257436c91f50f7e1d3c3b98929104624944898193129e27ec90d963b0e6527ee4fd8968acc3455c19651f594c647d410083a707521252b2fc3a7272d59762c085831469298e8fd895d14c6293c52f83a7075624dc52c83a92ba1298e531963309522562531c4a92c6625741d383a90756255449b95d112ad25768fd8a63095258cc4ae565b8f861dd270bc4ef1c2e077473b5659828e5302b2bc9512cab12a48fd8a28aca71f244bf4e4fac6624ea4f0c3a707561c244f04e4b9c6e392c1878e4eaca30a746fc564f812a3622b26c17326ed58ee2ed85c90bae17441d383ab0e121c2c4be925512d951e610c9478aa3f0db425354a9874e0eac0b981712a3d2786385951e939f0e9c1d589cf24aa27824cec3a707561c24385899c94a752a446b4a45a8320cfa516c4cf1f6526162648e6a929f294c522851f129e2614b26963b0a8228b2b26c3a5074e10744b949858a7e147c4a7853d1309291652285db0b92175c2e8964c94a71484529897aac9b14d44be564b9d963cd414e8e00ac930a8c6fc564786520df2b22c7190681590eb1289dcac830fbc96a908f045558fe84e83b4ac5f005c222962e9c570e941d48e2b1f7d58f67a6830f1f292526b198948ac770e941d3841c9ac71f0c6b154dfa2ae537c9ded62522a93f5e2f693bc9c5738ac2298fdc9f570e941d483ab1f56) (ReplayFast.packedGroup 6 0x4eda4c7c7132add1106349844081ff005c156818701fd26361c193c293171f0c8f149879e12572a4c1c20d235d26063608d6e92fb139ca86497b841a42b24b1c211245105d60ba896321c625f24b1c239046a2c0c4d485dd0b9617642e9888710261a3c493896282eb25ec0c389bf135209440ba871112fa438ca02888692f725ec4bec2d3135925ee43290e3111623744bd821f1392505c4dd497b802e08e411a8b030bba172c2ec85d3232921961b88187055a1d5416a4241830e291c50f9233137508fe120823f05ce0b94432497781fa125a4b9ca0b0a8225aa177c58720e5049e1a5812705dd258e4d88fa312c525be01d92948ccf0944313866692db023c4a649698bba172c2ec85d312c5259e15690b692cb2c0c2a4495f847208d458185dd0b9617642e996451305256e299941692b3347c1ba4957a33e043a4aac7d523ad25461388ec8830f06e40c3494f9d2a0dd24a6c2330ee308d4a7a465b8cb6195c4e441b9820e1a6c98c4187837226340c389d30ee2452c4ec47718ee225920dcc965129a0dcc4e5818713a6253c1c88887102608e411a87d113b214d40a6893119ee277c0b881b8929b27a40c3894d13a5253e0c389d3042e25924a6c965247a27623bbc50907d51dc629a89d883732c0c4e64187934a25940dc89cd129e1ddc4e88027046608dc3b8895713960db44c6818712a2512cb254187837227344b2894d06da26341b789e902e21ddc4e88235065227640a4859f1c9209bc0c3494d86da26344b2894f04663b2c19489551c711dc63b881b9139a1ddc4e8895713951dc64f381b9139a25941b7836d13d225344c641b992ca08e411a8b0313be05cc3bb89d1004e08cc11b80152c8a0d0419f89e70e061ed4102852f0ee227a41b8836f131a05844e589a50326051c71c81b912830a74726477192ca279c2978173129e1ddc4e8874f0f7e25044f289590ee226924acc965124a2314a0383d1093125064b2894f05a6250410a808320cd1dc63e086590ee1255e171895692ab05244ec494f92aa272c4a789e90db6279c3bb89d1047208d4b2289cd05c626944abc239046608f4756494f929e0dc44c64955929e0db44c6494f929e27a44aa836f139525564b281b1004e0054185814702c208e41198e51061e38e24a7c1b1129e27624a8c239046608d4b22832d139a272c17181471ca1253e368823904661b84ae1832d1395061e1068187228d1dde1b08776929b50ac4ec477793960d8c4c683a513c60654013801506ca27a44d2858d0e9a25940b0921b028e208c49489e91396177411c82330b9608dc4ec86ff0dc2392c723829f0eed0e960d683a492971a54165487b829205345ce42fb85f60d7a429c2a910a621ea4a4c5031b49250e32393429277005c3ec9150926f55cc9ab9406926314acb2648a785720b5a40bc73b0e7a1eea2edc8a70771175e27584d91f0d1726116860b266a20ba2a9c4a915791336254849f1545132638a861a894f453c4988a211d19024e02480928757138c2668fb28753137c26e84c91f6d0e9611c82370ec60d7a014c5990ee900962be85770eae16c200fd56d2195005e01483ab22ae007c00b962522aa009404a94f4804b175c25383a9004a1f342a984a90b9205cc1d2836d2c6658a21d2c3a51291175e1d48219004a253c87180290952221c2a990610b91174610b930726ed0ea649b8e4e805300942518028874f17c41dd43a5ac66256401280290952154c4aa895f004a0e9c1d484a91c9e17241d2949712a91726b198956874b00943e6894f043205cc0a69252805358ccb2b4025926e00a4012894f12b60e942a985c92c4a129c169894b12ae250c49d817504a2205a2e4c553129a0b444a7821f21c6221c409886d0b9228243de896c8b93176c2e485d70ba225444be946712cd25464a791c0874b256c49b83a5074e4e5c4a8495b926e58cc4ad493782124454a759655002e007c0848093126d257e2bf9626805301f4a758028875701f4a75402980520eacb2f8a28875701f449b402992be25bc4b94025874e0eac92a894f005200944c08a5902e6293c3e89045287e15fc2c089a1240a297a012c02512d24ef40df496f810a24ea4b4c2052c45257e043808312a100a601284a70fb6589438c85db005217242e8946528321d0418e86fe92bb53546c2495987da0e9600f83a5002e0e9cb2749538b26430a4a6c3a5074e4454210493d8f1e19fa49bc3a5074e36222a9ca1d00490ece3e994ba876334bc562439b8b0a41120dfc719068906263e185b4804b0eac1d481890ebe154c012821912ba1f244a78029074a005c1d381bf02c6266c4ce893d125a2364409886d12261cdc399914f0a9249544c8925b04e633120dfc18906d60e6a0c4c553004a08644ae839b076606fc4a78a131422264c1d890fd142e160449688d9102606240a6837313dd154e4ae87c9004a06fc2a98a13287e0ec601281bf02e205cc1d8455387560ea43af895d0f9200944a79625126e154c524961913ba41d40799660926f25743e48025129e0e941d391bb00fa577ca6f4025ac6606fc4b7839b06d60e6c01290fd126e24f45248587133524f62c08593133d24de1cd802521fa257449b894d129e1f244969131043a24f24a6c95d129e2924b29899a926f06fc4b788d9122625744a787c92c761ccc4bd895d0dbe)) (q (ReplayFast.packedGroup 6 0x12bc89e892c802f005ca3f44c3802e130a4dfc0172b3126ee00b95e68eb7005c3ad41a7802e069a0cfc017033d067600b819c936b005c80b49af802e55d24d6c0172af51ade00b86b69257005c49549ab802e56324d4c0172969269e00b937092e7005c93742f3802e0bca4b6c01721e925a600b91e68593005c1644961802e44d24afc017216924fe00b90928fe7005c3f94933802e3052432c01720551a0600b86808057005c01545df802e177a32dc5351bdd0e9659480c086971db433142ef80760eec2348fb4819b0a740664241804e00540b3417598a218b20b0c1610452007411a801502ea24fc4998960831f10cc4bb417584520584432823502ea0dbc1b689c91312063c4e1858d0b5a3c620c7c17505a6063c114886506de27244e287c10482058408483a513561d3c0c38685241226fc4b982351e3a196c4da82371e0e08e4785834b06da26241cc830b0b320bbc49490e90da25612177c823046608d474c926711b610cc7894175845205844328109074a26ac1208187055a0b5c4d6817513a2262474a82110722221c445886d110249ac4df892716c626bc177917d093a26d2177c42913861d4417743a586ce0da41d28361131227244e189ad04224e642c6820f18fe06544458823110206f48ce8037114921961148187055a269c4af82d705aa26b40ba837513120e9410889c307222194445495f848208a44d381610bba08e42e5823513aa3c2c171830f13563c7c1b286fe848308a411a823913522c0c4df8161003a00544b48963138e063c120893f1267023c0418d64848308a4297817505a626244d6820d281e26ea0c7c229138e058411a89c50c4e3c6a0b0c229030e09440b0824113510586499818f030e09441148239046a25a40b082d3135226b44af833f02da52ac03e874a82c308a40c3816112da0ab416a836f139125b6499876713a2007400a896c93a305d41698378926705840c3825104520ab411c8233046a26a44e282d71606258c1b689bf12c2271c4c4820d0f8e189ca7f893292c708e411a96449273100c96a4289873a4b5401d90e4847f398c1388e3882c3063c0c38251045208e400e8233046a00544d489a72c8a090411f8161011e53d20b0c17502c108fe0c38251135209044d58235047259144e38961160626fc49c8255046608dc4e286270f8e3cc47a88dfd1d8e24dc14480a1047d05861148961138e269c013801502c20dd44c482d3028e27143138e6290cb208c4b189ba831f061c12882291352278411489a7046a08e40c382ad0bba007411985cb00460054b22896113a2023c49f82d901ce4ecc04188650df2063a4f0c187055a008c00a89d105aa0db407349d1846608d408c94f492e7172c2ec836f05a619e24b5c2811d3d174e09186b5261109060c382ad047208d42e98237048108a61148973003a08cc11a801529ea023c08c89d1030e08cc11a8ec31d32257c128896b0a56281a4efce9512a908a64b98187047200741198229046a08dc00a94f5011e046408a8095023a27441f6841b1a0e277c1858ead1d3e3a646e28ec71d760a0c1408255073a179c96a933911223b0441789810d6a592a4efc235046653d400a801d011e025420d83ed023208e44f0964513a2061c2ee8239046608a411a82371d5a3a7c74c8dc51d8e277c75d828304aa436c1ce85e72c964b5435a918693c308d411994f5002a0074047811913a2009c8e989d512d627b4501814d1c7127560c38233046a435a4b9c1870bba08e400e82330b9608d411b801516062754a7a8973011e046404a89d10a8a1bf44f0825113da282c50186df2c95278611982351d3125ce11a823916060074119801529ea023c08c89d113c20e645b48187046608d44b949e1802a007411a823329ea023c08c89d1012a275411c8187055a1774013823705ae05d44e981611c723b0c7568e991d8e277c12890db20b6592a4eac23504722c0c0c382ad003a08cc00a89d529ea023c08c809513a2278416b89d312e73b0c74c825112e527864ea839916d20db41b785dd0472009c11985cb002a27824eac23504722c0c2ee8027003a08cc2e5801529ea023c08c809513a215144ea836f06da278637b951293ab061c1568239004e08cc11a801505ae05d474c89df02c60944aa089d493bf08cc11b8d4084830cfca3281ff0f5e0d7a0bac241047208d44f08b030a9208d411c89e1160609044ef8a4301c605d411989d11d8527864ef80e302ea21940c38233046a0b4c4ea89d121ad277e0ba8241129a04644329471002a08cc2e58237209a349c4ef8233046a117422f94a11baa09c46ee49df92ea28f451f942d1465277601d83b693ab275450149d99a1e082a4eaca0d140248f44b5424182ea253400a801d012a08840c385dd0472009c119823505a6591408c811513a2274c0c08d07041607340d1923f038a131c12090d713f909060c38233046e0a041208ea51c6e135475449d38e2e15146ca49d1846a08dc4e7c9c1139b0a7478389cb84e23cc24e0cddb04e237f24dec2030f7526e62a484249317084c4c549538426358a26fc21312a50eae26f83aa936317b4b2049a581fa581a4d1c7db2c292686687957e933f1514ab8499da9fa53ba17dc1a505f5266e19491728ac304e42b049938eae50ea41fc5f1107d1fee2fa87fa862b11bc18a499188fe) (q (ReplayFast.packedGroup 6 0x253c1bc529f811e012420e52739d963ab41888e38a4df0dbc1b29033048e00448d1526781be3f6a92dc5cf220944d61b39134a27b3b2489e8e64a4a71c641d952298fa6562a810d033048e003c81052198a3e5242904d10b04d548163dd910b0e3a09aa8fdcb3f1942328ca168c9a93a3211c4e84eff89d613bc77f4ef39de640028fac4eb1939479e64e84ef22490bde17b835e9df31d742ef4e55a3261c7c2ef4e4b9caa392ca208ef8a3c7153cac285469a3b296c0174b45968a2d0c2958ca6968b14d45a247759f2a3d347bb8e5f1a3a1dd47b651db8bf234da8ebc691055a061c1c6866f1f59288651085810b0a2bc28ddc21914e946be00b941ea33f1d842ef43f59c2a383c1fa8d42a32b151c3e99584a31704fc3408a5aa30f13642778e22a2fb1b146b7478d8f1a1eea879d0f31a6539e66fc872d1bf939c67388e789b6f36d46df84511b6d089e0ec8226a2e316c4aa68484a2cb45948b3d16709d613b47ba51679ede13bc7cd5165a0c6395c8afc4e91cc1455e27784ed1f71455627284e709c23f0a38ec7210e3a177a8a9c1c527fd45463ad914f834e15ea322c6450f7544f61868f52a26b17149b751158416464c0c04ef389de13b47e04e7b80420602261c4c31cf538fe7698e3f09d63bca87ecebb1d8a13ac71c50f78a1a153287ac2ad030e0e3414c8681215143c691b81d1038a3eba874c35b016a4caa872c2ad030e0e343c5866d0cea1b142ef50db86d243ea86bd4212b2207b2861c7810f161eea85bce85041542d674a945c8a2701dc28950ad9e52100c79847538cfe1d4c2ef509fa9262ec2849c7d9140a41ee4d68740a0e7032c0638a8ca0cf39946c281851f254186afd87890cfd416e210850b084d37de0c9895281cf02ac07343b79b6637ac6f88df7024657dc1db502b8bf64c72810c5c304d5405e1278d0f0d8e0cecafd85de839702ac0e54fdf8e4605fca4482f29fb709ac0ce886504153f662f6845d2b02242a7e7c7af0f4e1d027e5c50d067a06022a9c55318dd228645084aa9f5f0604105493d8bee24f27d6c9ad12bd3eae027847d01d11d1e84386170e8e46827d4c5db25553d8ea4480e89ebb36543a185f713593ce6098802a8abf046c089820a89f7236446a88c5119213ec27e879f03d6157a791cf231e7229bc0a78a689e7305240a68a889e4729ec55e814715213c2687b92d89dc308840d081e29d9f24cc3cb4ea986fa4f9c1964ea5834e15e2751c75b0ae9386e70d92a69d1b15dc8664e85826a060273dd2a706591ece3d9857a9cef18fca144a6585462992739d2d920f61fda709d08125964d7a6f1c6c7060937266e48de31c260a7479c4de3853e0a8c6f145718ae226f213dc27b072939be3ad857a9cd7028c5324e1ba366386a21dc9730056131c06d81a7087602ea727c1a90055392e72a8313061a3d7271bcdc51d8a06dc71c4dc99b923b841508ea29ba33aa46e882a11df938ae7a781231cc12ece2cc85851765385e0d481a50055144e28991da9bdf25cc08f4ddd844248fa6ead219165a1b526b1c35520d135062fa940081ff03fc1654d2f85721922414c3ef08be1dd62f8803b0d6a0e7c09184ef2106295c18887e91122225c10690e10366218447d93a305da1ba40b8874f0f7e1dd4a3988fd20f6018c41444b38d6612ca3d2c03508be1e9267bc11d0415337e2f8916699bb0c449d147e989de1fa486a83a699a701148324c9d993a334c74284e91cd5334e26884d31ce53276a618e9098e3041c8964c618e321d02628c74f2be5197632e8c0b1806195c607465da7be32d432e8ccc985b17dc98888510d7a1afc5078678983f1c5c2a28744982b1ed44bb4bcd9d862e766aa81851c712da62999044968b14845a24b298f22591a58ac2350ef61e14336910b0bbd2bce01c80371c7116fe2df86e894cf02b453343d38d860f4a575d29f25ed2b16021811921e203a2533c1e1273929968408039253d298e8228bd894c3148429a8b4c94bf32742958b3e94bb32ec2958b4a94af17c452b48a382460eda1fdc4cf07f6228a52cc00f210d295e188915e8ccb0a7c33248a389f2290c451928894ab003c1354a4f86e20b7a524c123148f06dc63843b7807e056486a83b6948713e43f147a582161e9245bd083007e22da520d33b29e928fe2c98591179928f62f89165280128de008802102cd28d66128585183d28a62c8858118592886575859115e5287ea188c74943b427c5ac853519a1286e66e858119a9286650c85910b02337a50cccd90b0a334a50bca170b26533a50bcbbd0b022ee250ac5d50b8e19ea509c7910cf9284600792f8924b14cc89846d39252220449288c50da5283e35695b6941b19ac33885de94173a5437987d30eae1e5c3dd8a098cda19d44d64a0780864792502c6f50dde177a259c12509b212ca501c31d060927464e881790a2d1e8623a93b6856b0ad43d08c7494030fac6c449ff9b8a38041878dea93fb0c4c72849fb8eae4f724fac52f13e927c696d86ae93df3a1c8058e6e93cb168c0d189e493db31842908c5e93d72c54a93407380ee01ca4f4c96903c5279e0ce81e293cb08848c549e3820a00aa4f0c21d2615275682c93d893a31454907871b06092726057804f08e203a49c785f90c7a19fc3aa867a938f036c08f49c580a64a1a308c6112abd270e29187090b02) (ReplayFast.packedGroup 6 0x6a41bc42c98eaa023404581150232047400086ab0cd21e543068c99124e2d8c9cb841907be1a8c2218229059200ac0d384bd02d51a8e0108e7b016e1a8c9bc845b1a411a8e0c08cdb0d45276610589d91142346264ccf291be20a7475d4c838ff658fa306c00105a218323aac0010eaa1ee62fc92a28eab0004a9187b9001e01143aa87ed23424fcc95a93968fdb0e2c35686ab0cd24c1a3aac00105a24f149178ceb023a1ab435582d30eaa4e5c289c00116c618f4221867f0b8e17dc3f683090ac20e24289889c8fdb0cb476f83768eab0b4c00082d1278a48bca9181190d5601f43c886690f2a1e043f6946727f6110c9cb87552862080c1c4816b09860dd23f6cf67215a50c4680829d1a0d1ee604a806f272d174e61f8c83196e2d2495d8c9885ef0e24105425789d63bca02ccbb329262eda000c05907da54ec727811905a24e5c9ec869d021255d486782452076013494d85e11c52000412b82731fb23c3a12bc30b1e623c6c7b88f9f0c6a0c9418c839d006a11744858e631ea2224409186b504b6218414282ec80030c2c6b285d31aee361c0008007217e224418c825710c24d846b840599c9e0464168939727b238a4084869d05a24e5c9ec9575219e393c81d85e105ee003c08c893f2a760164122929b0ba60c6419287ed0616046c05e82d30f721abc3d687d500e6072489483788f73042434e82d1272e4f64aba90cf1c9e40ec2f082f7001e046449f953b00b2091494d85d306320c943f6830b023602f416987b91d2a01cc0e4894f225354cc1a4933704e602047878f1f1c923c2c85f8123225246923f6d0cf1fb23dc22e9c30b1ad6360c6b28d871aee08bc31a860b073a0c641928d711a92174c35a803f02460a143f6493fa31610442028f7085ef54ec727811b02264e5c16995750466091481d804d0b86434c1f590cb16c61eb43ea80af127e0bdc07655759c9e0464ac6553b9c9e0b4408994eb815a4772727d5752b22393c168939727b21a74a75550d863242caa75d0cf1ee63c746ff8f9d0806179c30592d526b609cc44994eb11d601bc3169593248a10647c954a9846617fc50282469a7b1ea469e4e4faaea393cac890cf0d3a0424a7794eb1fb310147ec50a1801e00648508248a577094493c518b9aee100c6c14e4fab22433c1199397023a04540379349008e171434786af16c61eb43ea8e4f041606740d3950c9c9f4e5c0378e4f0d1e1abc3d495912692170c02392bb083256ccaba8115023a0b448c594a92165462e0ff93970d1e1abc3d682331cf63a140c093ff298641548c54e4fab224d249cb806f269a08cc8678047257610641f6957521a617848598115023a0b4c084879d298653bca9d84e3076a226c3ff95b70d5e1ed43dc8e952b32082c28c819d249a393c4a755b784661ea43d687d52b32082c28c819d249a393c1bc5599846607fc288868101360c2c18c8325272206c41db803b019d543605b950c9237246c66b5591aaea3542ac6c2d12b034e5cabdd3d929e955d6168864916c555c63fb80ceaadf1d049428744aadb112c454539186324e42aafc44d1151554e7648d8504ea3e72aa6c31b02cd12de25b8dfcaa274c84a8955379c2e0de2414c9031051296612390330b862962a99c3191dbe0de2a93c5c30b9e1bdaa92c45d2b0242fa454c4ab11524b42a8fc0e1005523462a088d09143228495540a78c6e029a44fc5ed09d21db4a9940a7814e227c9555513a78a24aaa86c5ad230153f61288c828c8f191c14a54ef9ee637c41508f28a9d735ac6c282a11a65539e1c585df0e3a1b1ca324c55a08a3152a66c7230a9108ae11588a909554f069e094cca9bf34cc6aa82a31b09535e1518f72a9ab0a4c73d921ca5d7170c97554cf86323b7aa61cf2d1f260a846fc4d519aa2530c1509536a987371414f8ddea9773e4cb248ec2a96b53d49be910b04cd52a618c9464a9230c641a1548984be00aaa40c6690cde24cc97c547f8f0218ec33f546f8e2e0602a35d495160a2cfc63f8b54a8cf320c5a48cb7193205c42a0874aa66f2d5459f8aff041e2d3a8fcd33723f1517e38e8342a897014caae544986f252041be53d78c761d929dcc0b52771463610b93d6868f1c741a34df7818637da45bc4ef116d25ee05a8298805325ec3e4918d00514e1e9c384bb24ed1cde3e387369e0b17c42fa94d71e09467eabf86fc8ebb0d7c3ae919e9d2345547485441828e39825e7c0af0c952f2e5e785990b0a2f2a81bc3890f763be681b8ef8a877565c07653e78f5e4f9a854d0a92439450691790e925324502a18c06f28571f549d987baa84319fc69b941b8c7a02ea70cc4471c3150263c885f722b357ec33c426da2b21d0438c826ca80357fc24c419f81b2067a9d5c64727554f9e325871ca7b704d46f14edf8ec64f6a766cecd28363b7a9efc043277e281a9e1d48901d90bde06d80e300560de40d282f6a44755fc91153bd8bb2172c33c4e7b803239ea9d9c61107d61c6c16453ab86ba0a529d1c6c522094e461af8378a6ef10dc24b5373a84256445b345138a261234105537181862e829afc9e50ec931863ed8c60a6af170ca32534380e60faa99ad57f0dfa170c392478d8442078a3c1c7830f194c66a0484bea61719a43ea93078cde1e0497cc71d0f754b6e3d7835906850bf61bb82fd27214b2e5028740929f)))) (q (q (ReplayFast.packedGroup 6 0x4d6c0fb922f0616014400986ab0466193450680290c361c7c3d7939103620884816960d076e1534293857f0ee900a601182330002433c8bd85fb05a20b4c8f6824722063844a558c1506320cfc49f85d3141a19ac0fe86ad00a2193430883e70a4e00a22e9c67f0c7a4fec2e94c15804600042fd935b0d5a08cc83d87410c7a3052949d0191c1147b601190cf00023844213917b03fa1ab42fd86ab04664a4c3348781231e47b450752938046000470885fb219e108411986ad26b64a4c335907b25db526c2135293804600042fd867f0c7a2d8a8a8c3e307ca454291bc1a70aed1ece10187b2947f160451f521983fe02ec4324fb580763ed44ee41bf837e15228f6ce550a91463e33786690d5a26b483d877b141d462e2fb86f6a2a718fc9e350378c1612ea6f3c41909911dc62fb90ac84531c64afd92ca80470b4c01142078b322ec2011c0230ee2081c00082290ce219ac7ae9037004619cc2a38de706fa3d04849503782c2000410382290ce619ac01186711bce0df481b9092a28326a4b0e51299b0242de7cb82751d8940de1ef93969bcf1f6400086710cd641ec4d6867301c607f43558a0f1bce55fc194836722293ebe3e1918e9e830f9c9cb4ecd81c623b60fb878c8047000411486710cd619cc10387d91d9a008ca91907b11da33fa701c5e723da18b267fc37d06ee0684873931091db081c00082290ce219ac01195231eba424c2a381152bb1008e1038229000219c433586730fb2380c10382291d9a008c000866b19fe106c1f687d90ce21114393869d0232058483d9093065218142618c990bce18b425d88ed2aaa43f2766c2d1000219c4335823725324eac4d68a0e8047081c00082290ce619ac33887d90046380e1bb83891bcf0584689cc2d20f5008e1148207000211fc239866b19fe1064046808b0fb20b4433886ab023a04540b08023135a424c1798265099133fe0b08f5c99932d2c64d8c8502e21d2a114c0010452081c3ec82d11992344c67f87411f9e1c64a5a4cff817a17dc39d947f19fe283a689c2070fb20b4466480010d5643acac594b4999304641144513860a4e4a114c207199207e4114822106fa0de4b0e85130002468481b4cc98a26000411491a105a207f47a094f4978b55ec2104bb3a8fe205a306c4630892116c70145138a2602340458115023a000411492fb234251c410387d913a612f43068b2991622d8a306c20713a6000411492fb0fb21d047e787b70e32183450b832d2725285e2b090b6897b4bec8d09471142e17dc45883291652266c69b84bd2526071491b89e8942f1d043db871922a65142289c001040e1f6428987af28fe17dc3a045138002081c3ec93c519d6047435582292b162ecc507929300021ee467e8d0f040e1f64168922f04521d041948cff0a26285c22f89d89767081caff93969753094c7d74229800219bc10386690f221f64114907a942f33f4766829d07de344a3b1cbc5142d0b2628f8425243100a63a4911506ce1d8ca4a82c917663284651802917512ece1c8888b11ba33245d98de69993333c6649653176d44569af8378935326a4a554f41a10e003c7a0900ea15b55fc37b4207840e563281bc2d104ce53d27a0d3bb03ed37ae1398d48969f16641a849d9a9fa30fa103c2d1040e273e9ec93968eab542410546a39bd60a7479344c39e6237f414e8ec68977179c97683b4859351ac5a7420782c2046400082c9097611bc16982d10c92326423986ad0d5604249cb84c3011a106410382ef94b654ba103c3ed0ce219ac33983e3141a1c6c1039387206e1fec04d837903624df436282ee898712ec16886490232153c85642ef939e3714762901305dd12ee00082c90ce219ac08a8119023a1ab435582d305a2008c25d80490986058438e892a898712ec28d81610985146e02495948987000416484bb0ce24a0c169800105920b4435586ad023a046408a8023245e1a7408484c30d460fb452d851a8d47000416986ab0d5a0b24168811d0232045401184c30eaa149c7bb83f71f2112ee0b082c90232000416882d30d561ab408e8115004619cc222869d021244541f6808b011a00ac35184bb08322764340854889770b4c88a808b011a0004164867305a21aac356811d02320454011802b0d4648bc338866b083a12ec52d8f40897705e425d87b7041544562a7800105a20b4c35586ad023a046408a82c9004648bc856cb6f1e833cb4b288ec29c0f10048484d218ce21ab4355871f141a1c6c81b475585a6000416886ab0d5a047408c81150592008c917869d0212130c293851b9ef6348479644c38ce219cc28d800f0e3e283438d90370a2a081c26183768e3f1c7c30d451b8d021ce428d871b1419008e00086710cd619cc00880190042008c25e929927724eac8a087bb0e3a445473d871f14190b260008755011a4b041644d21aabe37e2164c755011a022c08a811d00020b4c164838b02c21fb46908b63016e082c0bf8549000218f433f8e0719b600ba703c0b9023210fc2d48a5b1c0e393e7a094b31c4934861c587ed00562194351820a8b6f3c3c75d82711ee10b2608c87550c1a00041648b630c7a19fc2fb964b0bc232641f6869d272e106401784e312363f446a2872d0082498444988eb0c5a08f42db4d1988b6117c6fd49c193823712351c19d034a0de225ec0bb033a) (q (ReplayFast.packedGroup 6 0x3b820fec02303fa08a6339956683fb06ac859800105a605ec168927d02322704011844526fa047434e810906fa0ddc0d881a101a6094c3ff889b11f208a41798049012a106c58c86fb03fa3e4c1a58f9485e7270476c84890b6e4b542008774845304240008445023242cc16982d124fa27041be81b101a61ffc44d811d26fa0ddc0d08253022a058435586ad244608a42db851b08f23484878878c8453471c96a83ed0a9e381a011c1ab2166046403e800105a605ec0b082d104521f5417987ed0d5e5414a8b817f1382174c01184652a790bce93e89af13821194231901f0f2a54f2114c1ab21664df408a8119023a01f400082d302f60584168837d06ee068491f8253045205fc2e98023076e54e4179841b097b37e42328f92876f1aac3a389c108be16dc02485f928422192114c37d06ee0684859937d24fa26bc4e0846308be119480f85b7045254f21a0c9511e3908a635586ad25f646849ed87b90bf241843d7872520ba0d7c28691db083905ee0d5834105a256040bd81ab06824df43ec93c519d608a41db87d90e321d040b090cb0fda4becafd85f72342177a114c119023a0d049be87d905a60b4411483b7a1961f640b082d305a2454c8c786710cd633fc83d422986824df43ec81612196454c8c792fb06fa0ddc28981a10ec23f3c49e89e882f706ac1a0937d0fb20584168822929ea4f6421084bd0e321d042fe8537001e05ec8268343076e1b0c4b04537a10e53dc2e789f0897b53d49be87d9296a184c1338fcf02aa1dec1db91a086831f649ad8247283e4342114c9d30fb206ac0b082d3023a0454859808b26fa08a4ab7841b0f5e34f438987191eba463c50b863f272508a63ec82290e322d8c3a24229811608a40d590b326fa023408a8119023a274c000816105a60b4493e89c106820edc345868d0d56507c24280170c92303c1bb94a517510ede3ec86af12aa19ac3388d12868301f44e987d9004654e49fd845f08c6463c97d91a1097a22c475d8a63142e394a114c9d3000227aa0fecb190e3d06ae0d58b29045207f41a083b7219e000429c854f17d50ede0b082d100924c84a89851b1dce34f21a0c1ab05a600045948341045214e42a78f6d1c0e32120fec1ab16520b440fe90cf2b020bce0b080490f7234f4a8941fd83562ca41a0822905a6000429b811900fa06ac594822905a60b44000853903fa15344e793f283fb3f9c7b68df908be008a0d5c1ab05a20bcc86794f527b21094594834104520b4c000851f29ea4f642a49099284a05fc92a831b03fa04f21a0c1610faa40b20fec38b06f207f411081a319920edc0f142f383562ca4168842127b253d418c833f068252ac8bd8d3c83572ca41c58229061600040b082d305a2042408e8119022a022c04682f3035611144ef8c0f041605fc43285d301361d5420d8ec31f2237e4575c03915d51d561148b29023a04541698161011a022c0d589df181e0b441798bb307161d52773c6ab0d5a19ac33894e70e3a186a0d5c2d116520bcc08c807d071608a416980010356106c7f385d31bf254bc011846308ca545c8cd86171f1e3e4c3c191a085e738449a483191a7a4d5a0d5c08d0116045408e8b29045205845d984190716152484c872302fe4954179820b035604f25d9c2d11fce10742e993d92a5d2ca61148b290a9e2ecc5948415272d2ece1148bb31dce0b4c1688001127e2fdc5e88c0d17d24aec5874ee7976610841ee82290a922ca25d9c22916522ecc2a74c0f833a54da5d9cb2916c710649cb4b29845200041688b29219e2d8c5d9853917d73b0c7c882751afd2eceabd842496c70b4493e90cf00022c64a974b29845200041698b29084e14e449f8d7f1f222fdc6068be9161e09cc93c4b2985a249f40008b19005e4d24a974537927e303c5fb8c0d180614dc77349af97a62fe460c8beb25762c4244ec0452b3508a600081610fb2281435789af0c9a0b4c594838b2b161c64afd82291f9e43ac35f91a10da20ca428f911506ce2274a4a925906a241146004b2982c21f6450286af16522d8cac2935b0dde2ecc7a08a0c96c72d8c2a38b2897674df45d949af935e1c541d94b6396c62ca2849d35b29e92816345868d140a507a5d9c6f517652d8e3ec816105a22d8c9cb83df2196106431e9093140a17ec7e794b496531f640b087432906365437786af0e2a2ca28fdd271229a3b7a8f6c24f04ce442e687910aa05b3a543f686ae931f1c649b5898f0efa1bc44b09228999307242af4cc18c224d0a642cc0f161e2fdc91e8c04982b303c5fb8b85041e30225ffcee106ed1dd62bf871fa08a07f22d4c5690b511c6e0fb84870c920d7a2e9c00118510ede2bf904483fb2ffc5868c01285a2fea014c46f2619008e5888c1302e62c443a58bf88003000401491ed004645ec70881fd2206003c35582330f0250ac9cb40298002008c708917b29560b442fd82472206003c014908704ca185ca484029982a008c0009103001e38448bd94ab23da07f435686ab00520edcac1854b0002008c8bd8e1103fa00a4a5586ab0d5a433c881800f00a247b42fd8247182a0b4c18c833f127e0edcac1935b0d8a54048fd8527199232146608b4b2a2249e21dbc6c50b9e0fac38d854f0a3100a60008023219e45ec2fd82d105a647b412391031c2252ac0088c1506320cfc49f85d3088a) (ReplayFast.packedGroup 6 0x131e52f8da483074e240c18413047a14c20c1c74313da15fc8e794f513361eb40c186d1179a131c5a887db0fa62cfc5aa821f231231e492b4a5fa0ee409428a85170c2e4f924f6d397239e2cc41698bea8307365438b870321d6520c3ec958b000227b4a7a93bb047a093c52f8d55098e087c1c880830306221ca028ac896634e5c8e78beb27b64f9c3d6c23d270d131e59187ad21d6520c3a2957f2b16455472987171662099c812801b169a0ae475e949909f23ab476082e3098e3b7c59c53e7a72e473c2d98ec4a7b75454207840d1b050b5e1c382d6a7771f64a7a90eb28460b3c8f64e0da9ea43ac9dd45318a6238329ddc7db28460b348f653978e864e465b79389805e091c5f54413a712104c2048ec7219e3dc29c4cd551b06433c2038d76a0171f6c8055387964614d462f53659b021db46c2535f81f650da805c7d905bd28b62b7848f041527be4d38492930b48e416e42d7871a0b5616b82d489931c6426444e1a01627bc270898493df402c51689ee97672ecc6425357a1f6416299bc56f0989442e2b3856f090513264b684c8a15f1d649144fc1a21630127abc5d5215d383629f8b269c133d5c7068fc108ca3822986c86119b93d0e7a194e0a60f19cc16f48338c5a20cc97449b58e2e3a543e989b50f754be60b08680a5d71514ab0494b8b9a44344a55095800219f2264c4c912bd38160a7814d160137b616a91a905bd0b5e00082d699db42546764ce78a56339a6dacdb525d22f8c418883910c21ff40688e0505d637b2974cdb50485229601d88a4a5771e143bd8ffca5670f0c82c5293832a15720ecc3df086a177a0e6c1d9039a082a93cc7b527cd4986afa8548a487528c015521b8a22141c20e4c9d8a3e262a4f8d077083249523d6c7b70f5a1d123aac755193a13b44f851f58f0e24d2738cc0d0c4e302a734ce631d8e0c347a84db79b6e39c422c846b1cd11d1e2fb95fb0ef619e2264c261099115c69c485d510b50bde2b88746827304e409a82f70605351e060862b0c4e318a65bcd47196d47c63208442a3cf189c5af51db8fa61d02322cb4b18be051c5d842298fae08a2320c6410c89475e2518cb0a3a7545cae5516f934e572a2b1c56309813c2631a8f088317062c10c916ea2af4ad434b8976a2ab562c904515394f212a45ae514587161c64afd512598d212a455d4fcb8b864ba239fc67d0fa63f2c39f5115a47219226dac0411b69443e3e9907a9ffb0e2c97c49738a7e25ca744cfbb1d1213bc7fe4bb78b2616445db4db5807200f46da510b89463082869c4a3182d13362668c168d9f1ed43d886cf134d13462688fe8a1a32b7c2548cd4a16b0eccaa750af8b8e19e2845c8b1090541864d38498a0bb1ec424c4cb7996e189c65a502d8ada159424150198bf211bc9514fd1977e189c5e04fcb8bee1e14afd867a93eb433472947cb994a335c5ab8cd10f9627d233bc5d50ced3ef6009910e9f733a548614fb7a82230ba7becc170c4e30627a0c8df10924aca780c0751f951e9620287a4962b19d458a4ee78bc6422a2cfc59f28711b4e2c486d28cb7086432d4d93842e364a289c7a90a25139e27391569dc319a48eb4a03800242d23f4c03f0fd119962f7866487fb1f2c1fe49c78d86280a07bc0f7138d0ede36583b69d47084c85749258f92249274ec04124c128360b08a0c9d23158c23685c508860084736c5c7098939ae18c83550b8e1714a4782989cab19bc33481610bbd394e127910a80c3218c0304e198626361a2e4c5e30b9121fe00082d48a7b14f443f4ddd8a4a583a6c9c523281d017e297805e9a8b087c74e4d219eda111c7bd461b92c2186a68ccdf9089a3dea689cfd11ee133fe22e84471f012ece26e8bb2990b32148aa9364990b3ee47df84ed1cd92ca65948e57099e3daa5d9c4e31d212d8e7de84611f712ca626584e51cb9298e2b0832c9457064c90d4a178a6229821a1c34328b62192346d45f046a0cfa306c60d0d1927c626a91f51f6d277e2e68019210d273e6a28eba92e31b349fc90689257516c495484b9a32212c2318df08a7b28ac2a0853d12e126c62288f7c935f3db47bb8df91f2626c47bd49738a622d5a4acc7d90e8125466bb846b1b09212e68c8f6e8fdb1b14751477588b239aa3b0c21916811d5689291e7228a327238fd2430e3d1d1e926886a8e3f47c42c8859317851a3694990191c311a2e38b95588ba739543dd453784ce4bac1324513846a1ebc38e8934876f0d64181434ba01e421a17dc0d901be00aa179c37d1bba0dda169d4692a510b463e486df28ae2492114c7570f7506ae0ae815f005505ee11080e3023d008e18e95431bc100060bd81ab05a60b4401182290002433c1229033048e473452c94ab03ee004c2e385fb21a634f42448345060a144c1af85a706e900060b082d126fa53d49ec82f3135200044aa87b50d161a34164834317d60beca238f0085f7153c1df8420800300040b0937d29ea0bcc4d482d127b20b4c1be83770442068496d923f1632403c07b8beb29ee20dc42582fb08420f044b942f385a60b44132861300ea25541be83770342364a114c02300020b4c0bd81ab05a208a48678245048e2964a5585fb1a7a54e41a289ae8453008cac641fd92b20df2011c17b004607f41148115023204740d5800105a60df41bb923f02fe05dc2e9877523a6))) (q (ReplayFast.packedGroup 6 0x14cc5af4cbb9ee235dc13a8eba88ab3dbc22a8f6897d717bc97a8242973b361c1898d4896f31b1425f4a61801e0faa52eca6114b92dd629980c096a733fca988f72967f4094acb886496733dfc3968f82966b18a46174b199632032c0638a9096332ee40618ade960b394c1a54a5fa99637f23b8c2d70ee1285e99a87ba8a631f7486544b787324eac3dd43e587ca01ea0f6c4b71a65060e9ae802a819f033c0c1874303da0c9c5f5440ba80e0f4421242d38d36415c0839556819f07b421180cf17d6433c1698d7f1f223db42058e7085a714c40f6c0cf05a64f6c0c18423019e07b480382d28f5b3b1c5f18f708a634f6c5f54423884600040678531166a35fa298d3db17d6108e06781ed1672365217bc2f7041507b658c80cf83da108c06743258e3a0d12067c1ed13be060c0f680cf14be285c58287ad04be04246fc8f6d1e5a14c4050829d0f221e547618f951f1e0c9423484e91cbe06dc7da4b05942e033c16f818314be07b41b785318cfa11146bf8f911eda2fac9968327064a0c6429888911f2a397c7a6832f2619297e0f681830f5a3aac12f94c294ab1a6c14a4423a19e2faa067c00103da060c21190cf0f5a285c12f94c3220600b402889df084e35fc7c88df91eda397c79685e708be498c11780a10216226c53b87ff00fe033c0a18288942f07b475549df93be368c2018d8a93bf10442028fba8f5b108c0f6802f2075108e0f68bea852b041c16541ed942e32ec50b81ed14b5097e15c82d506c20a544ef829283db285c0f6816104be108ca7a87ad1aa21aac35685f916de10941f19025202e42623d6c2b91fce1c92211c18303da53d452f82d702c2108c7f39099284a1c8c90782610d221eb43569481202e283c4ea856d21891eb612f94f508463f9c15c8d5084bf0b5c79581ed16a653d452f804f05ae00040b081830f5a3f9c12f8fdf059e529a3d6c183167e013c16b81ed000240948b1832d0f5a4a9c30b836906ce0d64075938f08f646cc507895d14aa2c1485b4b53942e50b2211d4f5142e40942114b3f85720b541b0929094ab497c876829f1739285e0c18743064e07b46ca8719277653d416a902524711eb613593e504ce0afc8588ffa8847108c5b747258572480a351c7bb0c221c92298d54f14aa440a209c00f2b51102616a82df01f60b2a203d23905b100d601a80888593179c2f68f9c858b00d401f8d4883db1a8c164818303da08ec86783270632104c3a182c5084e2d443138b52858b398c7b88f9f14ae3d420f6c2c905ae060ca7a82c516ea0c740f684070a62554c4ae94d30812109c5a8865916aa1bcca23453182c253d42fb8791261e3d5c4ea89ee880f0b5ca7a82c5255e101c4ae85b3216d101e3c8934483db1b4416b94f5058a354426187910cfa553c5bc8c99080e109c5a88b550c4e1eb45a98b3f0a62285c0f64b7988f216cc8944b758e8650b45ba874303061a8c19682d729ea0b140b082c9009e22acaa98b6f14b64f5452f86590d9a04f4879836f03da14cc5bc50f3865a0b548798a6304be069a879c2d505be0b0415f811b084a46fc8124b758e86060c16b94f5058a058435182c91aa2130cb25872d16ea18a45a990f3084e1d0c0c1832d0bf211bc23c83c114b6109452f915102791a8e0c183250d4547e66fe8d3304e6376a351d4f505ae060c16291f905ae3cac0c182d729ea0b1418d832928560b2418584c32c961cb45ba862916a64e2487984450d454e26879846f258b275421250f3a7ce2dd2872c1db20a30b5c0b14e0d96a219645aa46a3ac964e24351491d84460b7a164c1830592247465dd0cf28592476193874285930b5c0c194f51c1a2e741649553053e0b1487642c99c1a2e740c1853f0a5614d465d94f520a20b24879829d123a43b2164d54f0cfa53d423b82c8a0a353d416b879128613836706818329ea0b5c8fc82c5914e0ae41b08399072e4eac962944f058a1eec19e90a89c1b060c1949051030614fc2958535197653d47068da92a9e0b264ea82c920ae099a828c1830a7e14ac29a8cbb29ea1504185831b1c1a19f4222891d0d4617e402993f92071247631f891c9c1b060c29f852b0a6a32eca7a836f0f161e0416a8e530582296c9ea8a5f093e439448d4cbba9ea50845ce8cbb2aa60a7c70690ec99771d0c379954f287214c42138cba9c1b229c70690508613528c184491d914e0d8448e51f99aa23cae0ed8163809647e40b181130236417a351d64b1e5632642f8889711f64a043518eaca88f2dbc52d842321324092a1cc67d0bf211f498e90f3053a43b2a18c32d179a1e2c3c0836f1ca6229c16f90ed1d2a3ee414e86c7067643cc9f28a630abd50b62138b6e8a631d0ca7a95dd0a61401e2138743063a53d4b018425285a4f648128de1200e4162a16d4f505be508c812542b830650861948742a713138c64c4f2b99323cacb25418383064e22a07c2cf27b139e61678b1c93db39e4700418393da060c9fcc42507ba296a9f3c49f16bd4f6e8678426a72f229c6a85391941a56c29c3c7931d0d495e7ab9310a3ab02b463cc2bd290927b60c18743239e53d48ea90eb2906508c38c922905aa365415c82bf13da0b7a5a6c96d05b12ce638b89ea9663541c7654ac9934e25da4f6d39306720bca3d6d0e3110a23f42d992568a6340949f2956083074e2416981832721) (q (ReplayFast.packedGroup 6 0x33aa44d24d10b9515e36c9457282d4e9618893a4a39b0ae412f91cca90b142c03b545f981612a4550413f840204fa869d0d328be300aa40cbe5170951c633d946b8c7a2b22a34c4a3177d2f962518b8e96172f7c5ec8be5247a2c2aa33d4a50055517e24f8c0aa1a71274869545b8f161e0433685d2a7c3327c5da8cc7041e333203bc0770301492e92593e099cb33e4672865919c13a164e88e84a88f264caa78e6ea8731524a4e854e9f0b141c6b74ef786e20b52594cb291f0925ee4bd82ca9deb3bd43528ef6a8631d0caac86fe937b18441f54573816e15cc4de542d814610c29abd3571dc94f46afa9098986750cc6198be4a14b164c2c88b929e0b3c14852516b9dca0b5284ecf2f1d8a0a7c7cc4fc7a71e4a1a7e2cf6f0bae3982738c5fb0cf515ce2b984428eeb3b1c6fe8f9d0eea3dfa6e4d18f0a39349e5da849f175d2cd659a8fc70bd63f1259ac5e30bca3f221f8cdc914a20fc4693462b9ce218ac59a45758aea1e049e8435b8be2427203dc07b181d06a61ba835b034a06a41ab948922d51d1e3d787a70e8d50ae7cb8e63036e37f29e1c2d72785509e08f80fb05a950962fc8a30a843112c9684de3843e378a09fc205027e278a433c8670721274690789d083af03ac0eb8f62a7f3120c50a51bb87ba27ba6f1c21d23750e261c48de2a2b30b5c8ac518785ae57ec8c353f185ae174a4abc2d71f7a209a10dc21b12ad2fce5f68c23184a2f7c0cb8bf2a7b71d3c7d746a38d8a1a8a62bc00f00364f6a57ecc5715f94ec626a8f6aa50f105424a476f8f7e1dba80bc3390415059e0b392872761286680b8a18a7cf26b44ac40d5a5aa117c06a506187be4182973c42127b20a52965d2e72bd21cf439d95faa02f160c2ca8cf087170e2c965496392c6405a5d9c51f176504be09795d689c3147c27053b3800219ea3bac2a30ee93b9e2328ee6a3b304148ec4229870e08a2163c643058d3ce611c8f38a4cf08849334061807e0182641c6d1190543d63d493b29fb708d47ed425b8622096a14bd0f5052d16be1ce85aea5971f54a4050178e324b2a5e4c239202d282e2d08a0a85a314cc168489f88ce227a51fca3f17914f9634d9109a7b63ec24efc9df0b8e44229edc3e12431387e241841509252a4eaa285930b022a4a6ddcdbb1c5e136c70f53bb98f21eea9d8c12d0a394e268098f74a6ef42642a4535d89522a1a9a3c0c515494ace9598a54899b1334250849f15514d16008922e960704f425f84c516060afc9264f8384323e0a99ac0c317b94cb60638a88858f0b1ca1b4b7585860b6a593cb7515b32b6459352f5a5ea44a2986cd170a91463e3d4918e81ab00ec06a52f5997611a40f652ed883a109c037912ea4bf1c7c8224b3996723dea910cf9b1f1e1cb47cb4fe5a9460c02510c3df0d2e124a3f6c10b14411ece2e787b30fd91006901840118c5024e03680929f7f41649ec8fbe9f4b269c24b4edb9aea078a55ccfa51571389e7438ff909b63f924efce270346277a3fdc1d1038a094a2f9c01327e114162f987fb1db6179476b42f78a0e141417b521993c61262901c4a3094a2b0a1c4c3890601458e0d391629f6300ac4f193769b573ec420184051b5523fe38488fea15b0e2c3639221092d1f9604187e4a0232a242548ba095b315040604ab99572127c56c47338f921cca14dd23f05351f7e3ef90ac838f071c2094fbf892a124c08294f693bf442471385cf1cdd074e0e989de9f63363c2088fc69b1b122c21049e38202278a55ccfa5202232d2207c4990202538a200c4a91571074e2078401081a36320e3c1d3038e082a47fc7c711fe1cda4fad02504d23ff22f9c7fb0be617a47e344d193ea421a1d5c6c522110ea61d583a909a213a47d844d1875213447df51619696020c56a4fc38f5245821d5d62107563f0c2658feca347068c2bb51618f5e1ed42e9413b827645828c7c7af0f6a1edc2e9413982720c12772d239204a2952769cdcf1da6114c7724fb189a63ec28c3c6110bbd44967e991249fcf12a4290853514f93f4e24f94269f4f409420e4d9782fe1c8c17b92548cc33f9c33043ff9b2e3f4c7d383ff1f8d459e0098021234609228b1c75b0af943be8c390ef1c1d41ce3398dec87870f0c93890fa8e5f1f243974fcd80264ec245dc8bb1f99325e6268281192d22ee83988baa2bf1414b04444f894a2ada211d047089d0a5614a94f5237a108ca7a87d92bf944168829500a1e71df440b509385ae463a502c7d902c21bb437889610d5d0a5616b8294864f07342d84295a1e6108c3ec8161140a424c19387410e261c54506918f05aa53d42fd8294864f0c9ca7a5093884600043ec836d06de43cc84987410e261c5450680eb000216c442594f523f2410c8b28b191821454624b89ef020a0faa529c7c314a60622879c42302c22814ad850bb843a062285bc63517d5415e8b38e5722be399a4a8c9511a65401e34795969a07153c0674b638c6a340a059c0b30885116e5b1845b08ba3fda211c4550a9e108a7f3d0bb077134de1029218852b34dc14a4fdf87ba10827ddd17b29e93ed63ac83749363533c1be4455a5da1082227c44f08aa119c4d8444f9ee63e642278f809f0708741098a689e9b24443974f2babf23e2a755d4d31ee5368e75e8e9f1d32029c75f4d8b8bda4d1c85f4cff8a3e033a48dc91b0a6a) (ReplayFast.packedGroup 6 0x51442e19527034e092480b832c827308d408a8b03027213248cd4139811a04e494d82fc82732c0c11a8115027213262e1906082730ae408e8119059a2c0c09c808d011649fc11a8115000209ac79b84c9005637d458593e50cf92c2e6a88b0b2c06106ca7d4df58882177a581c08d01160474a78927f046a04542e785d50b8e466c1358fad059a0ae460791bf0eba0ddc37782fd9bce1d0a136cec91b8a3afc352822a82732c0c15c811d061609b404594f124fe04540468df522aa04e43e985cf05fa09aa6facb0321d6379e20c9238827308d48aa87d3181e4e4c8df813896070c2c16a826d811653c493f824f059a1f6c8cd826d19ee26842e190f30dfd268e3e68b0286bb1c64398835d06aa268a63ad07918e934de42b802b1f6210dc69b95049b830db40704b038d0a196490342f585ea450c5814da1863a41ba264c71923b6556437686f1083213226c6d3a120de51926c5c7b11bce43aa69cce7b016134ae35992f299ef43aca419154928711fc49ec78f127a4bec8d086390ea64b7a447c2b9111e097c392894328b2214491491d08ea717dc3a9881699bf2b542508cb08a2b3f0c28a47538c761d4a660c5991f5d2f9669b927906892e4e2778cde9723089416a4b8f8bf211bc33d4b8d8bf24a0a5c5c71923b52e2686782949323264423f879521292e1e08a8cf6970b11c481445d38ba626f25c1c03f00763702435d1f1004221aa5c0c7bb102e47443f94b7f9bea100c35294f925a91c1e9f993d90e0d2df628f95ed14b52dee71c8ebb09b23b025bcc45d1b152be62528ade950f296c2a4802e94c33b6c97f830693c30f1c1e485c314c126262848cc092f717342e291d11d9d25569b793b903c523964b682da91c73e1410548cb9f9e1e5a461c7d905f120469a38c10835f0d840d747f1853a3cc202bc15f00ad1e6e10081a112f51c6e35284030cc11c0e423927124291a4eade83c68cb74094959455982e61e6a296c0c32ad513ee0ca913685ff1a44a2e4209ab1651ba0c5c001012d03860c58b8f093e2e1c10480e1150d08260c584a9171d038627d8b8505fe038410480fd2046496227dcbe503170004070898909f6529c0c58b87078208248e58fb11f9a52ca17fc2ff0a5915560b8865a8a5b2a1c07094a709522e1c4aa8b8e85ff13ec5c480e1294e2e1c10480fd0b02408c5c642f98e821abc3898715141906360b9852d031907be384874d095e499446188c5119623940f786d481c303843478b8e81c3128c5c2935d01c203f41ee91b1294e2e1ca5c8b8d1712160417c40e197161a0c347869b171e2dec1c287cd294e12a45c38a8701fa2be40708b910e12189cab988d1126e245c48883d1118e238ca5c92650aaa2e32070cb890a6a08643d584fb294e2e1c3478b8f09522a1c34b869301fa038474a8b93214a505c17c88d9292e46c446283d1171620944b18b7e81c314d43478b8f09522a1c07e87cd294e2e1c27d87b113122df40b282ff135615642bf85811a562e348de84331abe34e42bd91d9236245340d38e4b01c210640fb455981fa14d410c85b505f223648d88813171605cc32d42ffa75e03f45c990a525620be48d88b8a85f310cc5c6869b0c9210dc2148af9043203f43478b8f0f9a262429a85b511aa23244f98b8105f20234045811d28cd0be62198b8d0d1e2e3c3e6869b0d2e1a4c07e84371b1a19242148af904321ec44c483bf078211b4238846f1712177c29a85b511aa23244f98b8105fe00ac04594ab03ee047c38d90e7044a0be49b682f289f72e14a4084a529310826a538b87041210cc5c6855903162e3c3e684a9150e572c4938af907a22e2c10c852b0b6a13ec2578b888ab3529c5c38433171a11b4238846f1712156420a95cb150e12a45c795b112aa2e445c9874d13c115664c494a7170e0f04884801b17122be429a8e251fee1564ae58a870216023c6d04559882e36847fa810b0d4a5272104d4a7170e25dc2498a8707a2087425284a9170a2e3c51083dd03162e2c20a8417171225542908b9303122364462882516fe2be40b994070a022e4438187d927224b14856418b80022a1c25294a715f22e145c391c900021a3c543821d170a2e1c28f8083296a124c2148433171a08245c5854517222e243e48581125a41140c588d517064ebc46489f306c22e02104cb8500022e1ca5a8c7116f60e14347849308662e3424c820901e22a1c041851f043a05ccab48b830fba2de45c887bd101e20444aa90cb11821fc447e8b9324b2193493285592cb52de60008a870a3e05ccab48b830fba13dc5c68b85170e56c45c48b790ce219cc23984212692429425791111cfe3ecc775814d17c552d628f868f00022a1c4c483d107ba0f7c5c581730fca55a45c88b830fb64e441c385d50b8e41eeabf907aa39352d48e48b8aa96b10743478001150e26241e883df0fca2e449c895b10baa3d72a59c57f0d1e2624a598433090647fc51083bf0eb552ce5c685811711529e24f84a1293b2e3ca4cc001150d52568228c9e83bb18f4b05416383ba058a6acc301060600846ac549392e632c2a48cebb2777535c6f8521f923600ba80ed21f277536fe7b78be31d890a368e28e9f051a37126d8cdb11b7e0a7c6d74bdb97b6128c5f04a1f871e0b523b0c21f0ec1132e80e8f6f1f0e132c7c74381870203cc50f548f812e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d411b80b7013600ac909809d013e002c0048f731e1e0bf42db8f49023a045467e924d1ed61aec7b8860b0bc634540009167162e42cc9a68bef06920da41b3830b1eea05c4198930918620384318862f0ed6083447340b7aa72000408482f505fa02dc06887f9115e12aa05bccfd046e54e401b8e5720be060c60b40b5aa72042405a82f51ee63ca47b88ee7050623dc3fe80d1006e410c72b40b58212000c0508f311e523ccc35295248163033408c811d022a022c046810907da08e405884190a3602d405b822f017605d404d802b294634040508d1082eb54e40ba82fd05ea37f43528dfe85fb3dcc3528f7082eb54e41419191051a0bd47b98f291ee23c3c7b68b351eea3b9c305872d02e90bd616491f2851b37f46ed8df91be227b4700860b09c612ea141d5391db2270409cd1f30b6d02eea868d50816f0464058851b016a54e420c8239023a0454045808d090a0b5ca51802b017641644bb80b70882520c66d802f049250a46a840bb87ba02c205bc0b10a3602d408c84852a72106408483dd12ee520c66d8df91f263dec4528f6c816b02d405880cd0116023416b80b720b239da05bc115023208e408e94a3005602dc28d8001017604e416682831eae19f469b8560850750643ca93f8816f08e470b8355017502d670882390232047408a808b011a08bc9be94a3005602dc8dc80b4827300046ec8408816b02d405884190c7a00040ee867b0e86487a05ac0b10a36046400084452b3a212a058c119023a0454045808d000204e411780b127f61114a1293c0816304e4066808b011a0fb40588115023a0464084950d016908be11c92d70172490a05ac23926fa2704a51802b013602e4a9e80b504da3b1a05ac039054603443fb87ff209623e405a81579e364aac7bc40b584e2055c78940b1827208e40668119023a0454045808d000204241f68e1105ae528c015809b017202c405a841b138216dc01d825d27924e5411791ef1136120c80f81b10ffe28c450a867d036e514406885f71f0a1d9c7338e5b1cba08f425a425d9d8e3af474c85e71f5108be4e085b70c7e000408493c923de06c4a28942926961e541668ea883534d2c78f40b58272023411c808b022a047416b94a3005602d405c863f1c220334000841d0bf24c745188993027a145469c871d2ab22df4a974139819a0464045808d07da04e470881a9045e106c4e0822f0bf2384408e811526fa0974ac78da284bb08e4a51802b0136042401c82551e363c447838f170c120a740688aeb0fee0c2c82589d1229a3c5427c83d484ab17e41388f311ef2029cac78f7e845f38442db8115023a384408c810926fa528c11c802b1382026c000839d007607f46d18ec71d3e3af474c80b70bce08bc304806725aa0a24448889b1132412c41e87ff0fc6034427b8ba9065e0974156828305aa20ac35884b128323b0421d867c83fb00ec9ca889b0ffe273406841a98232033409c8e11138204e40668e1108c606a422f8445011a07f412a8f0f04e23aea12ac41b207a3e3a0fec1390a3e107404692c08353111408c808d2582344a09cc0cd023204e40d4953d08ca27020d4c119027254e422283ce8273543409c419d8d4a0d0209cc08d0116045408e8119019a04e4185823900fa0b5ca51802b033a082c0b681a91fca07f474241a9823a045416b808d0232033409c830b011608e4a51802b033a082c0b68d5100fa00049f9828d1622305c4d989b718260bd428f841b03521d2c76c906f060e2fc45fc86b1059a31845e98c190d0a189c3e395730e123cc478d8f9d122249ec31a82550fdd0bd60008c1713d643047c8428d811a08e40458115023a0b5ca519385005507f628f938503530d2416b830b1aa2042458889c10e962fe41b180e120ca051c5798e4d1e1239920cec239290e02dc6ba85c717c904e60848119019a354404682390116045408e937d294600ac04d819d2a9a04e20cecf9d1bfe2bac7644139827237f45328ec6827327045798aeb01a23a7c3ff88f91dcd033609c8235022a033414682f5033a0b34264919a833b023408a811d24fe47a408c808b29e208d400082d5114e09840ce81ff06720cf40fe89e70f060ddc543875c833b082c0ce81a885eb1c940458ee504c90a3604594f1124d033609c927f046a047408a808b011a0bf416a80cd06d20dcca28828d0b721f2ca51802b061205fc17a89f0861309ac2e783088f970cb484c877d23e916e618c909922910a36046808b02720bf416a82ad04be0c2c1f6828d0b722a1c12445b9823215240848a5b1bf23b0c7968f6d053a16e2146c1190212106c28d90cf14b637e47c88ec31e5a00bc050829d0d26111457540cd811a022c09c82fd05aa0ab412f830b02320474a78927f046a0454000810907da303c10580cd269a0c7419493012a4e09ac197886502fe05dc04d92ef051a17f43ef428d9aa254e476c8db51d762dec14640cd823a045493f808d011604e417e8235181e082c16a811900fa033470882490c020c6482191492a72171c84c8177220a4f943e540cd823a045493f808d011604e417e8235181e082c16a825f06160464a788b0304d646fc432817f065a026ca2881b10212296c2a48df91f223b0c79685e901992c0e08a82350993170c2e7906085fb49fc11a811d022a0b341cc836f06c20db493e919b09a2) (ReplayFast.packedGroup 6 0x4e247cd417582ea3e1c26b8f6e82eb404c2698f6a8273423c7eb413382664032095c2df05aa1a4416540d180764cba066c4eb017700fc0ac90d5077902c60008e0d161d029e24982c70929027e0ff8203215102366c3830f1ae1022e2fc842680ef17c43744063a5563af2005c00128e1000e0018e110016018c03b851b01763de203bc00b0006384432680b10232047408a808d000204241f6808b1a4a344c6fe8f511d8e3de47b8939527921064448889b1f2221843ff809b1e624d648748f9f245a082c35a830f147a320c39587670cfa027c59c8483014615fc8f7947305da0ba49988121065e3e242888076813f18fc05c8297296d026e01c829d25b1022e0018e11019a04644e080630006384408c808b04e2273a045c00b00063844058811d022a022c046810907da026c6838ebd1d5a3aec20c803b0bce0ee4761889711f6027c74f80a123de06c40538ecb1a5a1ad427192cd21c238e41858cd2814f000c00085f7269617542ec946a813f384408c811d022a00049ac82371d76179c7568d0700023b2c69686b509c64b3487086e31c720c2c3b3905f19a619f401581df13f1026e13880638016000c70880b1019a0464000810907da376c78d8e991e163c4420c851b1e2e3c3c033845f0c7e06a435a830f0e5a138c51e400b819a000c708800b1d323c6c2f48d0d0232376c1e8810907da026c88a8f13089a028c04f841d1e1e147c9ca91ef1122224c825904f115e234c21684ab00c601943539074813f000c0668001083617e478b8a3108f216cc78c409b9bb60f44000810900ce02d4a4b40679d323c1c14e80a11e3617a409c845f1e1d002e0018e11019a04644e080031c2202c40058f5104e23ab2005c3d100063844066811900020fb4005911500ce106c2fc8a3108f2407c04d82710b663b0a04dc5b31f21019e1e893fb00ce026c9ca85b68137224482592aa80cf3aec01d825c8017019c11683d10006384432680cd011a000408483ed0016028404d80a7013e09c46828ebf0c7a4d2c76585e5016a16dc8f78289105206c40958e39260a3b0205ac63d171d027e0018e11019a023408483ed1d8e07f412a8f708137000c08c808d0002111433e87952582212a005c0031c22272c74f4003819a000c00590cf2a79002e001851b083602c40668119023a0454045808d07da002c86789c11aa209fc1518ebd1d5a119404d400b80163d447858271219e3ab2005c0b508ca433c118810901a20e7c04d80a1013e3c6c74c86a50bc61824575803900160b9c784409f81420e7c033809f1d8e00e45328e7305ca3c2204fc6a50bc63b9c138809f1d8503467bc8f11017709c475e409b8212026c6878f1b1d323c1c78b86a5046e08ac78980b90056417c9268e491e2a0c342678e128137042405d8d251e623b1c7c8823701360c2c8f48e68813734945329081013620c4015904b249a290c7c440bb84e2341c7618e9f04da08dc05c802b20be493471c83fb1d8102d686789c0813f182c47788f1209623ac99287e28007033408c80031bfa376c1388dc5269a042408c80cd2a72000c6fe83ed1bfe1a946ed828d083222846f9400b8c6a426c97e4003823254e405880cd07da000c0058d5129de42cc9a69043073a0b2401d830b0f3a0ee4448889710c223ec04f8f331ea63c7473280a1274a0a1c12d409f873a0a847988f071e4e3934116860b0d6a13bc04f882e8017000c08c9539016203341f6827f00160bf4164803b0772224444b886111f602d41518659016e42cc9a6904306161a947a88f9f1cc61ad4a7640b78d4a3b1a05ac2c91f3a3d4c78e82711d920a9c859934d208621341858fa11cca21d435a93a50fd213bc89f86e8801709fc00182d7023254e405880cd023a0454045808d00020fb400582c900760ee444988eb016a3e747a98f1d0682182c138934d208618b41538fa11cca1f24922885512061fa40da9096816b000c000808d0116045408e8119019a02c416b800b07da00ec0849524801754e47b98f491ee23c3c9dd85e30c163aec859934d20860c2c7ba8e57006e048c05a84851ed2028c00540b59cae048c7ba86b5046e02e487d802b069249348d28f6b2a02218499c8909013f1944374400b861628ec00586330ca23da486d8ce280171ad41188259105a218c9b04003823254e405880cd023a0454045808d02120fb405a80b70006026c051809f013a002c16483b911361ffc06980bb01a20b2406680b1011a08dc045802b24260464a9c811d022a01f40ba8767030643ec7c08b7f1efd060e70b836906ca082c0c1821102da07d44458391161a2f640a3922482eb02340458115023a02c411b802b019a484c0ba81b1019a0464a9c811507da08bc1be82cd23b908be185819d0f5905d6068924d20be08dc8b390b3269a385c1b4950104160d840b68183042205d43e787c11801084610682111619060e1c1837f17cd05d60fa888b072a2fea05dc11d022a046405a8237016e026c01580a301a2417ca9c810900060b241dc889b0ffe034c909809d013e000405d9167162e42cc5f78369041a05c41c18c3103ea0d84445939917f902ee08480bb2a4a3b2205dc10905920ee444d87ff01a6225485c889311d62f8ca9e86630cc216ec05d40d1a5ae346a05dc0011cd218b4a08945480170334058808d07da022c08a811d0232)) (q (ReplayFast.packedGroup 6 0x2bbc2548cf2893710cc24d45b988fa16e23efc3ed1401192691c82d4814f48e432480a68f9711c4ad047c580fa033a3dbc29f25f91eb62748e668f1b18049a4477fa8be128c55447758092023a04fc2d705724eac16a83970732027c582476b80a6012c2444769800642ac07e83dd09ea3f1c210475d800652aa395c18f086634fa344cb1910220382317cd2d1d85181e8d584208b7b557435743a18742028c3f3457184262a2c57e44b788da15c21c8c70b0e650e0e2f3893886b7048c0a8412f938244340f640a58bee3d744b0881680cf046408485b7138200ec22f80a50bce100c1a988912096413c09780f900ce09c474f80a123de03e474f81190006295495592d105aa3af475f839100de11cc04a80451c6d067622f8109095504be201803b021254f40ce9524814b16dc08c89c108be4df40018ceb278a548c08a811d02120e0c07c953d14be0294244848506b60114097435b9d8e16dc01d937d047e4fac7cf835b2912581483843839d8e4f242db845f00763cc417e80a125b247cc3ff8f671c0e226c9c18d41047e13bcb028f9f04db140c97740a59d8e16dc08c89c1000633ac084953d04da297ca9e8ec70b6e270422f803b1ece381c9c1823f27d63e7c1ad90710eea4e34b0280a5203d0d6e1858e6920de0d241aa8f091e610d4e9ca83b90bce3b1a11fc23f1c9105769ec91d2804f009c00d815d13cd0cce0369323000644ba157c7d92351096e4f18494836718dc86488491aa5029628180a480b737644bb40318bd61ad4018835b172653643b587691122226c449880d00b502ee2949534813b13bc01f839d0d6a048c23584b7124222dc05d876b0ed2224444b820d0366218447d8cdd274a4a040b8913f0e1621e443e887710da07d44748337013a18bc12d40d7807e13bc1ad40a58ac60084ae0405b8fd2295c1068861274a064c66e86b5024608c4277803f073a24bc06b83530c6a20bc02d83330c0e263202dc05b014a1f8206bc70b070605c443c887d10ee21b448981f511d216f406b86070d3e18bc15786888b7f16fc5bc4725806e00c401f8d3486670ccc48c80d6852f0a5c4be84ed09aa3fa2273cc8509ce2ecc2758ff88dd3011c03795b5074f000c047435b86b60e9a0ebc1cb0abe075a323ca03081112de2f586e9121a24821c3c6e9121a23ca1aec5eb09d21db4374430184a6564a097c12f12d10ade42c8869056d04d61809487026a4de2104c7db070e191c90e835d289e53540bc817d041212da38ed12326d51b8e3968ce08d8302842f687a48d4f11946fe45719d22413400880130ae119861978cdc8c67112c7bf409f8402027a0b1c2d702c513ee2c584fa8c63000c213461b8006455a27ac00309e910b62c8842c8bcb01c43e2417b800605ea2dcc0f9275903de00180f681f3000407c4561846a2cfa2adc23524cd018627780608a2b269c8a8450d8f6e43d227cc23513e9135e8af93a289a317b433044c98bfa467a25bc387096d067e110819e897717dc95d44b58e9a16142ad44b18d1e1f6483d443b81c64da4ae5851b091110b610c853503110e361c68f7907f2360a1c6c3f7082235e214dcdbb0536399c26a8e228537134c2768db8846f390411b8e4709aa3bc211bc4d309da38f207cc38d053603e498e878b0f0218fc9dc800326be4a6411b93c519d6047463c945b1ffa2ea207cc0f90536000c9ac874329b50e3607c935905361d0c518800329b50a6e06780f9853603e4995801122060e3421640f9853603e41c682b929ea0da48de438d81f20a6c15e838d0c7e000c9e2811d19d64cac3ac878b2772430c5c38253041243da216c2b929e903e6815829b05720b3407c935929ea000c44e8ea887f755dca8d429b87f619f43249231263a17e424183fb0cfa10b45c8829a885b18fc00193c687f7449c1b282d4877b463c4d6854c81f303e41de836b224d0ef607c9299077a0fec3bf82bd0f1248a4a6643fb81f2088431f837306d64cac51b8954877b03e407d9299044218fc9dc836b04164cac69c850d057a430a07cc63f01f219f49dc83bd08e641621dec22101f6038c08f838d01c61e34110800304a6440214dc63f22b652f207cc0f92462088431f82370cfa48bc94c9127286e004400c8367297a47a44f340f980064d1431f8547073e088400c80f902fa0a6a1cfc00301290e461cf8001180619f41bf8390873f0e7c64683bd0cfa32e4601864d059e30fc893828107f60db45d788bb10a649a21fdcc0318ba46f411e8e9e873f300c1b0836318ba46f407588bb073d0ef61b8836f01d622ec62e8c03237a0e7e11e8dc4872319f41b78c5d06ca08f464682cd187e449c4b5437f86de46f21a0c5f9016a2b22198c0010fb650243a043098006153a17ec7f11d8d06be1b681ae85eb03848528599184900a62fc802885d329dc2548b5085cb1f243e88ca085bb1f6c16e42cb853e3cd2164c1a30866120473784872bc6357a163c5f70cf10a5e4be8e26851b433c196428980860464ad14287a5a241b404d428380865682136c46b255909766858efa81df03842cb80ee84b31d342c28fae84ab08040fd81e2845f0dd41bd8387218508ae2fb80790c320fac28492c9046a1cf4afd85df0d7e09a48c942118d823e12101cda514a907f63408dc8836b19c430d8a0c83531f7416784d08307170c843417582ea) (q (ReplayFast.packedGroup 6 0x43ec1b58bb12cb20da462f414b893e48ec658818f1979017e0978bd50296000461087cf200a221c462881301f6017c24f8c1102f60bd48228d1713d5017e58980011842345c60e820900be308a104c0fb162600046108d17247227ac60e83d11262209424f8bed182205ec929943c829700047e04145a35e24ba09ac145026a31020a2c0010946312209ac003025e000462487cf163e085c0c38395110e222c40988dd026a31140b9852b126241140a0857f1d9a2e5c483897f289a31346238903186904d62a284f4825f150c1128259025e42cc12290aa825f096447f8c3517aa08f40978c4b0002552c624412f84b223fc61a8001189204bc0018c410c522f54859823d1d8d04be5a1825911fe30d409a814b028a150c4ee8bd5047a275c4ed8001189208941b88363189a082461d8659025e46f452c8e28825f06c400081091aaa3b2474f807f121a553c33e82850fc211140718c612ae204ba09ac25911fe30d42a189dd17aa08f40008c4906e20d8c6268659026a1c6454583311d912a2e99991bd1cc904d647f8c3b04b230d42a18bd5047a089461c813505c63d4c7288e0b1d5927764ee80bd0a86297e11290aa93bb096447f8c3516862e5c0a3816517aa08f46d982451c7123fe16685428ed3248449c454384b2150c61e46258db63e7a2a1c0fb000232ac5a18543175a2c842518c9b093e1a6c68b8ca5168a408ca8e948c8a8703ec2a1817b1515150e0008afd195509660c3854313ba2d0c3128c3d11fe1da40008cab04b2297c0008cab15fa1a6cae583d1120632a40008cab0f9a1da407d8d1702f6329c5d6897f11b2494c46288251901096634d825895fb128c64d4a8b800232ac52fc49f194909660008cab195e19645a18219093e0964652818f195123fe5a1862517f51da65a18b450a7e345c64d462580020b341b7836d189231345cb836117aa30ec32c8625188214fc3a78001189219641068cc08c4b000c64e80ce8a872d0c2a18541059a00046248627044a2f542518c4101fa189452f868311fe127c6228c4302f61da252fc0fd000231243e38499124e0f4449b8c448c4b00041668c490cb20dbc62645438e4e2d0c0008c3d1956297c64d86250a86153c7c84a5f9a2e329c5a1800119561f1c313893713fb0f4491c49dd995a0b3462548df85820b6a1eacfb50f2d0a5e1ea82972a16399a282c29d11bd12ae93984ab1cce0c347aa44ab861e27f21ecc8ef20924e2c7988d6b04ea3a7a0d9ce4d1cc239746d981b31cb50f5614b8e271cce134c73e41579c220eb40334063875a3844033809707da106403183d51122412c0ab43d59c22018c04b83ed158a27041d68a5702c2277496a93950a0a24f480f84eb1c86043602291110ff6023a032c7910ee1018e04b8a5f05b21aac34e8a5707da384456289c10076179c1dc8893115e2244825841902c2147c03e8fbd100e48bc90c84ab008a043411f806504e2018a032c03b0bce0ee444988eb1122412c7888e991e0e18241ec83d5053a18b4032870927d64fd45884a5f9bce025a52bc44514ae384453b85b7158a297a53bc41b0f71297e22f89c094af11142588ac52a72011c20d8d08896312c422295a50b6d12c622e953c85af0b5c258430185ae0c020ebc2d703ad029616b80a4826b0b5c09a421185ae0842521c2d7282528fe16b8d3886630b5c19847fb85ae1fea51ec2d71701174e16b85d293130b5c4c44a3b85ae2e1a4a1c2d7128524f616b893c8ea70b5c3a94a3185ae33da435c2d710d528b616b901c942f0b5ca2d49bd85ae26f2507c2d72911282e16b8a16940f0b5c7c24a0385ae3f921a5c2d706951a8e16b86a294030b5c98549f985ae4b2a17bc2d705ed0eae16b83aa838f0b5c0e349f585ae365a193c2d7064d135e16b84d693e30b5c87949e985ae3d8a4e8c2d71459132616b84c8939f0b5c8f849cd85ae528a0e6c2d7039926d616b89b4833f0b5c0cf474785ae1d1a4e5c2d71add26de16b90b08e7f0b5c39f464185ae19024d9c2d722a9263616b90c293030b5c7dc497d85ae33223c1c2d70f0525a616b934292bf0b5c911495985ae4f7a4aac2d721e1156e16b855a92730b5c904492f85ae3eb2490c2d7201d244616b8fda8abf0b5c2af490d85ae30b2484c2d71629240e16b8a0a80e70b5c03948f985ae4792479c2d7140d184616b861091e30b5c4f448e985ae283a40bc2d7102d239e16b95fa91c70b5cb04478985ae1e22469c2d727fd22ee16b921c904f0b5c41348b785ae4dea362c2d70d89229616b957e913b0b5c9bc487d85ae4802363c2d70d8d21e616b905490ef0b5c926425385ae094a434c2d712bd215616b905e8f770b5c3dd420b85ae082a3a5c2c12a2d0fe616b917c83e3025c12782d505720fe43a58ad51696326c602948f0a3e35ac0f88277108622249cd41f1853a07c23a5c85518f611bc7df43f9a2c2215463d846f13aa10441fc8f7884370b5c90241f18e964e6c0f8821a90c74d8c27c48558d5a025c0e98d891b4a153c115958490a70b5c471420f99de33d4655820f178d212651f85870b26166467847ad89d61eb241ecc05180e4dd4604482d842e4702415d3d929ee572a414c7af1df1204616b8d950ea625623fcc1b10ff22d5c7028b248ff3051c0a48c668fe305cc3e8852b28991fbe23390708fd30b5c28189808fcf) (ReplayFast.packedGroup 6 0x1bc438780748e2f05844b04241a06a004c97740758de61df403a81d1038a4b743e986a32b160dac37887590e2e090446989ad040a192c15d88ba8eb30dc43be86a300ea1f4c69e958b038a074438b8713091a01cc4aa4713ab96261203ac7590de61a8c69e80750e261e4c1b8877f019e000c16f477f880223b407e94008eb301d438987930efa1f4c37986a31a7a562c38b87591e4a16cc28047598f260dac94b887326a240c4244842711da2ae203ac71306e201d416f87498232033a389c77d0dda1bc440b870f9dee0ab40c3896c857b0af4a27470d8f0e1df432593f08d471e1c3be87ba8d133bf42758e4486873ce41a1455b8efe1294a2f4515924209aa187cf9b1d8a0c3c7a745019f321a947cb44559766321427387ad1d0d0f2e28f874316dd0cde66f849d15f1081e31e82070cfe00a419b8743083a0f7468e4337866e106431e867f0bf646848e59239210e018a19bc0290c7a081c3558421052a01e43568337069f3f3c4d943378052115217cc0290842109c011949a84c71aac3c0866f0c7a00040b0898d27e226b417c866f02c218f44c689ad0f024fc42a4826280c729dc03142f98a9a523a131c2630cde56f2131c66f0002058431e87811402409417c844300220064047826285f31e543c0866f0002058431e898d135a4fc450086a3204e03ac30890250f22098cad392b508320ea452d86891bf1098e0b080cf052a10541e5800f0ba5081e2fb95ee83e31f24535821902e2081c0f88aad06e20384a1f8aa483e31c2c0f842078e1605c43e48541153e081c409886d122620b41a78336840f2a7c44390e283e3366455240a5976e081c6614075940a008e0b082f900461bb4334877b0149008e17c85f702c2008c6ca8f5d29061c4c38a87170c7a19ac45595970a2a2024213402382c21f6417c873b11ce156c05285f70cfe008c0218111141a00040b081b51b165522011c0010ab607c416782f90bee22ac14a92e7004609940388075136e3fea011c0230dfd07c600081610fb20be439d88e70ab602942fb867f141a07c404b81111b1507c617c87d90e76239c45585f70cfe156c50682950c3210840b0887f04c64c444a1829522f600040b081f10a0244a465d84eb21fa178673182751a91156e17c873b0a871afc47444fd92720a5217cc8ab0fb21aac17c84fc8a03414406e81aa89fb000450886ab0fb23f3c4d98ac5052913d620a90dc881718f4ad1847727650f862fb87850cda18442ef43d58e8e0bd6a2e881726010b5e3c7867c850b1e4492b421f867a0a52104ca1d13a6246a0bdc755002d052e30b90b4826b36142328d32825f3aec2358ec8824b05543f5406380c616da040c2a317d501fe156801680bf005c5588b1f042a017c0c3807f187a1f6c25284a9094231046248c4301020494347864d0cd619c43398c45135a0b5c626852b0f764e4417c8749274233041b68b9680ff005c55884a5188201fc622812580be005c55884a913a63122040c05f002e2ac425495b3189101fe00b8b1f156205cc295956880bf005c558805f042a2c7a02fcb1f0102311403f805f1896005c558854923961f941e8929f1371020600b8ab1024a2364409808301010496625805f00fe287c61e85410f92005c55895350942310c34783dd092610cc623897f0b0a2e5c1b88c4c810301fc50f8c3d0fba017c6258cc518725484391868f07ba573c3dd961f0ada4f4203fc01705b1017e6208017094a2ac200bc017025e061c02f814b00fe087c3e7838f1c62127c16a888511fa345c91c83e1010233b450e923b236e339c5b24081a4720f4482c8d1701f6000c443888b118a23742da80810e3e286466882212ba60bec21f882501be21f44328c88810303ec0bd91b71091005e0408209024a1f4c0978187029601fc1c7849f026a0a1417a923920b21a6c1ef8435002e24bc33a83bf07aa18c42bf961a85eb494c1b49356850b127c5dc8a1d16ae33448d392390fe2221c1e88c67118a20949298c88826b04d46214081824a052c001808084b3088400180e3284d082611081250fa6061c097814b00fe000c1c7942701c6036424f8c43041203ec34d923918ae0f7c1fc855b0b4a4aca104cd17188504960a5800319fe04bc0a5800300fe087c8718887122622244808209031a189c09287cf18d61cdc36887a30d5219349b689268413052c0018c4b1a2e06362a480ce824b15fc0a58003019e586c097407f8002312407d812f0296017c1c7818700fe33d40928f25208a55f42ca817b19a90496000814b1a2e3122040c545019d01fe000807f1916345c00090e3110e23147928ce913fa209203fc00116ce438c44388c5000601fc38c872319e633a42a4840a80ff000c67f90e3110621d444388c5102600045b38217149a292c34d8d17247233a41e883df02e624c4a0387bd0a0213f4679807f01021c34387812510d248a42f087590eae325467793171745052e000812f043e052c5b38c49197e438c29f8887208a204c24e857f1f46063466a8c8b19d21a6c0c7872319de16142c38cf5178e263421d414b825e087c0a584a31695052e097805f094631048c4888511fa222c34d814b1986500c34d8881031e25dc65e82090d3625dc214818f197a572c1018ee50e460a144c68258850b41144f98b6f215e323a12cc18f0afe10ec84f42099046)))) (q (q (ReplayFast.packedGroup 6 0x2a3c04182150f7a203c4609265095a204c46c881510022dac1e881730e1226544cc9535225a31c42bf80f104022e540878385017e20643e493f709a604a4ac385570d660cd430f8623177a22e4820816b033617045e1868724f50946079825124d621c443788031086217c0878277053a0ac21fec2b7177613f41fe8bbf09fa0adc5dd87090e4e3f4439b8917118e1f1c58092650432234497184d517710ff62918bb8856f0adc5d784a528d2000454742b789fa0adc547850717562c042a084a9208a2efc1ee961f0ada0ff45d2456d87ba1a3c39192550ec61c7c2b687d50f750ff615b8a8f0a0e2eac27e8b0121c6221c4898541208a05c41fe957909da2ee2283c5070fba0adc54784fd1602020c34783dd1a2e587c5ca85d1174a1c8c92a87bb0ada21aa2e8c70b198a05c412891fc8a0f2efc15b84a9151d0ade15b87ab124d0ade0008d17172a249c3d8868301fa46c41ee84fd1602150410c8bbf0f8e000c3938fd1056e54d42bf85071756190c63586d122ba19343cb450781fa46c41ee892700060894855938f130e107ca72850713a10ade07e8001177e13f446a88e1056e22345d290e302fe49545d582252156082c4c381ad027513f627e8bbf298e12a454784fd177e128c5d78003019e13f431f8bab16022efc2518baf0ba22f0231fcb010c7e2e940b8821909fa2efc3e68bc101c2196c1668b950d0a128c1288baf0006033c28f854517761c4493594bf10e20a0446e8ba70b6a0d9438f465b951e13f42548bbe8c7f18fc5e087db0e3213f45df84a928d2349c54780fd00060894166811f28f620ac52087408c7f531c31f8bab17822c0427e8bbf095251a46938a8f0ba315145dc8bbb02e61f348028887208a17446ee871f10f60f4474a95ca8c7f13f45df84a928d2349c0d98a8e89fb2c045e084fd0c7e1a3c3ec89970cb6307cad991cb1776424c8d0852b10220b3c38c8b95210e2e941288f171aca1a5670880628cb7000432d8a8e8c7f00045478083160113f631f8bab1782265cad9909324bd0f7e34787d92b66472c16a8c7120b20f7c31e88111dc23d743d787190052106427e463f9782265c28f95b31b2a3d7438c863f22d5196e2528bae8c9726b43c44643842e462444588dd0a821c7c2da4631aa563e7a303cf0b04e23d422f9c6750cda051217fc6950d320ab40c3941f235e17dc17f44e18292053c59143f1829205345cd41c79a2e0b62035c57902d64e843ad406980d201ac0e343b1909244a218bc7411f9e1c648f642db9caa1e5a0f8caab03e22a6a169c16106ee20a49c942bd89a6135473342bb8eb615e425c89ba830b17c4a874021857a22dc01082bb139904ae16982d881df061407786c3063a35d418b8631076204aca0c8397002623e2095c0ef030a0c5c31882df05aa04ac18e86c305b61bf434886a30e462a1a1d8c0ef030a0c5c213412b863a1e1c16d8317030a03bc3be929706ca0c7494b8355084e1b0c182801b108e4ea40958a0b07ba145a095c0030efe53c409542db863a1e1c0778185062e18c41d88791252e0d943c987030fd6107486584890cb60b6a1d8c6f101de1e1c3be86c30472562c4c78b4c862f061407787910c9606ce00180ce830b1df40d981850f0e562c07786c30de208e44b6942305a906160d986f100ea1e4c3be879101de1b0c18e8d750f0e406c9d49297060a211c381927506aa004c00d89bd253640e40c283170fd617cc52880e1287a353441e4317862e0384a1e940d10790c5e2af8a50830b06cc37887930efa1e44361831d060a004c81c929725361e1c00d80ef108e4ea493a89bd06aa406c6ba84e11d36061452e855f07e106163c9877d0f2206cc077831d108e1b0c9d49275252e1bc418280132072406c2708e9b25361e1c00d89bd06aa01d43f585f307e20ec456a8bb11696030c0c28db0836703bc18e86c316de00bc37e40ef8d8603bc18b82390366151c39189a70d4503be077800303661b0c18e82390fc2526c3034571859a0dd218bc6f10a9d040e19d810281df03bc0bbc31d239d03be3c9831d0f2205dc18b86c3060e0084b0b83230c961fac3c3877d047203bc14c85c50c8628f2077c4891c1235440708b1117ba03bca2043178f22192c3c987eb02ee0c7436884891c120d941aa82e10ae235440708b1117ba2fe40a38867062d06ce3d1831d252e1b0c182801325361fc43c883551aa21e1c3c9802106d60d243818847203608e437e897b287a17f48c081b28f470c7494b86c3060a004c94d87f10f220d546a8802106d60d243c98703108e406c3be8817287a1e8c0d947f18d860c749d48d750f22157c3f547598d860c7437e464b863a1b0c11c85fd0c960c0c3f086fc8c9717f4361831d0472192c4b085fd2b621bf2325c31d0eb2004c1aa85fd0efa08e43f886a3206a1fcc21a864a8fe31b0c1b285fd047223923acc6c3063a0c141b283550bfa1d643f88a5505b51fc62fe831d0f261e1c3be86c304722584ac5897b1ff91d661b2833b06721d623f5c7eb06ca1e1c6f647eb8d860c740bb8fcd060d1f9672990868fc31e1c3be89ab2b151e8e3618239273e17f44d3477f8d1e2dd215dc2bb052505de1b5837300ea05da3acc6c304721a8c1a2896111bd05de3618303060e05dc83486fd29b62a1c39194ae8e1f0cec30b826b0036209a03ac7910dda) (ReplayFast.packedGroup 6 0xdec0ce80e9142248dc87f80a902aa2474429437b8346044c08d885320ba409a1aec04f298a03ac076947b271e044c08d80ab229e48dc364885285af3bc414f8f3e821725f40ea89e8801b105463d841505ae042c0068fef06ba47846cf435d80aa09d4777400d882a003216bc4150a062782139c22113cd08fe14f90b68217105402a95eb186e0f1c1e4800d2a8e569480485c3001e0fac281823f04e637346ad8eed08ca042c3528cb500022b4a11fc4150792003c1e385c307d6140c02a95472b4a30dc804800d2bd608fc139c27304ea1a941388d3b1a9638646b382a308ca56fc85b8d6c84e71a9c7108e811b3a3fc4085831304de299479080a12b7e3cf211fcd5b08223bb2118c0c10e5a0bf44f64227a7fa2a7a0f5ca291469067602787ca824f0f3ca7a40d5890a405405f40ada32e4bf203bd0c712ce4e2a01ac0351cae01dc6a482d71cc601dc6a480351cae01241388e4900da0dec04a40779cc600d411f8e56806b00d434e80ad1cca03546a484051cc6179c0ce81271216225c47d8557237a0c647338e510d6a01dc72d81eb1c9a40ac07c926f05bd01de18585fb075a18f433d867908e61d9c8b2807683d700d473180ad1cca03546a484050bce067409385571cce46f418c8e510d6a08c44858891073a18dc30e882e824f067422f81271b65067605682271cc902b601a86a51cc500d601a8db3033a39341d681eb015a398a0f5c0d5006a36cc0ce8e4d268239246f58e62833b067471c8273053e07ac7324273833a38e402085f5044e399422e86350e36398a113ce3903d703542f0419d83d6352406a8e65006a36cc1d68e630232446c0ce41eb806a36cc02684051cc609cc724933b22f6399c7328635113e39840f08ea11f7d049e026845d088e399472d85fb081500d6731803501aa089c73240358706225c47d889b0ffe1fd444888610806179c6a48deb0216392413a8e39239a393406780a1116a147c8f78a8b04260c2c83183191ca21ad41ae81270f8633049f786b9000e00d2093c6b50bce0e1c372892522761ca446c81eb280a049a1aec5e709d216641c342278706225485c8ee71c9a089c6a48deb04ea39248e68e38844f0e0c44a90b91dce39341d6809f033b395c35284030bce39241388e39008e11346d992d5112e224c44a88fb115e42e40ce8ee7253609248198e4d1cce17141858e6b2772394435a88f906ba0e5c1138e60811f011c850808e889b395c72482711c721a943268403015a4d2472685ff0c6a399c44f8e610232078488940ad9cca113405691cd1c9237ac08c903b244e44d4859444d9cae117420186a50bc638e413893951c92225485c87b7013e39321bdc37b047e35221bdc0490006446411f8d491c9209c416bc78d1c7108fe13a90cf1c7103c620b80f081ab384411f82d706f6111406a437b9cc60dec1f687b90806395a1bdce111c72061472681111b660a7416b844d00060dec28d84191cae397c30f84d4889b300c3dc85c11cad0dee7088e39030a39340888db3053a0b5c73185e900da000c2268a771cae187c1c18be31122226c25590490ffe17442b6837b1cc111360888db305ae384472f841d089a135216bc74b1cc60614726806d1c2238e416b86ad08ae421c9ec87e51cb21dec1fb91a10c860c2c3118445053a4bdc5f188311cae413c28344578e96093c16b86ad13420afc08884571c2238e40c28e4d1b660a743a582d70002398c0498e570806187c1c18c030c7e226c41d84ba88af17dc11a95cd20c222c216bc1851c9a01b47088e390d06188c3a385f71cc6093c11a829d0d0e268449c8ffd0c7a396c34c8f7d05ae115c730469992124c02343c78526011a0e3a385f700da26cc3c286790c7a3efa2e8c78b0f0224e43f2833b0582263225dc29d0bea02843d28d4902c218f40208243061611cc73084bb1cce1744448883e897717dc28984bb0582190c3a386790cb71e143dd46438ce6243225dc06d2a2e49f484384bb274118fe6d9829d008217d41d68e5b09061e3c31f883904860c2c486463f915a4b4206ac1851c9a0354311c1111b65061607c8807124503567088af300da399c71c8e630bd2035473085d10fee224404d818502121dd472b45d19cc2384471c806d046a412482785071cae0dec33a866d0f161e0410d82c10fc9141e23792d11cb50dee14e80a10f5a41c4068830b095606c41bd837d06920d641cc828b055a1f9206ace111c720a7405085e92a3211cc72b8e5b0706100c5f1889101aa0c2c82481b10f2a141c864456daa32395c7088e39013e1e54726867d23420a744b7919b03620ab416785d089ab147c7318e391cce1d0c396809f12823062226c56d1cc2113426a456d8892118c2b6461f888a117c2238db30506396a2e8d3951122412414e891f05151706223845f0adb396c1448db28ad30d542554557a6b6202a291c6ab0d5a0192283c34906f513f605a802908de13863568262889b11342318e5b1cc21e5401444d5932236ca269c53328ad0ede1db94870ed10ff65ce8d5487e30fc42708afe866b186403c8910856f283472a8206856b11c402780af00f218649c780e9023603f448842b18f7615a4862427782e6505210ac0752329066e1ee81070d3627d2094c59116ad043e0c98281056903c620a80ce817f038458084fd056e2eec29783fd0002)) (q (ReplayFast.packedGroup 6 0xd3ca7a4571ab962ae22abd5db0e85142660c8c13182214245fc4341801a569c067428da19e0d040b0828d0bf2155c2b6d5b9019d155e53b94f4851b17e4a3f8557013e17e4a3f88e90c2e1ab435590a3209a003c843893913660b3c19d8065051a4e4a2abc6ad0d5617e433492cf043514266c98b108683058450a83410a0f02d48cc45058a3656f227ec02f09ca00d2270c047019d0a76716829d1e8913561b78164897b409c2098ea4891f170c2e787152861123620b92b4870f17f43618716821f216443a810e85f3000c855416b8512264423b930f1b5227240b580010d5a098c17c838708aa0cda1c3c47702d61ab4131828905f2008e011854e82d72724144848f08420a2423b863d0cf6123c0458a150cfa27241c38da9261e4b0c246848b07ba26340b592ff01d60dac4db83711e024f8a0b5c7810f16264407c811b0a9247ec1fc922902d6409c53185711789123e23b89c91b524c3c4c88289097a123c22a9403197d123e23b867d0f02285497292c313221354270848f09fa07fc0fc88530af113f624792c308ee26dc075811b13a2571c2a344e18e26572c1b880ea89ab11dc24693cf091626dc4c6947b0eed12f623b84bd0b860fb40e98d89091a4f3c24589b701d651ec00087df0cfa14244c644bd8c7a19fc270867a870f17ec1c344bb8e761cf48ac407f80fe0b5222bd4f70d5d113638c892a8893587c55c41178032003c08b8119277e094a066c0350bce11247568ec51c6e048c0664449853a54fa223cead14923b12018c31100611046223853f288a0384208844906160fb429f802f2652156c16783630e0d112629f830b07da000401790d3059a4da4859815d00ce4fcc9428c610a9910462248001094a128c5f7817128c21042224c4a5153605c4a308aa4888f129429f84a3088e2ff40008a9e888f45a4208caa500023082206cd170ab5102e2a7802e880719742a38e74868f173c2e39087068d0fde61993b487e34f64309849884b7124c12d81310d9d01a60348094874f0c7436180ef0dfd02561d38094873f011c88d806d073d0f1e18c8d62803b17642e5867a8037003c00e801b28f637ba1c5c77b0cb50e0e5448ac7156a50cc62840c5818a031c07043538952332a143c7cd0b6a2414354428382ca00d41f886448017000c00583dd293d08be05f932d01c1089e0178e07081a3dc20c2d43d0147059401a40a181da39ec9e1409b8df650cc733402f8f8a35fc0178f9101363c5c138835281373e440508f930d4a026c7b682870bce42443e28d7f005e01b49a48ec3272a225485c841081431f146bf8227014204446fc40a181363db414390910f8a35fc7088ec3272a226c3ff88912092028c05082d9055a089c0c28f2d00821d2c017829d0516141494a8be3099a0d247bd81b1061610d4289822e844f1f146bf8e112a5d028e3e28d7f005e0d4c01787c51afe028c6fc80430816026c7b6828721224e54448904f078d028e05087c51afe025c04d8f6d050e42443e28d7f005e4d247618f9104e23c5c0c28f2d053a2f8c18586ad00da28c435581611f4e107430c8bc90716257cb1e409b8f8a35fc01783530f8a35fc02480a1223254b2049c7c51afe026c7b680931c223b0c05180b51f7e54b2051c7c51afe024c04d8f6d00921a741138f7b01464a742dc83ed1e5a22a422489911f1d028e05182270d3a1f146bf80931c223b0c04d8f6d009200bc6fc8d19053a3cb40c28f1707ee5572113c093013613f47b640a381261f146bf809b1eda0124017958f01261ab435587c51afe3844761809b1eda02840b08f911ef6089c222847d0cd619cc6fc8f5d155a028c5558aeb06161b6c4af8f94844f024c04d8f6d01422a8c68c84031f55024e0498f9301421f146bf8445089612f41418f7a81273e447c986a501363db405087c51afe089c1c18f7b088e01b404983c507da55b4796444781363db41138f911f261a943e28d7f005e3c5c99e83f7a57e0fb44508f76844f0fdc761952d1bf23e447c986a501420fdca5d8ec30072178c55487c51afe1d2c04f86af2aca3cb43ee82270159026e7c887c51afe0eb484885e7050e026c7c986a507ee3b0c9ca8271112a3c5c85c806d08231edc79695bf1a5e0f144d743f78f8a35fc017934881370a1c3e28d7f005e026c1a9d3491d850a1e1d680a10f8a35fc2228d2108be0a0c6fc409b8f8a35fc04d8df91f2209c40888f16813708ec848804106a6226c3ff87c51afe026c79681852a5902867c887c51afe00bc084934902323b0c6fc83f70bd203e4796829d01420a1c7b6909108be47ca143c3f701f23cb43e28d7f023237e401793491d86000c08492a3203211141438f7a87ef1f146bf802f2692046400180011f223e4c35294bb181642441fb8f6d0a363dda1e3cf7b20b24b441e34403a00e13321e3d2311e590e1e026840a870700bc0ce81b3170907467e285d7276102360468d54838b07140e8820a86f70464479435d8356078a15ec1b7017d072e05a94530925049e06c8865136d0096ad2802482171eec1ac88b6804b049c01292a10b8a411c61b804f021608149434155857a3fcc2768e82824f0094006898701d502a62d5802581520784075804f0152072c054804f20fe4c6c08d81130b9641ac4298127124200ac057802481530d740d1804f001a4a8445585c70b96) (q (ReplayFast.packedGroup 6 0x19e447480010d5a1afc04b8643063a0c2c1528dc71daa38ec75781b702460aa40ac880510c222cc26b8ed10d764c54176855106921d92154c8e3220d0a962f38dc507da111c01a425d84e604443a58333073e17dc9428dd304ba3bec76b8e4308d213ac0d1863d0cfe19e4000809707da190c18e830b11463ada0d1c483034509ce11a893d08e63efa114c4c317c5077670185e9193220ca0e9c1110e96000c40392850bee1114306863d0886077433f85130452155a0d1c1610bee468433f87532605033606682fc833f125c3d890fe81270aa400082a50b6615fc19a81a30442024c15e95cb12ee10fc15d819f147228bc513859b1445067e11080730afe584452180fd0002067c2a383eb13963f2c22d82fb002604b4139811903a6100c65842fb85f610120cfca4301fa05e40cf84048577173c2e385dd057625a215ec57f0b660a9415483350126068c1109611148603f400087b10d2e409c87f956310ee10fc1e485dd0cee12e42a3845b080a04646c882bc880b088447895d28793088407e8a432ac6281c4e5817d0002434c33e80a70e92574cac98a508127068c521822101fa000408485a510ee0dccae587ab0d2e0f2450380928793171c2ee95e5142a3b3a1b9c51124b6558a19ac2a900020cd42cb849d1a4d0cd61548001017e53242c991d685bb229445842a9854a15fc55c868f05521d5c8ff82dd0f22559216ec7d504c61e5a154c2a9094a128415eccb90b2232c2154c2a90b2a127456e42a995ce164456f42a585520004152849d0946286a154c2a5093a1294570858115bd0a961528cb30b0232c2152c4a1093e160c56b8001198d0a4e0618ae30cb22b9a120d335157507a60f4822e818b031455580cb152d07a606280cb153104a66728c18821f363c2298d9a80bb03f400183dd236246b420f938f2955006e0878b5d00ba006c5a08129249212a453c90450946147c5a48003084a0f7450e4129825209fc00d8b4100ba2d840878b5d21c612a44428a79109e088407e81e9017a2c4432c82a882530904110812901fa07a2129c253012907a60878b5d0946047c0018b488253043c5ae805d16c204a405e801b0ec22d0402e8b61021e2d744ba8293163a12a453c822101be036407e8b1103d20e4c59d8885247e23f4432923b16b63b7c1b381e10e050a4e083869b14aa090411080df01b20cd4ae54241821e454a00dc10f16ba006c2548a788037006c05f822500ba2d840878b5d1622196433e84a3059a2d2407e8b1d0006047ca75836329a22cea00dc22500ba2d840878b5d1622196433e87c10362166425182cd169203f458e8003023e1a14903801b167620ac1b082451ac104a632c8b1080bb01745a4810f09462d7202ec12916be043c5ae805d1682090405f91a7111623744928b56852302fc0b283c880bb0dbc02e4129825209061b9805c825302fc02e8b5712ea0dbc4da8b41143a452a02ec10f02522d0416f82d500ba09148de90b3266603ec06780350a3e047c12082211bfe0af4822424181f6043c5ae811f0442411405f857f0d4a50aa02ec10f16ba04a45a087cf200a2214427888710820b7c0848b25162208f412080bd023255ac32a8749004a355475d86a5080a0a4402e8278848304a45928b11047a043c5ae82df048202de05b8ec884832c4414680f90f2a1e4464c8ec51d9613a45ab4129964a2c4411e836506e20e5c59d80bf025202f40618a79059a2c7414082411d3e094614988bb0022006404a94aa848302f485990aa82530dc41b287d7164a2c440878b5d02520b34075824126b642cc999903323f2004c1609021116e2e2c8f38dbc848302fc592823d0ff205946d7412996762c94588823d163a0a0442b8e9f048a377a087c00114f2090416e8b2502520d941b88b3b017e2c4406182cf163a03cc140823d021e213415241298252147c12882e18002523a128c2e11622000453c821d05ba09043ee89750d1e472c45295e1239e1be449d947f133e562c4d98b59059e2ccca7f825116390b860948973143a246cad78b4882532d8412084bd06c62c4459d812905c114b698f8a6085c31d3c0008a79043a0b7459282410fba482c36886db16be14b417082e316660b3cb09452d800229e410e87c30b6a235443a8241285e0a0473c44bd96c202fc9248b111d46235c427800114f2087416e8b250a5a1934ad990f916bd0b76120800114f212f41b7836d06c22c445b080bf1bee2cea120c241097a1a3c16e9565051a19bc334802f0aaf1f5416a8c710832218c14a42dd968212f416e9044897b246c50e89d304810b760948b60848300045a484a514f102ce347828d0d5e1f743248001068101ae21295a700920154146806b1a7a0584403873919b600ba035d5a7080d015603580552c0615b202ac00d00d60a340b080550bfa1bbc49d916f080d01561e78055001a058420d94f5051a507c7e795b10166315c91c82dd136502cea0f800d2b9501ae02a8557004a003420d8545016607dcae594972ba61ed43d5941f0bfa40d41208011002a273c4d585b100d502ce2ab800d02c216ac029917922fe2714a0f8fcf0b8a12642499173097a02ca2d5c5ab21a2454c892814d006916ae14695b28aaf01543a185fd0a0b141406743c98ff200d202ac5572b4a155caed941f00aa00341e4800f0b561f642b845aba83e) (ReplayFast.packedGroup 6 0x433e801d00162e2ca0f816b800603e44bb816b215608948b5400b800228540058548845f4094204420d86e209620a6c0010bf222ac05a847903ee511a098c14d036206141208c17029a30842ce841f162e05240988c270a4a08341b7836118622fd40c49089228d0536070822f17fa110c58b80e1045e2ff41b68be11842053420681312562309a117c241182e10fc1174241962e04c461382190a5609043e48395186230846c986d90a762ff45f0836117ea31446e04395984209043e48b17043204c46138d930a7611a45fe4241872a111c6188241088e30c41ca843b08d30dbc5f0443b887603840988c27162e14ac10c8173028e1dcc21d80e1103e137c610445b843216d48448a2a888f10ec07083950262309c58b852b043211143e18ea30b32235446b8875103a23f4223819314561d3c9368c51131645dc89f8983207e1ad437388f5218d111e5fa844706c22f82223c131184e2c5c295944488770e541b68be1088e10ec618444786e20e5221dc131184e2c5c0b9946118410e565fe87d1162e08641ca888b11ba10ec61591eb184110ee5fe8131184e2c5c2959045087631942068c308877038420f85931841107e1178bfc8827168c8da413182622c5a206c591184104c6098840d05b104c620f8c2f0432104c21d8bfd02620dc4618862b09a63082098c13117de10ec5fe841f185e104c61086dd088504c6209800302fe308421d8bfd06da2f840a682cd0e4642641a280350262296491a8bc48877104c1c7822f0876096460b843f8b1e308221dc41f071e104c7db843a883f104c20f8c0b0a7e116c223843b97fa08bc869843f0afe376421d802d005d111e2238c0a88b7107c2ad444786da2f84208844386e230c221fd36921a5107e6108c1f0fa61f6c618923d17f9104e07084131862107c5fe8599045d107e61080e1082630c42cc820d085a14d40a488d911ae204c45e881d228e2fd41b08be1296210442aa859f185e302c5f784ad0a8a41da209c0e1080a2f842098c210a6a452a209c36f17f91016185818484830d945fa422fa08a308429a8b1683d308bc0f4824087f30fe420e41cb888a03ac306410182c217e405a84950926072c4f781010f6a1eac1e0816123b200ac93b87410807296c2a4802e87f300b4210412999f204a21f5ca81150a29ac53989a314d90f9686792e687ab092c8598a5905290f269cc8d4f23390e26219834c86e713ec3cf8276866b01d40924333804a108205dc52924a244cc05d429d93be468a0eacdd1053a0a7c1518de881cf000402681d501d202bc12280e706da0c9682c82d483ab091407381d5009a00049df80dd06da40ec16a85c30306055c5c44183857e248448840e780023fec07382cf2076433c0c182bb0529039e026800101ce026419294490f4e45ec6f64325800203ac3ea9072860f0ea4a25829685f7333c6518c87231a2d52054c47b015109de292827685ef1ea438742ed8f4e20a20bec17d07c9009e00980268593050427342118f5e084215ec6410ae50aee08c9112831717740c54137826e0dca086c20502190ade2d182c883df16240f742a98bce1c6a152c5750aed09763d7850c84231ea44c441dd8fa6232a0dcc675142d06d61508f0883530bdc1fc418b8b8e1eca0abc11912b104ae1028210821b07e4503406383724f92016c02d083204340318c7105a90436016800300c60b7a016c18b00c60b7c07c82d514aa018c16f9321009201b4a78833300c60b54156802d2b962524a80801680c700b40318097059a0434630854b02ba4fca086cb8d00c6025c166927d1c22055a031c063021a0e6493e8935221a0b3cb00410d805a04346309376821b018c3a5806d072e000c4ac8399021a3ef420d84191c2200b42e886c7014e507463083390a921d2c1cb8399000605844fa81b5057e0b62053c3890676042a031c419014e018c001812a80c7018c05380031f7a0e6401686ab104e31849f98548814f018c0018399021a3ef420c8361014e1aac0ee8492814f0d8405380351e4612a486b40a787320dc41b68363116e0c1c35585c728b9018e0018807014e0d8c995810d1c220e5c4ac81a90836097403140cda83e230a031c02d1c220cb44e08003083610642558bdf00c6295c2db8553019a09ce239961e84bb00d427785b6814f04341cb800312b206a420c80a7005a3844001841b065a00d40c284ab1e4632642778b9f018627020d4c1a9021b000c08642298ff6104a0d4c0030832101c708802d0c6201b4001874b1f7a058420c87dd059e09948cd87e50b8617343ee961f0932081496d868d035222da0eec6c7060a042c39082b6835318f48e586ab0fba0cb41b78361040e209c338843303520c920e9c849203d06d6167839900da1f94132919b281e18ec96d85c3234243348168dc8805b17dc016879107a9055e0ab85b6805b06d40168694836b00040b0802d0bee19cc33580970d5a1aac20c88a5036a28344d6952683471af42a1402d8f2209cc0888235250a00b40accf570cfa553c845402d82b209cc03680950022248c01681110e960ccc1cf8235250a1a7400086ad012e0fb40e981a305ba081c302864306161dc439381dd04523dc20d1c273250a04443a581a282b309cc088874b250a068c12e827300da0254016801302221d2c199839f0bee4a1431e867f0a26))))) (q (q (q (ReplayFast.packedGroup 6 0x5841128f25026208dc2d185a1178e33d475188d510ea49a464a81ad01ee000c0c7843301fa227463c94a523b226a40c04237844a03dc00181610e5610cc07e90ab10ee4764a8f420982ca4dcc01a41d787ba10cc6af410382064fca048cffb012105de3f9838a82a3115400b409b8ece026a09cc37102720b7a09ec23705460a6a09cc161027a04e43488ef6827b058484983348273559433786690c9504860b28f230069045e19984248127006c079833701e632c40498ca5022e021c0008cd50c52360a08bc09723c20b347b393d92b6a019a049c0f32926024c82240f381e6304408b8121044608f400d813915be020c18590d1059e08241ea8363005e355442b802d02ae354209cc0f3022e3044090823d044a005c166830b01fa0be412294eb06c625ac649412186160a42079c0f3022f0b54156801705be006c156801715be329451983df1a2e335c9528cd081e7319c1b78c1118ce03cc66a811709522b7a08bccd519b2005c1b6871f13460d8464940f3859e017c0008adf01e6006c0418cd918ce0db405f871f04121c0481790ba821b345c16a4085a2c2021c0428a7a80e3099403883f0811326c41bc400786a62b6a002c80d000a13940178089101a0014277803f06b6001c7aa8151024213641af8141021a3d2c01692ef04da13dc08b885d269a00fc30383ad1db23adc74b8eb31d623ae422883f30bb61f8a08bc03f1ec23d7c7868f5907e61f8c8258891217d043609083ad1e9638ac016885d02224054242801a81132034002803f06b6001c26c8f4b007e20341ad835f000a001c2778f551e9e3a4ca7a880d000a00fc0a8812109de0d6c0038f5525de13941af8f4f291615947498089021a1cf440b9099058247b2086c08904da0eb4aef40899ae63ad413a8f5a800f20341af8089000e04340778321225104360448177101a001401f8151024202240868117138e368497786c305e203bc37d854516462bec1d7937f0035045e003880d000a13647608d7d04ea3e22086c0cf000f022411c803f101a05440908009000a13941af883b0ffe05041d691910272522c003810d1c7e4b4c09e8da1022e26fc8d9413d87a6393a086d19110ba043409e83ad25a6373c769916c827b1b0c18e83d326262942086c6c302322b149bf9112800f2034044803f02a2048409c948b23220d7c41d800725a604342b280c7005a464409e953d2102270209ec74b102e04f2086c02d203e04440ea825f1a5e25c483e857a800f02241d69191005a3b6401f880d02a2048409c826d000a4bbc27b800706be05040868edd1df61a2430483f307b6412c448845d24c50436406803f02a204840448139075a043209ec31d21b10436a45856710ba1b0c086802d232228ec403813d00364dfc9138484827b12c40888dca8273022401f880d02a2048400284d909ca20ec09c91911d8104e609c802f005a3e2a09cd2d3053e42041e98de5018f010c08b8094811300fc4068151000e002400284d909de0d7c41d8141075a02240638139005a3e8409e8f431fda4b4c84082d714ce43ba09ec4ef018e00b47d0803f027a42048a68503005a3e843188111076104f609e8551229a140c277802d1f420eb47828eff1dc625e477484510862413c44883ef24c504e64068005011213bc765880d000a13bc4678d86821f0b2c7d040c789ca00ba044c03f101a0544004800509ca13bc0a083ad01120b242538979027a3f742a880cf1c223a2c74484510862413c44893a68113203400284d909de3e34a86803f101a05440908007001200141af87ff0fea1b348a6810d0a0602248bd813d0d9a13bc7cd8fa109de0eb41ff80e7009a075c9bf85a101c21084706408989de38048a68503027a154427b84ef007e04e40448395018e10a44bc825705420f1c7a340c7875a0f1c78183ff07722244825904f018e36b47ea928d2005031e15084311e7502261d683af018e02246d38979021d04e68a6850309de04e48b6845304ae0e5618c91bc84af13bc1d68fe312f2095a09cc13d0aa20eb41ca8d4307ea38bc4bc8e1d225604e421843b1a29a13dc2f68e151c5e38cc1f9860907b625e4825912b0dad0e56235916c86bf13ac00243218bfe0c847b2434d840207ec47c433180ea243212cc6e124190906393840a845f17142ea863d13dd083625284a3150106e688880ce82d3011404a87fb02d105ae3ed9584828b17ec0ad94488017000c0a285f90842033c005949a828b00040a2814da8ba19e431e8976801705140018001019e002c2fb84ba8017000c0008145277a553c005816b08f211f40a690cf037209641d841b983ee0904a7a416ba83e000c0058421037211fc52f816a8373000c0dc8225059a1f6c85583171f7506e6001800b0842507c0a280f9000209641be837903721d74b0e822e8373051400582590006033c2a280f906f247ec424917b225105ae00580f9000211cc4ea8408828b06e40b0816b0fa6002c33686750002282488781450e8e57c416a416b86621ed438c816a8373083400580030372089406790ab0a9211dc1a6420d841a002a0dcc003019e1524005800306be25340dc435f8f021e542a4800b000603e43da894f29361084237847d23661d740fb851d06be51f400580032872053409e400b801600045094241844a0b341a5401d889a1522005c003019e) (ReplayFast.packedGroup 6 0x96a0b4c74302d22c9c01741a3a8960196146813f00ca0cb40b485f90cda068c06081e382c2443a0d1c13f03c6087c032832d02d21c9c6a3813f0346078c10f929d00ca0cb40b48dfd17b603e417e41a3827e078c10f81a283eb2b0c9b8813083c7078c032810103c6002c0fa840683c704fc339828c827f04fc0f180290472105cb0f4239827e078c067802904571054b0f41e3827e0a34237866b0bf2587c82c95cd040a1a3496383cd29e904fe18a85f9277a3d5c564813f034701941968169080104fe33e84790bf23d5c0ad93bd062a002c1e081c7263204fa0bbc00b05b1019603281770f221d1c0b085f9058e4c04a2e822f102e07d20bbc06502c217e435581a3082a0934aa0866902ed068e03285f90a0a058433586731eba068a032c23903c61aac35680650f224a14a7a822b049b00a4355849284731e440f186ad0d5622940b095db0cd63d748c5421f8ce631ea0f1c5f9079a1e443a3945d03c64c020b4c21f09560c2c0b48284843f05a4185828502d217e410f95c902031054080421fa89607d418589c502d202d40b080530bf2096a0b4c16106161aac3568169114a087c849931082d300041468673095611f44ff91850616271423782a5061e05a43f6808c843f1ab4355821e846f424c48693e6843f0c2c2644217a47201c20efd64512c907363c181cd0b59073e0248252838b1b6492041c38dbe024a0c3c5270a9a00ba07dcbf9247a306a066c5352929018e51f8a2c80af2ffc1be402ba706015c110806305aa509c07d802a80c7015c16693d906da4ccc9c194f480af076c9c1806305be0b5402b80cd038904b681282610d2205842a3854f13aa402c15782dd2b09033615f829500a6003427a841500e703342a74063a706077c03187dd281e0a540298415092216f2031c1df02c24e0c16c82bf0d6e4ccca7a40578a16151c9c194ab05be142c096948505aa105410f807300c6014402b854920160abc198874080e74e0ca5582df05aa0ab40c383df042d00ae1568187039e070c025885500e600ac057905883bf076c1118855046e0db491a90432706047c1b1837103be0714a428c610e3221446c68331146e0a6416784891aa2133211bc1c5042f142c2a441a38bf21bdc0d19300841f01b403c842483eb105c06741f38bde090a0f1c817019d075ea0f9585075507460378094813b0c4404e413f827e3e920d9c1b308ca118c7cc41b39bfe11846fd419f9f3e361c13a8eca832739b481c418f8e8e17dc17a41818f2224320b8c32d06c24a9a0b7c8511eba495a03dc1ff040201ea00cc019002202520b6cb53015e54e20afc32902d1050e2ea8435237504866e4854881ef02bcadd40f583a200d2064d02504d2562a03fc31f0485017e16f805d80ba01fc0908aa500fe2a440648af10b320e3c5a180270cb2128c56a8361159a262c4d1852b00be345c57440c980fe0dbc090407f80ba2a941b68abd004e08f41b1837115e201fc92b8f57237a31845668abd15960c0c1718eac80ff19641b6807f2b1201f49ad8c61204238a203fc6591b0a4c9cac4405d8952009e03f820901ee32ac064802715da129465f87c300ba024c03f8bc702620b640618d17236e3c9492e8cee80ff009c03f8a4f19e901fe03f80f7195501fe3e1802715da129465f84a101260d8c1b6813118de03d403f805f236e345c82c8cef1e4a10a42c2814280ff32543a78223004e2bb410e8161070206440cc8cef0b46075c219829d00fe078a0a1c02715da08742da904511aa32ac464836313e6325207bc0272c6d03d65b3816d02e205cc6458ce9213254841ee90bd24c2021e2d181d680ff01fc0f0830b055a4a4464a876702c2021c677843918b610cc51091a30eb641a41df8481049a0b1c255408785021614797407f8126017601384a115d9009e098808719e64f5403f805d06e22d9c10c807f004e024c67a924b0b2a51e49ed88d7192a23f41b0877918dd021e03f805d010e002c0138017055a0db407a871906e20d8c398924b29a2325207ac07f00ba0db46378017191603d467a80f706c6325207bc2e303e503d603f837100bb2f1c013809301ea147c02e8cab002e04c407b8c9506c2082207bc28122ea502c0c98799103503d60d9808681930dbc67a405d978e009c049805d1e4a51da02ecbc7004e024c2cb961b00ba021e65f8027093a024a013c027010e0dc41b78208810f33d40988027002e021c63780f501920db45e383611d4627dc64a40f599ea009c07b8cef0e9a000c0438c6f0262005c1b680cf178e147c1b08ea3032a31d464a40878616021c0c08208810f32fc06480f5178e038c1858131004e089400b82ad16ce0d8c043823d192a09441408e9f216635aa07ad44516cd03265b3853f197d009e06480f518ca03d411080e30192168c4f2816108260ddc013815f13c610cc0cf40f581922d9c6558217178e050c67a83931116237407a8ea2828703242d0818f236a253a07acb671e4a14fc1c48cbe819332ac5b3816119de08dc5e380c90b0e438c822888b1e4a4f5429f8823197e59644da8c6e819333bc5e38195195604c400b8b67042e0e145258cf5041e0e4c1e4858d0192222c63f8823037a050c1d0816f01ea07d211bccef026232ac5b38181197e08dc64a836b19ea14fc1cd4237a466005a0c0c0e304420be207bc389002e)) (q (ReplayFast.packedGroup 6 0x4dc8fc80f91c520a8408e81511fc20514352937282a3000c08480f91c524d6c8e391f925aa224c457845f208600d418c9085028b471c6918f9f013a3d4207cc00101f217ec32391bc826f000ca138221019e07dc00091cd026e002c8de9103001e05143c589810f02556c49c4137a39a0476821803526b61e7416a82ad0419046600189a9067d045632c8241199d01be867800327b24b82033cf2b0d4a581202dc9d9196e3c6a02bc5a9102d000e0a88003023204540ae81932bfe01bc3748095008a06bc033811d283e1d0c3a091db0fb6015c16a82ad00020cb402d8d57081225248128339064e05ea02bc2d50a3e015c17983770afe142c62a85690405047603381af02a2000c0c995ff023a01d41d98290823b06bc0338093032601bc04a804502ba000c08e8159085628ec09b8b2882b3054400181932bfe1d143ed82d500ce06bc0ae8ceb02b24bbc30d83c30405056600195ff0e8a1f6c0498ceb02b204dc2654159947649d4a45856f00b504760d780670126064c0378095008a057408e811500061fa42a3850b147610ac07a4067839e064c001815902320574242848b09120544aff811500ce369428584330399019e0338192839f04640ac815d091212140a8811d022a1d0c50780030326131c033c6e902ba019a0acc1510006064caff815d2a460464000802d0e86520caac873f134a05620d7c19302a2000caff815d000211140d7802d0e7d06be08c95388327572c0ae8151283e1d2c9a6806682bb05440018ceb0a3604740e7815d03fe012408c955d25160f348f087430b8e121c99b963082bb07fc024928b0e8658c42b3819282a3000c0a894db2691054600181af05aa04540c3815d041e0844aec8dd9247201bc04a804500ce0b5415681190002229c8868d510e4600b43ca838b02a1084600181af04220b94107807d00022c3c5fb862b00ce0864127827a8423083c10d41af8006061c0ae820f059a0dbc1b290b30e0e49f4033415d8032000c67595230422087c0d782cd02ba083c03341af823a000c85980470dd20c0434095cb292e571c2b781ae843f000c0c34211800608440c3421b8612089a108c20f01fa576410882d524721ba4001840b0232083c00180010a724e5c033421185aa48e40378095008a41641568dd90006548c000802d0cfa3d5c4d288b102a1083e024878d00060064310851b2b961ed429e854f2a5d08362778016824f037c0934207951a12a45da409182320242100c6a5206d074602181d08397008c28341ab985200ba086c10d0a91062e0118d3c80430d54010416f8d1e04fe01195b081e7008c865407381ea024a038c7d500d300040118dec80cb011403440298cfa008e0388065004600a40798073171a1a4a039c02301e60fe2038c023005203cc146842080cb008c07985f907f1008e170802300ca05bc016829500e6120c0c587dd0cd619cc33880f302c21a3c91c849900e210cc102813e831703cc324407381e609cc0b7406582de19c486780732b920e9c032416f81e605bc8d0868f093207ec1009239051a0d2c0c5416f81e61a3c0008449081e0584117866f0faa1d5c1de87ba827f3ff434686cb25b64f5a096c02b02c903ce079802d02de04fc07980790c32421c000812c827f1a3c0b786ad039603cc0b08295171217e494795c9051a11bc09f866b2b9a1b1c10081fb040a177c0d58211068a0f9c1ac8e1b1d1905be0798415052a072ca07816f0649072e07981610cde19cc3ea8669001a1a3c0e5829500f24d8c10d41cb805a03ca0c5c02d0529042e70880ce81e703cc000810b02de523a085c001291e00a408580cf0a3600043a18807005e20249fd891a82df00a4103410b8d5a1aac0b0810b0c324f6416e90588217033c70880f302c2148c7ae866b0c7a0c940b7836d0b621c7c80f40f3819e01bc3ea87810c221e443ca82db000219cc1a082630cd219bc355886302161b140c583a9256603cc77b81ca8217058412e898c80531ab435580290ce619c41fc820d021656fca078619204a2f24169410b841a1ab4355802907f2083c3638a0d0c2a0a540008fbd0215083e01483f9052a106433586710002058410682370d5a1aac339895f048e083c1f193f10bbe1b2497684ab094e2b64017420f80520fe414a84190cd619c40b0820d046e1ab4355867312be091c10784ab074a54ba107c00100520fe414a841925d9083601483f90d5a1aac3388001041a0a5420c9349041e1b1c45292ed0659083e00086710cd600a435586ad041a0a540b083f908323d7410793490ce62834308918b25da0cb41ac8956841f0fe420c934927e60bba106c02907f21ab433586730ce20584a07861900f213e481285df0bca0bb4a2195cd03fe07e42398477086e0d741bc40298ce600a400090cf0a0e08ac106820f207a4f34a97420f841e083404a80ce841b0f0414641ab8bbe27bc30a918683470834174410582d2512c6e1813f0bf2156c1d3810482d319f423e84792a9e17e433c945d062a058470f8143092612340674105862a17e433e8479034611f433c945d02c2125c220810504aa06ac0298b7302d1068e33e84790bf2056ca2e8315034647fc42441a38bf20c5498e867d08f211f4a2e81a32aba071c70f874314b6393a0d1c479009244a20b4c065138a068c0b080530bf205a4146841508de) (q (ReplayFast.packedGroup 6 0x416c41918002251a0c6c001128906160008a7a83070004540417d80022af20bdc001156905d60008ac682db000455b416380022aca0aec001157d05660008a6e82a30004552414d80022ab20a5c001153105160008a6a824f0004555412580022a72090c00114e5047e0008aae82330004542411780022b5208ac001159d044e0008adc821f0004550410980022bba07ec00115a103ee0008ae481bf000456140db80022a9a06cc00114f903260008a7081530004541407f80022a52035c00114d1019e0008af4809f000457b403380022b8a018c00114e900760008ac0802f000453f4015853e01fc332400b885212d2001c10f1d95000600180cf00020884005801527e6005c08f80df01b2007200bd3f3040a06fa00ac0fd046a002c00082210006049c08f400b8016085c06d400b8006409403340018006019c00b8001001602d47df400b802e002c001893f0506000c00a8017046a002c0678001029600cc16a803105fe53742f987d31f9e03242b840338002052c166839904ce45144b14031802e00a40018015046a0de48a09025042d005e018806b0066036c00180b704ea3e740278017127e32ec22e840517c5005e0358033016e09d400a80db013e3cc40278003046a033c00b82d527b20e6418b81850dde03ea00bc0e1006602dc13a8f9d00060ab46b481ed271e02a4319811522523d042c58016809f00cc05b809f009d01ae06d8003000204c4018811300d60e344ea95bf056a3542035c00301b600c4089800102620424104825f00d625746a8804f271e3a7cab68ebe8227000c0008131021224fc65d8079178a0ae44ae804f1fb23b2200ac01501b7000c033c03129e9005601880148067000c02d401580060004092800b013e0054098805b0016000409880b700060484067803304ea3cc47ce8185061607cc41c87fd113222d485f81ed1976044c7e3404f84ea3cc414f8f9c802b000c0a282c1055a0494005809f1aa2257411a80cf0a92414400b8035009e10548128503002a5774033404f8016000c210811708f611c402780db077e44a434084ed026e1c3408c414580060494005809f1aa2044c0678fc7178904de4678eca824b000c681412180065714067411b9d760c4c7ba41159efe1a947c040fba2de572c37a941e80d7000caa940678002019c104401582ea058ca804011858253d2006c01b00aa003437d85b106ce4c0c0499035002204541e7802506da0a646a880fa801b046c02a806b0bfa45e40129381206a00540088115079e003495486fb26060d9c1b68dc90a12047614c8d508237045401281b2823317f495493030241045601189f880d716c42fe806b25060f3c38f912880d717f406780032546105c03540f98b6244a2040c4650101025e001809681db0c2c8e740e38d9a445a020c041019b117415440b18faa03ca050c0230249022615d80ce80f7008cab2407980f2009c5a88535005e0f5c044807b041202841d98ccc81432d44044807b176a51d4013407b804e0db41b8836318c601ec6664089804e2d4429a802f00f2327c066914b0b222ed410a8ccc80f70964648407996a2491c205406f895a4a4a02dcd8500b31a946c1403180b64cec02c803100060004122903b219e033c1b78e9506d217149b78409204a10848ca854e80b7016402d91cd1dca14da02dc06f044a088403c83750496000c0fb8059006204dc00091cf048e40cc82185c7002600d449f8e29060a016c68f80f904fe04c48fc86a5028901e6037822500b200c41b4935705a901be00190aa80b300c40018059059a0dbc122824720662964a5585c70026291202cc0310006016499d8b8b048a0474067405980060164001811f044252ac000807906ea01bc19f834506aa1ed4204406f849604dc8e6806f030901e600194ab0632378484c818c80df000c49f80f929dd01660fd94268063433c018800300b252ac0fb9427019e4d6c0fd822105e60de41a4806f239a51247e792db204a577a037c003026e410c01a87252a7224fc08480ed00b647e40da815080b7000ca814059a076171c8218113009a4cec01880030466046c16a82ad00b201bc210805b01b207840e4887902f5016e00182d5055a046c01a80cf00b60de400182d5055a0694607817d220a005a037c1370062000c02c8e29207617142e182450632033c28f933b017a24fc00082330cba038c08c837900de4f3c2af93b9035a10249f08c15283e1a9432c82fa80df00c416a82ad0006016408d903b0b8e410c01a80cf0226013499d823300f6016e00b885329d1016601882d5023640ec2e1804d000608cc02d842100b203640e4818280b70b5416080790ac2303c2af4059a39a00c40448003026e02f449f800127c201642d68500806304dc0a6933b02260e648ef824506320db4001903b0b86033c02682cd046600c4630909928ca1ed40378119287500c6001822525e224fc81d80cf009a0b3400082330a6e016c06d80ed014224fc01a8a87283e06a4a8080270d4a360c7a88f9f00623dc2050c003019e147c05e816b0d02157c0c88fdf059a000405080b1022a2f44606866717d103b60018e2881432ed44a98ccc80b724fc9e180ed014205b40b5905b00b505360018a5e826f00042fd814d0f161e4400583cb23c600ba08ec31926ed03e60018001284e410c9ad8221006a) (ReplayFast.packedGroup 6 0x2662a2851f0022010c3e9806906e202c41b2805d044a08d44fd80b50196026406240cb841a05740bd801d29821d44257882123ed031611a80c30952032c5958c73032a156492e40b5825a052a050c04303b9026600880430fa615fc3cb80a10eae0a0203ac02b0841010e0218075019d01ee244801a8087010c03ac0f113e1010ea41807b0de21bb406287930d161bcca1881fb0e32123c8758043016a01d42658049206a121c13d911d035101d60fd9319087a5542021c6f3016a1bc40fd807500864e7404c8bce81e31bb437881f2819700742548c76818b0314034c7d300d10316058805c81771f2405d40bf850a2cf2056c1f110a102960fc812a813b17c42df408b8022460a03fc5eb0139019e008917080bf0a84056404f819609a2016c5d504cd008e3df81ee8023017c01181c701f6008c082801100be00b404580fb031e36ac28f8101004601fc25184a5004e013c8a586d901fa05ac033407f894601fa045c101004607d407d802300f2060408080a50022063c28f805f0c9a12a4109904506a2045c08a86d902d6001a008c1b50202022407d80231eae017c008817f02f2081407880bf25f2022c98e86790352033a045c4e1004617dc0458045283a069205fc0fb00be004405f85f92436575205fc20503fe008c98e941b0cf1004608081b9036a017c08580fb00463d5c08080f1002241dc93a851926021ebc0678e11082e298c25380bf0af20422008c0cf00be042c28781b501f6008c7ab810101e200447088417040e064c15d8215098a442c81680c502e20cb41cc8397020503160118f570bee031437b410b81f6008c0da805f020203c49758517241e4c040678e112b3e042a080c02301e20db40d240fb8022085c1b780f180be004407882170022017c078866d0cea03ec1f381b307d2040401187d70462095207dd23901f5040601181c681e3008c0e381aa80bf008c08080f102d251740ad805f016a008c40b935480bf03c4080805e82d303c408085f700bd03c60788023020217ec33c863d20b2064a096c4a9026103c608080231eae061c08080f1004604b4103836d109216b4894841904c503c60c38101004603c40b4841c81e3074c0c3812d097e03c41038101025a008c1b685ad07520426013874310924884254810883a7040409682070bee1bdc1b685ad1092008caa79423019e443480f4187825a12fc0168187019e04040c741878a8e061c1038101025a008c1b6805d0b5a0c1a080c023034a1e440e981e3020200443c586750cda1e54011836507f6064c91c886314a90406011810084631a6c0c941d383a602d20f1c1e30a9206d20f1c0110cea19b413081e283a7008c0e1c36f034904b60088023236e064a02fc1ab016a008c13183dd0a9202d40d580230cfa098c20a812d07ba3d5c0c991b720b212fc239875500bd04b605a8023025a098a0d5c0b5004606ac01691bd29ea008c0e180fb247236940b581a482ef0e640bb41c38a9e02d20d5c5f709761bea0c0c4a9022505de16080a6816b06d405a802302ed02d60da80cf1c2202d415c8011236e416423990fb004606941b1836503a502d60c08743016a345c0d540b5a0b2008c05a8e11051206040e18743005e592c1188c992c96138c01189ff05fa1cb412d428380463d5a0e1c023040e064c0e18397073207a60108a548387033c10a874b0732029a0dac0cf005b00b412641a99296064a085c171034903ee0118192818b1f6c8ac40bf802211cc9f44011818a00b401487910046064c06280bf051a00a4008898d0f52008c0d282730f2a01741cb836f02ca1d5408381a8817f00a40118273017e00a41bf8206817f008cace828d005200444c680fb034a0d941b7810b017e07a4a7a92f505ee02340e18136821703ec0f64011804618e47388011032503ee1488028818b00a40858283004606943a18239036a18bc11e836f044902fe06280bf1832030c07d429181d60a161b882068507008c509418f8046063a03fc4a500fd098601186ed0ef60984131420780460692034c06903490436106809a803f043401780232b66043400f8a5a821b008c29895b302190476326903106c60dc400c8851023907c603a91d0800300040f841f58002081a0e5c0010395068e00081a282c300040fa410580020412047c001011d001e0008006828705840a1428180022a4a07bc00101ed09ee000834c80bb000402e41c78002071a02fc00100bd09ce0008a4e8273000409c426d80020faa0dcc0010371031600080c484d30004149426782c20d1a0cec00103390996000838283d300040f44077800201da131c001080d09860b083e084bb000480540858002021212dc0010fcd0966000855a84af058415b41fd82c207f212ac1610ba50946000852c849b0004a4742418002378a11cc001099908de00092ec846b0004808423380021002117c001240508ae0008ab8844f05848b1422580024492110c0011fa5087e0008fe6843700047c142198002113a0ecc16103b1085e0009306842b00047de421182c239ba107c00128d908360008f22841300043d041a782c2069a101c00125fd07ee0b089ac83ef058439c41f382c2269a0e7c001277d073600093b6837f000499341b5800248aa0d9c161126502660008098835f058443240e9800203a2075c00101d5069600082de8327)))) (q (q (ReplayFast.packedGroup 6 0x23ec765815f1d82413c44d806500c2216c01b84c480c33b047658d05006a1ac436684b929b2035c1968ead18da0184a1a406580ca3b020afd1211a5614bc259407f82b6004401e807d00820eb40978215008a00d401f804707da3b242f683bb112222cc8278861005e3b1c03f80951d82448407f8ead25120bac297832f1f4e080474c40ff863a41bc1e98349211a3a7a04ac85d006e522a03fc3ad025e00d401f8ec90bda0eec44d87ff1d8a01fc5238e9f02460f4c75640658982158c01bc551006e3afa022c0450452025202cc6270c49011e03e804102b600bc02c84e309ba011c0328f9a808f01f40ad815f00b100f60ad805f0102011c12485c521660e7c3748019042a0d8414c80ff007a00ba0b0c2ad0101056e6f38080804b009423880b482af48e404040c38226030c58486590195044e08c865901f901ee2a0807a80f3044c32c807881e3056425480f08227044c2548078816b4164040401f803e02d203cc01f00f1055600f81a2827f007c0b04007803e001a02ec01f00b9009e00f8026827b007c1394129803e04a209ac01f04d904c600f8130825b007c12c412b803e2f2a08bc01f2495045600f82388217007c11a4109803e08ca082c01f045d040e00f82248203007c11040fd803e060a07dc01f174103e600f8c4e81bf007c06f40f1803e2caa073c01f16d9035600f8b368197007c5834033803e00ca05cc01f18f902ce00f8b708147007c5a3409d803e31a2047c01f16ed023600f8c768103007c0c9405f803e069202dc2a10d81007e00f816f01f5016627e804080ab010c065404f83a21072024c06d0572006441b4041801a00e40208097003e00442db806d00923dcc7b886a502610126a4883c51d55010601c800d012e007c7088f731ee21a940208131034a53bc1cb81568083025c0248df11c223dcc9a490b30b8a3dc4352801f0262069402080b906de06fc242804f01a901268e680e7041e011c81d808f23aa06942e2879b0446094a020d4ef06c20a6201ec7b52906010201cc00d0072003401e818b1b2a00bc28d8049003201060fb8a5a807b146c131403b862600d201cc41b012d00de22c942c801b003404e8d55002b027c4ce400d807234cc00690e50069003601d8d77039600dc4ae8d551b0a35ac31a8041007a00342fe8d830d4a2fac18681311ae20e1c09f8758801b00dc6aa803d028200ec6bb81cb1b0a17bc6b5800d0082361c1fe9365002900e601d8d770396361401b8d550bde35ac0068d81008200e402a8035036e016402f4055806e355401c803b1aee072c4ae8d851ad618d46c186a51dce020447783d90616267482482ad138a4f641478d7d1af20d241d18609249e1ac4173931f1ae100de01d8d771ad6180401b8dd7006900de0068d81008200ec6bb81cb1b0a01549b28d872676360c69985e30d4a06dc01b805e80ab00346c08041007635dc0e58d8500aa35ec02d88f70ffa01fc0ce8d3280ff06dc01b88cc80b700ec02d8d7680ab00ec6bb805500b7016c9a88d8680b700ec6bb81cb1b0a18d402085eb00b2197a02ac03b1aee072c6c288ef209e5082006c05b006a00ec6bb805500821e4c03f8d7b08da12dc00680931afa133c017407f807635dc02a85fd074e35c402d8035255e34cc0e58d8500fe355418688da80ff00ec6bb935100a9016e4cd8055808200ec6bb81cb1b0a361c02d847b004a02cc02a802f1b061a94371405b80fe00ec6bb8053013a016c1858b730119016e04e8d551a6600e401d8d770396537c6c28d870bd6010446d824300b635ec41a846d217202cc02a80930cc61b64670407f80fe00ec6bb847b004a033a03fcd3300fe027601d90cf1aed01fe01a8d87008200ec6bb81cb1b0a35541fe88db1af611b425b8d7d09b6024a020c03b1aee072c6c2844b026a06746bd403b807600446c2403b8076410c1d680a321ca00ee1d6804100764d6c6c3403b808200d46bb8cfb013a34cc01d827f00fe35c418c8e6b048d02766bb809d088a119c0e68d80813b0274020804d006a35dc0788d872106224443081cf01ce09240d282450b860e5c18c85150cc235c2078d33b00831934020895d013e1934020809d29bd010602080a3814653d2020cd551aee0b1401a85ed013a01046c0846709d624543f7889506160c3485c8d71013e35ac97e869d0326069415f8177072e2732020cd551aee01040788d86808302746bb82092676360c3268d550082223c4ae4041911e3a9c02040f188ba4faa04ecd651aee360c04e94f323be00d499d84ef1b0d02766b28d830c160a541168d770bda24fc22e86a504e208041da8d55112e477c12288fb006a0b1499d81310616361c04e86510b5d00ee6998d77007635ac1508635019a360a051c0590c9a254469980f129be35dc0788d550146027c6b540a3807617b402f8b63047e06c4185814f014503c66bb803b0bda47346b582a10c6a431c26888ef20924e2c15693d91b1102c600893f301e603c405887dd059e0db422b806d07ca03e2079c0f3045503ee2a7824c81e71f7407940f98e3e03e2078c1c70455008e3df870904ee008c3698a2511821a7c7a640cb80221c72062c21918a605b4254801f18b101ce02187d327b901c6425807280d301c403487d301e608ca04cc13d02aa3a3c7f584db200101c60e1836f00e101a604c836f00d1) (q (ReplayFast.packedGroup 6 0x11e01686df1732039a016c045008e04f40164041808a011a016c045008200b425480ca805b01040aa83dd005a021c250801a805b1b7c299804100922364489839127a200b2020c1190082235c47e804f02aa0114035808700361de40a2404f81fa071400b404182321644022806b01fa01042568533031207940aa849f0036021c00b86d5165a0712020c727008a14cc36f8041005a0e4448b88dd00920464035819727a604841b1824080930874254895b011d00b606484a901a900ae29986df009200ac120892d11b2238445e8913111a13cc1c884ad005a1c9c8718b2f00831c8c0bf9077295e153a016c041005600b40248241125a238444690e30952028a016c119006252b406c402b86161b7c39380410df60044299802b01fa046401685491ffe19640a2402d808200ac08c830b0dbe1c9c37d8e6702ca00b4064819706c60482016c0fd061605fc39192dd02ca00440aa849f1a2e0f74a57801b02ce2714072876b090a445c071802c80571b7c2998049043a24b446c8913072212a406a8041117a13cc256830b0e4e1bec7338165009e41dc0159254809f12a410e80490dbe02ec07340498082164408c84a9011d010602280410b02163c00d803d008f032c254806a807b319401e40418dbe0c2c00885330f92011c1558041075a399c0b281db017e38d400d404784820dc410d404182aa14cc3e4872705560eb40208237270d011629987c90dbe0c2c39381b1029e084c2c981651cce0aac37d83ad02aa1e4c74380418a92056c7ef403d802e12a40594023885201ba002c005004601040d8813f0a3e040c01e808d032a4d4c4a980b900d20302020c00501be128404e8081236e020400280df00be03ec1b880b906c603e404685850332008c28f90bb11aa23248e190528047033c0048108803f003400ec009012d0016254817d000a0304008801f02ea010c3e9806900aa040c4fd85a70f9a007408580232b5a0572011c5212262236446a88c511920dcc0ac401f8046007408480050182040c219801f007f42f410291b0803f040c011801d236e047c342859108660574290803f02f6104c3af810b229a084c7518edf003e235446b827f0cb2216442782b3054e09c4143403f8046007408191b70b22047c4d1814a804716243a68109000a0304078842d11aa2324011800b02ba13ec89c810b06c605ea005c545217a57541ee8205095a002c24a402381e210b4470888d2c720312002c4a90212040c3e3872702fa14cc01f801d0b0200141d683c1077e008c0ba874d286601040ae8709095e1b4c278876f117e1a9448b872e8083042408183dd02864e140fe84ad01e213c413e842c804704f40be810b124a23544648041085202d2002c4a9008a001409e8174800b0014254817d007e00742c0853302121c9ca1980f1004610b436e815d11b2058c1ee88bd27da4952002c0b5085201140d884a9007e00740be8533020204140818011032206343e38727008e02fc37d81750e9a50cc02486a50d421964329864f000a34a470792b90e0a034a002c1411706136485f84b51136232400288d5085901263a685811f921dbc26c8929110212d2023c0b5008a12a40be803f003a160408180110e4e11d400f813d0df605d432c8ef2808b12a40be803f003a160408180110f8e042c49281950426235446b88c9103a01042148485017a08340dd4041832a1604084911f0aba057425683dd24aa03c4a318162807f12a40be8533020600443938433007e121424085a30b4205d4132875f0266043201fc109020610cc8ec8a210a66004439383ad07820efc0d382570422089c4c9810b0afe12b40ba89252866236445e84f0807b46dc040403787a224da017c2050bca0d12010c03d012d00660ec84808013002400c803d00220444a9e400980320fb40238009008a00f4008807d00823a744489049006a00bc18980211f4100be03e8041238a3544024953c80430c2c89e802f1bfe017c0408399072e0ab40108f331aa20a2a017c349042a41ba00cc3ed002200f400c80c700fa010400480471d3a226c41d8045112a42e444890490bea0eb402f8dfd2942420403b8399072e0c2c73480211e61006602386a5004d002603e804102b600f41d68009009e3712004c215003201f40208045006a011c1f68011007a3b2405e803700c2002401781b1028e38dc3c980c3163500be01e807d0082011c022803502b60044764803f07da17b41dd8895113600bc00c8215006e018476380651d3e224c475880d009203fc74c8ead0c16048c0a980b700fd002601e807d0082011c022803502b60044764803f07da17b41dd8895075a04bc0178019042a00dc0308ec700ca3a7c18580bd112623ac03d80090cb2017c024811d1d32032c305807e801300fc1f685ed0776224c475889b101a034400481530d4a03342dd807f8a8218b203dc7671d8e02f410a807d008200d401f85ed0776224c4758891209e0e740d881471c6e030c04a80ff013e3b0475681311d321aec31385c880cb42e47734061875a04bc05e8035007e3b242f683bb112a42e444d87ff00c23a7c6a890c709524b62030c4ab061615a46ae403782b6004401e807d00820eb409780bd008a00d402383ed1d9200bc03f8ecb006e3b143b6807b0dd500de03e8041042a00bc01a85ed007e0eec44888b3112e) (ReplayFast.packedGroup 6 0x10400f83ed003a006c01d823b25a62f8c8e288390f5a2264019804b12f2540200dc01d04760ff400d826f006a0c4c70080471e3d012e6db8b930c1d007e00e823b003e0ff4008803500360c4c08d8e0104762cc4023c09f00b63cd2021c01d019d007e008800704763c149748831106a412485c8043003e00d4a9c93eb026d010ea9c823b003e429c6f88f73013e01dc7944041803a08ec65d403f847639a201dc013019d00a61ee8029016100ce4258dbe8057017c0b283710066004c01583f70df6056c999819e8057059496e8a370066056c01587190686014c03a402ba2e600cc009815b266605943ed836324220dc496e800500563f3c0eb830f204e07aa019c54f25ba0594880813900be1f6c1b1854723c60cac191909900574e8413594f48053126c9e8402787da001c00bc4a30261004e02f800f8082152400780470082004c008800302b601741b28361002e009c1aa8321085d009e007836506c2004c02080470fb601741cb80170e76004400181df00c63b7c2d68849239e075200bc165000a009c255824b1f9e415c2d681ad00ce005a013c165002245341ab8359002e1d541258098802f16c42d684330af9004e1b1800f8102000c9a74007849a4adc0038dc3012e003a003c097000d003e00194f4800f24fc003800f012e04e4009400f800e000c02f8081002e003c9378a54801f017c00b836f00860e5c12e8081000613540f4800e802f01e404b80170022000c6b0401b9d9200ec7d040178042004e03c80111c52000e00180b4801f0cb425580048007003c014805f0732003c04082c100be00840678003239e40848198c610026029c9bb4003801e017c1b7836d0006433c045400f802200ac088800d1a5e00ac001808100be11d4238800f019e00d4755909d09d6021402e930c801f004402f8d2f00923542001c00f01020b0402f8003002234bc9ad8399114a00fcad5820301d60674024804704120db409e8da1000a005c734800d1d56427401384670036020c019403f80064d6c027400f84ba003c067806d1461003e007805f04ba000c0218081057e0b040088d2f0e76015c15e8397041602946a880430022080c075819d0092011c6d0836d000a44f407a8116801f4d6c001c0030096020415f82c100be433c01f800f206609242e185c5072e410c1cc836f06c20134038856b0416145419e82b0809b21dc09d88e304160cf428a400f801e0204160805f07320d3c001805f07320204160803f072e433c01080cf00a2004c02585490a9e135c026836f0b6201c2026c19b2041012e057804d01d100fe0018021019e017c111808106da0e648108c6101e6066c2a4400380be013c05780e90096067407595ab002234bc1b68003084e00fa027c011005734bc6a8402981ee017c1b68244804f189c094401b8056006a001c02503c201240238005048a12ac834875503920dc41118003040600a41288093242e1754211400381ba0394023822306e2091400280490956078401290690eaa00d400181af136e009c15f8080804f001402482450956011c111837103c200948348755006a000c02e93f30805000e013805d000a0c0c6ac8a0317e60a0c001839906261b1c74f8ec90586196464b4049a67e0db48284047808e0d841224047808e0d8c024801106c20d9400280eb010246dc82c847522524964095823d016d01260ad8090808f011c0d080ab273a033a023c0cf0112088c1bd403f825a05545e690ed053e419a018c4a9026100b61b0800480571284005402386da001200bc00521be4af489e400b830a01240168031008e00ac00b800b00d603f40aa90e3208a222c28f821f110200fc01195d480930614054802d0062011c5b4402d805a0512023c02b002e002c2c3806a808b0dbc002402d801601ac01580170b0e03f43e68213032a00b40898185008a25fc46b881d008e06f2016c00b00d6084c01681190056005c07e87cd030a01144bf88d7103a161c0ca9367008f0dbc106404582aa03f410f80419a2e0202016c00b00d600ac00b858701fa1f340ca874d1baa3ebc0e084cf030900ae07e8041005a1d5c0c2802b0022002c035807306de02a46988030805b002c03581850b2600ac07e849f003646dc16a8361026900ae01581190eae00140088145001601ac07e8185041a059402280a900e6006c07593ca80570514005806b000a084c07e8659093e055400d8433030a08340b286e101362d3c01f821e801700ac005813d0232004401e800501fa0514089823d030a1b842c8802d0b46010624f801a805b400477e93a1015a52a2005c00b027a0462005c00b0ece00b2005c017030a16143a6802b02aa03f43e6803d000a1b8451289291102002c06c821f095e294c0f286d4805700f400280a90056061201ec36d00bd00b6089814480571b7c0168041005612b4023803d0952039a01ec6df005a010401584ad008e087438480bb094236642548581003600f4047404781b21c2407e85330e66245c24f88dd118e006c4e184ff007a079c6cc81188057010429987c9008e00ac10e8049095216d42d28581016500ae01686df01b200ac6a28030805700b406c80fd008e010439385490056050400885330f921b7c1859251122e231c4e1801706e21bec08c8fff052e195c2d1801a808f00b436f88d91226011c2548b9901b1))) (q (ReplayFast.packedGroup 4 0x17c018816100021f6c0038c1f17ae002c02e817328c1001e0008031021e104400540018002001c00980058012033a000c005049a00340188000801b017c067824d0fb6307c006400580be011400c80270062043c000c05f0262049c31387cd0016000400a8017000a055c01b80da803300c40a6805f0a3e008c0708ea311ae20742cc8213001601740a49147005a0492006c011004204c44f5800c800b00a40024003800609e200bc1070101005634d8080801b3bd4001c01100060c2c00e801b0056033a001c00500060204156801f0019000e00e805f088a08ec01280150092006ca7a80410032000c00b8be2802b00740678081055a006c015830b001b007400a800c804b00740678025005e006c015c00500560062006c01d0076003200dc01d04ea003200cc03f00360064002801d006a00ac0674035803a08ec1fe80350626233a017c081055a0c2c00e823b29ea097c01c40198616006400e80110102033c1568025005e027c01cc0390077007411d81ed04ea3e744878f30805f00744ce401980320c6c01580428033006400dc31d0d8635d4077801d047653d402f839707320edc19c833b04164e8401740198086004400d80330102017c11d80130732045491c90590d3608243638603003100ce003812c803f00f4075401b8022) (q (ReplayFast.packedGroup 2 0x4019800f000900060188001019e009c004810e8003017c01881310002000c0a6837101c2001c093862705a20542003c05f0062000c0a6837101c2147c09887cd002200041b280a1024a002c2bf845a8007147c01881310002001c0138127021e189c36d815b0e6a24644228003049e53d40768058800f) (ReplayFast.packedGroup 0 0xbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35752 : (runProg 6 (evenMask 217) (s35752,get4 s35752 0) p35752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h28 h40 h48 h76 h84 h86 h88 h92 h94 h103 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s35752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z7851,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4426,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1829 40),(R Z5372 u86 86),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2577 113),(R (R Z6981 u28 28) u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u20 Z155 20),Z3613,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1025,(R Z4748 u76 76),Z1025,Z1025⟩,⟨(R Z1971 u104 104),(R Z5601 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2805 u86 86),(R Z7160 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3829,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1282,(R Z4912 u76 76),Z1282,Z1282⟩,⟨(R Z2214 u47 47),(R (R Z6054 u28 28) u92 92),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3017 u106 106),(R Z7290 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4112 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5076 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2349 48),(R (R Z6825 u28 28) u92 92),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u94 Z3212 94),(R (R Z7665 u28 28) u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3455,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4544,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5400 u86 86) u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u20 Z2657 20),(R Z7024 u116 116),(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3645,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1086,(R Z4789 u86 86),Z1086,Z1086⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5715,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u40 Z2862 40),Z7192,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨Z1323,(R Z4968 u76 76),Z1323,Z1323⟩,⟨(R u48 Z2243 48),(R (R Z6478 u28 28) u92 92),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3062 127),(R Z7385 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4180,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5112,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2382,Z6874,Z2382,Z2382⟩,⟨(R u63 Z3238 63),(R (R Z7687 u28 28) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3510,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z879 20),Z4620,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u103 Z1913 103),(R Z5466 u106 106),(R u103 Z1913 103),(R u103 Z1913 103)⟩,⟨(R u113 Z2738 113),Z7049,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z259,Z3716,Z259,Z259⟩,⟨(R u88 Z1162 88),Z4821,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2131 u106 106),(R Z5772 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z7232 u28 28) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,⟨(R Z1389 u92 92),(R Z5003 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u48 Z2261 48),Z6729,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3119 u92 92) u116 116),Z7479,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4292 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1751,Z5163,Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z6900,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z7764,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z961,Z4708,Z961,Z961⟩,⟨(R u40 Z1938 40),Z5545,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2776,(R (R Z7114 u28 28) u92 92),Z2776,Z2776⟩⟩,⟨⟨Z286,Z3764,Z286,Z286⟩,⟨Z1235,Z4871,Z1235,Z1235⟩,⟨Z2149,Z5814,Z2149,Z2149⟩,⟨Z2984,Z7263,Z2984,Z2984⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4058 u76 76) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 Z1527 94),(R Z5028 u76 76),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2319 u47 47),Z6762,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3165 127),Z7628,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4348,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u103 Z1798 103),(R Z5337 u86 86),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2541,Z6936,Z2541,Z2541⟩,⟨Z3317,(R Z7815 u116 116),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),Z4448,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1833,(R Z5377 u86 86),Z1833,Z1833⟩,⟨(R u49 Z2597 49),Z6997,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z163,Z3617,Z163,Z163⟩,⟨Z1038,Z4754,Z1038,Z1038⟩,⟨(R Z1976 u104 104),(R Z5618 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2829 u39 39),(R Z7164 u116 116),(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z353,Z3842,Z353,Z353⟩,⟨Z1287,(R Z4920 u76 76),Z1287,Z1287⟩,⟨Z2223,Z6194,Z2223,Z2223⟩,⟨(R u63 Z3024 63),(R Z7304 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4126 u86 86),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5081 u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2354,Z6839,Z2354,Z2354⟩,⟨Z3217,(R (R (R Z7675 u28 28) u92 92) u116 116),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z4580,Z811,Z811⟩,⟨Z1871,(R Z5406 u86 86),Z1871,Z1871⟩,⟨(R u20 Z2666 20),Z7029,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3663,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4796 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5733 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z2881 u24 24),Z7198,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z424 1),Z3878,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1333 94),(R Z4973 u76 76),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u48 Z2248 48),Z6565,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3073,(R (R Z7424 u28 28) u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z658 79),(R Z4262 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5138,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6881 u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),Z7742,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4656 u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u40 Z1926 40),(R Z5491 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2745 113),(R (R Z7056 u28 28) u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z264,Z3733,Z264,Z264⟩,⟨Z1174,Z4828,Z1174,Z1174⟩,⟨Z2137,Z5782,Z2137,Z2137⟩,⟨(R u113 Z2955 113),(R (R Z7236 u28 28) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z472,Z3996,Z472,Z472⟩,⟨Z1447,(R Z5012 u76 76),Z1447,Z1447⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z6736 u28 28) u92 92),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3124,(R (R Z7568 u28 28) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u94 Z705 94),(R Z4310 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1760 u106 106),(R Z5177 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2528 113),Z6908,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7768,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z966 u84 84),(R Z4733 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1942,Z5556,Z1942,Z1942⟩,⟨Z2781,Z7129,Z2781,Z2781⟩⟩,⟨⟨(R Z296 u86 86),Z3774,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1257,(R Z4883 u106 106),Z1257,Z1257⟩,⟨Z2153,(R Z5840 u106 106),Z2153,Z2153⟩,⟨Z2990,Z7271,Z2990,Z2990⟩⟩,⟨⟨(R Z510 u106 106),(R Z4068 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1533 94),(R (R Z5040 u76 76) u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2329,Z6777,Z2329,Z2329⟩,⟨Z3182,(R (R Z7644 u28 28) u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z728 15),Z4366,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u103 Z1809 103),(R Z5342 u86 86),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2545 49),Z6942,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3322,Z7836,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4480,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1837 40),(R (R Z5383 u86 86) u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2632 113),(R Z7006 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3632,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1049,(R Z4761 u106 106),Z1049,Z1049⟩,⟨(R u103 Z2022 103),Z5669,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 Z2841 127),Z7169,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z380,Z3858,Z380,Z380⟩,⟨Z1298,(R (R Z4943 u76 76) u86 86),Z1298,Z1298⟩,⟨Z2230,(R (R Z6302 u28 28) u92 92),Z2230,Z2230⟩,⟨(R u63 Z3037 63),(R (R Z7334 u28 28) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5086 u86 86),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u48 Z2360 48),Z6851,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u94 Z3221 94),(R (R (R Z7679 u28 28) u92 92) u116 116),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4593 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1896,(R Z5416 u86 86),Z1896,Z1896⟩,⟨(R u49 Z2705 49),(R Z7034 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),(R Z4806 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2099,(R Z5754 u106 106),Z2099,Z2099⟩,⟨Z2912,Z7218,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R Z4981 u76 76),Z1356,Z1356⟩,⟨(R u48 Z2253 48),Z6716,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3093 u28 28),(R (R (R Z7431 u28 28) u92 92) u116 116),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z671,(R Z4276 u86 86),Z671,Z671⟩,⟨Z1729,(R Z5150 u106 106),Z1729,Z1729⟩,⟨(R (R Z2400 u106 106) u112 112),Z6886,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z7754,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3530,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z922 20),(R Z4666 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1930,Z5530,Z1930,Z1930⟩,⟨Z2762,(R (R Z7095 u28 28) u92 92),Z2762,Z2762⟩⟩,⟨⟨Z270,Z3741,Z270,Z270⟩,⟨(R u88 Z1218 88),Z4856,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2141,(R Z5796 u106 106),Z2141,Z2141⟩,⟨Z2965,Z7251,Z2965,Z2965⟩⟩,⟨⟨Z480,Z4012,Z480,Z480⟩,⟨(R Z1470 u30 30),(R Z5018 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z6749,Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R (R (R Z7575 u28 28) u92 92) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4322,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1765,(R Z5317 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2532 113),Z6913,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7794 u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z974 20),(R Z4738 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1957,(R Z5570 u106 106),Z1957,Z1957⟩,⟨Z2791,Z7135,Z2791,Z2791⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨Z1262,(R Z4888 u106 106),Z1262,Z1262⟩,⟨Z2157,(R Z5846 u106 106),Z2157,Z2157⟩,⟨Z3002,Z7282,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z518 15),(R Z4082 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1542 94),(R Z5048 u76 76),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2340,(R (R Z6806 u28 28) u92 92),Z2340,Z2340⟩,⟨(R Z3199 u30 30),(R (R (R Z7649 u28 28) u92 92) u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4396 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1820,(R Z5354 u86 86),Z1820,Z1820⟩,⟨(R u49 Z2549 49),(R (R Z6972 u28 28) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z7841 u116 116),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3449,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4504,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1853,(R Z5388 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2636 113),Z7012,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3639,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1074 u86 86),(R Z4785 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5708,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u127 Z2850 127),(R (R Z7176 u28 28) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3864,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 Z1319 94),(R (R Z4950 u76 76) u86 86),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2238 u111 111),(R (R Z6458 u28 28) u92 92),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3051 127),(R (R Z7339 u28 28) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4155,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5104,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u48 Z2364 48),Z6861,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3232 63),(R (R Z7683 u28 28) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4610,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1905,(R Z5436 u106 106),Z1905,Z1905⟩,⟨(R u113 Z2727 113),(R (R Z7041 u28 28) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3706,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),Z4816,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2121,Z5760,Z2121,Z2121⟩,⟨(R u49 Z2930 49),Z7225,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3911 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R Z4992 u76 76),Z1381,Z1381⟩,⟨Z2257,Z6723,Z2257,Z2257⟩,⟨(R Z3097 u28 28),Z7459,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4280 u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1735,(R Z5158 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2510 49),Z6895,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),Z7759,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z88,Z88⟩,⟨(R u20 Z926 20),Z4684,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1934,Z5539,Z1934,Z1934⟩,⟨Z2768,(R (R Z7109 u28 28) u92 92),Z2768,Z2768⟩⟩,⟨⟨Z275,Z3760,Z275,Z275⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4865,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2145,(R Z5801 u106 106),Z2145,Z2145⟩,⟨Z2977,Z7255,Z2977,Z2977⟩⟩,⟨⟨Z484,Z4032,Z484,Z484⟩,⟨(R u94 Z1480 94),(R Z5023 u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2314,Z6756,Z2314,Z2314⟩,⟨(R u127 Z3154 127),Z7601,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4342 u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1788 u39 39),(R Z5329 u86 86),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2536 113),Z6917,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),Z7804,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R Z4742 u76 76),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z1967,Z5579,Z1967,Z1967⟩,⟨(R Z2801 u86 86),Z7150,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3817,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1268,(R (R Z4905 u76 76) u86 86),Z1268,Z1268⟩,⟨Z2191,Z5872,Z2191,Z2191⟩,⟨Z3013,Z7286,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4094 u76 76) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5056 u76 76),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2344 u111 111),(R (R Z6820 u28 28) u92 92),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3203 u30 30),(R (R (R Z7657 u28 28) u92 92) u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z743 79),Z4416,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1825 40),(R Z5364 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2573 113),(R (R Z6977 u28 28) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3373,Z7845,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,(R Z7852 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4442 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1830 40),(R Z5373 u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2593 u116 116),Z6993,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u20 Z158 20),Z3614,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1027,(R Z4749 u76 76),Z1027,Z1027⟩,⟨(R Z1972 u104 104),Z5608,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2806,Z7161,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3830,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1283,(R (R Z4914 u76 76) u106 106),Z1283,Z1283⟩,⟨Z2217,(R Z6090 u116 116),Z2217,Z2217⟩,⟨Z3018,(R Z7291 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z574,(R Z4114 u76 76),Z574,Z574⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5077 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 Z2350 48),(R (R (R Z6826 u28 28) u92 92) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u94 Z3213 94),(R (R Z7666 u28 28) u92 92),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z4554,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1868 u116 116),(R (R Z5401 u86 86) u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u20 Z2662 20),Z7026,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3647,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1095,(R Z4790 u86 86),Z1095,Z1095⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5716,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u40 Z2865 40),Z7193,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R Z4969 u76 76),Z1324,Z1324⟩,⟨Z2245,(R (R (R Z6481 u28 28) u92 92) u116 116),Z2245,Z2245⟩,⟨(R u127 Z3063 127),Z7394,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4188,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5113,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2383,(R Z6875 u116 116),Z2383,Z2383⟩,⟨(R u63 Z3241 63),Z7736,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z889,(R Z4650 u106 106),Z889,Z889⟩,⟨Z1922,(R Z5474 u106 106),Z1922,Z1922⟩,⟨(R u113 Z2739 113),(R Z7050 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z261,Z3718,Z261,Z261⟩,⟨(R u88 Z1165 88),Z4823,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2133 u106 106),(R Z5773 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z7233 u28 28) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,⟨(R Z1390 u92 92),(R (R Z5005 u76 76) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2262,Z6730,Z2262,Z2262⟩,⟨(R (R Z3121 u92 92) u116 116),Z7481,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z702,(R Z4294 u86 86),Z702,Z702⟩,⟨Z1754,Z5164,Z1754,Z1754⟩,⟨(R u113 Z2525 113),Z6901,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7765,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3561,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z962,Z4724,Z962,Z962⟩,⟨(R u40 Z1939 40),Z5548,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2777,(R (R (R Z7115 u28 28) u92 92) u116 116),Z2777,Z2777⟩⟩,⟨⟨Z288,Z3765,Z288,Z288⟩,⟨Z1236,Z4873,Z1236,Z1236⟩,⟨Z2150,Z5815,Z2150,Z2150⟩,⟨Z2986,Z7264,Z2986,Z2986⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4060 u76 76) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1529 94),(R (R Z5036 u76 76) u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2326,Z6763,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z7629,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z719,Z4350,Z719,Z719⟩,⟨Z1799,(R Z5338 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2542 49),Z6937,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z7817,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u79 Z757 79) u111 111),Z4462,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1834,(R Z5379 u86 86),Z1834,Z1834⟩,⟨(R u49 Z2598 49),(R Z6998 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z174,Z3618,Z174,Z174⟩,⟨Z1044,Z4757,Z1044,Z1044⟩,⟨(R u103 Z2015 103),(R Z5635 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u127 Z2834 127),Z7165,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u40 Z366 40),Z3847,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1288,(R (R Z4938 u76 76) u86 86),Z1288,Z1288⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨(R u63 Z3025 63),(R (R Z7320 u28 28) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4128 u86 86),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5082 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2355,Z6843,Z2355,Z2355⟩,⟨(R u94 Z3218 94),(R (R Z7676 u28 28) u92 92),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4582,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1880,(R Z5409 u86 86),Z1880,Z1880⟩,⟨(R u20 Z2667 20),Z7030,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3665,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4797 u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z5735 u106 106),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u88 Z2889 88),(R Z7199 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1334,(R Z4976 u76 76),Z1334,Z1334⟩,⟨(R u48 Z2249 48),(R Z6678 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3083,(R (R Z7426 u28 28) u92 92),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z659 79),(R Z4266 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5139,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6882 u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),Z7743,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z914 u84 84),(R Z4661 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 Z1927 40),(R Z5492 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2750,Z7069,Z2750,Z2750⟩⟩,⟨⟨Z267,Z3735,Z267,Z267⟩,⟨Z1181,(R Z4831 u106 106),Z1181,Z1181⟩,⟨Z2138,Z5786,Z2138,Z2138⟩,⟨(R u113 Z2956 113),(R (R Z7237 u28 28) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z473,Z4000,Z473,Z473⟩,⟨Z1464,(R (R Z5014 u76 76) u106 106),Z1464,Z1464⟩,⟨(R (R Z2292 u76 76) u106 106),Z6742,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3125 63),(R (R Z7572 u28 28) u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z706,Z4314,Z706,Z706⟩,⟨Z1761,Z5184,Z1761,Z1761⟩,⟨(R u113 Z2529 113),Z6909,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z7770,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z967 u84 84),(R (R Z4735 u76 76) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1943,Z5557,Z1943,Z1943⟩,⟨Z2782,Z7131,Z2782,Z2782⟩⟩,⟨⟨(R Z297 u86 86),Z3794,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1259,(R Z4884 u106 106),Z1259,Z1259⟩,⟨Z2154,(R Z5841 u106 106),Z2154,Z2154⟩,⟨Z2991,Z7279,Z2991,Z2991⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4070 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u94 Z1536 94),(R (R Z5041 u76 76) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2330,(R (R Z6781 u28 28) u92 92),Z2330,Z2330⟩,⟨Z3188,(R (R Z7646 u28 28) u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z731 15),Z4368,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,(R Z5343 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2546 49),(R (R Z6959 u28 28) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z7838,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4488 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1838,(R Z5384 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2633 113),Z7007,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3633,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1070 u86 86),Z4763,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z5673 u106 106),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u127 (R u103 Z2846 103) 127),Z7172,(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3860,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1308,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1308,Z1308⟩,⟨Z2235,Z6314,Z2235,Z2235⟩,⟨(R u127 Z3045 127),(R (R Z7335 u28 28) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4144,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5087 u86 86),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u48 Z2361 48),(R Z6853 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u94 Z3222 94),(R (R Z7680 u28 28) u92 92),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4594 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u103 Z1899 103),(R Z5417 u86 86),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u49 Z2706 49),(R Z7035 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3697,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1151 u24 24),Z4813,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2107,Z5756,Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z7219,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1363 u28 28),(R Z4982 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2254 48),(R (R Z6719 u28 28) u92 92),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3094 u28 28),(R (R Z7432 u28 28) u92 92),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z676,(R Z4277 u86 86),Z676,Z676⟩,⟨Z1730,Z5152,Z1730,Z1730⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z6889 u28 28) u92 92),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3256 127),Z7755,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z923 20),(R Z4668 u106 106),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1931,Z5532,Z1931,Z1931⟩,⟨Z2764,Z7097,Z2764,Z2764⟩⟩,⟨⟨Z271,Z3756,Z271,Z271⟩,⟨(R u88 Z1228 88),Z4859,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2142,(R Z5797 u106 106),Z2142,Z2142⟩,⟨Z2966,Z7252,Z2966,Z2966⟩⟩,⟨⟨Z481,Z4016,Z481,Z481⟩,⟨(R Z1471 u30 30),(R Z5019 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2300,Z6751,Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R (R Z7576 u28 28) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z710,Z4326,Z710,Z710⟩,⟨Z1774,(R Z5318 u86 86),Z1774,Z1774⟩,⟨(R u113 Z2533 113),(R Z6914 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R Z7795 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z980 20),(R Z4739 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1958,Z5574,Z1958,Z1958⟩,⟨Z2793,Z7136,Z2793,Z2793⟩⟩,⟨⟨(R u15 Z308 15),Z3813,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1264,Z4897,Z1264,Z1264⟩,⟨Z2159,(R Z5850 u106 106),Z2159,Z2159⟩,⟨Z3004,Z7283,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z519 15),(R Z4084 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1545 94),(R Z5050 u76 76),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2341,Z6813,Z2341,Z2341⟩,⟨(R Z3200 u30 30),(R (R Z7650 u28 28) u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z738 15),Z4413,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1821,(R (R Z5356 u86 86) u106 106),Z1821,Z1821⟩,⟨(R u49 Z2550 49),(R (R Z6973 u28 28) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,Z7842,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),Z4512,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1859,(R Z5389 u86 86),Z1859,Z1859⟩,⟨(R Z2645 u116 116),(R Z7013 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z194,Z3641,Z194,Z194⟩,⟨Z1075,(R Z4786 u86 86),Z1075,Z1075⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5710 u106 106),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 (R u103 Z2852 103) 127),Z7186,(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3866,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 Z1320 94),(R (R Z4951 u76 76) u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2240 u111 111),(R (R Z6462 u28 28) u92 92),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3056 127),(R (R (R Z7340 u28 28) u92 92) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z643,(R Z4164 u106 106),Z643,Z643⟩,⟨Z1659,Z5105,Z1659,Z1659⟩,⟨Z2365,Z6862,Z2365,Z2365⟩,⟨(R u63 Z3233 63),(R (R Z7684 u28 28) u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,Z4611,Z864,Z864⟩,⟨Z1906,(R Z5447 u106 106),Z1906,Z1906⟩,⟨(R u113 Z2731 113),Z7043,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨(R u88 Z1158 88),Z4817,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2125,(R Z5768 u106 106),Z2125,Z2125⟩,⟨(R u49 Z2932 49),(R (R Z7228 u28 28) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3976 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z4993 u76 76),Z1382,Z1382⟩,⟨Z2258,Z6725,Z2258,Z2258⟩,⟨Z3100,Z7467,Z3100,Z3100⟩⟩,⟨⟨Z693,(R (R Z4286 u86 86) u106 106),Z693,Z693⟩,⟨Z1736,Z5159,Z1736,Z1736⟩,⟨(R u49 Z2514 49),Z6897,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7760 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z937,Z4686,Z937,Z937⟩,⟨(R u40 Z1935 40),Z5540,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2769,(R (R Z7110 u28 28) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z277,Z3761,Z277,Z277⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4866,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2146,Z5805,Z2146,Z2146⟩,⟨Z2978,Z7256,Z2978,Z2978⟩⟩,⟨⟨Z485,Z4040,Z485,Z485⟩,⟨(R u94 Z1481 94),(R Z5024 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2316 u47 47),Z6758,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3162 127),(R Z7624 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4343 u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1789,(R Z5330 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2537 113),(R (R Z6920 u28 28) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),Z7807,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z139,Z3594,Z139,Z139⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R (R Z4744 u76 76) u106 106),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z1968,Z5584,Z1968,Z1968⟩,⟨(R Z2802 u86 86),Z7151,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3820,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R Z4907 u76 76),Z1273,Z1273⟩,⟨(R Z2210 u47 47),(R (R Z5981 u28 28) u92 92),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3014 u106 106),(R Z7287 u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4096 u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5073 u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R Z2345 u111 111),(R (R Z6821 u28 28) u92 92),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3208,(R (R Z7662 u28 28) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z744 79),Z4420,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1826,(R (R Z5366 u86 86) u106 106),Z1826,Z1826⟩,⟨(R u113 Z2574 113),(R (R Z6978 u28 28) u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3375,(R Z7846 u116 116),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4444 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1831 40),(R (R Z5375 u86 86) u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2594,Z6995,Z2594,Z2594⟩⟩,⟨⟨(R u20 Z160 20),Z3615,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1031,(R Z4750 u76 76),Z1031,Z1031⟩,⟨(R Z1973 u104 104),(R Z5610 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2815 63),Z7162,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3831,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1285,(R Z4916 u76 76),Z1285,Z1285⟩,⟨Z2218,(R (R Z6185 u28 28) u92 92),Z2218,Z2218⟩,⟨(R u63 Z3019 63),Z7292,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z580,(R Z4116 u76 76),Z580,Z580⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5078 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2351 48),(R (R Z6827 u28 28) u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3214,(R (R Z7673 u28 28) u92 92),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z792 79),(R Z4561 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5402 u86 86) u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2664,Z7027,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z206 1),Z3649,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z4792 u86 86) u106 106),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5718 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u40 Z2871 40),Z7196,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3876,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1331 94),(R Z4970 u76 76),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2246,(R (R (R Z6482 u28 28) u92 92) u116 116),Z2246,Z2246⟩,⟨Z3068,(R Z7395 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),(R Z4254 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5118,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2384,Z6876,Z2384,Z2384⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7738 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3515,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4652 u106 106),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1924,(R Z5488 u106 106),Z1924,Z1924⟩,⟨(R u113 Z2743 113),Z7051,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z262,Z3719,Z262,Z262⟩,⟨Z1167,Z4824,Z1167,Z1167⟩,⟨(R Z2134 u106 106),Z5777,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2952 113),(R (R Z7234 u28 28) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z462,Z3993,Z462,Z462⟩,⟨(R Z1392 u92 92),(R Z5006 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2276,Z6731,Z2276,Z2276⟩,⟨(R (R Z3122 u92 92) u116 116),Z7484,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4302 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1757,(R Z5173 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2526 113),(R (R Z6905 u28 28) u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z7766 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z964 u84 84),Z4728,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1940 40),Z5549,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2778,(R (R Z7116 u28 28) u92 92),Z2778,Z2778⟩⟩,⟨⟨Z291,Z3771,Z291,Z291⟩,⟨Z1241,Z4874,Z1241,Z1241⟩,⟨Z2151,Z5816,Z2151,Z2151⟩,⟨Z2987,Z7267,Z2987,Z2987⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4062 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1530 94),(R (R Z5037 u76 76) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2327,(R (R Z6767 u28 28) u92 92),Z2327,Z2327⟩,⟨Z3175,(R Z7631 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z726 15),Z4358,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1800,(R Z5339 u86 86),Z1800,Z1800⟩,⟨(R u49 Z2543 49),Z6940,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z7833,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),Z4466,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1835 40),(R Z5380 u86 86),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2607 49),Z6999,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z180,Z3619,Z180,Z180⟩,⟨Z1046,Z4758,Z1046,Z1046⟩,⟨(R u103 Z2016 103),Z5663,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 Z2837 127),Z7166,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u40 Z368 40),Z3848,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1296,(R (R Z4941 u76 76) u86 86),Z1296,Z1296⟩,⟨Z2225,(R (R Z6245 u28 28) u92 92),Z2225,Z2225⟩,⟨(R u63 Z3030 63),Z7328,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z590 u28 28),Z4130,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5083 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2358,(R Z6845 u116 116),Z2358,Z2358⟩,⟨(R u94 Z3219 94),(R (R Z7677 u28 28) u92 92),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z35,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4584,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u39 39),(R Z5411 u86 86),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2668,Z7032,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z226 65),Z3668,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R Z4798 u86 86),Z1129,Z1129⟩,⟨Z2083,(R Z5736 u106 106),Z2083,Z2083⟩,⟨(R u88 Z2900 88),(R (R Z7215 u28 28) u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1338 u92 92),(R Z4977 u76 76),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2251,Z6713,Z2251,Z2251⟩,⟨Z3085,(R (R Z7429 u28 28) u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z660 79),(R Z4270 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R Z5141 u106 106),Z1712,Z1712⟩,⟨(R (R Z2397 u106 106) u112 112),Z6883,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3252 127),Z7744,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u86 86),(R Z4663 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u40 Z1928 40),(R Z5493 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2753,(R (R Z7070 u28 28) u92 92),Z2753,Z2753⟩⟩,⟨⟨Z268,Z3737,Z268,Z268⟩,⟨(R u88 Z1216 88),(R Z4842 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2139,Z5787,Z2139,Z2139⟩,⟨(R u113 Z2958 113),Z7248,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z475,Z4004,Z475,Z475⟩,⟨(R Z1468 u30 30),(R Z5015 u76 76),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6743,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3127 63),(R (R Z7573 u28 28) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4318,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1762 u106 106),Z5186,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2530 113),Z6911,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7788 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,(R Z4736 u76 76),Z969,Z969⟩,⟨Z1955,(R Z5567 u106 106),Z1955,Z1955⟩,⟨Z2787,Z7132,Z2787,Z2787⟩⟩,⟨⟨(R Z298 u86 86),Z3799,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1260,(R Z4886 u106 106),Z1260,Z1260⟩,⟨Z2155,(R Z5842 u106 106),Z2155,Z2155⟩,⟨Z2992,(R Z7280 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z512,(R Z4072 u76 76),Z512,Z512⟩,⟨(R u94 Z1538 94),(R Z5044 u76 76),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2338,Z6787,Z2338,Z2338⟩,⟨Z3194,(R (R Z7647 u28 28) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),Z4370,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R (R Z5345 u86 86) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2547 49),Z6961,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7839,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3436,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),Z4492,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1846,(R Z5385 u86 86),Z1846,Z1846⟩,⟨(R u113 Z2634 113),Z7008,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3635,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1071 u86 86),Z4765,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z5690 u106 106),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u127 Z2847 127),Z7173,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3861,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4946 u76 76) u86 86),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2236 u111 111),(R (R Z6453 u28 28) u92 92),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3049 127),(R (R Z7337 u28 28) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4153,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5093,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u48 Z2362 48),Z6854,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u94 Z3223 94),(R (R Z7681 u28 28) u92 92),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4596 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u103 Z1900 103),(R Z5424 u106 106),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R u49 Z2707 49),Z7036,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3703,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z4814,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,Z5758,Z2108,Z2108⟩,⟨(R u49 Z2921 49),Z7222,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1364 u28 28),(R (R Z4984 u76 76) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2255 48),Z6721,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3095 u28 28),(R (R Z7433 u28 28) u92 92),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z682,(R Z4278 u86 86),Z682,Z682⟩,⟨Z1733,Z5154,Z1733,Z1733⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6891,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3257 127),Z7757,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3533,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z924 20),(R Z4672 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1932,Z5533,Z1932,Z1932⟩,⟨Z2766,Z7102,Z2766,Z2766⟩⟩,⟨⟨Z272,Z3758,Z272,Z272⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4861 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2143,(R Z5799 u106 106),Z2143,Z2143⟩,⟨Z2971,Z7253,Z2971,Z2971⟩⟩,⟨⟨Z482,(R Z4024 u106 106),Z482,Z482⟩,⟨(R u94 Z1478 94),(R Z5020 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2301,(R (R Z6752 u28 28) u92 92),Z2301,Z2301⟩,⟨(R u127 Z3152 127),(R (R Z7577 u28 28) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4336,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1786 u39 39),(R (R Z5320 u86 86) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2534 113),Z6915,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z7796,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z986 20),(R Z4740 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1959,Z5575,Z1959,Z1959⟩,⟨Z2796,Z7140,Z2796,Z2796⟩⟩,⟨⟨(R u15 Z317 15),Z3814,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1265,Z4901,Z1265,Z1265⟩,⟨Z2162,(R Z5851 u106 106),Z2162,Z2162⟩,⟨Z3006,(R Z7284 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z531 15),(R Z4086 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5054 u76 76),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R Z2342 u111 111),Z6817,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3201 u30 30),(R (R Z7651 u28 28) u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4414,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1822,(R Z5360 u86 86),Z1822,Z1822⟩,⟨(R u49 Z2551 49),(R (R Z6974 u28 28) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R Z7843 u116 116),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4516,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5397 u86 86) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u20 Z2654 20),Z7015,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1082,(R Z4787 u86 86),Z1082,Z1082⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5711,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2859,Z7189,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z396 88),Z3868,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 Z1321 94),(R Z4957 u76 76),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2241 u111 111),(R (R Z6473 u28 28) u92 92),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3057 127),(R (R Z7341 u28 28) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4168,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5106,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2366,(R Z6871 u116 116),Z2366,Z2366⟩,⟨(R u63 Z3234 63),(R (R (R Z7685 u28 28) u92 92) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z875 20),Z4614,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u103 Z1911 103),(R Z5457 u106 106),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u113 Z2732 113),Z7047,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨(R u88 Z1159 88),(R Z4819 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2128,(R Z5769 u106 106),Z2128,Z2128⟩,⟨(R u113 Z2940 113),(R (R Z7229 u28 28) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3980,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,(R (R Z4995 u76 76) u106 106),Z1387,Z1387⟩,⟨(R u48 Z2259 48),Z6727,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,(R Z7476 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4288 u86 86) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1737,Z5160,Z1737,Z1737⟩,⟨(R u49 Z2515 49),(R Z6898 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z7761,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3539,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z943,Z4692,Z943,Z943⟩,⟨(R u40 Z1936 40),Z5542,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2773,(R (R Z7112 u28 28) u92 92),Z2773,Z2773⟩⟩,⟨⟨Z282,Z3762,Z282,Z282⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4867,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2147,Z5808,Z2147,Z2147⟩,⟨Z2979,Z7261,Z2979,Z2979⟩⟩,⟨⟨Z491,Z4044,Z491,Z491⟩,⟨(R u94 Z1482 94),(R Z5026 u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2317 u47 47),Z6760,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3163 127),Z7626,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z715,(R Z4344 u106 106),Z715,Z715⟩,⟨(R u103 Z1796 103),(R Z5331 u86 86),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2538 113),Z6930,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),Z7811,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z4745 u76 76),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z1969,Z5585,Z1969,Z1969⟩,⟨(R Z2803 u86 86),Z7158,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3823,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1274,(R Z4910 u76 76),Z1274,Z1274⟩,⟨(R Z2211 u47 47),Z5990,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z3015 u106 106),Z7288,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4098 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5074 u86 86),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R Z2347 u111 111),(R (R Z6823 u28 28) u92 92),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u94 Z3210 94),(R (R Z7663 u28 28) u92 92),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z745 79),Z4422,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1827,(R Z5370 u86 86),Z1827,Z1827⟩,⟨(R u113 Z2575 113),(R (R (R Z6979 u28 28) u92 92) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,(R Z7847 u116 116),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z4446,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1832,(R Z5376 u86 86),Z1832,Z1832⟩,⟨(R u49 Z2595 49),Z6996,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3616,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1032,(R Z4752 u86 86),Z1032,Z1032⟩,⟨(R Z1974 u104 104),Z5616,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2821 63),Z7163,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3832,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1286,(R Z4918 u76 76),Z1286,Z1286⟩,⟨Z2219,(R (R Z6186 u28 28) u92 92),Z2219,Z2219⟩,⟨(R u63 Z3023 63),(R (R Z7295 u28 28) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4120 u76 76),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5079 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 Z2352 48),(R (R Z6828 u28 28) u92 92),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u94 Z3216 94),(R (R Z7674 u28 28) u92 92),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4562 u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5405 u86 86),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u20 Z2665 20),(R Z7028 u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4793 u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u40 Z2049 40),(R Z5732 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u40 Z2876 40),Z7197,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3877,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u94 Z1332 94),(R (R Z4972 u76 76) u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u48 Z2247 48),(R Z6558 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3071,(R (R Z7411 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),(R Z4258 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5129,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2394,Z6880,Z2394,Z2394⟩,⟨(R u127 Z3248 127),Z7740,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4654 u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u40 Z1925 40),(R Z5489 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2744 113),Z7052,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z263,Z3722,Z263,Z263⟩,⟨Z1171,Z4825,Z1171,Z1171⟩,⟨Z2135,Z5780,Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R (R (R Z7235 u28 28) u92 92) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z471,Z3995,Z471,Z471⟩,⟨Z1393,(R Z5009 u76 76),Z1393,Z1393⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6735,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7485,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z704,(R Z4306 u86 86),Z704,Z704⟩,⟨(R Z1759 u106 106),(R Z5175 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2527 113),Z6907,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R Z7767 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z965 u84 84),Z4732,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1941,(R Z5552 u106 106),Z1941,Z1941⟩,⟨Z2779,(R (R Z7117 u28 28) u92 92),Z2779,Z2779⟩⟩,⟨⟨(R Z294 u86 86),Z3773,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1242,Z4875,Z1242,Z1242⟩,⟨Z2152,(R Z5838 u106 106),Z2152,Z2152⟩,⟨Z2989,Z7270,Z2989,Z2989⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4064 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1532 94),(R (R Z5039 u76 76) u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2328,Z6773,Z2328,Z2328⟩,⟨Z3177,(R (R Z7643 u28 28) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z727 15),Z4362,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u103 Z1808 103),(R Z5341 u86 86),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2544 49),Z6941,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z7835,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4468,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1836 40),(R Z5381 u86 86),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2610 49),Z7000,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3620,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1048,Z4759,Z1048,Z1048⟩,⟨(R u103 Z2019 103),(R Z5665 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 (R u103 Z2840 103) 127),Z7168,(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3854,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1297,(R (R Z4942 u76 76) u86 86),Z1297,Z1297⟩,⟨Z2229,(R (R Z6246 u28 28) u92 92),Z2229,Z2229⟩,⟨(R u63 Z3035 63),(R (R Z7333 u28 28) u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z591 u28 28),Z4132,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1606,(R Z5085 u86 86),Z1606,Z1606⟩,⟨(R u48 Z2359 48),Z6847,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3220,(R (R Z7678 u28 28) u92 92),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4586,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u39 39),(R Z5415 u86 86),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2701 49),Z7033,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z4799,Z1148,Z1148⟩,⟨Z2084,(R Z5737 u106 106),Z2084,Z2084⟩,⟨(R (R Z2906 u104 104) u116 116),Z7217,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R Z4980 u76 76),Z1341,Z1341⟩,⟨Z2252,Z6714,Z2252,Z2252⟩,⟨Z3092,(R (R Z7430 u28 28) u92 92),Z3092,Z3092⟩⟩,⟨⟨Z669,(R Z4274 u86 86),Z669,Z669⟩,⟨Z1723,Z5148,Z1723,Z1723⟩,⟨(R Z2399 u106 106),Z6884,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3253 127),Z7747,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z4664 u106 106),Z917,Z917⟩,⟨Z1929,Z5529,Z1929,Z1929⟩,⟨Z2755,Z7081,Z2755,Z2755⟩⟩,⟨⟨Z269,Z3739,Z269,Z269⟩,⟨(R u88 Z1217 88),Z4849,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2140,Z5788,Z2140,Z2140⟩,⟨Z2961,Z7249,Z2961,Z2961⟩⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,⟨(R Z1469 u30 30),(R Z5016 u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6747,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3128 63),(R (R Z7574 u28 28) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z708,Z4320,Z708,Z708⟩,⟨(R Z1763 u106 106),Z5191,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2531 113),Z6912,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z7793,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z973 20),(R Z4737 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1956,(R Z5569 u106 106),Z1956,Z1956⟩,⟨Z2790,Z7133,Z2790,Z2790⟩⟩,⟨⟨(R Z299 u86 86),Z3810,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1261,(R Z4887 u106 106),Z1261,Z1261⟩,⟨Z2156,(R Z5844 u106 106),Z2156,Z2156⟩,⟨Z2995,Z7281,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z517 15),(R Z4076 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1539 94),(R Z5045 u76 76),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2339,Z6791,Z2339,Z2339⟩,⟨Z3198,(R (R Z7648 u28 28) u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z733 15),Z4376,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u40 Z1819 40),(R Z5349 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2548 49),(R Z6968 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,(R Z7840 u116 116),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z764 15),Z4496,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1848,(R Z5387 u86 86),Z1848,Z1848⟩,⟨(R u113 Z2635 113),Z7010,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3637,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1072 u86 86),Z4766,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z5692 u106 106),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u127 (R u103 Z2849 103) 127),Z7175,(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩⟩,⟨⟨Z390,Z3863,Z390,Z390⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4949 u76 76) u86 86),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2237 u111 111),(R (R Z6454 u28 28) u92 92),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3050 127),(R (R Z7338 u28 28) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4154,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5095 u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u48 Z2363 48),Z6855,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3224,(R (R (R Z7682 u28 28) u92 92) u116 116),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4604,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u103 Z1901 103),Z5429,(R u103 Z1901 103),(R u103 Z1901 103)⟩,⟨(R u49 Z2719 49),Z7038,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3704,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z4815,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2109,Z5759,Z2109,Z2109⟩,⟨(R u49 Z2929 49),(R Z7224 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1366 u28 28),(R Z4988 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2256,Z6722,Z2256,Z2256⟩,⟨(R Z3096 u28 28),Z7451,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z689,(R Z4279 u86 86),Z689,Z689⟩,⟨Z1734,Z5156,Z1734,Z1734⟩,⟨(R u49 Z2509 49),Z6893,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),Z7758,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z87,Z3534,Z87,Z87⟩,⟨(R u20 Z925 20),Z4676,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1933,(R Z5535 u106 106),Z1933,Z1933⟩,⟨Z2767,(R (R Z7108 u28 28) u92 92),Z2767,Z2767⟩⟩,⟨⟨Z273,Z3759,Z273,Z273⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4863,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2144,(R Z5800 u106 106),Z2144,Z2144⟩,⟨Z2976,(R Z7254 u116 116),Z2976,Z2976⟩⟩,⟨⟨Z483,Z4028,Z483,Z483⟩,⟨(R u94 Z1479 94),(R (R Z5022 u76 76) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2302,Z6755,Z2302,Z2302⟩,⟨(R u127 Z3153 127),Z7596,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z712,(R Z4341 u106 106),Z712,Z712⟩,⟨(R Z1787 u39 39),(R Z5321 u86 86),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2535 113),Z6916,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),Z7803,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u20 Z991 20) u24 24) u28 28),(R Z4741 u76 76),(R (R (R u20 Z991 20) u24 24) u28 28),(R (R (R u20 Z991 20) u24 24) u28 28)⟩,⟨Z1960,Z5578,Z1960,Z1960⟩,⟨Z2800,Z7146,Z2800,Z2800⟩⟩,⟨⟨(R u79 Z328 79),Z3816,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1267,Z4902,Z1267,Z1267⟩,⟨Z2189,Z5867,Z2189,Z2189⟩,⟨(R Z3012 u106 106),Z7285,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4088 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5055 u76 76),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R Z2343 u111 111),(R (R Z6819 u28 28) u92 92),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R Z3202 u30 30),(R (R Z7655 u28 28) u92 92),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z742 79),Z4415,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1824 40),(R Z5363 u86 86),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2572 113),(R (R Z6976 u28 28) u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,Z7844,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4526 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1866 u104 104),(R (R Z5398 u86 86) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u20 Z2656 20),Z7023,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u1 Z199 1),Z3644,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1083,(R Z4788 u86 86),Z1083,Z1083⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5714,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2860,(R (R Z7190 u28 28) u92 92),Z2860,Z2860⟩⟩,⟨⟨(R Z401 u104 104),Z3873,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1322,(R (R Z4959 u76 76) u106 106),Z1322,Z1322⟩,⟨Z2242,(R (R Z6474 u28 28) u92 92),Z2242,Z2242⟩,⟨(R u127 Z3061 127),(R (R Z7342 u28 28) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4172,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5108 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2367,Z6872,Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R (R (R Z7686 u28 28) u92 92) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3508,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z878 20),Z4618,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u103 Z1912 103),Z5464,(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R u113 Z2733 113),Z7048,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z250,Z3713,Z250,Z250⟩,⟨(R u88 Z1161 88),Z4820,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),(R Z5771 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z7230 u28 28) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,(R Z3986 u86 86),Z455,Z455⟩,⟨(R Z1388 u92 92),(R Z5002 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u48 Z2260 48),(R Z6728 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3118 u116 116),Z7478,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4290 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1750,Z5162,Z1750,Z1750⟩,⟨(R u49 Z2518 49),Z6899,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z7762,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z960,Z4700,Z960,Z960⟩,⟨(R u40 Z1937 40),(R Z5544 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2774,(R (R Z7113 u28 28) u92 92),Z2774,Z2774⟩⟩,⟨⟨Z284,Z3763,Z284,Z284⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4869 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2148,Z5810,Z2148,Z2148⟩,⟨Z2981,(R Z7262 u116 116),Z2981,Z2981⟩⟩,⟨⟨Z502,Z4048,Z502,Z502⟩,⟨Z1499,(R Z5027 u76 76),Z1499,Z1499⟩,⟨(R Z2318 u47 47),(R Z6761 u116 116),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3164 127),(R Z7627 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4346,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u103 Z1797 103),(R (R Z5333 u86 86) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2540 113),(R (R Z6934 u28 28) u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3316 u112 112),Z7814,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3596,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1023,(R Z4746 u76 76),Z1023,Z1023⟩,⟨Z1970,Z5586,Z1970,Z1970⟩,⟨(R Z2804 u86 86),Z7159,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3828,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R Z4911 u76 76),Z1280,Z1280⟩,⟨(R Z2212 u47 47),(R Z6018 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3016 u106 106),Z7289,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4100 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5075 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2348,(R (R Z6824 u28 28) u92 92),Z2348,Z2348⟩,⟨Z3211,(R (R (R Z7664 u28 28) u92 92) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z747 79),Z4424,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1828,(R Z5371 u86 86),Z1828,Z1828⟩,⟨(R u113 Z2576 113),(R (R Z6980 u28 28) u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3380,Z7848,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35752 ok35752)
