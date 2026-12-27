import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s20268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298086833846011674640) (lf 57349) (lf 57349)) (node (lf 11142328850567594819598) (lf 105015977410568) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191345281055680184474) (lf 6936642381429482881036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227941)) (node (node (lf 9887652990688889487364) (lf 131949449314328) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 139100906021021) (lf 14965588004) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 945837291111497748) (lf 16577781959) (lf 16577781959)) (lf 3359067)) (node (node (lf 5838921751) (lf 927843783054671916) (lf 5838921751) (lf 5838921751)) (node (lf 7047028745) (lf 909832140706365500) (lf 7047028745) (lf 7047028745)) (node (lf 66528306045013) (lf 990910671452045348) (lf 66528306045013) (lf 66528306045013)) (lf 95668450738200)) (node (node (lf 1269911) (lf 113255335444544) (lf 1269911) (lf 1269911)) (node (lf 51132995625029) (lf 891789696731021320) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105535) (lf 9003002007648207601732) (lf 2105535) (lf 2105535)) (lf 109964249694280))) (node (node (node (lf 7158066364012550996100) (lf 1134992876326060056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308986035) (lf 134155384815624) (lf 16308986035) (lf 16308986035)) (node (lf 14832853149) (lf 1098955282677268492) (lf 14832853149) (lf 14832853149)) (lf 3457327)) (node (node (lf 9731956875) (lf 8855220867485170778140) (lf 9731956875) (lf 9731956875)) (node (lf 581699) (lf 12818645028) (lf 581699) (lf 581699)) (node (lf 16980517099) (lf 9002893894868871446548) (lf 16980517099) (lf 16980517099)) (lf 3178857)) (node (node (lf 10537361555) (lf 113255335444524) (lf 10537361555) (lf 10537361555)) (node (lf 13893197963) (lf 990899682979577924) (lf 13893197963) (lf 13893197963)) (node (lf 13872496543863466164312) (lf 945863679390810150) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1080953531236483100)) (node (node (lf 270361) (lf 927851482454802504) (lf 270361) (lf 270361)) (node (lf 1761367) (lf 93461307228168) (lf 1761367) (lf 1761367)) (lf 8658034753) (lf 702640708586242064))) (node (node (node (lf 1006706695) (lf 109955995058200) (lf 1006706695) (lf 1006706695)) (node (lf 65424633159703) (lf 1004418175020449804) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 6936777489418304241676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277117)) (node (node (lf 1204243) (lf 981870486714056732) (lf 1204243) (lf 1204243)) (node (lf 98531217785703672605851654) (lf 122609640030246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943823) (lf 118753161691172) (lf 16040943823) (lf 16040943823)) (lf 3539321)) (node (node (lf 51131384569869) (lf 981880382318870574) (lf 51131384569869) (lf 51131384569869)) (node (lf 7449731143) (lf 1004421477716131914) (lf 7449731143) (lf 7449731143)) (node (lf 16846250203) (lf 8117540263416377835562) (lf 16846250203) (lf 16846250203)) (lf 8053612588)) (node (node (lf 1315106069256880132) (lf 981897974504915022) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9076798002144061571222) (lf 990889780730806280) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761) (lf 7895909104260166680592))) (node (node (node (lf 5033287691) (lf 1080973869248479256) (lf 5033287691) (lf 5033287691)) (node (lf 9224227824150619963546) (lf 1004406080929234964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 7969939272735994298380) (lf 7852597349) (lf 7852597349)) (lf 3260743)) (node (node (lf 14161436819) (lf 1080949679992766492) (lf 14161436819) (lf 14161436819)) (node (lf 1646665) (lf 1004423674591936554) (lf 1646665) (lf 1646665)) (node (lf 8255332435) (lf 972880879511109668) (lf 8255332435) (lf 8255332435)) (lf 119857706909763)) (node (node (lf 6936696433977169445004) (lf 900822184887844922) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 50033618214931) (lf 118760074444888) (lf 50033618214931) (lf 50033618214931)) (node (lf 141304224522429) (lf 8117477222917199183932) (lf 141304224522429) (lf 141304224522429)) (lf 900822190994817082)) (node (node (lf 1053944579064422562) (lf 138546787582036) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8120901657) (lf 108858631045128) (lf 8120901657) (lf 8120901657)) (lf 3424537) (lf 927820693310537744)))) (node (node (node (node (lf 90119) (lf 1134986279256752144) (lf 90119) (lf 90119)) (node (lf 1433745) (lf 108864469516296) (lf 1433745) (lf 1433745)) (node (lf 1810525) (lf 8117234002149041668108) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 9731940491) (lf 900805692213264412) (lf 9731940491) (lf 9731940491)) (node (lf 532543) (lf 105015977410596) (lf 532543) (lf 532543)) (node (lf 13282196222757368004680) (lf 9002812830075578630164) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3318163)) (node (node (lf 13745439023113) (lf 1135009369000722476) (lf 13745439023113) (lf 13745439023113)) (node (lf 13490503876) (lf 1004423675799896124) (lf 13490503876) (lf 13490503876)) (node (lf 16980549861) (lf 1098999263142838308) (lf 16980549861) (lf 16980549861)) (lf 13086916632)) (node (node (lf 1237135) (lf 119852807913536) (lf 1237135) (lf 1237135)) (node (lf 46734814781461) (lf 765693303332175880) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056383) (lf 972886378143219782) (lf 2056383) (lf 2056383)) (lf 113260637093966))) (node (node (node (lf 2483101701) (lf 113254932512792) (lf 2483101701) (lf 2483101701)) (node (lf 1466517) (lf 122604942032908) (lf 1466517) (lf 1466517)) (node (lf 1827031) (lf 891789696731234316) (lf 1827031) (lf 1827031)) (lf 3227955)) (node (node (lf 13892706443) (lf 85769960472604) (lf 13892706443) (lf 13892706443)) (node (lf 1630403) (lf 105014769303590) (lf 1630403) (lf 1630403)) (node (lf 1974501) (lf 8117513229723985657876) (lf 1974501) (lf 1974501)) (lf 3285391)) (node (node (lf 12550627475) (lf 131948912214060) (lf 12550627475) (lf 12550627475)) (node (lf 14832722117) (lf 1098986074036666436) (lf 14832722117) (lf 14832722117)) (node (lf 8389615707) (lf 990910671452045350) (lf 8389615707) (lf 8389615707)) (lf 10939187244)) (node (node (lf 10805813393) (lf 1080973869248577608) (lf 10805813393) (lf 10805813393)) (node (lf 47834326425623) (lf 111055640756232) (lf 47834326425623) (lf 47834326425623)) (lf 17249050865) (lf 927820693310210064))) (node (node (node (lf 4764917767) (lf 900822184887795736) (lf 4764917767) (lf 4764917767)) (node (lf 33539064487979) (lf 1004423672578670604) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 7305757406889440149516) (lf 1876131) (lf 1876131)) (lf 3440961)) (node (node (lf 5570207763) (lf 7600959364060951412764) (lf 5570207763) (lf 5570207763)) (node (lf 113812943986823) (lf 122610311200806) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040714415) (lf 882798990016725028) (lf 16040714415) (lf 16040714415)) (lf 3391869)) (node (node (lf 85837127663780156267462668) (lf 900822184887795766) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1071978770998050958) (lf 122609103339594) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727329235005) (lf 9003001993354556440618) (lf 68727329235005) (lf 68727329235005)) (lf 95662008434734)) (node (node (lf 10847144912193109418018) (lf 8855419053356566134862) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5973401685) (lf 909830483788398600) (lf 5973401685) (lf 5973401685)) (lf 3293449) (lf 79168461438992))) (node (node (node (lf 11476787339) (lf 963883575726948376) (lf 11476787339) (lf 11476787339)) (node (lf 35738222026781) (lf 909832138022010900) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 972854492306014220) (lf 7852564517) (lf 7852564517)) (lf 3195211)) (node (node (lf 10182728842672787832836) (lf 8855419025868775440412) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7047028807) (lf 882810542271004722) (lf 7047028807) (lf 7047028807)) (node (lf 16846332147) (lf 945863679390810148) (lf 16846332147) (lf 16846332147)) (lf 89619861700624)) (node (node (lf 8117414155484147122316) (lf 102262634971194) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 133605361377491) (lf 120959097700444) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980353213) (lf 972880880585080892) (lf 16980353213) (lf 16980353213)) (lf 1080966176089964602)) (node (node (lf 33538124898341) (lf 122610042732607) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564376776) (lf 1098989367538040840) (lf 14564376776) (lf 14564376776)) (lf 3375389) (lf 7600959357463881646096)))) (node (node (node (node (lf 1138821) (lf 85764859985944) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 122609640030216) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 846753699786424332) (lf 68725718605909) (lf 68725718605909)) (lf 3162411)) (node (node (lf 10537246853) (lf 981870486713892892) (lf 10537246853) (lf 10537246853)) (node (lf 1564859) (lf 111063492804644) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 7969840197942238478356) (lf 7181262891) (lf 7181262891)) (lf 3490145)) (node (node (lf 10330573015638421454856) (lf 117653516058668) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1663051) (lf 1099000917242314812) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 972870983906312230) (lf 7986667575) (lf 7986667575)) (lf 89620667007004)) (node (node (lf 8191210140627507527822) (lf 1135026961187029056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51133264076821) (lf 891794094777597960) (lf 51133264076821) (lf 51133264076821)) (node (lf 1958079) (lf 990907373722501202) (lf 1958079) (lf 1958079)) (lf 119857706909780))) (node (node (node (lf 4630618117) (lf 138546786959384) (lf 4630618117) (lf 4630618117)) (node (lf 16443138197) (lf 860285394758287372) (lf 16443138197) (lf 16443138197)) (node (lf 761889) (lf 1098955282677284876) (lf 761889) (lf 761889)) (lf 3359031)) (node (node (lf 7600842263877932630150) (lf 837755298235498524) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11953868501719538221060) (lf 122608163455014) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1957999) (lf 972858890352525332) (lf 1957999) (lf 1957999)) (lf 3277173)) (node (node (lf 14698373275) (lf 131949449314348) (lf 14698373275) (lf 14698373275)) (node (lf 14832722061) (lf 945864786217418822) (lf 14832722061) (lf 14832722061)) (node (lf 8255266875) (lf 7305757423382114566186) (lf 8255266875) (lf 8255266875)) (lf 10939269164)) (node (node (lf 319523) (lf 963880279473832008) (lf 319523) (lf 319523)) (node (lf 12618104419557713690646) (lf 103358119854088) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3195139) (lf 1080943082922508304))) (node (node (node (lf 108861718642823) (lf 5637668888) (lf 108861718642823) (lf 108861718642823)) (node (lf 94905178124558541550600218) (lf 105013292859412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 846753702739410956) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 10134659219) (lf 900805695434719260) (lf 10134659219) (lf 10134659219)) (node (lf 127008023109831) (lf 860285396771553322) (lf 127008023109831) (lf 127008023109831)) (node (lf 8657969257) (lf 93465468026916) (lf 8657969257) (lf 8657969257)) (lf 3383707)) (node (node (lf 121508719730843) (lf 5637668918) (lf 121508719730843) (lf 121508719730843)) (node (lf 925775) (lf 990907379560972370) (lf 925775) (lf 925775)) (node (lf 14020102025498824769596) (lf 7969876248729490063420) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 963865988708352046)) (node (node (lf 25841543503883) (lf 981902372551442516) (lf 25841543503883) (lf 25841543503883)) (node (lf 5973401625) (lf 103361072824328) (lf 5973401625) (lf 5973401625)) (lf 3293453) (lf 79170474704912))) (node (node (node (lf 7453250302387237781643) (lf 117653516222488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723570860061) (lf 1004421474092253204) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 846758097832935444) (lf 16443547845) (lf 16443547845)) (lf 3227987)) (node (node (lf 10537312389) (lf 1134992876326813724) (lf 10537312389) (lf 10537312389)) (node (lf 5973286981) (lf 972882534818578482) (lf 5973286981) (lf 5973286981)) (node (lf 16577880243) (lf 1098986069003108388) (lf 16577880243) (lf 16577880243)) (lf 107212047908880)) (node (node (lf 221207) (lf 1135009369000935482) (lf 221207) (lf 221207)) (node (lf 981902380672499858) (lf 134153237332072) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056879) (lf 7969885260326791331908) (lf 1056879) (lf 1056879)) (lf 113262784528448)) (node (node (lf 1351112876580225060) (lf 105013292728328) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 67626206978131) (lf 990910671452045320) (lf 67626206978131) (lf 67626206978131)) (lf 3522845) (lf 8855337954478412857360)))) (node (node (node (node (lf 1204359) (lf 900805692213133336) (lf 1204359) (lf 1204359)) (node (lf 11289920815357227327522) (lf 122610311200776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6241820701) (lf 945832893064970252) (lf 6241820701) (lf 6241820701)) (lf 3391789)) (node (node (lf 5301739535) (lf 783712101364776988) (lf 5301739535) (lf 5301739535)) (node (lf 11806492703664705601568) (lf 118760074313764) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925291) (lf 7748515297854340235284) (lf 1925291) (lf 1925291)) (lf 3195235)) (node (node (lf 3959644179) (lf 927851479636181036) (lf 3959644179) (lf 3959644179)) (node (lf 12175328513094792527882) (lf 945863686705791044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528440393833) (lf 972880879511109670) (lf 66528440393833) (lf 66528440393833)) (lf 900809546141335580)) (node (node (lf 4362346525) (lf 927851480038883400) (lf 4362346525) (lf 4362346525)) (node (lf 64327672045637) (lf 990873288056143880) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056893) (lf 9003002018643323879512) (lf 1056893) (lf 1056893)) (lf 1080983768276009050))) (node (node (node (lf 10000375941) (lf 95663149137944) (lf 10000375941) (lf 10000375941)) (node (lf 16443220117) (lf 1004410478438940684) (lf 16443220117) (lf 16443220117)) (node (lf 876647) (lf 7969759128750899150860) (lf 876647) (lf 876647)) (lf 3391803)) (node (node (lf 10035172900632860393480) (lf 9297996768450533867548) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 15369576645) (lf 122608834625574) (lf 15369576645) (lf 15369576645)) (node (lf 7449731119) (lf 1098959680724336660) (lf 7449731119) (lf 7449731119)) (lf 3375481)) (node (node (lf 51129505521677) (lf 1135002771931004974) (lf 51129505521677) (lf 51129505521677)) (node (lf 1613965) (lf 1099000917913403462) (lf 1613965) (lf 1613965)) (node (lf 16980599003) (lf 8117414162626811232298) (lf 16980599003) (lf 16980599003)) (lf 10939433004)) (node (node (lf 1466531) (lf 1080973869785677896) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 972870983906312200) (lf 135804250415303) (lf 135804250415303)) (lf 3285391) (lf 702640711002193936))) (node (node (node (lf 1138699) (lf 138546787123224) (lf 1138699) (lf 1138699)) (node (lf 138001260109995) (lf 860280997248581652) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 891789699013197836) (lf 1990851) (lf 1990851)) (lf 3293509)) (node (node (lf 12013723795) (lf 8043708243428550230044) (lf 12013723795) (lf 12013723795)) (node (lf 7896134315035445444742) (lf 1004410480452206634) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990771) (lf 1098976173398310948) (lf 1990771) (lf 1990771)) (lf 89620667195420)) (node (node (lf 103914386137229) (lf 963880277192015926) (lf 103914386137229) (lf 103914386137229)) (node (lf 598033) (lf 1098993770618060882) (lf 598033) (lf 598033)) (node (lf 139105067049149) (lf 8117459208518689669180) (lf 139105067049149) (lf 139105067049149)) (lf 109964249595958)) (node (node (lf 90068884532267570048622626) (lf 1080983764853276756) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5973385241) (lf 107759119400968) (lf 5973385241) (lf 5973385241)) (lf 3178773) (lf 783705505637187600))) (node (node (node (lf 24740957921293) (lf 138546787287064) (lf 24740957921293) (lf 24740957921293)) (node (lf 68723570745373) (lf 122605479460884) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 990873288056274964) (lf 7047274567) (lf 7047274567)) (lf 3359063)) (node (node (lf 3691192343) (lf 102258474139692) (lf 3691192343) (lf 3691192343)) (node (lf 48933166948361) (lf 122607492726834) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224480056519836713138) (lf 972888576092618788) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1134996725959720976)) (node (node (lf 1319063) (lf 963880277192015936) (lf 1319063) (lf 1319063)) (node (lf 51133264076883) (lf 76968364179464) (lf 51133264076883) (lf 51133264076883)) (node (lf 2105595) (lf 9002956971651933814852) (lf 2105595) (lf 2105595)) (lf 131952334995520)) (node (node (lf 25841409253391) (lf 12818104328) (lf 25841409253391) (lf 25841409253391)) (node (lf 12765696388745191374874) (lf 666609713080860684) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3490079) (lf 7896134284241535614992))))) (node (node (node (node (node (lf 90117) (lf 963849490866536464) (lf 90117) (lf 90117)) (node (lf 11745452175) (lf 122608163454984) (lf 11745452175) (lf 11745452175)) (node (lf 9224371956933029675162) (lf 7231790286609372577804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260709)) (node (node (lf 9887652997286160605194) (lf 85765531205660) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16980091037) (lf 105014769303588) (lf 16980091037) (lf 16980091037)) (node (lf 135255904018630) (lf 1098959680723795988) (lf 135255904018630) (lf 135255904018630)) (lf 3440987)) (node (node (lf 14429642899) (lf 102260219002924) (lf 14429642899) (lf 14429642899)) (node (lf 119310502125765) (lf 972882535489667132) (lf 119310502125765) (lf 119310502125765)) (node (lf 13724918087124272316500) (lf 118754235842596) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 10939269144)) (node (node (lf 1269903) (lf 1080977167783411776) (lf 1269903) (lf 1269903)) (node (lf 64327672045651) (lf 972854491231649800) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056439) (lf 1098986069003403332) (lf 2056439) (lf 2056439)) (lf 109962102505544))) (node (node (node (lf 1089541) (lf 102258474057752) (lf 1089541) (lf 1089541)) (node (lf 133603213598867) (lf 860268902083624972) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353181) (lf 765688905285812236) (lf 16980353181) (lf 16980353181)) (lf 3506479)) (node (node (lf 9731956871) (lf 783712105122873372) (lf 9731956871) (lf 9731956871)) (node (lf 614467) (lf 14966128676) (lf 614467) (lf 614467)) (node (lf 1974507) (lf 8117459186528457113620) (lf 1974507) (lf 1974507)) (lf 3211625)) (node (node (lf 10537361547) (lf 1080977167783411756) (lf 10537361547) (lf 10537361547)) (node (lf 15772377291) (lf 1004423676336767044) (lf 15772377291) (lf 15772377291)) (node (lf 13872528070710259417176) (lf 972885277557686310) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 1134996726765027356)) (node (node (lf 4362346513) (lf 9298086864632337252424) (lf 4362346513) (lf 4362346513)) (node (lf 48934106587207) (lf 103358119837704) (lf 48934106587207) (lf 48934106587207)) (lf 1056881) (lf 79167790186512))) (node (node (node (lf 2617319431) (lf 119852807667736) (lf 2617319431) (lf 2617319431)) (node (lf 11437512784544503578646) (lf 972882532268441612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892581) (lf 7969795157547918180364) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 1543675923) (lf 1080949679992602652) (lf 1543675923) (lf 1543675923)) (node (lf 98531217821732469624815622) (lf 118760074313766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943791) (lf 120952453382180) (lf 16040943791) (lf 16040943791)) (lf 3187075)) (node (node (lf 85835946946058649289785356) (lf 1080959575597416494) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5302181903) (lf 990902981514461258) (lf 5302181903) (lf 5302181903)) (node (lf 16846250171) (lf 972870984980430890) (lf 16846250171) (lf 16846250171)) (lf 138549404860460)) (node (node (lf 10773348923200854310916) (lf 1080977167783460942) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9076798002144061472918) (lf 1098976173398310920) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211529) (lf 8043483056850111528976))) (node (node (node (lf 2885902347) (lf 109959216431128) (lf 2885902347) (lf 2885902347)) (node (lf 9224227823600260169882) (lf 882810540257738772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 8117513225325939146764) (lf 7047258181) (lf 7047258181)) (lf 3293511)) (node (node (lf 7748434236364146507923) (lf 85769960718364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4899528773) (lf 105014769811498) (lf 4899528773) (lf 4899528773)) (node (lf 8255332403) (lf 990895278289027108) (lf 8255332403) (lf 8255332403)) (lf 138549404860483)) (node (node (lf 8117288054694580748428) (lf 927843783054721082) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102158438020456222141603906) (lf 122610042863704) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549853) (lf 7969939299124273365052) (lf 16980549853) (lf 16980549853)) (lf 927843788759089210)) (node (node (lf 1053937981793255562) (lf 981902374564741206) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14564376776) (lf 1098987168514752520) (lf 14564376776) (lf 14564376776)) (lf 3490073) (lf 79170474868752)))) (node (node (node (node (lf 155655) (lf 9298140877041540218896) (lf 155655) (lf 155655)) (node (lf 1974447) (lf 111063492804616) (lf 1974447) (lf 1974447)) (node (lf 6241869909) (lf 666609717644263436) (lf 6241869909) (lf 6241869909)) (lf 3211559)) (node (node (lf 10537246859) (lf 927827290380140572) (lf 10537246859) (lf 10537246859)) (node (lf 516155) (lf 122608163455012) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 7231970434992514236436) (lf 1925227) (lf 1925227)) (lf 3375457)) (node (node (lf 18143619751945) (lf 109955995140140) (lf 18143619751945) (lf 18143619751945)) (node (lf 118760746303684) (lf 105015977771068) (lf 118760746303684) (lf 118760746303684)) (node (lf 138554908754148) (lf 134148204068900) (lf 138554908754148) (lf 138554908754148)) (lf 119857706909720)) (node (node (lf 1564823) (lf 131948912214080) (lf 1564823) (lf 1564823)) (node (lf 64327135158293) (lf 801722100888010760) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023663) (lf 1098987168515031110) (lf 2023663) (lf 2023663)) (lf 981897979403911246))) (node (node (node (lf 4630585349) (lf 5637505048) (lf 4630585349) (lf 4630585349)) (node (lf 2007219) (lf 105012756004876) (lf 2007219) (lf 2007219)) (node (lf 1827023) (lf 909804095509151756) (lf 1827023) (lf 1827023)) (lf 3277107)) (node (node (lf 11745222791) (lf 837755296893321244) (lf 11745222791) (lf 11745222791)) (node (lf 1663171) (lf 105015306240038) (lf 1663171) (lf 1663171)) (node (lf 2072817) (lf 945837292588253204) (lf 2072817) (lf 2072817)) (lf 3457393)) (node (node (lf 14698111123) (lf 8053751852) (lf 14698111123) (lf 14698111123)) (node (lf 1663173) (lf 1099000917779185732) (lf 1663173) (lf 1663173)) (node (lf 8389615675) (lf 6936777505910978658346) (lf 8389615675) (lf 8389615675)) (lf 4496736300)) (node (node (lf 10805805200) (lf 109959216529480) (lf 10805805200) (lf 10805805200)) (node (lf 12618104419557713788998) (lf 118753161674760) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 17249042672) (lf 79170474541072))) (node (node (node (lf 4765048839) (lf 102262634922008) (lf 4765048839) (lf 4765048839)) (node (lf 32439015923739) (lf 105012756545548) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 7748479264659274694668) (lf 1925351) (lf 1925351)) (lf 3473729)) (node (node (lf 3422740499) (lf 900805693018800156) (lf 3422740499) (lf 3422740499)) (node (lf 127008023060679) (lf 12818645030) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855513644349823500462) (lf 945849385739436068) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 1080966172666970166) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1071978770998018190) (lf 1099000918181838922) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 14020102025499227619388) (lf 7969840214434912895026) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 900815593925050414)) (node (node (lf 10847144907794593103878) (lf 9298140911126400680014) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48934106603545) (lf 945859281344233480) (lf 48934106603545) (lf 48934106603545)) (lf 3326217) (lf 79169132527632))) (node (node (node (lf 11476885643) (lf 1080977167783411736) (lf 11476885643) (lf 11476885643)) (node (lf 68723839311931) (lf 1004413777510744084) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 9002983962463372509196) (lf 6778560549) (lf 6778560549)) (lf 3244363)) (node (node (lf 10182981044251920580612) (lf 9298140883638609985564) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4899528713) (lf 1004410480989077554) (lf 4899528713) (lf 4899528713)) (node (lf 16443662547) (lf 972885277557686308) (lf 16443662547) (lf 16443662547)) (lf 783715955024183312)) (node (node (lf 8117414157133615890572) (lf 1135009369000771642) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410953375891) (lf 122610311299164) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445872513900345000124) (lf 9002983988851651575868) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1135009371618508858)) (node (node (lf 24741897609229) (lf 14966128703) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777864) (lf 990907372917112840) (lf 1777864) (lf 1777864)) (lf 3391773) (lf 900799095949033488)))) (node (node (node (node (lf 1204357) (lf 783712100156669976) (lf 1204357) (lf 1204357)) (node (lf 32439284424723) (lf 118760074313736) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398294557) (lf 882782497342259212) (lf 51133398294557) (lf 51133398294557)) (lf 3244331)) (node (node (lf 702640716170477700) (lf 1080949679992438812) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1564847) (lf 122609103093796) (lf 1564847) (lf 1564847)) (node (lf 1958123) (lf 8117414150532183326740) (lf 1958123) (lf 1958123)) (lf 3514795)) (node (node (lf 1269787) (lf 131948912050220) (lf 1269787) (lf 1269787)) (node (lf 58829979639883) (lf 1004411581708681284) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880279) (lf 1098976173398310950) (lf 16577880279) (lf 16577880279)) (lf 783715955829489692)) (node (node (lf 1318945) (lf 131949449314368) (lf 1318945) (lf 1318945)) (node (lf 64327403610181) (lf 909808493555515400) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445859000902036996286) (lf 9003002015344788996178) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 131952334995540))) (node (node (node (lf 2483200005) (lf 95661135872024) (lf 2483200005) (lf 2483200005)) (node (lf 1548437) (lf 1004400582834143244) (lf 1548437) (lf 1548437)) (node (lf 1585337443753328672) (lf 6936741460621285212172) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3424567)) (node (node (lf 1187857) (lf 7896044218846057807900) (lf 1187857) (lf 1187857)) (node (lf 11953940559313576148996) (lf 107764957872166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584210991) (lf 9002983966861419020308) (lf 7584210991) (lf 7584210991)) (lf 3309941)) (node (node (lf 1286173) (lf 138546787581996) (lf 1286173) (lf 1286173)) (node (lf 1663117) (lf 1004418178912763974) (lf 1663117) (lf 1663117)) (node (lf 8255135803) (lf 7453331375972059414570) (lf 8255135803) (lf 8255135803)) (lf 4496818220)) (node (node (lf 352291) (lf 9298122893429356281928) (lf 352291) (lf 352291)) (node (lf 119311441748167) (lf 846770192460890120) (lf 119311441748167) (lf 119311441748167)) (lf 3219847) (lf 1134986279256260624))) (node (node (node (lf 13745036271623) (lf 119852807749656) (lf 13745036271623) (lf 13745036271623)) (node (lf 103916399648939) (lf 122605478903828) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 9002857861673805905932) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 10403094675) (lf 9298059818845317169180) (lf 10403094675) (lf 10403094675)) (node (lf 118211393151111) (lf 860290894329774122) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657395039200723048) (lf 1098971775351734308) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3441023)) (node (node (lf 88521223348365) (lf 131948912050230) (lf 88521223348365) (lf 88521223348365)) (node (lf 647185) (lf 1004423677276291154) (lf 647185) (lf 647185)) (node (lf 16980599029) (lf 8117450201319434911804) (lf 16980599029) (lf 16980599029)) (lf 1080959579020197934)) (node (node (lf 58827026571307) (lf 1080981565829988436) (lf 58827026571307) (lf 58827026571307)) (node (lf 66526426882073) (lf 1098981670956531720) (lf 66526426882073) (lf 66526426882073)) (lf 3326221) (lf 1080943082922672144))) (node (node (node (lf 1155085) (lf 119852807913496) (lf 1155085) (lf 1155085)) (node (lf 35738221912093) (lf 990896931314827284) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892455) (lf 882786895388770324) (lf 1892455) (lf 1892455)) (lf 3277139)) (node (node (lf 85771907383428) (lf 95661135872044) (lf 85771907383428) (lf 85771907383428)) (node (lf 7047028805) (lf 990896933328093234) (lf 7047028805) (lf 7047028805)) (node (lf 16846315731) (lf 909835981346619428) (lf 16846315731) (lf 16846315731)) (lf 927831143100301328)) (node (node (lf 221199) (lf 9298239979323086733370) (lf 221199) (lf 221199)) (node (lf 1089988771729391762) (lf 134155384815720) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1007735) (lf 7969939303522319876164) (lf 1007735) (lf 1007735)) (lf 10939433024)) (node (node (lf 1351112876580225036) (lf 122605478772744) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51133398278171) (lf 118754235842568) (lf 51133398278171) (lf 51133398278171)) (lf 3359007) (lf 900799098364952592)))) (node (node (node (node (lf 1204363) (lf 85767544340504) (lf 1204363) (lf 1204363)) (node (lf 11289920813158002606098) (lf 12818645000) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8389369885) (lf 972854491231846412) (lf 8389369885) (lf 8389369885)) (lf 3457325)) (node (node (lf 3154239499) (lf 7379481341585722294300) (lf 3154239499) (lf 3154239499)) (node (lf 11806492703664705601568) (lf 122610042732580) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943787) (lf 7969876226739257507860) (lf 16040943787) (lf 16040943787)) (lf 3228003)) (node (node (lf 3959644171) (lf 109956800512044) (lf 3959644171) (lf 3959644171)) (node (lf 12175328519691862294538) (lf 1004418178778546244) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926621122665) (lf 990895278289027110) (lf 70926621122665) (lf 70926621122665)) (lf 927831143905607708)) (node (node (lf 270365) (lf 7896134315027861192776) (lf 270365) (lf 270365)) (node (lf 51132995510293) (lf 81370839941128) (lf 51132995510293) (lf 51132995510293)) (node (lf 8658067521) (lf 1098997064119681112) (lf 8658067521) (lf 8658067521)) (lf 119857707155546))) (node (node (node (lf 13221601413) (lf 95665565057048) (lf 13221601413) (lf 13221601413)) (node (lf 134153036513428) (lf 909832137485139980) (lf 134153036513428) (lf 134153036513428)) (node (lf 942183) (lf 8117333081340843999244) (lf 942183) (lf 942183)) (lf 3473723)) (node (node (lf 9731956877) (lf 900805692213428252) (lf 9731956877) (lf 9731956877)) (node (lf 13490495621) (lf 111063492804646) (lf 13490495621) (lf 13490495621)) (node (lf 16175194347) (lf 93461307244580) (lf 16175194347) (lf 16175194347)) (lf 3424633)) (node (node (lf 33537050976269) (lf 900815588623450158) (lf 33537050976269) (lf 33537050976269)) (node (lf 1810573) (lf 945866985240674378) (lf 1810573) (lf 1810573)) (node (lf 16980598971) (lf 846770195413827626) (lf 16980598971) (lf 16980598971)) (lf 119857706909740)) (node (node (lf 1315075282931302404) (lf 9298239987019668127816) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 119311441649815) (lf 990885382684229640) (lf 119311441649815) (lf 119311441649815)) (lf 3293443) (lf 7379400270195359711248))) (node (node (node (lf 2885787659) (lf 109956800512024) (lf 2885787659) (lf 2885787659)) (node (lf 7010609527555859234970) (lf 860285395295158292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 9002902897670079692812) (lf 1990819) (lf 1990819)) (lf 3342661)) (node (node (lf 14161207443) (lf 8855364982673246896156) (lf 14161207443) (lf 14161207443)) (node (lf 8486430125394151096454) (lf 945860936517435434) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255348851) (lf 882808885621522468) (lf 8255348851) (lf 8255348851)) (lf 10939293740)) (node (node (lf 121506572181645) (lf 117653516222518) (lf 121506572181645) (lf 121506572181645)) (node (lf 925713) (lf 1099000918718709842) (lf 925713) (lf 925713)) (node (lf 17249050869) (lf 891816087292264508) (lf 17249050869) (lf 17249050869)) (lf 117658683621430)) (node (node (lf 90068884532266470469812234) (lf 119854821228628) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 66526426865689) (lf 1098986069003108360) (lf 66526426865689) (lf 66526426865689)) (lf 3277077) (lf 79170474786832))) (node (node (node (lf 24740957888517) (lf 1080981565829988376) (lf 24740957888517) (lf 24740957888517)) (node (lf 11658900734477227884572) (lf 1098983322371915796) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047274535) (lf 1098959680723779604) (lf 7047274535) (lf 7047274535)) (lf 3424599)) (node (node (lf 5838675991) (lf 4295409708) (lf 5838675991) (lf 5838675991)) (node (lf 57729259970569) (lf 1098983324385181746) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007157) (lf 972892974139195428) (lf 2007157) (lf 2007157)) (lf 10939105304)) (node (node (lf 1319055) (lf 1080973869248479296) (lf 1319055) (lf 1319055)) (node (lf 48933972369477) (lf 765688905285599240) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105591) (lf 8117540277710028996676) (lf 2105591) (lf 2105591)) (lf 131954482479168)) (node (node (lf 61026049810471) (lf 14965587976) (lf 61026049810471) (lf 61026049810471)) (node (lf 12765696388745191309338) (lf 666609713215078412) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3522847) (lf 8043708236831480463376))))) (node (node (node (node (node (lf 155653) (lf 981863889644453904) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 107764957872136) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029609626) (lf 7748299120674179547148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309861)) (node (node (lf 9887652997285959254020) (lf 837755296490553372) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 138551150198940) (lf 122606955348004) (lf 138551150198940) (lf 138551150198940)) (node (lf 66528037642313) (lf 6936741465019331723284) (lf 66528037642313) (lf 66528037642313)) (lf 3490139)) (node (node (lf 14429642887) (lf 1080966172666970156) (lf 14429642887) (lf 14429642887)) (node (lf 118760746303684) (lf 1004421476776607804) (lf 118760746303684) (lf 118760746303684)) (node (lf 13724936101522781798484) (lf 1098997064119549988) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 109962102112280)) (node (node (lf 1564827) (lf 1135020364117164096) (lf 1564827) (lf 1564827)) (node (lf 51132995624981) (lf 990868890009567240) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056431) (lf 8117513257211776352326) (lf 2056431) (lf 2056431)) (lf 109964249989192))) (node (node (node (lf 872488965) (lf 4295327768) (lf 872488965) (lf 872488965)) (node (lf 1089973376418857106) (lf 1004384090159480844) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138553297944732) (lf 846753699786440716) (lf 138553297944732) (lf 138553297944732)) (lf 3162419)) (node (node (lf 13892722831) (lf 85767544553500) (lf 13892722831) (lf 13892722831)) (node (lf 680003) (lf 134153237332004) (lf 680003) (lf 680003)) (node (lf 2072811) (lf 7969903248337021779988) (lf 2072811) (lf 2072811)) (lf 3309929)) (node (node (lf 12550643867) (lf 117653516222508) (lf 12550643867) (lf 12550643867)) (node (lf 14698504331) (lf 107764958167108) (lf 14698504331) (lf 14698504331)) (node (lf 13872528070710125199448) (lf 1098986069003108390) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 95668450738220)) (node (node (lf 270353) (lf 963880277192114248) (lf 270353) (lf 270353)) (node (lf 48934106587159) (lf 107756703219720) (lf 48934106587159) (lf 48934106587159)) (lf 8657969217) (lf 79169132363792))) (node (node (node (lf 4764803079) (lf 131948911968280) (lf 4764803079) (lf 4764803079)) (node (lf 11437512784544503480342) (lf 1004421473555382284) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1925349) (lf 9002812825677532119052) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 1812111379) (lf 85769960554524) (lf 1812111379) (lf 1812111379)) (node (lf 118211393167559) (lf 122610042732582) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911055) (lf 6979633188) (lf 16040911055) (lf 16040911055)) (lf 3219847)) (node (node (lf 85837127663781805736280084) (lf 95665565368366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1071978770998051014) (lf 1004423676739420234) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846119099) (lf 9002983978956046925866) (lf 16846119099) (lf 16846119099)) (lf 837765199141748782)) (node (node (lf 30239724199943) (lf 113257751412814) (lf 30239724199943) (lf 30239724199943)) (node (lf 9076798001593970114710) (lf 882808885621522440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227913) (lf 8855139796094808195088))) (node (node (node (lf 5033517067) (lf 1135017065582231576) (lf 5033517067) (lf 5033517067)) (node (lf 1548349) (lf 1004410478975811604) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 9002956940865608237068) (lf 7047258149) (lf 7047258149)) (lf 3342663)) (node (node (lf 1220629) (lf 1134992876326518812) (lf 1220629) (lf 1220629)) (node (lf 57729259987013) (lf 1098983323848310826) (lf 57729259987013) (lf 57729259987013)) (node (lf 7718199347) (lf 103361072824356) (lf 7718199347) (lf 7718199347)) (lf 89619861536784)) (node (node (lf 8117414157133615939732) (lf 102260219052090) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 102158438002440724053245970) (lf 1098997069152944216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549821) (lf 9002956967253887303740) (lf 16980549821) (lf 16980549821)) (lf 102265520816186)) (node (node (lf 1053944578863022218) (lf 122605479125012) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1777878) (lf 972888576092618760) (lf 1777878) (lf 1777878)) (lf 3522841) (lf 1080943082922835984)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080943083460100112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1974417) (lf 122609103093768) (lf 1974417) (lf 1974417)) (node (lf 8389369947) (lf 9002677717688710758412) (lf 8389369947) (lf 8389369947)) (lf 3227943)) (node (node (lf 9731940485) (lf 85767544471580) (lf 9731940485) (lf 9731940485)) (node (lf 516151) (lf 107764957872164) (lf 516151) (lf 516151)) (node (lf 7449960523) (lf 7305757411287486660628) (lf 7449960523) (lf 7449960523)) (lf 3408225)) (node (node (lf 48929945329673) (lf 113254932676652) (lf 48929945329673) (lf 48929945329673)) (node (lf 14497161414) (lf 122608163815484) (lf 14497161414) (lf 14497161414)) (node (lf 8121147479) (lf 846770192460890150) (lf 8121147479) (lf 8121147479)) (lf 13087211544)) (node (node (lf 1564815) (lf 8053751872) (lf 1564815) (lf 1564815)) (node (lf 51133264076869) (lf 846758097832804360) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023615) (lf 8117540285406610391122) (lf 2023615) (lf 2023615)) (lf 1080977171206242382))) (node (node (node (lf 1409392645) (lf 131948911886360) (lf 1409392645) (lf 1409392645)) (node (lf 12685041813) (lf 122604942049292) (lf 12685041813) (lf 12685041813)) (node (lf 761945) (lf 972854491231862796) (lf 761945) (lf 761945)) (lf 3309875)) (node (node (lf 13892706439) (lf 7379535384781250838556) (lf 13892706439) (lf 13892706439)) (node (lf 1728707) (lf 122607492284454) (lf 1728707) (lf 1728707)) (node (lf 2072805) (lf 9002956945263654748180) (lf 2072805) (lf 2072805)) (lf 3482023)) (node (node (lf 12550627467) (lf 138546787287084) (lf 12550627467) (lf 12550627467)) (node (lf 13624713357) (lf 909835989198389318) (lf 13624713357) (lf 13624713357)) (node (lf 8255332411) (lf 9002812842170206535722) (lf 8255332411) (lf 8255332411)) (lf 102265520603180)) (node (node (lf 1335331) (lf 1135017065582329928) (lf 1335331) (lf 1335331)) (node (lf 12617969311018801217558) (lf 120952453365768) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3162371) (lf 963849490866044944))) (node (node (node (lf 13355835527) (lf 109955995140120) (lf 13355835527) (lf 13355835527)) (node (lf 67623924949035) (lf 122604942589964) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 7969840193544191967244) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 3422773267) (lf 8043681221830785957916) (lf 3422773267) (lf 3422773267)) (node (lf 118210990497927) (lf 134153237332006) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974385) (lf 972870983906312228) (lf 1974385) (lf 1974385)) (lf 3539325)) (node (node (lf 86322065875085) (lf 109955995140150) (lf 86322065875085) (lf 86322065875085)) (node (lf 647241) (lf 972892981051457618) (lf 647241) (lf 647241)) (node (lf 114852675792889672658288700) (lf 9002857882564526833714) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 927837191689322542)) (node (node (lf 10847144912192639614982) (lf 1080977168320561230) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5973401673) (lf 972880879511109640) (lf 5973401673) (lf 5973401673)) (lf 3244301) (lf 900799095143497744))) (node (node (node (lf 13624369291) (lf 113257751363608) (lf 13624369291) (lf 13624369291)) (node (lf 33539064438813) (lf 1004418175557320724) (lf 33539064438813) (lf 33539064438813)) (node (lf 2007269) (lf 9003001976861882023948) (lf 2007269) (lf 2007269)) (lf 3342667)) (node (node (lf 10182981046450943836164) (lf 1080949680529866780) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57730333745223) (lf 909832140035276850) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443662515) (lf 990899676335603748) (lf 16443662515) (lf 16443662515)) (lf 837759150552727568)) (node (node (lf 270363) (lf 927843783457488954) (lf 270363) (lf 270363)) (node (lf 133605092909203) (lf 1098999268176199772) (lf 133605092909203) (lf 133605092909203)) (node (lf 1056891) (lf 990895279094595644) (lf 1056891) (lf 1056891)) (lf 109962102112320)) (node (node (lf 33538124898317) (lf 105012755791880) (lf 33538124898317) (lf 33538124898317)) (node (lf 1794139) (lf 115455700910088) (lf 1794139) (lf 1794139)) (lf 3473693) (lf 7896107262643771342864)))) (node (node (node (node (lf 1335429) (lf 837755296490422296) (lf 1335429) (lf 1335429)) (node (lf 63225878470707) (lf 122610042732552) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725718605853) (lf 891789696731217932) (lf 68725718605853) (lf 68725718605853)) (lf 3309867)) (node (node (lf 1140973575) (lf 85769960390684) (lf 1140973575) (lf 1140973575)) (node (lf 1441187619047702560) (lf 115461539381284) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 2056427) (lf 846758100785922068) (lf 2056427) (lf 2056427)) (lf 3539297)) (node (node (lf 3959660571) (lf 8053588012) (lf 3959660571) (lf 3959660571)) (node (lf 58829174300683) (lf 909834889686761540) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577781975) (lf 882808885621522470) (lf 16577781975) (lf 16577781975)) (lf 837759151358033948)) (node (node (lf 2214830105) (lf 1135039055815114816) (lf 2214830105) (lf 2214830105)) (node (lf 48933972254741) (lf 945837291111350280) (lf 48933972254741) (lf 48933972254741)) (node (lf 8658067577) (lf 1098993765584797778) (lf 8658067577) (lf 8658067577)) (lf 13087211604))) (node (node (node (lf 4630683653) (lf 95661806960664) (lf 4630683653) (lf 4630683653)) (node (lf 2007229) (lf 860290892316508172) (lf 2007229) (lf 2007229)) (node (lf 843877) (lf 7231889365801174908940) (lf 843877) (lf 843877)) (lf 3506487)) (node (node (lf 18143082815497) (lf 8855274910680699322396) (lf 18143082815497) (lf 18143082815497)) (node (lf 97926681115941660810297348) (lf 122608700391462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960495) (lf 990873288862040084) (lf 7449960495) (lf 7449960495)) (lf 3342709)) (node (node (lf 33537051025429) (lf 95663149285422) (lf 33537051025429) (lf 33537051025429)) (node (lf 1810629) (lf 1004423676470984774) (lf 1810629) (lf 1810629)) (node (lf 16980599027) (lf 7748479281151949111338) (lf 16980599027) (lf 16980599027)) (lf 109962102112300)) (node (node (lf 417827) (lf 8855419050058031251528) (lf 417827) (lf 417827)) (node (lf 135804250415315) (lf 882798990016725000) (lf 135804250415315) (lf 135804250415315)) (lf 3227907) (lf 702640709660016656))) (node (node (node (lf 9740205138888510980100) (lf 131948912050200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103916399583387) (lf 105013292875796) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 7748515293456293724172) (lf 1925315) (lf 1925315)) (lf 3195205)) (node (node (lf 12013707411) (lf 927827290783072284) (lf 12013707411) (lf 12013707411)) (node (lf 127007486173319) (lf 1004406082405629994) (lf 127007486173319) (lf 127007486173319)) (node (lf 1974511) (lf 846774590507466788) (lf 1974511) (lf 1974511)) (lf 3506559)) (node (node (lf 121506840682645) (lf 8053588022) (lf 121506840682645) (lf 121506840682645)) (node (lf 7583948817) (lf 115461539561554) (lf 7583948817) (lf 7583948817)) (node (lf 16980599005) (lf 882808888037507132) (lf 16980599005) (lf 16980599005)) (lf 1135002774548742190)) (node (node (lf 32438613270539) (lf 117655797940308) (lf 32438613270539) (lf 32438613270539)) (node (lf 5973385289) (lf 945863679390810120) (lf 5973385289) (lf 5973385289)) (lf 3457297) (lf 79172890624016))) (node (node (node (lf 24740957888523) (lf 131948912214040) (lf 24740957888523) (lf 24740957888523)) (node (lf 68723839311917) (lf 1004423673115541524) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449944167) (lf 945837291111481364) (lf 7449944167) (lf 7449944167)) (lf 3293523)) (node (node (lf 1677910035) (lf 837765192095219756) (lf 1677910035) (lf 1677910035)) (node (lf 4899512329) (lf 1004423675128807474) (lf 4899512329) (lf 4899512329)) (node (lf 16846315699) (lf 990900775847247908) (lf 16846315699) (lf 16846315699)) (lf 981874338628845584)) (node (node (lf 10551816850932691550222) (lf 927851479636181056) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1089990970752647314) (lf 666609712007053320) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1007727) (lf 8117513256112264724548) (lf 1007727) (lf 1007727)) (lf 117658683621440)) (node (node (lf 1351112876580175884) (lf 12818087944) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 67626206978123) (lf 1098999263142838280) (lf 67626206978123) (lf 67626206978123)) (lf 3408159) (lf 9298059812248247402512)))) (node (node (node (node (lf 1335435) (lf 981870486713761816) (lf 1335435) (lf 1335435)) (node (lf 11289920815357025861650) (lf 14966128648) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718556701) (lf 990868890009763852) (lf 68725718556701) (lf 68725718556701)) (lf 3359023)) (node (node (lf 3154239495) (lf 783712102706954268) (lf 3154239495) (lf 3154239495)) (node (lf 1441222253865320480) (lf 120959097602084) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16846250155) (lf 8117450179329202356244) (lf 16846250155) (lf 16846250155)) (lf 3309923)) (node (node (lf 6107389979) (lf 1080973869248479276) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233317385788735498) (lf 972885277557686335) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528306077785) (lf 103361072824358) (lf 66528306077785) (lf 66528306077785)) (lf 89620667334684)) (node (node (lf 2214797329) (lf 8043708267617806041160) (lf 2214797329) (lf 2214797329)) (node (lf 64327672045589) (lf 1098959680723648520) (lf 64327672045589) (lf 64327672045589)) (lf 8658034801) (lf 1135026963804553306))) (node (node (node (lf 13221666949) (lf 102258474139672) (lf 13221666949) (lf 13221666949)) (node (lf 30239992635415) (lf 1004413776973873164) (lf 30239992635415) (lf 30239992635415)) (node (lf 942187) (lf 765688909446594572) (lf 942187) (lf 942187)) (lf 3506491)) (node (node (lf 10805715085) (lf 927827290380304412) (lf 10805715085) (lf 10805715085)) (node (lf 1026930679425286276) (lf 122609103093798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194343) (lf 103358119854116) (lf 16175194343) (lf 16175194343)) (lf 3449251)) (node (node (lf 51129237020685) (lf 927837186387722286) (lf 51129237020685) (lf 51129237020685)) (node (lf 120959836651660) (lf 1004418179181199434) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846315739) (lf 9002857878166480322602) (lf 16846315739) (lf 16846315739)) (lf 131952334995500)) (node (node (lf 1315106069726666786) (lf 1135017065582624840) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 135804116164807) (lf 1098971775351734280) (lf 135804116164807) (lf 135804116164807)) (lf 3318163) (lf 7600761199080276983824))) (node (node (node (lf 5033271307) (lf 963880277192015896) (lf 5033271307) (lf 5033271307)) (node (lf 9224227824150620029098) (lf 1004400583371014164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 7969903243938975268876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162439)) (node (node (lf 12013756563) (lf 963856087936303132) (lf 12013756563) (lf 12013756563)) (node (lf 8486466154191170060422) (lf 972882534281707562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852679251) (lf 891816085010481188) (lf 7852679251) (lf 7852679251)) (lf 102265520676922)) (node (node (lf 121508719730837) (lf 119852807913526) (lf 121508719730837) (lf 121508719730837)) (node (lf 1728595) (lf 990910678095855704) (lf 1728595) (lf 1728595)) (node (lf 17249050845) (lf 9002902924058358759484) (lf 17249050845) (lf 17249050845)) (lf 138549404860470)) (node (node (lf 102816082649227) (lf 1135026961187029076) (lf 102816082649227) (lf 102816082649227)) (node (lf 8120901705) (lf 945864778902454280) (lf 8120901705) (lf 8120901705)) (lf 3293461) (lf 837748699823554576))) (node (node (node (lf 80999653353768227677749252) (lf 117655797940248) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685107357) (lf 1099000914557960212) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 846758097832951828) (lf 6912794663) (lf 6912794663)) (lf 3490135)) (node (node (lf 3691175955) (lf 102258876825644) (lf 3691175955) (lf 3691175955)) (node (lf 7047159881) (lf 882810542942093372) (lf 7047159881) (lf 7047159881)) (node (lf 66528306159701) (lf 990907372917112868) (lf 66528306159701) (lf 66528306159701)) (lf 4496654360)) (node (node (lf 1564833) (lf 109959216431168) (lf 1564833) (lf 1564833)) (node (lf 64327403610195) (lf 846753699786227720) (lf 64327403610195) (lf 64327403610195)) (node (lf 2105583) (lf 972885278631592004) (lf 2105583) (lf 2105583)) (lf 138549404860480)) (node (node (lf 11142328850567594852390) (lf 105014769303560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510733439179) (lf 6272559594774731063308) (lf 121510733439179) (lf 121510733439179)) (lf 3178789) (lf 8855364976076177129488))))) (node (node (node (node (node (lf 286725) (lf 1080943082922999824) (lf 286725) (lf 286725)) (node (lf 1071961176664260750) (lf 122608700391432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 7969660049559096819724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326245)) (node (node (lf 9887652997286160605188) (lf 85766202294300) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1564735) (lf 105015306240036) (lf 1564735) (lf 1564735)) (node (lf 13282160193960349040712) (lf 7969795161945964691476) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539291)) (node (node (lf 117657878806662) (lf 102262634922028) (lf 117657878806662) (lf 117657878806662)) (node (lf 118760746303684) (lf 990896933999181884) (lf 118760746303684) (lf 118760746303684)) (node (lf 16980549875) (lf 120953259130916) (lf 16980549875) (lf 16980549875)) (lf 109964249595928)) (node (node (lf 1826971) (lf 117653516222528) (lf 1826971) (lf 1826971)) (node (lf 64327135158341) (lf 81366276538376) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056415) (lf 945864780378947654) (lf 2056415) (lf 2056415)) (lf 1135017068199903304))) (node (node (node (lf 1409359877) (lf 109955994976280) (lf 1409359877) (lf 1409359877)) (node (lf 1548467) (lf 105012755988492) (lf 1548467) (lf 1548467)) (node (lf 1827035) (lf 882782497342275596) (lf 1827035) (lf 1827035)) (lf 3195187)) (node (node (lf 11745222795) (lf 981870486713974812) (lf 11745222795) (lf 11745222795)) (node (lf 1614019) (lf 134155384815652) (lf 1614019) (lf 1614019)) (node (lf 16980517093) (lf 7969939277134040809492) (lf 16980517093) (lf 16980517093)) (lf 3342697)) (node (node (lf 14698127515) (lf 119852807913516) (lf 14698127515) (lf 14698127515)) (node (lf 8634058124478159274122) (lf 122608700686404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056315) (lf 1098993765584617510) (lf 2056315) (lf 2056315)) (lf 95662008287276)) (node (node (lf 532513) (lf 981894675970031688) (lf 532513) (lf 532513)) (node (lf 65426781003847) (lf 108856349065224) (lf 65426781003847) (lf 65426781003847)) (lf 1056833) (lf 900799095143333904))) (node (node (node (lf 2617368583) (lf 102258876825624) (lf 2617368583) (lf 2617368583)) (node (lf 1531963) (lf 990896930777956364) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 7231970430594467725324) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 3422724115) (lf 1134992876326354972) (lf 3422724115) (lf 3422724115)) (node (lf 127007486189767) (lf 120959097602086) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911023) (lf 846770192460890148) (lf 16040911023) (lf 16040911023)) (lf 3375485)) (node (node (lf 85837127663781805736280076) (lf 1135002771931168814) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 999912930287337614) (lf 111063493050442) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2072701) (lf 990885383489945642) (lf 2072701) (lf 2072701)) (lf 95668450885678)) (node (node (lf 56628540203047) (lf 1135020364117213262) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777753) (lf 891816085010481160) (lf 1777753) (lf 1777753)) (lf 3260681) (lf 9297861653864642740240))) (node (node (node (lf 11476770955) (lf 113255335444504) (lf 11476770955) (lf 11476770955)) (node (lf 35738222026797) (lf 1004411578487455764) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 8117540246923703418892) (lf 7852564549) (lf 7852564549)) (lf 3162443)) (node (node (lf 46731190542357) (lf 8855401011470265925660) (lf 46731190542357) (lf 46731190542357)) (node (lf 40136939708425) (lf 860290894866645042) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577896691) (lf 1098981670956531748) (lf 16577896691) (lf 16577896691)) (lf 734172510832263184)) (node (node (lf 8117414157133615939724) (lf 1080966172667019322) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102158438020455122562727954) (lf 1099000919121363032) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664395965) (lf 8117540273311982485564) (lf 139104664395965) (lf 139104664395965)) (lf 981886984287633466)) (node (node (lf 8633913991695749628042) (lf 122609103093823) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564376776) (lf 111057654333448) (lf 14564376776) (lf 14564376776)) (lf 3162395) (lf 1134986279256588304)))) (node (node (node (node (lf 1106053) (lf 9298239956233342550032) (lf 1106053) (lf 1106053)) (node (lf 16107552912) (lf 115461539381256) (lf 16107552912) (lf 16107552912)) (node (lf 6241869853) (lf 76968364376076) (lf 6241869853) (lf 6241869853)) (lf 3309863)) (node (node (lf 10537279629) (lf 963856087935975452) (lf 10537279629) (lf 10537279629)) (node (lf 516143) (lf 122608700391460) (lf 516143) (lf 516143)) (node (lf 8255266891) (lf 7453331363877431509012) (lf 8255266891) (lf 8255266891)) (lf 3440993)) (node (node (lf 10330573015638421454868) (lf 5637668908) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14497161412) (lf 1098983325056270396) (lf 14497161412) (lf 14497161412)) (node (lf 8121147447) (lf 882798990016725030) (lf 8121147447) (lf 8121147447)) (lf 138549404860440)) (node (node (lf 1826959) (lf 138546787287104) (lf 1826959) (lf 1826959)) (node (lf 64327672078421) (lf 882786895388639240) (lf 64327672078421) (lf 64327672078421)) (node (lf 1958111) (lf 9002984000946279481426) (lf 1958111) (lf 1958111)) (lf 1135020366734786638))) (node (node (node (lf 2483134469) (lf 8053424152) (lf 2483134469) (lf 2483134469)) (node (lf 16443220147) (lf 860280996711710732) (lf 16443220147) (lf 16443220147)) (node (lf 1056861) (lf 76972793577484) (lf 1056861) (lf 1056861)) (lf 3326259)) (node (node (lf 13892968591) (lf 7600896313666168111132) (lf 13892968591) (lf 13892968591)) (node (lf 1613893) (lf 105015977410598) (lf 1613893) (lf 1613893)) (node (lf 138554573144292) (lf 8117540251321749930004) (lf 138554573144292) (lf 138554573144292)) (lf 3178869)) (node (node (lf 14698111115) (lf 1135026961187029036) (lf 14698111115) (lf 14698111115)) (node (lf 1810635) (lf 1004413780866187334) (lf 1810635) (lf 1810635)) (node (lf 8255266907) (lf 7231970447087142141994) (lf 8255266907) (lf 8255266907)) (lf 102259078152236)) (node (node (lf 303139) (lf 8855401035659521736776) (lf 303139) (lf 303139)) (node (lf 12618104419557713788950) (lf 134148203511816) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3187075) (lf 981863889643962384))) (node (node (node (lf 13355901063) (lf 113254932676632) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558541550665770) (lf 1098983321835044876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892547) (lf 8117414146134136815628) (lf 1892547) (lf 1892547)) (lf 3522881)) (node (node (lf 5570453523) (lf 8855337961075482624028) (lf 5570453523) (lf 5570453523)) (node (lf 127007083520135) (lf 134155384815654) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584211049) (lf 990885382684229668) (lf 7584211049) (lf 7584211049)) (lf 3359103)) (node (node (lf 121506572230805) (lf 113254932676662) (lf 121506572230805) (lf 121506572230805)) (node (lf 5302198289) (lf 1004421478253002834) (lf 5302198289) (lf 5302198289)) (node (lf 14020102025499227422780) (lf 1098976173398753330) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 95668451049518)) (node (node (lf 32438747504683) (lf 9298239990318203011150) (lf 32438747504683) (lf 32438747504683)) (node (lf 8120901719) (lf 990895278289027080) (lf 8120901719) (lf 8120901719)) (lf 3260685) (lf 927820693310373904))) (node (node (node (lf 13624500363) (lf 1135020364117164056) (lf 13624500363) (lf 13624500363)) (node (lf 68723570860077) (lf 972882532805312532) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876165) (lf 1098955282677825548) (lf 1876165) (lf 1876165)) (lf 3162451)) (node (node (lf 10537312403) (lf 9298239962830412316700) (lf 10537312403) (lf 10537312403)) (node (lf 57729259986953) (lf 945860937054306354) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880275) (lf 107759119400996) (lf 16577880275) (lf 16577880275)) (lf 89619861864464)) (node (node (lf 270351) (lf 963872580610719802) (lf 270351) (lf 270351)) (node (lf 1089990970954113218) (lf 1099000919389798492) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1056887) (lf 9003002003250161090620) (lf 1056887) (lf 1056887)) (lf 113260637044800)) (node (node (lf 33538124849165) (lf 122604941836296) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133398278219) (lf 1098993765584617480) (lf 51133398278219) (lf 51133398278219)) (lf 3490077) (lf 8043681215233716191248)))) (node (node (node (node (lf 1138823) (lf 85766202163224) (lf 1138823) (lf 1138823)) (node (lf 11289668611578869858322) (lf 120959097602056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8389369941) (lf 909804095509135372) (lf 8389369941) (lf 8389369941)) (lf 3375405)) (node (node (lf 3154255887) (lf 1134992876326191132) (lf 3154255887) (lf 3154255887)) (node (lf 1441222253865320508) (lf 122609640030244) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1925323) (lf 9002857866071852417044) (lf 1925323) (lf 1925323)) (lf 3162467)) (node (node (lf 6107144219) (lf 138546787123244) (lf 6107144219) (lf 6107144219)) (node (lf 12175256455500754599946) (lf 1004413780731969604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805928259798) (lf 891816085010481190) (lf 135805928259798) (lf 135805928259798)) (lf 89620667170844)) (node (node (lf 2214830097) (lf 138546787582016) (lf 2214830097) (lf 2214830097)) (node (lf 64327403610133) (lf 972858889278226440) (lf 64327403610133) (lf 64327403610133)) (node (lf 8658067569) (lf 990910672257384536) (lf 8658067569) (lf 8658067569)) (lf 138549404860500))) (node (node (node (lf 4630814725) (lf 900815587817930776) (lf 4630814725) (lf 4630814725)) (node (lf 2007189) (lf 882810539720867852) (lf 2007189) (lf 2007189)) (node (lf 942181) (lf 7748398199865981878284) (lf 942181) (lf 942181)) (lf 3359035)) (node (node (lf 1140957193) (lf 837755300651417628) (lf 1140957193) (lf 1140957193)) (node (lf 11953940565910645915652) (lf 108864469516326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927727) (lf 9003001981259928535060) (lf 7449927727) (lf 7449927727)) (lf 3252619)) (node (node (lf 33537319477269) (lf 95665565204526) (lf 33537319477269) (lf 33537319477269)) (node (lf 14832672909) (lf 122608834904134) (lf 14832672909) (lf 14832672909)) (node (lf 16980599019) (lf 7969840210036866383914) (lf 16980599019) (lf 16980599019)) (lf 113260637044780)) (node (node (lf 1400995) (lf 9298140907827865796680) (lf 1400995) (lf 1400995)) (node (lf 119311441748119) (lf 909820588183601160) (lf 119311441748119) (lf 119311441748119)) (lf 3260675) (lf 6862891436130552741904))) (node (node (node (lf 9740205143286557491204) (lf 8053587992) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 138001394393259) (lf 122605478920212) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 9002893890470824935436) (lf 1925283) (lf 1925283)) (lf 3260741)) (node (node (lf 14161191059) (lf 7896134290838605381660) (lf 14161191059) (lf 14161191059)) (node (lf 8486466157489772093634) (lf 882810541734133802) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105585) (lf 972875381952888868) (lf 2105585) (lf 2105585)) (lf 3539327)) (node (node (lf 121508719763613) (lf 138546787123254) (lf 121508719763613) (lf 121508719763613)) (node (lf 925769) (lf 122609640210514) (lf 925769) (lf 925769)) (node (lf 16980598973) (lf 9002893916859104002108) (lf 16980598973) (lf 16980598973)) (lf 10939269174)) (node (node (lf 58827831877675) (lf 1135024762163740756) (lf 58827831877675) (lf 58827831877675)) (node (lf 8120901717) (lf 972885277557686280) (lf 8120901717) (lf 8120901717)) (lf 3490065) (lf 1134986279256424464))) (node (node (node (lf 24740152582149) (lf 8053751832) (lf 24740152582149) (lf 24740152582149)) (node (lf 68723839311901) (lf 105013293416468) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986815079) (lf 972858889278357524) (lf 7986815079) (lf 7986815079)) (lf 3342675)) (node (node (lf 1677910023) (lf 95661806960684) (lf 1677910023) (lf 1677910023)) (node (lf 57730333745221) (lf 105015306682418) (lf 57730333745221) (lf 57730333745221)) (node (lf 16309182643) (lf 108858631045156) (lf 16309182643) (lf 16309182643)) (lf 1080953530431176720)) (node (node (lf 1319067) (lf 109956800512064) (lf 1319067) (lf 1319067)) (node (lf 8929206034056095482002) (lf 76968229961736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14093889000144529899582) (lf 945863680867319876) (lf 14093889000144529899582) (lf 14093889000144529899582)) (lf 119857706909760)) (node (node (lf 1433647) (lf 14965571592) (lf 1433647) (lf 1433647)) (node (lf 67626072694811) (lf 134148204068872) (lf 67626072694811) (lf 67626072694811)) (lf 3440927) (lf 927820693713305616)))) (node (node (node (node (lf 1335443) (lf 85769960259608) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 134153237331976) (lf 12550824083) (lf 12550824083)) (node (lf 16980353243) (lf 76972793561100) (lf 16980353243) (lf 16980353243)) (lf 3408175)) (node (node (lf 5301985295) (lf 7895990175650529263644) (lf 5301985295) (lf 5301985295)) (node (lf 565315) (lf 122610311200804) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 882786897804951572) (lf 15772246187) (lf 15772246187)) (lf 3342691)) (node (node (lf 85232590957988797898440714) (lf 1135017065582231596) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14698537163) (lf 1004421477313478724) (lf 14698537163) (lf 14698537163)) (node (lf 13872528070710259515480) (lf 1098981670956531750) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 981874339434151964)) (node (node (lf 4362346521) (lf 8855365006862502707272) (lf 4362346521) (lf 4362346521)) (node (lf 64327135043605) (lf 2550431752) (lf 64327135043605) (lf 64327135043605)) (lf 1056889) (lf 138549404860536))) (node (node (node (lf 107762072780933) (lf 4295409688) (lf 107762072780933) (lf 107762072780933)) (node (lf 65424633258023) (lf 945860934504169484) (lf 65424633258023) (lf 65424633258023)) (node (lf 876579) (lf 9002776796880513089548) (lf 876579) (lf 876579)) (lf 3522875)) (node (node (lf 87970662170764) (lf 85767544635420) (lf 87970662170764) (lf 87970662170764)) (node (lf 1630279) (lf 115461539381286) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 108856349081636) (lf 16175194319) (lf 16175194319)) (lf 3506553)) (node (node (lf 51131384569877) (lf 963865983540953134) (lf 51131384569877) (lf 51131384569877)) (node (lf 5302214727) (lf 972888583004946506) (lf 5302214727) (lf 5302214727)) (node (lf 16846315707) (lf 8117459198623085019178) (lf 16846315707) (lf 16846315707)) (lf 10939727916)) (node (node (lf 10773348923200854310916) (lf 963883575726997582) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8191327264458147414166) (lf 909824986230177800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326211) (lf 702640712344371216))) (node (node (node (lf 2885804043) (lf 981894675969933336) (lf 2885804043) (lf 2885804043)) (node (lf 9224227824150620029082) (lf 860290892853379092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 909804097522712588) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 14161240211) (lf 981870486714220572) (lf 14161240211) (lf 14161240211)) (node (lf 8486466157489704943750) (lf 990896932791222314) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679219) (lf 909830483788398628) (lf 7852679219) (lf 7852679219)) (lf 113260637044803)) (node (node (lf 121508719730829) (lf 138546787287094) (lf 121508719730829) (lf 121508719730829)) (node (lf 50033618231379) (lf 1004423677678944344) (lf 50033618231379) (lf 50033618231379)) (node (lf 17249050813) (lf 7969903270327254335548) (lf 17249050813) (lf 17249050813)) (lf 102265520652346)) (node (node (lf 837765199679471754) (lf 131949449314388) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5973286937) (lf 972886377069330440) (lf 5973286937) (lf 5973286937)) (lf 3326229) (lf 900799095143661584))) (node (node (node (lf 9887580933094851559428) (lf 1135026961187029016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16980091067) (lf 12818104356) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 882786895388786708) (lf 16040911047) (lf 16040911047)) (lf 3539287)) (node (node (lf 3691175943) (lf 900822184887795756) (lf 3691175943) (lf 3691175943)) (node (lf 5973286921) (lf 1004410481660166204) (lf 5973286921) (lf 5973286921)) (node (lf 68727597867093) (lf 1098993765584617508) (lf 68727597867093) (lf 68727597867093)) (lf 13086588952)) (node (node (lf 1826977) (lf 1135017065582231616) (lf 1826977) (lf 1826977)) (node (lf 48933972369429) (lf 882782497342062600) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105567) (lf 9002983993249698086980) (lf 2105567) (lf 2105567)) (lf 109962102210632)) (node (node (lf 11142328850567594852366) (lf 105015306240008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675210) (lf 6567707499954620760076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195173) (lf 927820696129224720))))))
set_option maxRecDepth 524288 in
private def p20268 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a40e141c1835e070214ec0351bbd085e0da8216837706bc0dd41ff85120a720ecc28f03fd06ce0d981d883b706cc0ed431985460c72161c2a1058509161468244839b06c40e641c9836207220e5c1b103950806147820085170a8c18c424f8516093a0fec28f03f906f60d781bc843b06d410e4219836a086214bc289052d0a56144829485670a7c15942b7853e0ada1b2c2a506c90b0615082c086c70a941b145f38ca217ca327c6510c9d18fe328863e8bcb19442f241758d2605d22f7c6930bdd190e34986848baf1a4c2eb45e38d26178a006c6430019181e32186068ba7190c2e945cb8c86172a317c6430c5d16ee34485ba8ba31a242e846758d1219d2355c6ad0d55188635686208c371ab430d467b8d7a19ea354c6cb0d9118e636586388c331b2c30c46998da21a622dfc6d10b7d1a0636886808cf31b4433c46378da218da318c6d10c611a7e35486b08c831aa4320466b8d6e19aa2e6c6b70b9917ee36185fa823f1b0c08f45ad8d8616b2337c6c30cdd15de36b85768d3b1b542bb469b8da615da34cc6cf0aed110634d84408d2f1a6422045fb8d2e11022fcc69f088117de34e844082eb17e40ba45f38bf605d22f3c5f702e916fe2f98174823f179c08f400d8b7e00322ddc5bb001916de2db800c8b6b16d400645b18b6200322d6c5ad001909461458250862f0a8c18b431b85460c6a1b3c2a506cd38c60db8e309a43069c6904e238522388a706c2911c19385e1568e169c77169c6f04dfd892237f26f6c4f71bd9372614f8dc89bbb0a846ee42078526081a0efc1b703bd078e0db81e283c306dc0f043ff884e0ffa193c2ab064d0d1e2158346868b10ac1a2434b88560d2a1b7c2ad06dd098e148826284bb0a4412e425b8522096a0f2c1b703c90dde156837686e30ab41b842dd85520b721e2c42907890f0e21483c2878310a41e04225837208920f3c1b703cd0b7e15482de85b70aa416d42d785520b5a16cc2a905b10dd61568374877f10a41df4e39897e36aa203c427080d100e21384028803109c2004405884e1012708c2ad1c2138060db8e009c6f043c71ac68f0bc31af42f045f58bea05d2719c0350569349631a867d8d2619f2319c6bd0c6531fe63f8d249c63080c03481e29c5f17743594e298942129c22e40ab8156029c01042b5853e0ad2690c5a7086517ae2d383d90832039c5c285eb1c513206640837d072e0e4c64c4c8199020e2c1c38c9a9903329c1cf8d7286e70ab41b94c7f98fe32041cf8d2098ff0e2c1c38c7e9c5b09cc715c4191c3138a60cc8269022a0512713c38b1ae935de1cf838b1aed38962cf83d708322e140cd8695028a17c632885f09c33069c70c4e238a760972710cd7d19620e6c6cb44bb897a12ec22e4e1f8d1e1aee35e86ba970b066c20c843296eb387c5c2813f02822dd25c2cb9902762e1270fcb8d16fa04f45e74e1d994235fc1bf8d789c3732dc6c083891b250dce27b837292d325a446288b704ce2252693c4290a2a0b2c1e14d259906349c1c48d249acb325c6b283891aad0dce07083729c33169c2198de31b4d25a64b4891504d2241a12fc29104bd385e06b83749c2b10a41f24e13844a00840ee812d04c13846213842906dd086e0da821a92d309b413989689c1f0ab406b83729c1b14ec12f4e0b9c1631d41c08c789c170e6c1c48cfc9c130ab41b94e078d4a172634485c89c0b025c100426185220982701c2910a760982700c49f00de0792263c4630911130e26384c308b90ac614f82b085cf0b9c6be82ef1ae10b9e17d82e71b1137fe17d8463056937f60d9806503b5196634486589bf70324019838b1b8a370407545dd8d1217722efc6430bbd37e66fc839d070a2fba6fccbeb07162fd26fbc5850b0e0b141a24df587ae10ca6f9c4b3051e025c0ff429b8b320a240d3827505350a662cd82989be30aa4215842905bd189636186249bdf029405f4ded81c20dda121c28d0485170e2e186549bc30a246f04deb80560aca6f4c2a9009a02bc16f4de78c8a1876368861c9bcb05f40c680be8bd71a3429bc6cb0bd514d629b853508b90d2621580af0691378e32686918d261a426f0c1a7053905ae14885430976164a0b4c16902ee05aa6efc39f018e03b20e0c4650381377623e804b0585376e0df8dd980aa1b162ff85c38d8a170a6ebc1af0bfa07026eac1af0381374e05b8080838706bc0f481c29ba3024c0a68153032116f632c85bd1b9f18140df45b98b721ac42824dcd8bfa06fa333c6670d86194a6e5c15b01e537262338035073e0ada6e3c38b019203b26e2c4690385370e0768dc18c06176e35485da9b7f03ec28681110a4636f62f186930d7d36de06980d1032118266db8608869313241a44dbb88560d22331c6890cc5197636186668b5f16bc32e4007800e000423d81ca9b7319746dbc6c30d41184636186108cd3197c33446738b7219ca351c479058116ce2d986a28c5716e4315465f8b66197a6dac66b0d6e19c215ec2a70579182e30586c50c4d36ce362860a9b631b0c3044daf8c52184e35b86128bab1ab42ea4dad820604140104dab884e0c7c1a44da98c6e1b443634da785120a6a6d2c0790171368e1ec83d7079221f26d0c1790302059a6cfc17b0306059a0dfc1af037d36766ce8d9f004a00a45fc4d9f9b3a2e1c0178b749b3b009c016803316ed) (ReplayFast.packedGroup 6 0x142c2a38eb904f511de5658a7f046a2abc7668eb30bfa16bc4fc810b08ee2afc1c48dc888ef2adc1f2410b9dbe075c2fe86250c061a7c53f80330c0a177407680eb08ee3b5c0858acc9daf01040cc8ed70a0a140c13b859b155e369c32482270c662aac4e6821a8217042c563846d0ac63b62770c2f315953b6653f80331dbe075c30285dd01da17f43128041046a08ac5578aab0a1609a426c821c9da329fc1488ecd1d962abc55481eb14563b3e2b4815f0509042e53f803302162b342348dd502162b3476b8a7f08d23b7c01986050c06177434f8ece82173b7c53f803303ae18142ee80ed027e042a0ebca7f0066075c23bca7f08ca2b2a0ebcdd514fd042e11a8aae8083075c5578041046a2b32020c477158e29fc56584650082042c01981bf0c061a7c30285dd1dbe3b5c1ce8ecf81da14142a38ee088ef11dc6e4c335156511de23b8acd0082042c1cf890e88ef075c5578477126f057c14885678ace0a1223bc47715660cd45158041021603940be8185158e058c09e88868e9314741cb850288ef28ac53f8acb08ca01040858033037e18142e881d7155e3b2c55482910cb237247648acd02661594142447582663b620ebc041021603940be818504ca075c51581610276221a0ebc1d71556010476741d783ae08ac56641d784ca29fc56584650082042c01981bf0c061a7c30285dd01ca0a4427d8ed704763b7455f8dc7071614140eac27111f9042e52a823304522abc7688aaa81ff18d42f1810e80833b34557804104662952020cedf14fe00cc7658aa91d9a2abc5658465035e0a1c14989f91baa17f43128235044e2b345558ed7043a086c125824d03aa073c0eb87490bf616b441a893708ea11dc02080ff0216146c3674ee182660a4409f8ee09dcb1594557813f0ac62b1a771c4eb0a153b861428aae9daf137c76b8aaa9dbf03240638abf15563b761488edb81c213dc1124ed98a8e0a1276bc29109b2137411280e1157d3b560dd8ed38c020202768cecd052223f475ccecb1d713b3653f81e91d993b3e14888fd1d723b1e14882931d8d3b365548ecb85220a4c72a4ec980b60212300c5cd0c013b1e03381de9b8303ac6e081c0956f0e841d98ab71d8b0bbc23c804505853b0e0758ec19b82375275fc293041d3af61d98e0e9d7700a44fc4eb984922aa275bc4df0a053aae2758e16933f0f4c75547f18c6219123f4c7f106b60d443f447f18fe20d4c4cf44f586da0f12278c4f509e13ad6295854e9d6700cc0dd4eb1811e06a40b346c580ae1b146ea42b1808600ac02b85c305613abe09885450805028605080a300413ab613c81cf1cb13aae07d850d075d3aa61088ea789f608ea414c3511051268606d8020901b20341ab835113413a961ab834d11b539fe1a888ce9297066c73f4949929212144a549cd81f2143c12243d5939a21dc1ea8862879b0f3443e43df827e050460343cd87be0f324d8c1a1022121f643e89b107c2217243ec3cf07a2218a1e6c3dd079a21f2751c50d0a3d036e06f80db03213a861ef83d9135527361ee83d710b518ae05684bf0c550c8e0938323080926e620b83d91c3120364dc834d13991ffe3ff880d06a627323ffc35b06a21ffa74fc4c9015e0d2a721c267039e390a74bc2511d2e369a74ec1a71d37073c1338533023a0a5474cc2511d2f18e43234e9580ce186a749c3330691376e6ed81f28c3712640f146178966099c0e781f30c2e186c30e864b03b205bc6fd4de79bce0762748c1a7052939062998e408ae3073c13381f30c2e186c30e864b03b215c46d34e8f9d1e1ffc1a687f29d1f0d641a989a09d1b049470645f59d0a04c42fa82609cff0454299840f04a239fc0a34e8b80860732744c5290a9d3a1e20b81a107b210cc346854c9d0b0c9409784049d0715e42be8e81880a060c6dd45f18be2051a73fc5ef0c791b46021847b0da139f601c80929cf7060c2024e798102174c32d46158b76185273bc5b30ca939d66cf80be9ce70f646904e6585223992738cd6b19220e7c6a84e6f84e616da736c5e10c9207fa71ec5391c7917d60f181df093e17d2735c67b0d1d18ae164834a8b6f369c0a385ef0c9903de72382b481eb03dc07a821b0c5616da72bc1151cad048609081230041395e1388e569cd303e40884e678a26164a732c53f04be13c627885929cc712e40ec4e618912397e2d985fe9cbb17f426f85fa9b9b16b46e64e5b84ee0a6272cc1151caf14ac1284e5589320782729c59b1ca3369c2a78e4f8d52191a726c1cf04a1392e0938e3c9bdf06a40478dee9c933754723c6070cb539166d38dc502211b362a284068a23144408083b0844714fc094822304c517d609884048a6f14dc2fa45f18be21b32721c11d0a6609426fac61d0c6e37d40ec4e41823a0fea71fc183017d38f618f84049c3b0c7c1a44e13826215142024e05858a0d2c2c583c29bff06646fdc5a51b4d37d62ba82509bd7369c6efc1f51bb7186c3254dd1822e051a6e2c5e30c9936fe25c82009b4b14a41fc46d78866153c346c6a90d191b5634c868a8da701a40378dba8da316ec2fb46cf82ea1a72365c1b91c251b2601c8dd08d8700a46ed46bd87a636fa35bcc811c391ac62cf8df48d5b065c6d246a3805637fa349c28f1c090a6614482988d1306bc6fd4685853e37aa328c2a10d450c760198dc48387)) (q (ReplayFast.packedGroup 6 0x16de0cc85b68c2b0a44142856916d9159e763829114b20e6c1cf8adf15ca11d60af856684f70a4430286030bba1a7c07684750a09085676080ec8367033c0d941e788d600dc0df41c78b7a0ada0d9c4e506cd04de3098061026e2bf451a8a5f006e11ac57380c71baa17f4302865914023b1c569829f008206c402185ad00ca2c040d982f5056906ce1cd8331160d04de3098061026e28dc5188a23006e11ac06381b3037e17f430286030c0e18942ee86410476071c10e84d908da3b5c2858a470a8e04fc13d41c7818e071c0768389073628fc3608a46838f092451780c7053e0a4c09f827104d2291c2b189571272085402081b105220a4c0e381c50bf216b4245805903cd06ce0f48ecb145d04de3098061026e298c57480c7006601040d8829105263b1c56b81e904920ccc39788f911ea2c540e280650c2a37f209bc03708d608ec6ea86050cb204dc52d82b707120e6c57786c115e504de01b846b1baa17f43088acb026e06cc0f486ae83671abc1248dfd066629a209bc03708d6375430186410bfa18943088041018e22140f48249042e087421e84d90366076c0fc806308da142c2a3827b01ce04dc42548859d8e0e6c1c48adb15be1b0623684eb1da11abe7638a588c53193c360461380c22a345138ac3150e22145288b59046e2a94548846700722a242c482910b02092430980c10c5203cc0ad856b12e118a61488549153a056c458827712c9184e12484df043a18a431286130d5e240a548c0391b69240e28285470a922a740ad8eef1bfa0ccc548488595122a1c0be818501ca08ec442813302ca158c4814a95843a18bc2fc4903806a031c763846d1506142c12484d909d6087454a862d07122aca442ca8912060e6c4428a9c909701041488287047a05d43268847109616840ff488585223b1c54182491de2221407388229de3158c777490395120a447638a830492240c458827312c93bbe1488eef117209d44554eef852209cc13c896a92070a444814eb984ee2422561c061151a2a1c7778291046608d45288aa5018e00d426f8ac30d66177407681331d720a12561c467006a0a442828547050a04cc56180ec9d732a9426f8467006a151c02fc5051d721aca023c1b100be011c0064eef846608d4528839f15493b7e01c8dcb81ae03ca6dac38707322a5454e80d71b952d56229850a9587176c32b82b681ab072421d821a80c30a4476e806101aa2a345138a9516aa2a9411884ed045e294411283890026006c6da8093008202cc56189f49c93010c7754db582fa061419d816496ab01845138b5516b33b1c5414b5580c22a3406a8a2716aa0a4411280c11dba2a541c384dd1b692d5676e8a95070e13742298b5915062d546dac33b06662a74548806509220fbc1b38db506352d5676e8a95070e13740028eef14a208b45448b550cae1a7c282854906762a725aaca9516a30e1c15b46bd88f62c9206ac061151a118c55040619dd21af406a8e491dba29dc5aa8b51006e01825a8c22b16e12c2e0608ef09587010c17a8eea8d7b392459240619baa13741c580c9054a01040d882870bfa1814301866f0bba1a7c1b283671b8e03ac281850507a6143407d8529082a045c0ca85950a461af435f80430c8605d42d6806107f503567248b25006e035455fcabf0d69035601b82311dba035451f8a4f070e2b0a06ac22d1dbe114c26c80d504623b7401c8b5116b22dc42828b0b15a615246e58ade96172c2c01b81c31e03181475cc659056d2d6614882931d712d4601c8b5900720e1c1cc8dcb16a12d665ac83811b962db2724ce49006e3b860e086050cb23bf2724ca371c9207040de803314c63b1c1168ee09c9328142ff85b30c0a1724020847b0526010c01483011c913bfe1f7831a9dfb0bcc1594efb80aa381c2434ef9946e07ac56b4ef788f2121a334c66905153bd600782bc8e9300cc3a489f09de73754723ce4705653b6601b8ed89de303241488edd044a13b45ac4eef818e03245438edd15293bb602d805d15ae370458a4eeb80560ad42e180549dd33ba4232846315193ba6592846b15413b9e0ae82849dcb0bec2634ee195ae07a457e4edf852203541124dbd9b7a043a76cc02b13e93b5e2368ed18ac6142a766c69f0a053aee07b8dd49d73019c0f34e6180b6020272fc607037d392602a8487016613341074dc9805217f40e04dc185220a4c566c49f00de079a563c02903812aee72f8486956717740764aaf89220a2a3a4c029004e2942339c4610e91198633986609557119473081c0955311a46ea4a7f813e05d252ac0c71b811d2626f8748945711a45b849f98b76181223bc1590ad5010653f8ebb00822acc19c832b14562aec4fc8a2b08ee06ec53f49f988ee017430285d1010202dc4fc447794fe3b2c0f58aa8808329fc01b846b15562b1c0208a551b920e645668239155e3b3423b4dc994fe2b2e01b846b1587392415b4abf8c0e3752555ca7f1da20cd4559846b006e11de0df86050cb23b8415941d780ba042e30285d1010901060858041159a0e7c559839d066a2b1a020c4771dbe29fc019804103ae17f430286250bba03a4236823504562abc5558269043a1364772850a956f0194248831a88ef11dc561810d13f111de11a8aaf1d9a08ac555810b01ce29fc75986030c8211dc563839b070a2acc55f847109d6) (q (ReplayFast.packedGroup 6 0x29e417c833b149a24dc31fce47037d177e70a85de8be7125c193404b809611f416045df96c6017c271c42907a20f844ea42f988520b8417c83e316c5011e0238b270672011c59384e306562d22271c5f3143a29340238b270bbe063c0bf80bf016e0cfc59b86830c7e138a343c429084e0dc47088019089a37c231fc40907de18fc5ab4683884e278c181834d0fdd18fe5b58a4d02fe061c52c8a7902c604f43df45f3943a29340238b270bbe063c0bf842b017e02dc3fb45df96e6177c53c839d14b62daa2efcb7314b22d5c1c184e3866a2daa14ec429084e10ac3fc835f0ff5011e5b987b313de017c0238e1507c22d8a023cb73008e137423382b71d9a195a023ca6916e6119c15b86570d3e194c312865b00be27ac214842716ae0ab46f68af910de137c2ef8467053e0a7406385050a06065408b84e3043a086c20a83f904e203e434186870c6618fc2f989cd008e39624f1c05f0852109c5b183e107a2278a534c429084e27441f28a688f670e7c1c387b314f12a1e1a889d894f702dc19f87fa94d3109c5b183cf13b5296e1cf887f866a2c9a437ca5914f121a621388e5081e27723d7c427085603ae037849f064d017e434818f02fe109c02f8b5710de293405f8a1d016e1ebc1af87aa80bf017c4378a4c80bf109c7088453085610a41b8801b064e2d24151844d003237c459b8a5914f20dcc57c81b5018203ac02f8547084a04cc016805d01d217642d68045143921be19d80ea8f6729645ab42f985f2287202fc0eb10de0cd419d87b3164e29342b1803114b22dcc5ab846709ba0e1c02f486f94f203ac19a833b164e29343d984230ad2237c586813b10351ece075833b031e05fc215886f06a602fc3d940eb81d62dac213887e9467393c2a5487f881a296a075cb6b084e03ac519887e92e310a42138970838f00dc0e340eb96d6161c2bf817f030e03ac2b5823702ca29a2075c547044e15941198af916e629e455180c709be0e74234803301d638bc2824a698852109c2838e1107ca2d5c5b1837910e6103c40d4a5b882e21ca519c40b10f121ee04f8e6290d310a4215886910f60d4c10687ac926f109c0f78b0d0ac624da43dc429085621a41a8887a93df00dc55149bf885210ac4df83531005240e04f84b91bcd237e1cf838916e628a45ab48c987ba0dde5b18301142900d6526846311923854522803511be0ddc48182b50cb6172c4f78a2d00860f8402b43779c2a291401a88df06ee293246fc37b14b229021bbc29f11be1a9432c86a313dd00d65268e15144a00d44648463148a0e5415a86550b66237c51280351192118c5228395056a196c2ef837707c203aa1bbc429084e030406480c7148228cc27b837694b310a421380d6945313ac70840d781ae0dc24b8c2ad1bd924e62b4893782ba1092481c0371451237e2318a2d08f61224464c2fb13dd15462cc855090972394344c40d11bd19de2a2813104c119d62cd85291ca1138e271852b043919c620b84ff0d62387c28f466b9d4a39fc464462f9cee121a316c0db1c1105de0bb8e3e8b9f091c0f244418096072a1b2c05d1dfd0d8e21e8366862f0d741b18317066a37e218bc365175e0d8c064802300220c5c21b84e5178611e45e985cf08820cac5f445cf83d62ef424c893888830d941b18441027a0cd45fa444180ba008c1b180c9088111e60f7884a8883021407685db0b9d0c5e1b2832b17d20d8c0648023066a0c5c5fa43e78ba2373a1b2c36301920aec011801109ba0e2c1958335088206bc1b2813d08f2371c2ec85db0c4a180c18e81ef03d62f245db849903ca091c129821d177d0d96234838b09ba032431786770d6a0d9428183e701d61a242ec81ef03d618943168bce87cf0e841e983e717e118be0d784dd0192177c317860712060c745e781eb0c5b2eec24c81e5048e094c10e8bc088f30e2c26e80c9027a0fbc6e383670cde1762220c0c917522eb418bc05d027a0fbc1b386770ce2174c335807f06a60c5a1b1c03d173600f45ce84dd170e11a40d782bb0076008c008800f054a0cac19a8b93173201741f78383126e18b418d866b0ce211041b1847308f20e8416e8b908c5b137424584911712079412382531716033c10e81b30cea18b249bcb8d16ea24da161c36500160b0a4abc1ef037d24e612981e4926f11a40f7810b037d240e09d8dc6916314e41ff488588ca06fa425c13b1b8606fa029c05300f91b0623d804303951abe23c82ef008a0b02330c3670cc21942320c47b1d151856017802916fd0726067821d039206fa2b3c1c91ba911d66d985fe84f711ac01b8dd482bf0a447674137826e057c13d8a62866311a426f8dd50436072631285fc81ab03542fe8dd5086e10d410d860b039103566d8862501a909ee309827b146e0a4411a8b29073a3b3c590427b80c22ba4063827b09be0cc213dc27b066308d4594427b806611a413d415f826e184c030815f14460cc41cf847486630cc423ac235149d0cc60308a31018e11ac01b84df04f709ec6ea415f85222b2c0af8a5b07360e7c579847515f5057e565856702be0cc41cd8a7686632b2c2b3815f14ee2da41cf893716e1057e020847b02be1904539861508d600dc14f80410362137c6ea85fd0bf612441988a688c830e6430ac23514f5057e1cd839f0c2a057c11a8b6c8c2b0a4414285650c29) (ReplayFast.packedGroup 6 0x83425740498092057419583a7063627da244c01b002203ca18dc0b706350fd60f683418282021218dc32b008e0c6c54782f31dfa196c2e5805500862a0217bc0430d850576017804902ba07ac023846506561ebc7708ad882bb00bc023846505ee196c77e815c85ef00bc1a0804682bb109c024842b092e0c9c02c832b005e011c23283e70f8200bc232808106b60d6455d81be82730cfc02540b585f61a12024c0b500920cd417b83a7084e24e41fa815d14b22a5c023833506362a2c0f68a85091204e45538657070e137434f85030a3a385454d44898932161c0c3856308da08c4257825f041607820aec3f5008e0cd418d842703d607bc244856308da10940ae8efd15aa195417984990b6612bc55884cd091b11ec243448983de0fd40238335063629642138139091224e45884489808e08cc32a85b309122ac423d8ee51405122628e8e1516090fd619a8427151e07bc49c8afe863711941fa42f7809202d419a804706360e9c17b83f588c62a3a1d3c031004a281a17bc049016a0c6c1d3865b008e174c1fa833514b20bda21fc49903c90fd62138563084a04cc042805d15250e9e18d8335008e3bf4547431b866a2964023842708ca00bc18d8563084a04cc1d3865b1dfa2c5c02e80850c020ca21d3c02f0683119472f431b805e011c2328335063616f409c431b805e011c0d78229066a2c5c58d8aeb0546017406783290bfa16b455a8043140d04e609c8046862711ec54042f788562a3c5538a971526118c018838700ba0adc490865b0ba60d4c040413985ee0acc341813885ef0bdc15942e5834e169c0ff829d9bc6348209ccb1f16ce2d445a740b5809202d419a8a64816b0124535805d008e00c423180570566196c2e98427016a1094099807f016e27ca05ac05708c600c415986550b660fcc244856314fa147470a8a7080af0bec4f9404980e6011c0bf8187068204e453a8a6b13ca058c53e82a300ba118414e8a6500620e6415b86530cb619546d8865d0b96174c2d983a7078e0fcc024831b087e12342478a5713e6010c17d80b50b5a131c02b81cd01fa146428d8577021d01261f9839908c200c415b86570d3e194c2d782a313ca10a421383ef07ea29b41568ded14ba06d426f8eb70a32146c2fd848d06261a7433e85b107560ebc1728049058116c6214842b081e235a1f9c47b14ad0e9e53e8a7514ca0e64023842714e214741a1c34313b50a7653e8047053a29c428e838f06c31ecc1a1c40f11c50a7614e8a6d07de01cc0c7817f084e0d0c4f980bf06020fca1a1c073031e05fc213842b0606299c4f980bf14f50a76153805d054610a42138ded14ba38441b881b5089a030400c8df113e6299c012833f008a16c432f86ae82730d04039818f02fe109c2158361074e296409c83430bca1eb418180bf053a2ccc508833f016e1fdc20587fa853b0d041b083a702720d0c2f287ad0d360e0c14e47ad88520f8a14ec073031e05fc1818b39017e288419f80b705391a6e1b0813907de01cc1d445e594b210b42138b67169e0e0c34d434386c20d0409c8a591c2a0d0a1f9c0b70fdd0d0e214842706862d9c5ad83790f590d0e03980470a3a2d3c1c183f2827310a41a183e5168102d60188139016a01fa2bbc5e50aed0b0e21e843905851f0623d8ab48f67109c4ed47ad87de0f3c4e8469b87de276a1b0c34106c11a0e21485df85c20fa21b0cb6f14b22d4c5a28073031e05fc21585df164600f423782bd05c20d845af8303017e1a0a1b0c37d06c1177e03982af067910c623d8ac88683177c1a083a6885f126425743a780e60cf21a0c471007a0af41708a2906820e9c2178b5306c22d7c039818f085205fc1ec83c9017e286405b87ac86c301741518073031e05fc2138ac9017e28640d88043137e009405b8055100a17041b085ac885f28a4217842d169d10be03983ef07e60de421780b7142910be039818f02fe02fc20c869a87e70fbc1d4c18f02fe109c21589c106a602fc40243a796820d0e2168b44868301cc238803d057a28a40c7842902fe10ac18180bf0f82279c59e8b45141a2cbc3d980b707e60fc420587f7100610bc218834106860e9c1d486ce8f8301cc0c7817f017e11c401e82bd060628a421587c116a61a0e50c868316691f06039818f02fe02fc238803d057a0c0c514842b0f660fbc5088b33016e0cfc20587f68f6701cc0bf8187084e1ecc3e0823902ce22423e0c4270832249a3d9c073031e05fc05f84270f6601e420c88048f6701cc0c7817f017e109c21587b313820d4c40247b380e6063c0bf80bf030e109c215869b0472059c1a988d88d3705fc0c384270f86059c20b85651015177e5148073031e05fc0c3842714ea29ac0b18a6d07de177c4f980bf016e1f0a2efca6b14ea28a453683ef084e05045308419083615944ee432988ca0be601781be83670fbc0d9405f8d761a6a023c32916c6011c5148b5700be0be45b5837909c50be617c887e8653011c17c8b2714522d5c0c7842902fe10ac1f18303143a2cdc2ef8b6b066e0ca452680bf16921a0e05b833f053a1fda2efc2f9164e0ce42048047143a177c5868a2916ae063c214817f030e109c5268167017e02dc0a087c10f860d7c3df45df808e177c11c8a788bbf017c70a8b63021a287217ccaa308d600dc0238a2916ae177c1c08b6b11be)))) (q (q (ReplayFast.packedGroup 6 0x6e43bb88df0ebd27de2d081448ff736a475a46d587b61072358c6d507e5051613980e70826051231ac595032a0f6c07384ff11cd18c613e86308bc714940b885e28c6308843fd45e381ce3892121c2430c6a18c434885e30d721ac4087839d0a3d27ce1ac87ce86d30da427c49ef889a114c2654145832a05146d3441d81ce067c13b841d05320516324864d0bc217bc0a248e781f2143c49c47c184ba1f0412f482f926e223237fc12d03c5179e47385e68cfb19f4762463f8dfe18fc41749eb81f2149222ac4550995279e24984ae828b051408749e58052376436243a3898a0e8a4f1c59509fe147a4e1c03901e520ae0dc82ad09ee117237fc3d70c7e20aa2b7c6fb0dfe1172292c3d90342039c71b8b848a4314942b785208a9b13fc2a649bf883e10123e7c7cf069a1f324cdc06903c5093e295824e8f67068433884ff0ae61eca49ccdbd0a3d198e1ad83510f9d146e0228ec50a360152220c663088124de20d82771c3124ae07c8242924710141ff812b1c110ec628683b0900701144018ef68c7f0f641f0892a8be30b1426545c98b92015223ec0370c7d110623e844087cf00bc1f38e60800700bc1f380028297045c2f88e88829305240b6814a828b05c40a248e78c66090a440c19f1c891e863d0888107b2277a46fc13104c5235e5d583011a0521fe02185c28c1311ec3608609090d1fc62d0819f0fe121d61a989828c53369c31485228f430f841eb887487ab1e841ea486f8b820152403c50f01f21b3a331c60f0cc637723f8c9cd0fe2369a401ce0700a91b5629986d48c1b006c04940878b9a1832041c50f0a45000e04380030105170e01585c28ffb0d4c49145c380aa170c34247fb824a097a02fc05f0a4502d632c80b48fd318c43f445d38ba60152352c47b05e6121c35086a51b62196400382b28ff318bc15947e98d72147a3e0c06b03c5072627281c88c5b28a431644598a2611621fac05b07e911e601784788ce3165433847b38b323a1a2fac5450be90fce0cd83f2838f11ac0e34315881e0c52271c46d09c50ade01882b68f5b0a3c53f47a187c23a8234dc46b0d351b1601488848c2b00dc30a44f58a2613d2191c42106451b0e0cc8e5a8d5f107c71e46a38842392a34ec29f0d450c760d7831c8d3700dc15940b588c602d2341c46b0736071a029c2a300ba014c2d6445988b611646d68021059a0f0a339c40b1ce519c61eb86708487143c12146658bf61fa232fc65f06020ba45ee465f9b0e0bac5f646578a7a195a173c2e717be0b8c5eb4181830205e40b14657824e0da421084028bf70d641ab834d0ff917962108374820b16442c58429020a0f0c026c04d0321136623d81ca8983067c08743f3881e10ca1f4c1990346067c3d04305879e0c121f1c3d9083232ba1d1c4c108b90d960cd85a71cdd0d8e03381e4866f235c1a888e6862b045c18a43278336051218ac19b028d0c162cf8ea2842b00cc10a42ed88da126427142c393860d4c40342a185420cda15ac3ef06c60d92150c3e905da0c141508ab5056a0c5432f89fa856b10a4215804900ae28b452c832d15822af41d1833f13350a861f482ed0626118c1f1832700ae2a040d785e505420e8c1bd82b50ca616bc33782c30bf613742728acf04622ab2193c3e308c60c141f482ed08520c5415a86570d3e0c9c56083a313490c9e2148427064d0f8e01b8a80864f0ab46f68a29155a19cc567430587e60fa415f83c706090c5618a8a2908520c9c1ca838907ca2d3a193c3151452199458d837f1c2a2c7a18ac3e3006619941f483130852109c215868316560e2c58d83711c22030400d84d908a60c9c58b8315140d1a0e214839f072a0f945b3431588ca06bc15080451baa17f42d785ad0bf60c5435743e38cca0f8c547839f154d0f8e1f18a29152d0f8e33283e907120dfc58f82bf08520c241f14665866a3854332467d8cc61812332c665145219f45b7839716bd19f61ce839116cd19963328391070a2d3a332cb5306fe2d7a1f4c3e91501197e086885a87e710b419a8ac887d30fa402b83f30bc9177e2fd8dd687e70a941f483f3009228b44fd865f0c0a196435185de8cbf2b1c4fd45df86722ad21f9c05714b22b0455c848f159e0df41c38ac5156a0c0c3d643e9885210ac1f98ac507d2197c560838b07120e1456785df156a0c0c2388ef505b1197e214842714520dc47088acf003211341ce839f1be2177e59a833516250fa61f98ac5157227ec01484651baa181432c84290bbe10a415a8ab506060fa21f9c9fb0052119408683f314aa2ab44b88ac101923b0a1f9c39706fe0fca2e7cabb1ba9138e2b284ae886318940da85fb043a122c2e743f387e62b3a189c47b06260cde70a8ac4862710c423d8313159e147419b887688630cdc271431388f60c4c1f9ca2915810c4e19b847b086a08dc18983f300660324761810d13f50cde23d8431159e28a419b8ac106f61f02218c47b06fa0e5c32f8ac0866f11ec5148ac106fe0de40248431066e28b232fca5900ad179652c8ac08ba736c42e045bd8452015a2d8c0371d7515de03381e28a37172c33245199382105c4e545038052010c362448f846e015a01ac0351471015e0238049144a123c170805714ca131e237831a891f0124512804714a6123c19c8a64891f11941d3c0371de50c6e01d82bc82bb) (ReplayFast.packedGroup 6 0x33840f58d36903b07a45bd481999a633241c38cca902b07b45d0481399fa31e41c58d0883cf24a41a8892081ef079c235803701ed1fc62338d0a8f271e4c5c78b95070e2e723c9c793073e0e245f7479397b60e2c5ea4783871233fa3adc4dd0a09199e333828a8e6b33a4639838b19e11c16413884d109220dc74d885e8d631cd4358877f07b21c1238cc46505ed149613485248d631dfc3b68e2d0e311aae3558bd105e62f12355c30105ea355234fc0430c2d192e02184650c2f00a46ec8dd481c313dc07045f180b607ac76a45e38bc622ec485826d12c1178e2f1827304d223fa2f1c88904ce22b2292c1150b6d136e13f82608997136c4498267116912c60d480be88fb067c0cc8818889f32a41c38c9c864f045c207832687cf11ac43f43e388ca037a14ec5a503fd07f6235847c821304241ab835112e904264bd834d1305035606a820d041207f424984cb02120f1c18685f11b4626341f088508213042442b899312aa23142d180f90a4a2632084c44f0212124c258859f053a20d442a8817107e211c147850f06a21ac442788530d5e0f9c19c8176853b167c14e844f021216142be83e30ad6099432583510c2e178c2cf84930b0a12c41f3895112ca0ce4195828d0a1e05dc35884051311185e14e849303c2221c45e88ab1132073c05284930b0a0f9c45f8339065605dc1a38405060623042058d4087c7167c50684ad089e124c27d8507046e0f9c30b832b06a21a7c35580a507460d1c3b9830301ce0f8a355c94f1302039c473469f8e2e0e8c45e429d8ad20a72265c4cb13260d5c4be464b8b3e185a265c4cb0b3e185c1ab894d117627ac4bb461792a6230c4f5898a899721541ab884c81ab03540fec2830352023c2118e7481ab132c06a8a0d041208342278493021225a40fe83c7061a17c46d184d393aa0f4443b41fd89620b842278109108a191430e86470c32192c35585a70c9a1a4432485e103fa38ac1f989df06a2124c1f389db138a0ce42c741fd8b4e225447688a91146207c45b84d301f2073c30b89b103fa07c4012847b1555132e1ea84ca8b8f0c7c1a3458f82ee1aba26dc27304d22412265c0d5141a12b4104820d089e124c422864d0d22132c26d82650b1e38ac4d5835713bd163e476835711a1136e2c2857d0ad6141c11583eb0dfe25a46b48bcd101a0c043c183a28997102469043cf87c20f3a1f3c309061e17c41f2429d8ac60cd414e830e81ab0354506820d0412124c1f383c7061a17c4201c3e107ae0f3a1f3c493089e04242d081ff0c8a18dc32686910c921aec2f082e1095a0a242a380b30b0a15f42588403061e0c3419a8339065611fc2f881770996101426d856b04ca08cc6ce83e71a41136e27d85070a3e3a8c1d1850f0eb5100e22781090b4207fc322864d0d22192435d85e10a8e100c13285690466348431b82e10b420a2424980b30b0a12c41f285f106120ce419581771b3a10141f3c3e70a1e020c28f869908c2136c2c7881307e62e14439458f8b421fc407c8881021e010c1ce80550a0a1a7c2e344038b42161414e84fb0ac6147c1f2850f1a420f9c2c78177080a100c1958a248b1f0ce4199830907660ffa1f3c3e707e62e144ae43e7914a102c453429d892616142be856b066a0f942f88308821312b424985850afa09fc37f81b9044208ac22e856b08fe0cd418440d58b4228340ff83d501a9037e0f583e681ab0a7420486450c6e083450684ad0412124c06a826509c609fc113823307d6037c0bb81090b1e106450389a90d5e0d444cc41098cd61abc40e8357116a22844498e4311d1037e20486490cf6113c249858500e60ce41998089017602f4046810908321e4c06f8815113e27bc4d0892305ce281a44fc5850b160e8c1a384f9057e0d74532481593a60d5c4d247938e721e4c3a786170ec9042632386190c9219ec24985850b1619ac084834708b613e415f80df06ba299444f4521933a0d444da41098cd60e8c39083570e31035632486bb0c8a168414484930b0a15f42b584fb045608dc290851f07d6143c40a86ff03c225244988d4b192234645e68ce11a6e031c125803301aa07e4084493184d2099c44146ff9c461bfc706458f85a604f422accb106022e5a169cc6906022e0a06fc5910b1e162c6d6845503220f0423f80df09960b4c01048b383d6340244dc179031202fa422c29503fe1694498481d919a22b444d8e431111205642083571089204e40e88151022390c409489f911e227c53088b294cb14341d54a61839e07ca498c8ed04e624c252ec82701ce246a52dc2a9054e0c1a2f8c47f0be1295e13887e68fbb0d4c4ba4109821216fa3dbc40f101509c63db87b904e21f723fdc7fb1cad2956693845c8f6f09ac13b87b694a7067c0ca87b881c303841ba46298a1e18a2169c0ad1b5a0b4c0284a4d869a200251ccc77005e301a516c5a11b4d113e154844e944b0ecc184444f8556113c510c0a5068d18a62d086288147028c0284a1d805237640dd42e9943a0c041748bde943b2fcc1758d88941b069c5064a11818e16b2506c19b0342205a503c40f0832269a4d0c47f05ad11162218444932b2654461827112cd256607d80f912b1111622284ca88ab16442c7858b00a20f1415689a0889f113c22a4a038076024a24dc49b03c521c60358190879f0f3c43849fb836e)) (q (ReplayFast.packedGroup 6 0x92e2cd8117082a16da10dc2691bfe045474c421783be01a44384143833e39b207ec5f30679032e23187f080fb00bc0df860100f9002e0db8206800b04840b040018002001410b8136800300045468041050e0a4c1528ae9060a23cc47d800b146e04dc76380e515ae092412581f915fa08e40ac8b29110611a426f8199037a050c2fe85e90c4a16fc065821a80172a3401781bb0bfa36c407e800b060a138c02040fd951a00bc77683050e5603f2182c2a515d200045468041050e0a4c109830515fa08cc11a8a63026e2ca40198eed063a17f4218851d05461c9c58a8dc115ae092c12681fb03f21bf43a0819f0b42201a28eca8d01fb03f40204431808206c4149873311ee07142d643058002092418242a5854a08a453142a585223b6c58c82a5151a01840178eed0082032407ec8a714090006546804103620a44149800101fa298c09b80331dda001447a872f038a06ec2fe85ad018e03245748edb163103f6000804105260a4410b88f5038a10c477681b1151a00bc39781bb0bfa16b407e88fd01ca08dc5928823120e2ca40cf85a10a3a2552218c291042e2a342c48581146e01845748ee9140a00a41198afd03922c6411b853b16522c842b585491211085e218823315f9000614888f9000a018409b800115d1001654680731d963be2000c005052223e42188afd151a010411c82171652189c1988db30002138e35e81cc800b0a4447c843115fa138c0028ae889c70a4476d822d163203245314005951a00140638a6304722ca4234856712d110c654681e9060b3b2c56b425387c20d6432486bb0cf617841ad859f076203ec4a9830513621184022895c80cf2a7c033843106722c8a033ca191492094c5b7846900ce2d143d78ae101bf02dc06f448b9cf21a12033c25316de11a4524805d0546122c0178067035e06fc2fe85ad13a60122129c2530917010c56442539492094c5a287af15c2016c5148b53054a122c4e980cf09c629d2129ca490546017424589d304a5138e1188af4891700bc03381af0b6a17346e9425380922922033c06708622c8a033c067008e0c0450c406780ce28a45a982a5035e0ce4524802f03d607bc5708b090f5e12642718b45099a011c150804900ba1194189848713a61a8412985ac80cf019c57081eb091629222dcc6670d35122e5708333168a12441518b6f13aa11a40d78a190052177a218c3a705ea2862033cb6f0f5e2d142de80671492017401989d308d206bc6eb87af168a0a8c2d68ac904a7010c50c406796de16f44e985b90f5e2d1415189d508d2019c1298af5091625c4218448b806611a46eb425380ce00cc3d78b450546275423481af04a6079424585df8bbe25c618980468eb711a455f875a8b7b011c0248a4906722c8c4ed83a68b732dbc2c38187161207bc52480670932079412f897116a616e42de49db85c20bcc2638b228b73275423489d300660e2c6ea82150c0609e42dc49d38192031c4e949d589be13744e9caf512e22d4a1b3c4dd06cd04ae097812a938b04c42a2825e936b11b42854497855611b424b412b825600824d0c33508091b361a283470b0a39ea2a0c1310d9914f629e854108b9267e25f8dba933b11a41c185490eb50d2e052834a932700f415e4497892e11724c1c4d50b2525d600c80f292d3137c10c4965854e0ae452a41198c22018c0ed81190b5925861c081c68da7009402a45e7897e1b4c30d40c3818a030c06385e689e713cc2778592929f144c2c984f3078919861c18ce88a470e1c67e450d9b520942274c4e909ce164a270c19704f201e40a344cf8346121613a8da687e303bc07880aa813f027c6df42898b4e069c0ff86490d76143429188e901f6253c242850d0b4e069c1448351099e0b940ff86490c8a178433d869909820ec44cf84e107e20324022866092bb192433d83b106a63bdc6dc865092ab39b4087436389320d8a4a9c50d07a6148a4a7c9b11b8a38ea474c0fb0a1a16840ff86490bc219ec35d84c1133e0e2c28f43b181f60f4c1d847ad841e02bc26488e887ef0b1474f43af89720a3c324864d0c8a19ec3d6869907ee0eba4a4c16300e604da498c0f1012205a2482c4810b2523be19e88ed88de0af2474c3491c02081a460c443057922de0d18da6915b11b4454cb55095d215e42b8d828c73110c22584ae8297065c13c80790295187e24a84ae82df099c0e785a50966187c0ec816f02e63a5a30fc61f0c3a18e4322825102da37ea150c2a1008d229e0d7804313f206ea451c26b11dd228620c840b1181227e20c840b11d103de1cf80f68a77056c76f44db8a76136a44cc19d14a518c629f863089eb040c27a43238a820c8a140c2811d19014e0128052910306d454a40f581f203d22f8c59f0865134e01785f0879f368c1e784d290ef35441d38ce090e71adc640839506f632b241acce518a207ac69d41118222371414a4819906a21cc40c81ed18320e1c610487383de07a461b8387187d0e9e23583a690bf0e2c62a4855981e07b465d483590aa20d242bcd95071232e242ac1e903de30d23c1c8550f0631ea42ac387073e31d2429c91d06a22462427c46505de011430b45d3804a174a424c3b301c5211e0328aae908b11a434f437f86fe0e446c9483f872e0e3c1be8ca8906f132c4894835999207b4609482783de07a4611481f989a) (q (ReplayFast.packedGroup 6 0x16d438f840b0e3916d620784190f21165e135872c8aef15dc38882690e5915de13382730e29133e398877d04de1d7a125c7910e3a1ce43b9879700f2092a21dc07904f2092a21ac6f502621bb218cc26b116d002e05784c90015025604a87130e4a1d1c18c8e2d0e9d0c662cb8700812b025414187550b6a1d1c3a789b90e01025600e8015012a1c4c21a8319012510d604a87130b6a1c9421a820f0dd615dc266807918a2309423284ab0d4a1d5462383350836313a21ac0950e260c6621d81b908ae0c643aa86ff0e8e025421a43198b6a1d1c74886470d52169c04a8713037206dc20d852f086a149c12e4095812a083404a875306a237bc3a64095841e12ac37585b50e4a1d1c3aa859b099e19342eb83190b7a1d1c37581a3041e13342da8359012a02dc2db45bd982202dc5d145b78e4a16d40db80b983d62eca04acc11184a314423d8465090e182435080b91b6202540e543198e4a1d1c3aa859b0dd6133c32485e1041e135419d833306a61d346dd8345030605ec0b2835901ca1d2c162870106321d422dac7250e8e099c13a8745086e1d522cbc3d90e9d15de099801d002a1bac04980791821159e2cb8eb4826304c42b3443b88321d3a21bc1b9036e09fc71144358e8a1c4c21b84350ea910de3a2871304d2386421b84ab0ea510de1a883570e9a1d2c38083d10ea2035409a4435833209a42958e528433143c07c85e10c661aec087892b0a3e039475441cd808600a40e685fd1baa10dc21a82190c163a2a0e6cdb10c4a073421d8218893f097c12d849d0aed0c661e883188927320435b8493093d0df61c9837d1ae916c61c7838d06f235e22b3c1b9036e151413145378332065c377452f8836153a28ec17702c114362c2856a855b166421942a7812e14dc27042438342167c28780f90485026615382ad07d60262271c50f0a3d0ff62c1856a82db05b428642a9904e2152153c2a705520c221f9c59904ea34843468e88875f167c1f943679c6a17c218cc0fb09810b9e13b824a843b139410e42ad855a1c341ec83fc855b0f841eb8708849301e42db421d819e092410e8daf1bf90aae092825a801b00343368318835f06bc017805d1b99070602e8be481330a9c15482e70132296c3ac878505561c1c287819f0b4203e40ff86490bc21aec260851f073e1e0204cc2a717ae0aa46b88045055a35cc58e8a5b19d61d643c282ab0e0e35f4691802901f2143c2d0819f109e07040ff85fd0c9216bc6d8866f0bc21aec3288ec50d82130428f8099075e23a40618366893f32cc1c48d8e89270f1c43942ab85561dec24f877106a6083437842ab89c60aa415583510925138e1ad86f0893f0aa41558430892728843b8447996fa20745bb443d9b1a35ec1c38d98886312fc1a243fd87c21e521fac20b03c50db627f83db11cd0d3e07d85e10cf613041c283ac868315742aa8592860f09ac75a42b7892612542c942b386b61f0a157c2730f8d0a961528c76850f265414388b504ee25ca143c269114509ee3fe87d2847313ac1ba40a79ce2029c6458393192d029e1ca83971aad01b614980a700da0642118cca1071e3272117c031056508b602e808083b70aa4165810307820db422e41c988c611ec3fc41c788d616c20e1c35310d506fe052899e826b0b141a5411f80de127c0f1411989e60dd2060c2691bfd01860608af11dba2d340308b5d02322c0c08f8a6f04622a645b2899d08d21ad430381bf0379047e54c80c115e23b745a6806116ba0e1408c8b03027e032401980ed0bb6180c0df8eb2823303045788edd00c22d745a6822f045a2a645b28a6f08d200cc1c180c90eb6106c10a40c181822a62030c061066a0002062c05d0681030618380c1160606fc02081b105220a1c14982490e5e23f447a88f903f207ec11e823f038a284c4118b61120e00a40cf81c10b4217f40ff86490c9a19142f081750d32043c0318119026a0314297811e837f07a418340c18466018400080c105460cac59f40c18182290c54c8ecb15ba07ac02d8a6f018e00cc02088a71425030603083390001018615781c300c2030411c8136818301847658add153207ac0e180c116ba1a0c11c8a6e81832a647658add03d611ac01b81bf0c0a19642e885fd0cba0adc4238e61069e0aca030c1c315320184578803708d62c0c13d81c7060e07bc0df85fd0c4a184402d824903b607246fe843d169a2cfc10e84eb07fa03041ba427b83860abc11b8136838f2d7454c81c3006e11ac2c4818503de06fc4b086830c0a2d3453785d11d560fd42028dc115b9070e54c8b650386071c581827b060f3b2c56e427b88d600dc18386050cb209ec5ae85fd0c2207bc0308af1049237f415bc32f167d071e5b2803708d60a447658add03d606fc302865904f62d742b481c7073e3b9c53741c79d962b740f581c684f70e6415b41c3953200dc2358a4303862c0c0af8b5d04f60e6478041c385263a5456e806115e200dc0f481c3049217f43088dfd06662cfa030cedd169a10c45b28387055e018423c822d160607bc0e344799dba2d342188b65070e0abc030846b14de032423c8227160510c676e8b4d055e018423584fb046229bc5858389045e11e4581432d8852399a18ec4f104490c1e2348956860b029470282c511360c1c1968a20854b0a941ce83911a090a9668483971a01) (ReplayFast.packedGroup 6 0x46c025808f009602546cf84b1023502560258423001901ee00587910ee63a7439c4075814a36ea025c07b009606e40db800d1c4615dc398404b80f61c440cd81b9036e0034711872d022a012c03a81b9036e0034711872d19aa32f4394800b03f207ec14780c080eb01ec388819b037206dc0068e230e5a04540258075012a1cc40058e910c8a1874059820d0e7a12cc100809d06ae28745d8409580160a3c22d844908ae11440fc87290e623a44326809502e901d603d812500e9030611f85a70e61025607c856e80f7012c0dc81b7001a388c00581cf018201ec0f580950dda04941ad8768824b12ac0064095841a06e40db800d1c461c540dc81b7001a388c04a875f037206dc0068e230ed23a4432683510bde1d8c18a858f0ecd02560dc81b7001a388c3b4845b017a02ec3af8e910c9a0d441ab85ef0ec61d8418a87670a72107c18f8e811d0615ac1a383ff0b220b14316407b818206e40db800d1c46002c0e781d100f601cc6ef8e910ebd01ee0dc8cd5197a06dc0068e230e2a1b740d68c11012a01e403d84ab0ed21d7c748864d06a20d5c2f7876302ee2e8c35780430da61d9c2e08a11064d03060dc81b7001a388c00581cf0e2a09cc3af40758dd20d6c39e404b80ea012c0dc81b7001a388c0058149041a1cc436d87110e7a15dc10d84b3024a03020a4c1b9036e0034711800b0e621c443748577022a025c7488df50c89046e005809b83ee083a03ac04b037206dc0068e230e59012e0dc81b7001a388c005845b003e06b403a86dd0ebe15dc08d8e911a1a34ac66380b30c8a187443d8763041a1da425981d9013a026c1ab8761176600a402a85c10b5e16b402580cf1a6234d41628e0880eb052403a811a824b1914298852d0c3a076404e809b024901d6136820d00ea01cc4a5815d0f321ddc2d185b50a4905760db800d083e34e420c87731bb63a4203ac26d041a003403a877902ba1ddc2c783510edd05760db8115001a14cc20782511a7218f42b185ef1a7a16f41934075836e09b46198075022a00340058e911d3a191430e863704a215d4298852d03b202740ae858f0dc204920aec00b1d22191430e81d9013a21ec36f81248293046c0a482670e2d05260db800b041a1c8468684b30db21c5c5d98e9102de010c32285310a5a049430e809b03b104960db8cc7037234ac68681ad1a762ecc23d8465005217dc34b85bb1b66084c745411b801a033600581f70956083a006c00b037200740d681b7002a0a5c2f484cf024a05240b6815d012608f418383fb07da166c2a881cf049a14ac32286471a56331c619861d0c6e1aa4017887b1d5a09442a586d90e3605cc066811b06620c7c0ec81c51a6612d400643fb88361c52183c41b0e2d06662248457095d05b62248457095e0834005829702da073c0db84cf0892115c2578149081217a422d84d5060e0fec206842d0eee34dc093819887f70c1c0db84cf00160a5c0b681cf198e115c69d8465089212bc0dc8d2b0bd214ac1268149081206b42cd8e910c8a191c31b86190d52390c12881f30a96033408d8073005e0cc46cf8dd5038a38e42fe86e10b590c1e14b800b02da073c26785e9029206fc74886450c3a21ec20b8788837f1bbc1a9876e833338e418f834502f6100475e816482db04942f48149082e1d920a4c00b052e06fc0e881d3024a05b43af8149099e17a40cc8ce303d6313c6b683390666023c6a98d610dda0bcc1a985b8837f04940b6875f0292133c2f481b71a7206662108767034e19d20b6c4cf0bd20a5c005844908ae06dc0e7824d198e34e42578335099a34bc2358d3b08f60bcc317869a8293049426785e9052e002c0a487170e2a073c295859b060e05b472941498332049426785e9052e002c0a4875f039e0454756863d0c7618dc2f786210d8e13842b386ef0ef206fc2974149852e002c2f486c30c8a191c31b8ead0d5219342f78125099e057404a8148837f029471c4199852e17a426781250332002c38b871f0e2a14a40e78e43023a05bc31e863b0c6e1c8432186210c8a0fec43d8551062206fc38d4199824a133c2f48297001606643bb87670b36073c3fd4199824a133c2f48297001614a408b81990ebe073c756863d0c7618dc2f786430c421b1c27083fb0ace1bbc1888779037e14be43d876e8333133c2f481990ce908f620d8536824b057411e85e90b3606e40db825b04ba149c0928131099e154432386a90a9e14bc29bc40d0e3d08f60dc81b704b6044c0928131099e17a414b800b051e007400a87770eae1c5c20a815d0dde024c29b8079054e309411e8c4082bb112422b815c899f17a414b81b9036e09d413c84cf05561c5a2f4c297037206dc3be85e904ce09cc3b582ab0e4517a63be875d0e1e1e7c0cf85a1145a192410c83db0f2d165e29385290a5627ea120c6450c3a1934147809703461a4c12081748aa3166c45b86c30dcd0a5e3a185510e62166c14b86490e521bec39f819f04320f6c39c45518e6206e40db859704ee096c0928710829306e40a4855101ca3a9a2cbc5970e61177e3b5840d0ecd16f627d81b901ca08ea126c00b036e073c1378d0c812b1c5403c86ec8017025410485bd00160d4c10586f68017002c105878c847f093411e823f0d9d176e1838675086916f604a800b06b616f22dfc4190f1116f61a886f28b6f))))) (q (q (q (ReplayFast.packedGroup 6 0x12632e866f0569011e3e3840d0f8500d670a803502360a840d880470626015c0da84fb1192012458f89e9142a0a7c34e8463008600ac15886530caa3bac6d885b3033a1904360848701f2143c04b859d1272147c06186bf0d7216b40ba861d00c637ca024c03500ae0c3c0244035836a00d41b04057808e015c70a8a9b022f10a41e74057823611c40d6818f02fe10ac08b82bd007612ac02b80bf0bf5045e170805788ca06fc02b8e15036a046c5148117169e032410a8235027e2c1208bc1bf00ae0c4c2148403022d06fe072848f023506d60d684ab006a07342138351113d046e2148427085606fc2f9832b00360dc408d81b516b60e0459541b5870606d20d6c035039e06b443441cf8816109c20c841711d506fe01a811b037e073419f81cf08161064213834d119907360e6841303a506fe5a58383037d074e213842b083223620e7c1cf07060de41c08b3916ce0c0c59541bf967a29640df41cf839e0e3c1cc81bf14b22d3c59983031635073e5ad868716710736213842b081623620dfc39d00ad046e01a81ad023621a20d6c035084e106c344411b895606b4207811a835b12ac01a842b030f23841a888d4828f0d4c4c0411780662aaa01ac117050610240c3817f006a058c0478146809310a41ee887c806b045c52c815901ca012401a83a880932964072804914820de470a8a44806b06b41f78409009200d41958a3c836b0e6458d41ad809229020cbc92d081a249a0a4c417081624ba08bc1170812061c75881478856051c205840d138e0d4c4044147884e10ac08e83530a3104c620b89c0823b201420b880a822f10240bf818702ca059c19c81168237109c2158a87138100d60bf818702c600d40728048822f161c2bf80e50092123c23b8034822b13e40e241138552343461281eb1979033e26b8982819b128c25481c480f701ec1a887a080f7219c1eb886c80f301e441c83e1128901e61eb83d91075007611282270ced005600a807b019a1be200ac0cd00f600540d1877c802b01ec00680150ed604c413e879d0e46045c3a180790efa003413280cf0c9a17bc00e40cf801a099414a401d828e104c125401580f61d0c00e80cf0226045408e87230f3a1df400580970ae2116c00f801500e60c7c3518421029223ba067c00b012e046c005828f02ea033c3ae411b8016073c00682650c4618f40ec85751c99033e07c870e80f701ec08d86ef003a151c006845b002a033c03981970dea04c418f8e39050a060c0bd84210d46058c20088ef1bee383a0cbc00d04ca166c74886470d52069c20685da819f1ba4377800d04ca002c2cc829b034e191c30c86a903e6176c0e7840d086901ee2a3801d001a033c03d8285026208f203dc00d04fa0d640cb8547082e06b403d85de835b102422d801f063e049c3518149829210020cbc4170efd033e08d801d032e033c210831f024e1a8c2008527035a0d6422d801f0eda05266fb8e08819f12fc0058097001a099414781490e62033c2cb877704fa1d7c08e8e4d0c7a1a443218175055a39046d2835906220e943b68345058a1dd20a4c00d036a1cec370827d02921d9a0dac1a3001a099433a41978a8e00341328285034a04c40cb87170cea1c7a0cbc00d0a8e0a140988265037206dc0cb856d0a4e165c29482630e76044c1244197801a151c1428131032e06b43bb8599029506b60d2800d04ca394a0cbc00d034a09947298730819f0674381401d837e003400e84370506033c38d876f0ec61cdc08a80790b7e0d9200ec1bf001a007413e819706a61e3a0cbc0cf0ec606fc39b876f0dbe052600581cf012e0524322861d03b212d425b800d04ca18dc12786470d521864295859b034606b42b881f10a9601dc2348e5d1551033e1a981be803b0034132801d0e2e1c8c2cd85510c8e0a14354871d02621c7c2088e88803b06fc006800b08b606e400f801d036e00540cb86e3050a024c120870f0f2e03cc123813100f2039c1ba8bfd180a2fec5ff8bf91816074c06784e508f611944404197837e0c5400682650632091c09883270c4619342a8801d002a024c0df81970016025c14781b9003e1cc43bb8079082a045c04f84e1054e1c0c0da80f30bda03e45ff8bf90baa07343564327832e003413285ef064e1cc43bb8079082a3742193c00d04ca090403c82e70e16092c36a879a86330a140064315837e003414281310e6e1c6c3c7876f08761e2a0dfc6ef037e1be43798315033e1b9218ac6e90dde166c18a86ed02621bd420686ef0b3600341328da70c8e1aa42ed41bf8de606fc18c84370dd90c660d385a70dd20c5600682650016073c4818da684830034142813100160a3c39d87110e861cdc3988529022e1b0c25c859b0c8a1a641208728809f06140be8948809b013c026414b882a052a183c0ad00410a5e23f89048133026429e412b813204aa002c0990009048604c812084a302641f8424d81320e8a050c099014108fe04c84c2843702647144213813212ea100c0990d9507ee04c853483f302646d64021813200820e2c09908b906d6381871701ce1dca0b9c2f3045d04460cf811082df01ec3b2416d87ca0c320aec1a303fd05262cd8318824b0e3c1be40f58a7226fa065c46b019502ae04c81f7001602aa060c1b501e9027617089f2812b0bbc28d404b872e0dfa006c00d0956) (ReplayFast.packedGroup 6 0x16b22dcc5b917e60bcc5eb45b986020bd46be45b598d2306c61685a9170516b605782068b531194563847b1575167601c80d101de022c010459782fe085428b4595801e25d2068c9c30912034c06882b51cf9164e1d38d7e8937081424d458f849a0d1222bc419082e115a1c8c391046114f6229853c8adf15bc66d458785ca25da21bccc7086e32f214cc4ff053115fe3c187348aef11942bac47b0b9d09c6143835b04e1051e0a387e281bb03741a8835b100115c607c895a864f33ec63b838b1a09080606c820084ef0c9c496890f04ee22322b7cd2f09a6311a0abc353121905460ab815102e90e6e189852e838715841ad81c2844704a411140dd901e0d4c4e740d981b203721a0c4cb068220da196c3dd03f508f6196823d073a0e6a2b6c46d03e2154c257456791c20d6c3df45618f620d443d445158a2a242a2accc67027632ba2a8cd7d19620e7c6cd454f8832105c469454d905e24b22a5c35b0f910df61be817e8a870e046c7400388ca000a29fc2c306b60b943f1453d888e12ba24bc497067914de46d83530f890dc606a8370805b28e40168c1a89c71f441a98920845f0bcc117436d8b2a0db2002c00d000910ee177843a86c308341b044a18b42138a14bc53f0a6d04be0978296819b033410680148917129c250820d002a07121e5c02b091506be15181ae869f0f2c1a7428987a60a22109c21309050fc6292891487230e341f842318a7a0e44118453d9af635fc1ce8c9a87e30e4c1f8439b870a0e6c6bc40dd81ba05d229bc22104b914d610f825a8533166c51982988a6704dc0d643f9837e0aa2196ce1b07f2389c11e421b894e16a410d81fb06590fbe1f7817e8a6320944188937102114be444891f126e242a296c4eb047514ae70c84f28a3314644124525912a09dc499451f84d23ae228dc0ef01e20082135c26b11fd14664188277102102fe0d4808f017d145648f82771111142e5e683011ad113ee5d181fd178904b609682b4818700bc061412d824204b227aca07111113ce48a8825122e1ecc48744f188c20ada095c12b08010a9e0c282a689d330740f68cce89cb07bc0f48c3a80930e1402444e1988e336c0f58d2e896f3b2c25b44cf9a72313c0f58ce28987207c2618c3903d2306a261c1ed03de333225dc46d036912de5448a3503d62b4a25ac9ad0836232a259c5990dad12c6207893713b912560bb83fe891f063c079447f92fe26f443289ad136e27dc46942df8bce186c00b82de836b06d4285447787ca0c3a233c515090511760e283dd8a2a0f7222ccd411166319a147c28f140e234a22bc40b11d5113e23282b68893112c16f443b88ca00a4401412d825a0a1221cc2f507cd10de66f813919b910ae21484248273124409c4429850a089c209413980ca0cfc334813884df10a421588ab04de231a21ac0450086345a215c26704ea22e2214c27304f209b44b541ad836a06b411d40ff81f203fc4e64427807a23b220fc41f0509076e22c81db09e9098e1f9826287e30e4465b4377844e08cc071416b852205fc0b583f083a70ddc0e9441f844e098a20ac1f1095d104624e84108827151446f4107802e041a208c25703c1100e0df8e0886430c846dd42dd806a0b721ffc1a902c50e562ac839487f7248c1b7439b873608f21fcc23d073e386a1f9c49507e314fc0e243ef865a14540e243ed881a0fca0a5c59502950f7616584828777102c20b8990823b0474205840d10110eae0d087a487533884179830117ad088e11182630a8607121bec44b06f90e961a887f686d302641b4438987120e7c63243a3837e036e06d8e08872f300c606838718090e562b0817e81d73a7c0754391872a0e5c1c88d8086ff085416d437d88a6145a1bcc4990389041e00d810683cb07dc005829303ca07e41bb425584aa01ac21f437784aa05d2055c183031202ac4248de886e3155c2af817e86cb09e442c436181aa279a1a0c8c304da259a192c30907760c3a157c2af06490cc61a687e08653060c0bd816486270ca418988ba865309d413988d2864f0c9c13a827311c90abe13a82ae864f263c13c88be864b1ee413c87e6863b233c139897a86330e2c3ad43158ab606d2189c27912fd0c4623187f8845f118c317822e856f010c23d8efa856b02f405d817482e31a3c345867b0d020eac1d6857302e20fe2158c1830312038a04ec09d0f9d0aa604c83fe8217042c0dd409d813a0d4c48c42a78b121012116c02f04590a863ee87de853f0d64526429b81321012024c0c9027a00b402485d901d90a5e1928400851f106c20688cc825b04b409480208143028405f428b8cee0382127c0b717a5092e11f82498156081a123c4610c2d09062338e32847b08f41208cad07323262120c3810706328211ec44f196d085e25f8dbb0692266a026c06b02e900d601a804c842b00d414b40cf806a033a036c03500d907c601a82b6823300d408c41d9806a0d020e9c035042d073e01a831c839b00d44a741bf806a13ca0dac03509d106b601a84f081b700d406d419d806a39920c8c0350d9105ae01a816a831f00d46db417f806a164a0bac035032104fe2ca854c8237047c709411788720a2a061ced3065101f609d81ef00f900d670a8117018600d458f40c386ee0e9c54d40678bfe16cc77b406380522aaa01ac035066a019a02bc01b03c9)) (q (ReplayFast.packedGroup 6 0x8f40a382c30ffe0a742d2835b0c92158410c87da80db001c19c830880d314344f340518a6e0d6c0b3400782160f9400181ab078e0b8400a820f07ee01b4237830305760cac02887ff000e08a407980c501a6187c21780dd0802097c13885ef07f2058408e400785c20e8410781f7000e005411d8069040a0f741548095016a03fc0a781610832059e17e853682c318f41c1824e829f18ec6b68d590207213c5e740ff83de03f444f841908160aca07ecc0918da0e2c63140b58ace14fc20785b880d307dc1d0801500d202540898441016a03f408183c505fe037413784ff1ab903f611282490a1a14f205ac567028e0b0c139835b1892134c69840698442092a028c2931b960edc316823b093238c427b806900a20802036c3e507ee07dc0d582e1067a0c2419283b300da03f47578e010ffe025405a838110320e9c07f40b58ace051c161827306b602d42b740958b3e025413d85cf06aa27ac2a5411585161264415410b866a10241f28003078e005410783f7021608ec244830905960ecc1dc8115084a2714307843f050e093c69e8ce709a6314a08ac4a5095a155408a410b87ca083c1fb833508120f1c170822901960c241d9853f0afe0e243c985b118fd03fe21e8bc4818b1294256850d05fe120c0fd8114812b09ec1ad87a2810b20545d1406f805e042a001c3e5078e005410783f700060cec19c83330122022c192830903220b341d9823b0cc200842fb823d02f6087c1b182070a1a17ba001c3e5041e0fdc0fb83a102660f1c170801502c2053c49881691b420394077806f06060cac02881670042064c02c8003000e021404a80c5170211d462c40c583de35746ad8bc7086a02dc12340959a2e07bc6144085888202145d881ef16f10216022808504a230ba042c1ef016e34741238d1e800f001c65f8c15174e132467b40078882303c5cf8cc5016e0252001c7ff04f6108c06280ff0882000c28081bd0bfa18146d885d1080e2f845c080070109101e3608029010a3162001cc5b1b16000c5f140ff84f60d6c07f40c5880e165c2208cdd182a2e9c6798cf7004a1b0404380c48b2f303c5cf80b701fd108e1ad87d084a319f4563406f87ca053c0b480ef12620054107816107ee0f1c170833d06120b341d98167004201bc0978193040e14343ff80dd04a217bc40c838109fe0e9c6ab425181ba09ec2a5850f0ce217ba0a7c015041e05841fb8293078e0b84204833508460c9418485ab029e0ecc1dc823b04a2081402b425184a2183c29f88191ac90946307853f0bb6165c2f8419185260054128819081ff1e8c3e480ff0fa90256012809489931b0402180b70ba5059e090816685931324107406f9c0201bc08f8eaf0be600841648e9e8cc305a4048816502420b341844655894a1bfa329c57f03de0e22328c349041d190e1ad87b4816b071c5d18cbd016a3392317c4990dfe39521aac3550fa1015e02b817e86ab24841aa892883b315742aa851503b114b6317820e89cb139426743f38af614b2130c3f304c119066038c6b0716318231ecbcb016e312a31dcc4f016e2f3a317cde9040d18b66e5828b04750c666488d631ad60c646704627831a16446dd43f99ab2358469c81391a350b1e16384c50689048e301853e80e3048c03842a7889a0a9c1fc424f849e314a312c3010f75188e6708d6b1a3221145e64603995e36641c58d8c81af035c0938602800702dc001440799ea110466140cb880e032c678846119dd188654e813d14a118466a98acb19c5183e29f80dd09fe1ffa190c021060e0c822fdc5fb0fc90b8e00082e305ea2822300c60105e60bd45fb43d387a6206a0b0c25102c1183619683ee8b1b1634670460b8c162eb21b9c373071a08ea305ccf5012a341a301ce0f01ae113414d4161830605ec0b045b9938220141aa89d882ab05542dc460197b60c046c145fb86a20d6c3f0457d93760d444d14287850e0d6c1728a56860f02a4183450d8afa14321fec22909f10bfe2bd83fc85fb0d443de42f185a2119a0aac2ff05e20bf45ec414f82aa053c0ba45f198fe073c3c987190afd00160be80048b6302dc34f454384760a2c249407d80b602cc03e4523816e27d21bdc37b0bf510f62f8856e880f032c23484651b050e6642688bb12fa18d44a6432d8b0a0cb21c0c3990702101a1c6c1bf1c1d04961c68124880f198467843999a12148c676438d8b620e341cc8406871b16c42a18d7e86f70dec1c6838f1aad0dee6b583991aa1049621e81251b020dec6c945fb9ace35bc1c98d528bef049c20045f1816e311a125c21f049517be29f82c306b604721c0c399070233fa2c6ccfb199a33e410e8cd687a70f4c471452d8b06162c2c683ee893b26a41ad87ea880f0e0c6b9428b85163b6a1bac21503890966070852d06e9073e42b8d7719560e1c64f4057893a096402b81ce872f02642034389872e0e2442f8c5686470c8c32b81c480d33b6c2a280e0809b01a402645ed80020e9c30945e9802618322efc99b03a51756209811f0a810d961b285d5102d0d9613983648b2f02dc3c945158772165a189c3130a29176e61081fd18ad17663f383531309175613a88208b9f1ed41a9888a8b7f0e9c705436f837e0dba2dec7eb06a626621e9c3d311b916ee414882c8b5b07ac5dc40b58d8202d43074475958e11d436044c98992) (q (ReplayFast.packedGroup 6 0x74e0aa81d2834f007c104823b047a0fac1f281a7047615a41f5830305720f941d080d502ee367411d827f050602cc2af855706e2129472a832b080a0ed430685b702de093c30580fd0486134c6a44199841a097c0f381990441046e3358109101a046c14a423d8476007c19c83eb07ca069e136830883330d44480890d0bd6222a08dc64d0d22069a00fc2090166007c08d8199092a0cd411e41998166066411ec0cb045b0c3c0f1c15507aa074e0e983a71a461a7c5eb41d399d6330443f8baa833308ec1068177050a18e42378199085e098a09fc1bb0c0a1744040822d001228745f3412d8186002402e89e517c9046e11d8265041a02ec05e8089011a023c1428339061e05542d5811b0d6210ac0e981e282370f54297811b07aa0a3c09f401f841208ec10683c7025a226c0bb801f007e09841f583e506ee0c24162823d03520664050423d841a0a142ea8425047a081c17284b1010d06560ae81950a2219fc33c864f0d160a541568916832b3864488410b82160652133ce191215042e1d3810b09a61a7c5da4195874e042c34f8b7e803f007c19a8494803f05dc11d8285003e104c2a2811f1341007e11d8285113608342d5842507d60f9415c830304ce160c2c28257078a0f7400f8118827f11fc0ca839908fa0a5432486470d761aa4138813f0ae6278a138c863083a23420cac85b119625dc4d381950ce9099e0bb820d085e099a096c2090476023c1428339025a09842ea412d8672023c04680730476109413083eb07ca08f4184832504e20b3409641d383f2074a138c7970f221c74173877284db0ee41b842218442079a10fc01b043e10fa08dc11b0825078e20881e303a5099e1ff841e83c7041c24d837d03c508061a8820104da22bc13388bc84db09b4139896284d303d431c829a814707e4051426187ca28941f5425f841a16ea06dc3b701b507560ea89168203256442e8101108109461de848109de145a127cd8517d636444278cfc8497010450f82f71549092616c82d7001e2302123c419082e225a121c38b070631e465a8b99109e328a111c1e7040e132c133835112d9040e6ac8d6d0206338a110c8931c56244a10dc471132508660068260840f26041a8898a840324344458269120107661f983c4839f18bc217401783be078400b8448837b160c2bc856c836f149413a827311e1069e1d7852106ae0d344e441a3834e081a0aec2e511f5051e25e83dc8217309c0f58d0e815716b45d54005800a0054055810b08da156c2a98507041e0c3c1848293047e14540ec4131858a163a085c005021608cc055856904fe0c3c18487ad07ca053c1d9823c8157001429e89b5061e00140858233044e0f941078309064a0fdc1d980ab047a053a055c2930c720cec098803f015504c61978285084a28942a040e38bf60d6c43a4005800a129c184830f09aa1334170801508ee0b2c10d83b307720cb424580011db206f428383fd039d013e492893f12de390c4e8400589520c3c1e3830909ae135426682e1002a0f9416282cb07660ee4066816b000a013c11b823304520da4172811d06a6038c0ae840b1395038e2068130809f00540db865705ca102408e8353009e12ec11e84e3138e0fb44e040058416005426a84d709520c3c18483e507720b2c0b58e55019a0ecc1668325058a0f1c26682e1000a039411b823304520da410085270b12167410385d901c610341dd898881c7166415684b30d1e038c40c81a281c72634428821912a1001600a81b7000a01cc048808b0a66089c0714005807e36740028235039e051a002c005035906de14281ad030a00040de81b70b7d08764f088790762275a0d1c8fb104a24541b68916829726344c787e31312052c45f415d83462784404887912be168410c864902b9068e0cf81a30f55073e06581ce838f26344c3895110a2071c1d84207834a0eaa101c2751ca5071e692892a837b010400081c7154206f4309420185960ecc27c80cc81c7005401080e3012507660f8837482a306b40ec40ab815605420fdc5e9138507963e887b50f921f5c3ea86350f45073e2bf81cf0aea31fa0edc3e9102d06f623d822e8243048462641b7865e0e5c2124193840e0ac41244191992a31c46428b8d1802119406f4121988630e4630821d18b901266b38d63189a357c0248c9081c7048407140c58b4203120c7c3c70721007e00f822282cf0f5c1214161898a0bc20a2c59b0909048e0db837881ff0e441d440dd888e076a069c1e503c503161ed8144810f115c425407f81ba314a034c339061d000e0628003021611bc19c82bb065601a41078349052606ac043807f01e6063c10180d280ff083c1a482930476367406984991c6210bc06c854701fe096418c80510246053c0a0864080d3042c23780c5000601a419582bb06720b840998d9f02d203bc6dd820f03ee08a4124842f050210fc02c807f010f1ffc1eb814e80ff01b403f8c1b170631a423a8c2c80ff01fc0f78d691ad634645e684610b6101fe5d58cc11a0602dc01286c1010e01fa0a7c2c306b60e92085c003061d03fe70985391d0a10fa06bc0d7088e383a06ecd3d03d6339a069c4c300d903160018335061d02d605b84fa812b31fc2bf869f0f2501b6331827a800f139427484ce800701b400383390676000c50683c70bd20f944e182c50766) (ReplayFast.packedGroup 6 0x46e025860280130bec231800881372e7465c809b18f5046602e8025016e042c43740098b8600241e5409b80520c04641847b08ca010c08c8c0d016e0adc02a84cd0b8236c40e581f70135046608b83391941045e18083a6811302241f74115816e13c2086c18302f6058a085c65d0b5e011419f81170581041e0fc81d8820b12a410980cc8187008401a81f9020a030a042c30b0cc90186042815f00e60ce43098237020e0214085810d00020e4c030838700823afc1f580b30a760b841f38a0e821b0004039861308d62c3c7638ebf15ca02cc30081e90495042e03983390c260ce45658000810b041c75f8233046e041c19c80730b1216442c0856b0c72023c19985ed00ea0b8404282e2820f041c030820d067200141ea4107841a0ce400283ea82070ce4002402f805e07ac730404d820e0132078c471063503461cf824081370c04232820f01661a7a031ccd91a26353c2328103178600a4180804300c6311405b86d3056e17042668db101361b02031c063191233646a78d1308f62f0c180846501a2353408584cd090e182435381f70c0e1b140f480f08217353c5e18cd91a26010c08581f709b236c46e4410b8206083a031ccd91a9e344c5e1830108ca11ec563850300c617f42ff810d1b6216cc74584871256143c26887e882072bec00f40f5816e10e2078ce951a59019e23286c505de019a068c15915f6034206dc0db02e9038601781d705f1032e261807a81870f0c1df857b0b06101408c407b82d201ec02c40bd8ac612ea02cc0591126030c3214059841a016438880bd01c2173c15d80f10c560c842f480ca818702f4446820d112601641a8888b01e202942058dab1121016640880c300b2224a061c20d097e173a02cc35b0f6a0834449805906a2222c0528887112a0f8414482e5111e0b142e380c2817b222402c8359017903c6078831f11220cac07088930b460d6c3da834b026a204415f888f03420f44219817106be2232078c075068a1ed415f81a506b20d6c4448893058a223c44684ab0792225c156868f0cf6144444140e1841a1ed41ac8811111208342e78309058a223c10688870f6a225406cc2531c75032e20484bf0e22030c04cc31f067a3a0416382b90131030e448840b111902f610687b48173379400f40a187c206841b3810e812b266c6dd408d923a0d6c3e6408982c20262042c59505b5015e23c808503de02e200fc01f011a08cc0068057035203bc07880a080af007c11482330412023410680b30912186c0bb825b012a0b84044830f0612015c1a083e5058a0802044c229046605dc12d800d041a0cd4195846f06c209a403a8089007a372c44d80b3017a042c0cc863e817b02cc1e383e506060f1408182ff010e103c20c84b11311025611482330166109c05d809500ad02ee1f581548147023c0684095862619542f1408d811e034400f408984020d0203dc07b07be156203dcc91189a04f46b3405991120d5c44940578196013c02b83a7197a010c5d140578d56013c2e183a71745013e0b78cda803f007c1138057009e035400f8227042202cc03d889b02ee0824044805905c20c3418782bf06560cd403a80f505fe03841e083cf0216023404a832703de190204ac20d038e09cc0c3408d9b3a083405981e7064e1904096813e80b302cc02c80cb03c5016644d80d5041a0cac19a807505fe01641e088ed07aa092400882e90c36130c429405982ee3b6c26d861b00b20f5410680b30216042433583df04e6365c68080c318cd022600f804f00f6082444d80d5044e0fac0448309011a15740a8408d81960b840bb80d5041a02cc19e83e504c2047c09a80951c06079c111811a811312b4181833502da119c08a82ff078901ee0598089011a0ce4065822d003e06e41f580bb017a028a027c01f044e013c02bc08f00f5013e00f822704220834059805701b2069c13b804f02ba130c217845f08de074a0d3c20d0166042c1ea863f061e0ae419a842f033310b4003410b8a16188a06cc05701b209dc027833b067203fe152823101fe0e9a06cc01f044e015c19d833906f60c3c0aa84b50c21015e00f8227042208341e380d902ee015c13b815d04de042c23782610ca5042e31c842f0431015e1f280d907d60b8410685ab04120f1c00f8227037202cc0b3819901960c2413083b9058a105422280570ade046c0858782833305dc170820d01660ae4181832b066a09a42178103010e10dc08988350c962dd20b3c52b09e6091c2a6415d8a620fc4123816702b903661f5801f037202ec05e8089011a028e06c802107ca0b34051416f9a2a1a7c5e2411b8ade042c0898e49174501ee0d4851c809f013c1b283db00d306dc4cb82791189013e1f883db0a31007e11d8209003e069c034811b061e013c19583cf060a0c3c15c817701aa09fc10680f5047a05bc1ec807a809f0c3c15c830d06560afc0bb80d504fe0a0c132807501ea15a41b88e5504a2013c0cc823d0b6e116208dc0b307aa046c1958220823708ec1ea81770506283406a8265041a01d407a811a847b157c2ab84a507dd081e27a826680d301a411e404f841a22c402782071142180a027c199141a083414a86490c9a191433d86910c6e38640278511048620cc41e8e431085090e33d83b1069e0d0a027c5a7009e2e1419b423d81660f5419c82218196)))) (q (q (ReplayFast.packedGroup 6 0xe8a032c31f0842049c19e842702c5018e00080da80c3018419882a080c30d6415040358002053428d81530069016e043840f0832106c4ee404584de0112029c19f1cd1011602c851f03a901064958ea9094100ee2838509038900be04683570fa500a65c6802918020ce46458c9505f60e9c638402998e201cc0c8815d02e200bc04d8c95060200a4237832b191e0114646803b085e0cd42868c931b7619940a78303071e324201dcc950602009403984cd02e900be05b8c95060200a42378465004a01cc0c8802f191a01141958c8e805f000464a8c7d056e13340de842f02be156c10a81228053325408b8c8a803f007c000c03b00520004017821b154205f40c289f50082289c19a862102c6379429186248083000401780f0805300a401d8001005e086c23882bd0636286c3a4801113da11946ea86050ba201044f68001005e086c4f882910526077c031805b13f900a6000803b08e200bc1488293057a0c6c008802903be0104517823503d212da020c235030d00a60178001007611c418d822b043605f40c2806302c600a402c8a2314e6050411a8a5e80530004238802f0636014c36286050ba211940148291052601045798a31027a3b240708ad1159a2bb2020c6c50bfa19bc000804106560004238802f0636291c15e80130b12061451d8405047228fc1c281b28083031c36286050bba1194000802f08e20af400980290082010c2c48185035e01845a18405027a08e407683851675014e0148041000200bc10d81b105220a4c53b8af71496031c0dd85fd0c0a17742e8806316d204f476480e900a62b8c5668b4680c70cd4000405b9d9204f450b40558286130201dc03b005e23b4000403b80020104011803b00ca133402a8a2713ea2a940bb8aa080ab0194000832b0046000401d803d099a016c765818d133e015202dc041144629dc4f881770135015603180010076008c02081b100aa016c0638dd50bfe181c2d9806708f612341808a1f141627f426f82a3092217e2033c001007601045258a1b168e2b8c02181eb035d018e2328a2a80b7010451889ff15ee05dc0314055800200ec009800f005e01041488edd044a0154113844d00b6061c16d804300fa2d1c0338b2c80fb01040d780c915b62cc432f813880cb000401d8de51d7d0156000803d0076008c02081b113da293c5258a23147628bc51f846100aa124426e806480b7000418b8a0e80ab031c0648a311dba28fa017c02f06720002017c2e1008201f46f2802f1d7e133452585a9144d00be6f28ebf00fa02dc012804100860b8402a85c50b9a133476580b7004a010402d844f005e2b8a02dcecb016e00940208aa11506045402d8aa5010208d40f684b680fb379450d89ed1d9627f41708ebf099a01f4353860713ea11940f582f880fb0104246846513e9018619580008013066c44c81da800301f450d80d100c201f4004800113ea27c40c5817d0526058411a89fd143e07ac17980f681a308cc004406180fa04dc03089ec80fb002403e8233026d01f6774804100860004015800900fa0bec07a80b300aa172c32d8233046a185c52880d1154903d6000807d1d7e010401584cd023501f60ca804080133b2c03e800105ea0024309813700c228d451781e903f90026000804101ea04fc05b8009154101f67658a1b00023b6450089f513fa07a444286050cb201f4030817313d901f64fa8a011d9627f450d8ee9000204dc4f8807d008211ec75f84cd045d04fe0398187027d05ce2318172832b03d4550418783de12da0c1c307068d017e146850f00bd019615180650da1046e17d81c881f703ec2b8404b8236012c1ce83851b1d05de180811482eb300464a811518f9047e10687cc81d7380408f89c501d504661ea80ca808b011408c40dd88a603720afc56502bd04a6094853482e31264718415d841a057206ec45b01b903f607e817101360e14632417187060e74602416f87062e520b2c81302ca31ec1c28cfe82cb0e0c1ce8c7482bb082474a815d0171058624c8ecb0bbd057e765831509da0814317415d84120bb4236822b039d04fe25b861303da2a0a09dcc1f19a207b441a41358afa0d341ab89ce825b0164123841b125902563d3835b10c1024e262834505a20b1c049815508860d2403a82bf1b760f3405484810c4e025446b8455025a04d409f831b05a504d6099819b14060b4c09a813b027a0c042858bf117720e540f58194827f04d41808be5177207ac070413597e6037c6a1412d88d211946cd8335098e08d40654093858e131403a8345057e0b441e6812d026a024c2048151034a0b942198e6b027d024e163809302a3167c2d3897c812713146dd817b03120d241638075068a0afc16a82d1079a04b409a80a903061144049816302ca025416481a509560244010810106ee0d741d6867f0cf2193c3458de1086625fc20b8976827f25f41d8884c812713141a48075041e04fc2628dbb06920b1c03a834505a20f340548473012a12ac214828f012605446cb40938046024c6ce4151899a0994255831108520a3c1038d7b098e116209fc4c51b760d241638075068a0b441e680a908e6083c26680950196024c011803b09560e6c6a883111ad104d63f987a70762167c33f864f1bc21f7a096c7ed12f20d6c17289af095626cc20b89a4812b1314225811f0129) (ReplayFast.packedGroup 6 0x30201fc2c5007100ce006801f079e002c001827f05061eb4017c05101c601b4716814e8017003400f8005065611bc19a80f5046a08dc0058507067200bc01983cf07ca01241078349011900be00a813103860234028814f01ce00a200fc02f001a083c00f8e930cc9007e006820f003e03d400a8235046e08ac01f804f00ce141c05680a501d623ba027c46d0ac63b8c21789e70325007e00f800d0cca083c1a483330592095424c87ad03ba02bc74f802f046609fc13e81ab007e18e406980e0805f0034017401f801a007c017c32b0109007e0068665001a083c1a4804f0f5a2714017823b07d6055400f80951c2e0f543188877063a0d6c3f587df0fde1eec06287f2809f0034164820f06920fac0aa801f1c3a087c1148258803f0cbc092849c801b02a4047815d003e08ac00680a901ea08d412e846d06c2131c03980b3141a02643558151066601d409f81091bd60e9c6aa8465009d02a600f800d02ba02a42b28563015b0fac11b8118815322b400f40a381f60442050c7d713721e8a048c165027a03f40f580b71a8e10ec69f408b932605a2032c193041d00864d680d900ca1fd44de886512fe38ec1f086490c9a19ec34880210ce626da032c9bd135a219403286950c9e38ec4bf4065835208340d0859f07ae10cc09a840b011e01944db40218b3e068421984090f0e0d6c1a989bb134638e418f817b015a02a436685f700ca0afc04883b100420dac4d94005801a0012043c2bb010e2592006c00d003d00ee67183a71aa5003601d808b0aca00342a9855b08da1294050403b8116159400685530ab60c3406784a50075028606a80f107c9022e236820d115100e6184832b0ca100d611b801f0142040c04580ef02b2003401c80350cca0ccc0c140a1814603bc050803902b200340ad814d02a60ccc04580c28143083411480a3046e0f3c19c810302aa05440808339041a05640d1800d02b6053407284d709aa0ccc10581270142127c092870500aa25da051c3e501460ce419283ea81470fac0a680d10205028606b85f6805700ac08d40878a26037203fc63f02cd01de175810a808f01fc0bb8c10807b15dc612403189321f040f04007866a001a012c0310c2a2e940128c12806713ac1fd402d947200cc016401b85ca25fa00bc835027607a40f78c3c800f005c003816c802f02840028007014600f42378015002e128c26a84d707e608cc00d80870209006e0bc81891b4204e200bc2370035001e050800501460c0c00382cb002e135c2d54017800a08dc01e846f002a005c251801b8466000a00bc4af07e6071426a808101ba0f041198da10911001e00380b109460284002832b042e135426b8127099a0c0c05182e104160fd400b82df025e11340678257136a0f3c05c811d008e16d403b80b7003607bc5d540b998ce34046cb8bf11a5200942bb400781621354050800509ae049c19580a30606082c00385f7045208cc11b83cf0986011c2c681211b322fc46a0846901bd02c6050800508de10bc31c89e70a59028e08180a1814608dc05c409986820d5c2f1408d80a201b413980e2810b1944332406980d20fc2033c6390a7a125a00dcd6b1a3235a462681771799001e26a84d7000a128c19c832b066a0aec2378015000e026415381c5028e248c2c18105059e04ac07b801b016206ac033400789aa135c00284a306720cd4237801500fa001c13282850106016c1e783e508b2059a041c3dd07e605aa03ec11701021172003c4d509ae128c0028335057611bc00a8007008a09dc094829701e603b40e2804b028e0f92003c00506720cd4003812d19c634e46b68c4f0c760f8a003c00506720cd402d800680a7001c02b80b70085011e0a48196806f053c1ed87fe806300c4015803716ed009e01387c88087011c20d87b68017158c2b280431b3e154c02980c9017e083c2a9855b00a601f4236800a8087023c19c80050085002e283800a8087154c2ad805300fa03240478565001a010c33240538aca158c029823702d1014e0478339066612ac273858b0aca00342368553094a02941f9834507ca0212005c1f7001608fa021c5070a120932017c02f06b20232020c18f01fd009e3d1850f01f2167c1f081a10f96050402080a10bc218cc35d8053021e24ac12284a10106010c01384df073a118428286b306021722050c7cb0c9238ea020c0f907c2386469080a104ca1a3c07286330d7601020a0c50f034219c43e8413f813a083442940d98a9e12d2052c46d0ab6129406781c480f324d40a0813f00f220e44a280a50fb20d4c49e84ab01b20b944a3893f081a0b144a0831f086105064a180a506b61f6209fc93b014a0d643ec40a5841204fc10689430b4a20e40cf8945028207fc326869100f20a241a8893f127a02946f782c50b8e22741d78940828324ec1068357128504fe10489348113055c3e5404b8112012c41f809a827b37e404d816f17310226025860301360e0c653400180020222061c001018504e6000848e809b000402640bd800202f2051c001014504de00084ba824f00041c6412380020dca08bc00106dd03de000840281eb00040de40f180020fba076c001036903a600081ac81c3000416e40db80020dfa068c0010569033e00082148193000406740c7800207c2043c0010399020600081be80fb00040bf40678002)) (q (ReplayFast.packedGroup 5 0xa4008400780261264237800f0006083400a84d509ae00bc0048335041607842fa8083001a0ce40038d9d05c213341f283cf00b6365c69485771a01004e01780290006003c003832b00120b84106800d0672135426b84cd003a0cd400c8013002a00b4095836b024500b66ce8129005a0114013401d805e00a4001820d001a0ce400780071b3a002417084d509ae1334074823b0516007419a802d004e03f413b402d80a601640f280b716e900a600184d509ae04da004c02f001a0024132807e8013000c106800d001e11bc10584d509ae005400484990c36078404181ab0099002619a800d00060834017800908520a14119823500520994007846f0416135426b80150946020c03e813d00f2052c0168295012e19342eb86ad10360f4c051402f8956000a014c265001e000c106800d067211bc10584d509ae005426684ab09460cac1428429010601f419a80091b3a0b8401480b7008600b40258303012100b6021814b100a19d44044029801200a407e807902960a5432486450c8e19ec30e861903e607d40e8802f08d237542fe865d00ee2adc423821d0a520b9c25c809f0b36238c45283d30aee017a014cc2b18be15dc60b40118052004402b8017022615dc023401194ba0162007c003094611bc15e801107ea12ac4c98335001a0ce401683eb07aa003c065807f0852016c22c402d87d6000c255800d01b20c4c251846f057a00441fa83350672133401683d50852359a016c28f07aa02e2013cc11007a3142011c359055e009a007c265041a01ec1ac82ae801b00b40068265098e11bc19a808a801b000c106802d09ae00cc0d184c708de135400a84cd066a0af44c984ab09460cac0078011004604340b483f5133e0f5411a8e8f013a018401c800d0a4e03c406d8036807302ac5c1400d801a31a4180801e801b02dc006829f06020a6431487da806f0f34174813f001a007a019c3eb005b000c2558335005900be618857718dd00b6001820d0206000c003816903020434195899f04ca3674099846f0416135426b820d002a133425182bb04fa08d40f08071005a0c0c1f2810708ce0c8c03e402d85c2005404383cf003e003404484e30016028403780b70381007e6348c1b0aee30b2006c00b03d62ee46a28d11022a350a005ccc11756340c08a8d048007007c002800d08de002c31c853d085e12bc4f385ab000e22b415d80c70006145c1138065076a0944186400b801a007c002800b00060a0c01683c7060600e4017402d803e003400580030506089c119800506720cac019803f00a2070c07187ff029e00dc2cf80e7005a026c6528055180e321c27e82a300ba) (q (ReplayFast.packedGroup 4 0x11cc04983111d1e13fc6bf4001801a0004005c007000a0f52000c007000613340008d7b17e2365c0158d288003000c2558003001208341198007000a068c0aa84d509ae00540108029008225dc48d885b0fd626ac0a2840d0b7a094c4d384a3095200044d240098006001c00284cd001200bc007800d002200d411b802507aa007c009802110ee002c2a48592802700240068007000a00441ea8229006a003c017801b00260aac261890b04d6099a009c00f000600bc003800500220f5400d8229041a068c10585e7006204fc293820300c1004600184d7001200340078007000a13540748011081202f41ea823b0b0e150c249821f0bc900460018009041605a41948e950666267c001800d001e00bc0038005041a00a42a185bc801b001c0064009800612ac004400f800e0554006c00507d500260018007041a003400480030416003c244861a801f000c00380050626002410681fb000e00940028003099a009c00780b5023d003600686aa801f005c08981c909c100260018007000a08340048313001b008c0344009800e001400486ab01b200ea004c003000e001410584d509ae08340d5800d0d560cbc00484990bce05c430d81e1005210942de806b033a150403180a6801b001c00280bb0625002600380030676009400284cd0d56) (ReplayFast.packedGroup 1 0x6135426b8009000215a40148233001a001c002840902aa002c2c384930102154400d833b004a0834266832f019a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20268 : (runProg 6 (evenMask 217) (s20268,get4 s20268 0) p20268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h76 h84 h86 h88 h90 h92 h102 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s20268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1154 u24 24),(R Z5986 u68 68),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2343,Z6890,Z2343,Z2343⟩,Z3491⟩,⟨⟨(R Z270 u38 38),(R (R Z5054 u76 76) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1536,(R (R Z6172 u82 82) u83 83),Z1536,Z1536⟩,⟨(R u113 Z2634 113),(R Z7062 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3733⟩,⟨⟨(R u15 Z531 15),(R Z5355 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u40 Z1837 40),Z6502,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2979,(R Z7283 u82 82),Z2979,Z2979⟩,(R Z4062 u76 76)⟩,⟨⟨(R u79 Z747 79),(R (R Z5725 u96 96) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2141,(R Z6722 u68 68),Z2141,Z2141⟩,⟨(R u127 Z3252 127),Z7765,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4920 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1268 90),(R Z6028 u68 68),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2383 102),(R Z6916 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3540⟩,⟨⟨(R u79 Z328 79),Z5099,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6222 u82 82) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 Z2781 118),Z7136,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3793⟩,⟨⟨(R u79 Z645 79),(R (R Z5390 u86 86) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1901 102),Z6554,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z3095 u28 28),(R Z7356 u83 83),(R Z3095 u28 28),(R Z3095 u28 28)⟩,Z4178⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5766 u124 124),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2189,(R (R Z6749 u68 68) u82 82),Z2189,Z2189⟩,(R u63 Z3271 63),(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4981 u76 76) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1361,Z6080,Z1361,Z1361⟩,⟨(R u49 Z2524 49),Z6960,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3602⟩,⟨⟨Z406,(R Z5143 u96 96),Z406,Z406⟩,⟨Z1788,(R Z6272 u83 83),Z1788,Z1788⟩,⟨(R u127 Z2846 127),(R (R Z7183 u82 82) u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3864⟩,⟨⟨Z691,(R Z5489 u106 106),Z691,Z691⟩,⟨(R u40 Z1983 40),Z6612,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z3164 127),Z7479,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4307 u86 86) u124 124)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5818 u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2238,(R Z6814 u68 68),Z2238,Z2238⟩,Z3351,Z4762⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5018 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1497,Z6128,Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z7022,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3647⟩,⟨⟨(R u65 Z452 65),(R Z5175 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1818,Z6336,Z1818,Z1818⟩,⟨(R u49 Z2929 49),(R Z7243 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3955⟩,⟨⟨Z718,(R Z5653 u96 96),Z718,Z718⟩,⟨Z2096,(R Z6678 u116 116),Z2096,Z2096⟩,⟨Z3219,Z7708,Z3219,Z3219⟩,Z4474⟩,⟨⟨(R Z1071 u86 86),(R (R Z5852 u106 106) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 Z2261 48),(R (R Z6853 u68 68) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3434,(R Z4851 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4888 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5994 u68 68),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2348,Z6897,Z2348,Z2348⟩,Z3498⟩,⟨⟨(R u102 Z277 102),(R Z5078 u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6190 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2671 u20 20),Z7106,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3756⟩,⟨⟨Z567,(R Z5362 u86 86),Z567,Z567⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6520,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u90 Z3009 90),(R Z7289 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u79 Z751 79),(R (R Z5733 u96 96) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2145,(R Z6733 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3256 127),(R Z7788 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4622 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4944 u76 76) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z6036 u82 82),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6923 u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3557⟩,⟨⟨(R u79 Z341 79),(R (R Z5125 u91 91) u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6234 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z7159,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3823⟩,⟨⟨(R u79 Z656 79),(R (R Z5400 u86 86) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1955 102),Z6566,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z3127 63),(R Z7388 u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4262 u86 86) u91 91)⟩,⟨⟨(R u79 Z786 79),(R Z5771 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2204,(R (R Z6756 u68 68) u82 82),Z2204,Z2204⟩,(R u127 Z3292 127),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4992 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1452,Z6088,Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6983,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3616⟩,⟨⟨(R u1 Z415 1),Z5149,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1798,(R Z6280 u83 83),Z1798,Z1798⟩,⟨(R u127 Z2852 127),(R Z7192 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3874⟩,⟨⟨Z696,(R Z5588 u91 91),Z696,Z696⟩,⟨(R Z2027 u104 104),(R Z6620 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3196,Z7485,Z3196,Z3196⟩,(R Z4327 u96 96)⟩,⟨⟨(R Z939 u20 20),Z5829,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u48 Z2243 48),(R Z6831 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3357,(R (R Z4786 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5030 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1503,Z6138,Z1503,Z1503⟩,⟨(R u49 Z2550 49),(R Z7028 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3663⟩,⟨⟨(R Z480 u26 26),Z5184,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u40 Z1824 40),Z6410,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2943 113),(R Z7251 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3986 u86 86)⟩,⟨⟨Z722,(R (R Z5661 u96 96) u124 124),Z722,Z722⟩,⟨Z2121,(R Z6690 u116 116),Z2121,Z2121⟩,⟨(R u118 Z3223 118),(R Z7724 u116 116),(R u118 Z3223 118),(R u118 Z3223 118)⟩,Z4502⟩,⟨⟨Z1081,Z5934,Z1081,Z1081⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z6862 u68 68),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,Z3451,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4905 u76 76) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,(R Z6008 u68 68),Z1235,Z1235⟩,⟨Z2354,(R Z6906 u82 82),Z2354,Z2354⟩,Z3517⟩,⟨⟨(R u102 Z291 102),(R Z5083 u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),Z7123,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3762⟩,⟨⟨(R Z590 u28 28),(R (R Z5367 u86 86) u96 96),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1871,Z6532,Z1871,Z1871⟩,⟨(R u63 Z3037 63),(R Z7302 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u79 Z757 79),(R Z5746 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2149,(R Z6739 u68 68),Z2149,Z2149⟩,⟨(R u127 Z3261 127),(R Z7837 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4951 u76 76) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1324 90),Z6050,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6931 u83 83),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,Z3572⟩,⟨⟨Z349,(R Z5131 u106 106),Z349,Z349⟩,⟨(R Z1734 u38 38),(R Z6252 u83 83),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2806,(R Z7164 u116 116),Z2806,Z2806⟩,Z3847⟩,⟨⟨(R u79 Z660 79),(R (R Z5415 u86 86) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1959 102),Z6578,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3139 63),Z7435,(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5777 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2214 u47 47),(R (R Z6768 u68 68) u83 83),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3319,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R (R Z5005 u76 76) u96 96) u106 106),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1471,(R Z6102 u82 82),Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R Z6989 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3620⟩,⟨⟨(R u65 Z434 65),(R Z5155 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1808,Z6298,Z1808,Z1808⟩,⟨(R u40 Z2876 40),(R (R Z7199 u82 82) u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3881⟩,⟨⟨Z707,(R (R (R Z5601 u91 91) u96 96) u106 106),Z707,Z707⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6658,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R Z3203 u54 54),Z7692,(R Z3203 u54 54),(R Z3203 u54 54)⟩,Z4346⟩,⟨⟨Z1026,(R Z5838 u106 106),Z1026,Z1026⟩,⟨(R u48 Z2249 48),(R (R Z6836 u68 68) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3378,(R (R Z4792 u86 86) u106 106)⟩⟩,⟨⟨⟨Z244,(R (R Z5036 u76 76) u106 106),Z244,Z244⟩,⟨Z1510,Z6152,Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z7042 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3701⟩,⟨⟨(R u90 Z502 90),(R Z5192 u124 124),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u40 Z1829 40),Z6430,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2953 113),(R Z7256 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4008 u96 96)⟩,⟨⟨(R u15 Z731 15),(R Z5692 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2131 u106 106),(R Z6706 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3234 63),Z7736,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4524 u96 96)⟩,⟨⟨(R (R Z1098 u24 24) u54 54),(R Z5958 u68 68),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2301,(R Z6874 u68 68),Z2301,Z2301⟩,Z3458,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4911 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1257 u26 26),(R Z6016 u68 68),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u48 Z2361 48),(R Z6911 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3528⟩,⟨⟨(R u15 Z309 15),(R Z5091 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1629 u28 28),(R Z6214 u82 82),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7131,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3767⟩,⟨⟨(R u15 Z630 15),(R Z5374 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1894 u38 38),Z6546,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3073,(R Z7348 u83 83),Z3073,Z3073⟩,Z4150⟩,⟨⟨(R u15 Z761 15),(R Z5761 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2153,(R Z6744 u68 68),Z2153,Z2153⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7845,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩,Z4698⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4959 u76 76) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1333 90),Z6064,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2514 49),Z6941,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3591⟩,⟨⟨(R Z374 u24 24),Z5137,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u102 Z1750 102),(R Z6260 u83 83),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u63 Z2826 63),(R Z7171 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3858⟩,⟨⟨Z686,(R Z5463 u96 96),Z686,Z686⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6600,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u127 Z3153 127),Z7440,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4286 u86 86) u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5786 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2223,(R Z6788 u68 68),Z2223,Z2223⟩,Z3324,(R Z4757 u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z5011 u76 76) u96 96),Z194,Z194⟩,⟨Z1491,Z6110,Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R Z7006 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3639⟩,⟨⟨(R u65 Z446 65),Z5167,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1813,Z6312,Z1813,Z1813⟩,⟨Z2912,(R Z7226 u82 82),Z2912,Z2912⟩,Z3903⟩,⟨⟨Z714,(R Z5611 u91 91),Z714,Z714⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6670,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3213,Z7701,Z3213,Z3213⟩,(R Z4432 u91 91)⟩,⟨⟨Z1045,(R Z5844 u106 106),Z1045,Z1045⟩,⟨(R u48 Z2255 48),(R (R Z6845 u68 68) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3412,(R Z4806 u106 106)⟩⟩,⟨⟨⟨Z261,(R (R Z5041 u76 76) u106 106),Z261,Z261⟩,⟨Z1520,(R Z6160 u116 116),Z1520,Z1520⟩,⟨(R u49 Z2597 49),(R Z7049 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3716⟩,⟨⟨(R u15 Z518 15),(R (R Z5340 u86 86) u91 91),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1833,(R Z6440 u116 116),Z1833,Z1833⟩,⟨Z2961,(R Z7267 u82 82),Z2961,Z2961⟩,Z4046⟩,⟨⟨(R u79 Z743 79),(R Z5711 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2137,(R (R Z6715 u68 68) u83 83),Z2137,Z2137⟩,⟨(R u127 Z3248 127),Z7758,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4542 u96 96)⟩,⟨⟨Z1141,(R (R Z5966 u68 68) u83 83),Z1141,Z1141⟩,⟨(R Z2318 u47 47),(R Z6884 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3465,Z4877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4883 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1158 88),(R Z5988 u68 68),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2344,Z6891,Z2344,Z2344⟩,Z3493⟩,⟨⟨(R Z271 u38 38),(R (R Z5075 u86 86) u91 91),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u90 Z1545 90),(R Z6174 u82 82),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7067 u83 83),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3737⟩,⟨⟨(R u79 Z551 79),(R (R Z5356 u86 86) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1846,Z6514,Z1846,Z1846⟩,⟨(R Z2989 u26 26),(R (R Z7284 u82 82) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u79 Z748 79),(R Z5729 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2142,(R Z6726 u68 68),Z2142,Z2142⟩,⟨(R u127 Z3253 127),(R Z7767 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4582 u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z4940 u76 76) u86 86),Z35,Z35⟩,⟨Z1280,Z6030,Z1280,Z1280⟩,⟨(R u102 Z2394 102),(R Z6917 u83 83),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3542⟩,⟨⟨(R u79 Z331 79),(R Z5100 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6224 u82 82) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u102 Z2782 102) 118),Z7141,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3794⟩,⟨⟨(R u79 Z646 79),(R Z5394 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1905 102),Z6556,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z3096 u28 28),(R Z7357 u83 83),(R Z3096 u28 28),(R Z3096 u28 28)⟩,Z4186⟩,⟨⟨(R u15 Z766 15),Z5767,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2191,(R (R Z6753 u68 68) u82 82),Z2191,Z2191⟩,(R u63 (R u48 Z3272 48) 63),(R (R Z4735 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4986 u76 76) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1364 u28 28),Z6082,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2525 113),Z6966,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3613⟩,⟨⟨(R u1 Z408 1),(R Z5145 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1789,(R Z6274 u83 83),Z1789,Z1789⟩,⟨(R u127 Z2847 127),(R (R Z7184 u82 82) u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3866⟩,⟨⟨Z692,(R Z5491 u106 106),Z692,Z692⟩,⟨(R u40 Z1984 40),Z6614,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z3165 127),(R Z7480 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4310 u86 86)⟩,⟨⟨(R Z889 u26 26),(R Z5820 u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2240,(R Z6817 u68 68),Z2240,Z2240⟩,Z3352,Z4763⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5019 u76 76) u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1499,Z6130,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z7023,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3649⟩,⟨⟨Z455,(R (R Z5176 u106 106) u124 124),Z455,Z455⟩,⟨(R u40 Z1819 40),(R Z6338 u116 116),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2930 49),(R Z7244 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3971⟩,⟨⟨Z719,(R Z5655 u96 96),Z719,Z719⟩,⟨Z2104,(R Z6680 u116 116),Z2104,Z2104⟩,⟨(R u118 Z3220 118),Z7718,(R u118 Z3220 118),(R u118 Z3220 118)⟩,Z4482⟩,⟨⟨(R Z1072 u86 86),(R Z5855 u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6855 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3437,(R (R Z4852 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4897,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5998 u68 68),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u48 Z2349 48),(R Z6898 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3500⟩,⟨⟨(R u102 Z282 102),(R Z5080 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6192 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z7118,Z2700,Z2700⟩,Z3758⟩,⟨⟨Z576,(R (R Z5363 u86 86) u96 96),Z576,Z576⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6522 u116 116),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7291 u82 82) u116 116),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R Z4102 u76 76)⟩,⟨⟨(R u79 Z752 79),(R (R Z5735 u96 96) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2146,(R Z6735 u68 68),Z2146,Z2146⟩,⟨(R u127 Z3257 127),(R Z7795 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4630⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z6038 u83 83),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6924 u83 83),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3559⟩,⟨⟨(R u79 Z343 79),(R Z5127 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6242 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u102 Z2793 102) 118),(R Z7160 u116 116),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3829⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5401 u86 86) u106 106) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6568,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u63 Z3128 63),Z7412,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4263 u86 86) u91 91)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5772 u106 106) u124 124),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z2210 u47 47),(R (R Z6759 u68 68) u82 82),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5000 u76 76) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1464,(R Z6090 u116 116),Z1464,Z1464⟩,⟨(R u113 Z2530 113),Z6986,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3617⟩,⟨⟨(R u1 Z420 1),(R Z5150 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1799,(R (R Z6282 u83 83) u116 116),Z1799,Z1799⟩,⟨Z2855,(R Z7196 u82 82),Z2855,Z2855⟩,Z3875⟩,⟨⟨Z697,(R Z5595 u91 91),Z697,Z697⟩,⟨(R Z2028 u104 104),Z6628,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3199 u54 54),Z7583,(R Z3199 u54 54),(R Z3199 u54 54)⟩,Z4330⟩,⟨⟨(R Z940 u20 20),Z5831,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2246,(R Z6833 u68 68),Z2246,Z2246⟩,Z3359,(R (R Z4788 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5033 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1504,Z6140,Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z7030,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3665⟩,⟨⟨(R Z483 u26 26),Z5186,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u40 Z1825 40),Z6412,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2946 113),(R Z7252 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3990⟩,⟨⟨Z723,(R Z5662 u96 96),Z723,Z723⟩,⟨Z2122,(R Z6692 u116 116),Z2122,Z2122⟩,⟨Z3226,Z7726,Z3226,Z3226⟩,Z4510⟩,⟨⟨Z1082,(R Z5942 u116 116),Z1082,Z1082⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R Z6870 u68 68),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,Z3452,(R Z4861 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4906 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1247,(R Z6010 u68 68),Z1247,Z1247⟩,⟨Z2355,(R Z6907 u82 82),Z2355,Z2355⟩,Z3521⟩,⟨⟨(R Z294 u86 86),(R Z5085 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6204 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7124,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3763⟩,⟨⟨Z618,(R (R Z5370 u86 86) u96 96),Z618,Z618⟩,⟨Z1885,Z6536,Z1885,Z1885⟩,⟨(R u127 Z3056 127),(R Z7331 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4130⟩,⟨⟨Z758,(R (R Z5750 u96 96) u124 124),Z758,Z758⟩,⟨Z2150,(R Z6740 u68 68),Z2150,Z2150⟩,⟨(R u127 Z3263 127),Z7839,(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4662 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4953 u76 76) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z6052,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6935,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3575⟩,⟨⟨Z353,Z5132,Z353,Z353⟩,⟨(R Z1735 u38 38),(R Z6254 u83 83),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u63 Z2815 63),Z7166,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3848⟩,⟨⟨Z671,(R (R Z5417 u86 86) u124 124),Z671,Z671⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6580,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u63 Z3140 63),Z7436,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4271 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5778,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2217,(R Z6782 u68 68),Z2217,Z2217⟩,Z3320,(R Z4750 u76 76)⟩⟩,⟨⟨⟨Z146,(R (R Z5007 u76 76) u96 96),Z146,Z146⟩,⟨Z1478,(R Z6104 u82 82),Z1478,Z1478⟩,⟨(R u113 Z2534 113),Z6991,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3632⟩,⟨⟨(R u65 Z437 65),Z5156,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1809,Z6306,Z1809,Z1809⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7201 u82 82),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3883⟩,⟨⟨Z708,(R (R Z5605 u91 91) u96 96),Z708,Z708⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6660,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u118 Z3208 118),Z7693,(R u118 Z3208 118),(R u118 Z3208 118)⟩,Z4358⟩,⟨⟨Z1027,(R Z5840 u106 106),Z1027,Z1027⟩,⟨Z2252,(R Z6838 u68 68),Z2252,Z2252⟩,Z3380,(R Z4796 u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z5037 u76 76) u106 106),Z247,Z247⟩,⟨Z1514,Z6154,Z1514,Z1514⟩,⟨Z2594,(R Z7043 u82 82),Z2594,Z2594⟩,Z3703⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5314 u86 86) u91 91),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u40 Z1830 40),Z6434,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2955 113),(R Z7257 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4018⟩,⟨⟨(R u15 Z732 15),Z5706,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2133 u106 106),(R Z6708 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3237 63),Z7754,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4526 u96 96) u106 106)⟩,⟨⟨(R (R Z1100 u24 24) u54 54),(R Z5960 u68 68),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2302,(R (R Z6875 u68 68) u116 116),Z2302,Z2302⟩,Z3460,(R Z4866 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4914 u76 76) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1259 u26 26),(R (R Z6018 u68 68) u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u48 Z2364 48),(R Z6912 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3531⟩,⟨⟨(R u15 Z314 15),Z5092,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1630 u24 24),(R Z6216 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2739 113),Z7132,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3769⟩,⟨⟨(R u15 Z632 15),(R (R Z5375 u86 86) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1896 u38 38),Z6548,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3082,(R Z7349 u83 83),Z3082,Z3082⟩,Z4158⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5762,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2154,(R (R Z6745 u68 68) u116 116),Z2154,Z2154⟩,⟨(R u63 Z3268 63),(R Z7847 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4964 u76 76) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6070,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u49 Z2515 49),Z6942,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3594⟩,⟨⟨(R u88 Z382 88),(R Z5138 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u102 Z1751 102),(R Z6262 u83 83),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u127 Z2834 127),(R (R Z7173 u82 82) u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3860⟩,⟨⟨Z688,(R Z5466 u106 106),Z688,Z688⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6606,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u127 Z3154 127),(R Z7441 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4294 u86 86)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5787,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2224,(R Z6789 u68 68),Z2224,Z2224⟩,Z3325,Z4758⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5014 u76 76) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1494,Z6118,Z1494,Z1494⟩,⟨(R u113 Z2538 113),Z7008,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3641⟩,⟨⟨(R u65 Z447 65),Z5169,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1814,Z6326,Z1814,Z1814⟩,⟨(R u49 Z2917 49),(R Z7238 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R Z3911 u86 86)⟩,⟨⟨Z715,(R (R Z5632 u91 91) u106 106),Z715,Z715⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6672,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u118 Z3214 118),(R Z7702 u116 116),(R u118 Z3214 118),(R u118 Z3214 118)⟩,(R Z4446 u91 91)⟩,⟨⟨Z1048,(R (R Z5845 u106 106) u124 124),Z1048,Z1048⟩,⟨Z2258,(R Z6847 u68 68),Z2258,Z2258⟩,Z3417,(R (R Z4831 u91 91) u106 106)⟩⟩,⟨⟨⟨Z264,(R Z5044 u76 76),Z264,Z264⟩,⟨(R Z1525 u26 26),Z6166,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2598 49),(R Z7052 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3719⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5341 u86 86) u91 91) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1834,Z6446,Z1834,Z1834⟩,⟨Z2965,(R Z7278 u82 82),Z2965,Z2965⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u79 Z744 79),(R Z5714 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2138,(R Z6716 u68 68),Z2138,Z2138⟩,⟨(R u127 Z3249 127),Z7759,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4544 u96 96)⟩,⟨⟨Z1142,(R (R Z5968 u68 68) u83 83),Z1142,Z1142⟩,⟨(R Z2319 u47 47),(R Z6885 u83 83),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3467,Z4878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4884 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1159 88),(R Z5990 u68 68),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2345,Z6895,Z2345,Z2345⟩,Z3495⟩,⟨⟨(R Z272 u38 38),(R Z5076 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6176 u82 82),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2664,Z7071,Z2664,Z2664⟩,Z3739⟩,⟨⟨(R u79 Z556 79),(R Z5360 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6516,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2990 u26 26),(R Z7286 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4082 u76 76)⟩,⟨⟨(R u79 Z749 79),(R Z5731 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2143,(R Z6727 u68 68),Z2143,Z2143⟩,⟨(R u127 Z3254 127),Z7783,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1287 u91 91),Z6032,(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6921 u83 83),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3553⟩,⟨⟨(R u79 Z335 79),(R (R Z5120 u91 91) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6230 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z7147,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3799⟩,⟨⟨(R u79 Z647 79),(R (R Z5397 u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1906 102),(R Z6558 u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z3097 u28 28),(R Z7361 u83 83),(R Z3097 u28 28),(R Z3097 u28 28)⟩,(R Z4254 u86 86)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5768 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2193,(R (R Z6754 u68 68) u82 82),Z2193,Z2193⟩,(R u63 Z3273 63),(R (R Z4740 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4988 u76 76) u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1366 u28 28),Z6084,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2526 113),Z6970,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3614⟩,⟨⟨(R u1 Z411 1),(R (R Z5146 u96 96) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1796,(R Z6276 u83 83),Z1796,Z1796⟩,⟨(R u127 Z2849 127),(R (R (R Z7185 u82 82) u83 83) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3868⟩,⟨⟨Z694,(R (R Z5492 u106 106) u124 124),Z694,Z694⟩,⟨(R Z2024 u104 104),Z6616,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3166 127),Z7482,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4322⟩,⟨⟨Z934,(R (R Z5821 u106 106) u124 124),Z934,Z934⟩,⟨Z2241,(R Z6829 u68 68),Z2241,Z2241⟩,Z3353,Z4765⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5020 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1500,Z6132,Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z7026,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3651⟩,⟨⟨Z459,(R Z5177 u106 106),Z459,Z459⟩,⟨Z1821,Z6346,Z1821,Z1821⟩,⟨(R u49 Z2932 49),(R (R Z7245 u82 82) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3974 u76 76)⟩,⟨⟨Z720,(R (R Z5656 u96 96) u106 106),Z720,Z720⟩,⟨Z2107,Z6686,Z2107,Z2107⟩,⟨(R u118 Z3221 118),Z7722,(R u118 Z3221 118),(R u118 Z3221 118)⟩,(R Z4486 u106 106)⟩,⟨⟨(R Z1074 u86 86),Z5882,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R Z6858 u68 68),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,Z3439,(R Z4856 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4901 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6000 u68 68),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u48 Z2351 48),Z6900,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3501⟩,⟨⟨(R u102 Z286 102),(R (R Z5081 u86 86) u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2712 49),Z7119,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3759⟩,⟨⟨Z580,(R (R Z5365 u86 86) u96 96),Z580,Z580⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6524 u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z3024 63),(R Z7296 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5736 u96 96) u106 106) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2147,(R Z6737 u68 68),Z2147,Z2147⟩,⟨(R u127 Z3259 127),Z7833,(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4638⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4949 u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1320 90),(R Z6040 u83 83),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6927 u83 83),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3560⟩,⟨⟨(R u79 Z344 79),Z5128,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6244 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z7162,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3830⟩,⟨⟨(R u79 Z658 79),(R (R Z5402 u86 86) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1957 102),Z6570,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3137 63),Z7422,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4266 u86 86)⟩,⟨⟨Z811,(R Z5773 u106 106),Z811,Z811⟩,⟨(R Z2211 u47 47),(R (R Z6760 u68 68) u82 82),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3317,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5002 u76 76) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1465,(R Z6092 u116 116),Z1465,Z1465⟩,⟨(R u113 Z2531 113),Z6987,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3618⟩,⟨⟨(R u1 Z423 1),Z5152,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1800,(R Z6290 u83 83),Z1800,Z1800⟩,⟨Z2859,(R Z7197 u82 82),Z2859,Z2859⟩,Z3879⟩,⟨⟨Z702,(R (R Z5598 u91 91) u96 96),Z702,Z702⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6654,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z3200,Z7587,Z3200,Z3200⟩,Z4338⟩,⟨⟨(R Z941 u20 20),(R Z5835 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u48 Z2247 48),(R Z6834 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3375,(R Z4789 u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5034 u76 76) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1508,Z6148,Z1508,Z1508⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7033,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3670⟩,⟨⟨(R Z484 u26 26),(R Z5190 u124 124),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1826,Z6418,Z1826,Z1826⟩,⟨(R u113 Z2947 113),(R Z7253 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4002⟩,⟨⟨(R u15 Z726 15),(R Z5680 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2125,Z6698,Z2125,Z2125⟩,⟨(R u63 Z3232 63),(R Z7727 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4514 u96 96)⟩,⟨⟨Z1084,(R Z5954 u68 68),Z1084,Z1084⟩,⟨Z2295,(R (R Z6871 u68 68) u116 116),Z2295,Z2295⟩,Z3455,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4909 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1248,(R Z6012 u68 68),Z1248,Z1248⟩,⟨Z2358,(R Z6908 u82 82),Z2358,Z2358⟩,Z3524⟩,⟨⟨(R u15 Z305 15),(R (R Z5086 u86 86) u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z6210 u82 82),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7125 u116 116),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3764⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5371 u86 86) u96 96) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1887,Z6538,Z1887,Z1887⟩,⟨(R u127 Z3061 127),(R Z7343 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4142⟩,⟨⟨(R u15 Z759 15),(R Z5751 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2151,(R Z6742 u68 68),Z2151,Z2151⟩,⟨(R u63 Z3265 63),(R Z7841 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R Z4668 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4955 u76 76) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z6058,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u49 Z2509 49),Z6936,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3578⟩,⟨⟨Z364,Z5135,Z364,Z364⟩,⟨Z1736,(R Z6256 u83 83),Z1736,Z1736⟩,⟨(R u63 Z2821 63),(R Z7167 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3849⟩,⟨⟨Z677,(R (R Z5457 u96 96) u106 106),Z677,Z677⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6588,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u127 Z3151 127),Z7438,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4274 u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5780,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2218,(R Z6783 u68 68),Z2218,Z2218⟩,Z3321,(R Z4752 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5009 u76 76) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1481,(R Z6106 u83 83),Z1481,Z1481⟩,⟨(R u113 Z2535 113),Z6995,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3633⟩,⟨⟨(R u65 Z440 65),(R Z5165 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1810,Z6308,Z1810,Z1810⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7216 u82 82),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3885⟩,⟨⟨Z710,(R (R (R Z5606 u91 91) u96 96) u124 124),Z710,Z710⟩,⟨(R u40 Z2040 40),(R Z6662 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u118 Z3211 118),(R Z7694 u116 116),(R u118 Z3211 118),(R u118 Z3211 118)⟩,Z4366⟩,⟨⟨Z1031,(R (R Z5841 u106 106) u124 124),Z1031,Z1031⟩,⟨(R u48 Z2253 48),(R Z6842 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3395,(R (R Z4797 u86 86) u124 124)⟩⟩,⟨⟨⟨Z255,(R (R Z5039 u76 76) u106 106),Z255,Z255⟩,⟨Z1515,Z6156,Z1515,Z1515⟩,⟨(R u49 Z2595 49),(R Z7047 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3704⟩,⟨⟨(R u15 Z513 15),(R Z5315 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u40 Z1831 40),Z6436,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2956 113),(R Z7261 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4030⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5709 u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z2134 u106 106),(R Z6713 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3238 63),Z7755,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4530 u96 96)⟩,⟨⟨(R (R Z1102 u24 24) u54 54),(R (R Z5962 u68 68) u82 82),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2303,(R Z6880 u68 68),Z2303,Z2303⟩,Z3462,Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4916 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1260 u26 26),(R (R Z6020 u68 68) u116 116),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2367,(R Z6913 u82 82),Z2367,Z2367⟩,Z3536⟩,⟨⟨(R u15 Z317 15),(R Z5095 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z6218 u82 82),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2744 113),Z7133,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3773⟩,⟨⟨(R u15 Z634 15),(R Z5379 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1897,Z6549,Z1897,Z1897⟩,⟨Z3085,(R (R Z7350 u83 83) u116 116),Z3085,Z3085⟩,(R Z4162 u106 106)⟩,⟨⟨(R u15 Z763 15),Z5763,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2155,(R Z6747 u68 68),Z2155,Z2155⟩,(R u63 Z3269 63),Z4706⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4979 u76 76) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1355,Z6072,Z1355,Z1355⟩,⟨(R u49 Z2518 49),(R Z6943 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3595⟩,⟨⟨(R u88 Z393 88),(R Z5140 u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1762 u106 106),(R Z6264 u83 83),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2837 127),(R (R Z7177 u82 82) u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3861⟩,⟨⟨Z689,(R Z5481 u106 106),Z689,Z689⟩,⟨(R (R u102 Z1972 102) u104 104),Z6608,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z3162 127),Z7443,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4302 u86 86)⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z5788 u124 124),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2229,(R Z6792 u68 68),Z2229,Z2229⟩,Z3326,Z4760⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5015 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1495,Z6120,Z1495,Z1495⟩,⟨(R u113 Z2540 113),Z7011,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3642⟩,⟨⟨(R u65 Z449 65),(R Z5172 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1815,Z6330,Z1815,Z1815⟩,⟨(R u49 Z2920 49),(R Z7239 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3927⟩,⟨⟨Z716,(R (R Z5633 u91 91) u106 106),Z716,Z716⟩,⟨Z2083,Z6674,Z2083,Z2083⟩,⟨(R u118 Z3217 118),Z7704,(R u118 Z3217 118),(R u118 Z3217 118)⟩,(R Z4466 u91 91)⟩,⟨⟨Z1063,(R Z5846 u106 106),Z1063,Z1063⟩,⟨(R u48 Z2259 48),(R Z6850 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3418,(R Z4838 u96 96)⟩⟩,⟨⟨⟨Z268,(R (R Z5045 u76 76) u124 124),Z268,Z268⟩,⟨(R u90 Z1532 90),Z6168,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2610 49),(R Z7057 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3722⟩,⟨⟨(R u15 Z524 15),(R (R Z5352 u86 86) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u40 Z1835 40),Z6494,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2968,(R Z7279 u82 82),Z2968,Z2968⟩,(R (R Z4059 u76 76) u86 86)⟩,⟨⟨(R u79 Z745 79),(R (R Z5715 u96 96) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2139,(R Z6720 u68 68),Z2139,Z2139⟩,⟨(R u127 Z3250 127),(R Z7760 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4550 u96 96)⟩,⟨⟨(R Z1151 u24 24),(R Z5970 u68 68),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2326,Z6886,Z2326,Z2326⟩,Z3488,Z4880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4886 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1181 u83 83),(R Z5992 u68 68),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2347,Z6896,Z2347,Z2347⟩,Z3496⟩,⟨⟨(R Z273 u38 38),(R (R Z5077 u86 86) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1553,(R Z6182 u82 82),Z1553,Z1553⟩,⟨(R Z2670 u20 20),Z7102,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3741⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z5361 u86 86) u124 124),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6518,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u90 Z2998 90),(R (R Z7287 u82 82) u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4084 u76 76)⟩,⟨⟨(R u79 Z750 79),(R (R Z5732 u96 96) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2144,(R (R Z6731 u68 68) u82 82),Z2144,Z2144⟩,⟨(R u127 Z3255 127),(R Z7784 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4586⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4942 u76 76) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z6034 u82 82),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6922 u83 83),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3555⟩,⟨⟨(R u79 Z340 79),(R Z5122 u91 91),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6232 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 Z2790 118),Z7158,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3800⟩,⟨⟨(R u79 Z648 79),(R (R Z5398 u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1923,(R Z6560 u116 116),Z1923,Z1923⟩,⟨Z3124,(R Z7387 u83 83),Z3124,Z3124⟩,(R Z4255 u86 86)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5769 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2203,(R (R Z6755 u68 68) u82 82),Z2203,Z2203⟩,(R u63 (R u48 Z3274 48) 63),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4991 u76 76) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1447,Z6086,Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6982,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3615⟩,⟨⟨(R u1 Z414 1),(R Z5147 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1797,(R Z6278 u83 83),Z1797,Z1797⟩,⟨(R u127 Z2850 127),(R Z7191 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3873⟩,⟨⟨Z695,(R Z5493 u106 106),Z695,Z695⟩,⟨(R Z2025 u104 104),(R Z6618 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3177,(R Z7483 u116 116),Z3177,Z3177⟩,(R Z4326 u96 96)⟩,⟨⟨Z935,(R Z5822 u106 106),Z935,Z935⟩,⟨Z2242,(R Z6830 u68 68),Z2242,Z2242⟩,Z3355,Z4767⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5029 u76 76) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1502,Z6136,Z1502,Z1502⟩,⟨(R u49 Z2549 49),Z7027,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3661⟩,⟨⟨Z472,Z5180,Z472,Z472⟩,⟨Z1822,Z6406,Z1822,Z1822⟩,⟨(R u113 Z2940 113),(R Z7247 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3978⟩,⟨⟨Z721,(R Z5660 u96 96),Z721,Z721⟩,⟨Z2108,Z6688,Z2108,Z2108⟩,⟨Z3222,Z7723,Z3222,Z3222⟩,Z4494⟩,⟨⟨Z1075,Z5922,Z1075,Z1075⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z6860 u68 68) u116 116),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3441,(R Z4858 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4902,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z6006 u68 68),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u48 Z2352 48),(R (R Z6901 u82 82) u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3505⟩,⟨⟨(R u102 Z288 102),(R Z5082 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6196 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2717 49),Z7120,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3760⟩,⟨⟨(R Z588 u28 28),(R (R (R Z5366 u86 86) u96 96) u106 106),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6530,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z3025 63),(R Z7297 u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4118 u76 76)⟩,⟨⟨(R u79 Z755 79),(R (R Z5737 u96 96) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2148,(R Z6738 u68 68),Z2148,Z2148⟩,⟨(R u127 Z3260 127),Z7836,(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4646⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4950 u76 76) u86 86) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1321 90),Z6042,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R (R Z6929 u83 83) u116 116),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,Z3561⟩,⟨⟨(R u79 Z346 79),Z5130,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1712,(R Z6250 u83 83),Z1712,Z1712⟩,⟨(R u118 (R Z2801 u86 86) 118),Z7163,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,Z3842⟩,⟨⟨(R u79 Z659 79),(R Z5411 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z6572,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u63 Z3138 63),Z7434,(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4267 u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5776,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2212 u47 47),(R (R Z6763 u68 68) u82 82),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3318,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5004 u76 76) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1469,Z6098,Z1469,Z1469⟩,⟨(R u113 Z2532 113),Z6988,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3619⟩,⟨⟨(R u1 Z426 1),Z5154,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1801,(R Z6292 u83 83),Z1801,Z1801⟩,⟨(R u40 Z2865 40),(R Z7198 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3880⟩,⟨⟨Z704,(R (R Z5600 u91 91) u96 96),Z704,Z704⟩,⟨(R u40 Z2037 40),Z6656,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z3201 u54 54),(R Z7631 u116 116),(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R Z4342 u106 106)⟩,⟨⟨Z1025,Z5836,Z1025,Z1025⟩,⟨(R u48 Z2248 48),(R Z6835 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3376,(R Z4791 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5035 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1509,Z6150,Z1509,Z1509⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7035 u116 116),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3697⟩,⟨⟨(R u90 Z491 90),Z5191,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1828,Z6426,Z1828,Z1828⟩,⟨(R u113 Z2952 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4006 u96 96)⟩,⟨⟨(R u15 Z728 15),(R Z5687 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2130 u106 106),Z6700,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3233 63),Z7729,(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4522 u96 96)⟩,⟨⟨Z1093,(R Z5956 u68 68),Z1093,Z1093⟩,⟨Z2300,(R Z6873 u68 68),Z2300,Z2300⟩,Z3456,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4910 u76 76) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1256 u26 26),(R Z6014 u68 68),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u48 Z2360 48),(R Z6909 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3527⟩,⟨⟨(R u15 Z308 15),(R Z5087 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z6212 u82 82),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7127,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3765⟩,⟨⟨(R u15 Z622 15),(R (R Z5372 u86 86) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1893 u38 38),Z6540,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3068 u91 91) u124 124),(R Z7344 u83 83),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,(R Z4146 u96 96)⟩,⟨⟨(R u15 Z760 15),(R (R Z5752 u96 96) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2152,(R Z6743 u68 68),Z2152,Z2152⟩,⟨(R u63 Z3266 63),(R Z7843 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4670 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4956 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z6062,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u49 Z2511 49),Z6940,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3589⟩,⟨⟨(R u40 Z366 40),(R Z5136 u124 124),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1737 u38 38),(R Z6258 u83 83),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2824 63),Z7169,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3854⟩,⟨⟨Z683,(R (R Z5462 u96 96) u124 124),Z683,Z683⟩,⟨(R u102 Z1968 102),(R Z6592 u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3152 127),Z7439,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4282 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5782,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2219,(R Z6785 u68 68),Z2219,Z2219⟩,Z3323,Z4756⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5010 u76 76) u96 96) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1482,(R Z6108 u83 83),Z1482,Z1482⟩,⟨(R u113 Z2536 113),Z7000,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3637⟩,⟨⟨(R u65 Z441 65),Z5166,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1812,Z6310,Z1812,Z1812⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7222 u82 82),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3886⟩,⟨⟨Z713,(R (R Z5607 u91 91) u96 96),Z713,Z713⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6664 u116 116),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u118 Z3212 118),Z7696,(R u118 Z3212 118),(R u118 Z3212 118)⟩,(R (R Z4426 u91 91) u96 96)⟩,⟨⟨Z1032,(R Z5842 u106 106),Z1032,Z1032⟩,⟨(R u48 Z2254 48),(R Z6843 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3397,(R Z4798 u86 86)⟩⟩,⟨⟨⟨Z259,(R (R (R Z5040 u76 76) u106 106) u124 124),Z259,Z259⟩,⟨Z1516,(R Z6158 u116 116),Z1516,Z1516⟩,⟨(R u49 Z2596 49),(R Z7048 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3706⟩,⟨⟨(R u15 Z517 15),(R (R Z5316 u86 86) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1832,(R Z6438 u116 116),Z1832,Z1832⟩,⟨(R u113 Z2958 113),(R (R Z7262 u82 82) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4038⟩,⟨⟨(R u79 Z742 79),(R (R Z5710 u96 96) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2135,(R (R Z6714 u68 68) u82 82),Z2135,Z2135⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7756 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩,(R Z4534 u96 96)⟩,⟨⟨Z1129,(R (R Z5964 u68 68) u82 82),Z1129,Z1129⟩,⟨Z2314,(R (R Z6882 u68 68) u116 116),Z2314,Z2314⟩,Z3463,(R Z4876 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4919 u76 76) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1267 90),(R Z6026 u68 68),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u102 Z2382 102),(R (R Z6914 u82 82) u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3538⟩,⟨⟨(R u15 Z320 15),Z5096,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6220 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R Z7134 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3774⟩,⟨⟨Z643,(R Z5381 u86 86),Z643,Z643⟩,⟨(R u102 Z1899 102),Z6552,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z3094 u28 28),(R Z7352 u83 83),(R Z3094 u28 28),(R Z3094 u28 28)⟩,Z4170⟩,⟨⟨(R u15 Z764 15),Z5765,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2156,(R (R (R Z6748 u68 68) u82 82) u83 83),Z2156,Z2156⟩,(R u63 (R u48 Z3270 48) 63),(R Z4730 u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R (R Z4980 u76 76) u91 91) u96 96),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1356,Z6078,Z1356,Z1356⟩,⟨(R u49 Z2520 49),Z6945,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3596⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z5141 u96 96) u106 106),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1765,(R Z6270 u83 83),Z1765,Z1765⟩,⟨(R u127 Z2840 127),(R (R Z7179 u82 82) u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3863⟩,⟨⟨Z690,(R Z5488 u106 106),Z690,Z690⟩,⟨(R u40 Z1978 40),Z6610,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3163 127),Z7457,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4306 u86 86) u124 124)⟩,⟨⟨(R Z887 u20 20),(R Z5817 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2237,(R Z6810 u68 68),Z2237,Z2237⟩,Z3327,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5016 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1496,Z6126,Z1496,Z1496⟩,⟨Z2541,(R Z7013 u116 116),Z2541,Z2541⟩,Z3644⟩,⟨⟨(R u65 Z450 65),(R Z5173 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1817,Z6334,Z1817,Z1817⟩,⟨(R u49 Z2921 49),(R Z7240 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3943⟩,⟨⟨Z717,(R (R Z5637 u91 91) u106 106),Z717,Z717⟩,⟨Z2084,Z6676,Z2084,Z2084⟩,⟨(R u118 Z3218 118),Z7707,(R u118 Z3218 118),(R u118 Z3218 118)⟩,(R Z4470 u96 96)⟩,⟨⟨(R Z1070 u86 86),(R (R Z5850 u106 106) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 Z2260 48),(R Z6851 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3420,(R Z4849 u96 96)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5050 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1533 90),(R (R Z6170 u82 82) u83 83),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2632 113),(R Z7058 u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3724⟩,⟨⟨(R u15 Z529 15),(R Z5353 u86 86),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u40 Z1836 40),Z6496,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2977,(R Z7282 u82 82),Z2977,Z2977⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u79 Z746 79),(R Z5716 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2140,(R Z6721 u68 68),Z2140,Z2140⟩,⟨(R u127 Z3251 127),Z7762,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4562 u106 106)⟩,⟨⟨(R Z1153 u24 24),(R Z5978 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2342,Z6888,Z2342,Z2342⟩,Z3489,(R Z4881 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20268 ok20268)
