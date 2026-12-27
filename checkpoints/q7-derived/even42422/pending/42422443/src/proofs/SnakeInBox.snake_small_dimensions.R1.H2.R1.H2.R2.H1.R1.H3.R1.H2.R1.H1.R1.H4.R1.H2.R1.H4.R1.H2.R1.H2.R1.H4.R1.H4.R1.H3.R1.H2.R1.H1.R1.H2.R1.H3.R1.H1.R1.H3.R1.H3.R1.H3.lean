import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s9609 : Store4 := (node (node (node (node (node (lf 9518673074317735018500) (lf 16846332147) (lf 6443073580) (lf 9518673074317735018500)) (node (lf 100617059377319) (lf 3506491) (lf 8707610890496253411364) (lf 100617059377319)) (node (lf 516151) (lf 113254932381712) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 11677319192) (lf 7315693605) (lf 7315693605))) (node (node (lf 13356032135) (lf 16577880279) (lf 11677728814) (lf 13356032135)) (node (lf 128654538793122) (lf 3178861) (lf 8707908135768241799218) (lf 128654538793122)) (node (lf 100949364644900102929432590) (lf 116553870049296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803301) (lf 360476) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155204) (lf 68727329366109) (lf 16107044960) (lf 1155204)) (node (lf 130853629149350) (lf 13087014928) (lf 130853629149350) (lf 130853629149350)) (node (lf 16107839694) (lf 13825064976) (lf 16107839694) (lf 16107839694)) (node (lf 68727060930605) (lf 1080956277062205480) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 303139) (lf 3490065) (lf 8707610877302113878028) (lf 303139)) (node (lf 16308953267) (lf 1597536) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 1117024657037197328) (lf 1810525) (lf 1810525)) (node (lf 16040943791) (lf 1080959575597105196) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1597573) (lf 68727597867123) (lf 1080977167783411756) (lf 1597573)) (node (lf 8486322024707295297670) (lf 3178821) (lf 8707628904894762926116) (lf 8486322024707295297670)) (node (lf 1728707) (lf 783718697226534928) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 95665833492504) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 8121131113) (lf 927837187193028654) (lf 1138699)) (node (lf 3020251149) (lf 3187075) (lf 8560226107782356140102) (lf 3020251149)) (node (lf 1712209) (lf 8321859600) (lf 1712209) (lf 1712209)) (node (lf 7315742795) (lf 136347495268380) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973581) (lf 115457138689183988937637950) (lf 1117005965339394126) (lf 1140973581)) (node (lf 3154485265) (lf 92369915838504) (lf 3154485265) (lf 3154485265)) (node (lf 133605361361107) (lf 6443073552) (lf 133605361361107) (lf 133605361361107)) (node (lf 131957302051044) (lf 8855220874082240544808) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1351843) (lf 3391773) (lf 8707628891700623392780) (lf 1351843)) (node (lf 2007205) (lf 95660598820880) (lf 2007205) (lf 2007205)) (node (lf 68725987057693) (lf 92361929850904) (lf 68725987057693) (lf 68725987057693)) (node (lf 1974385) (lf 475180) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2483134469) (lf 16712114419) (lf 136347495694380) (lf 2483134469)) (node (lf 11342766245) (lf 3359055) (lf 8560226089090658467876) (lf 11342766245)) (node (lf 1035941177349128326) (lf 1080956277062172688) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 16643981336) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 136905775554793) (lf 1080963973644025910) (lf 13624500363)) (node (lf 7315234853) (lf 3539325) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192783) (lf 1080959575597105168) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726091) (lf 131948912312348) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182981044251920580612) (lf 8658067577) (lf 131949717749856) (lf 10182981044251920580612)) (node (lf 7583686673) (lf 10939531308) (lf 7583686673) (lf 7583686673)) (node (lf 135254360342726) (lf 113258019799056) (lf 135254360342726) (lf 135254360342726)) (node (lf 16108069092) (lf 1080956277868068904) (lf 16108069092) (lf 16108069092))) (node (node (lf 10773348923201055662114) (lf 3309861) (lf 8560226075896518934540) (lf 10773348923201055662114)) (node (lf 31339772715033) (lf 113254932348944) (lf 31339772715033) (lf 31339772715033)) (node (lf 12987084341976450695248) (lf 5100634136) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 7584161873) (lf 136347495383084) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1351813) (lf 7986798647) (lf 136347764326444) (lf 1351813)) (node (lf 1400875) (lf 3473761) (lf 1044928579018096682) (lf 1400875)) (node (lf 7315497035) (lf 3892674576) (lf 7315497035) (lf 7315497035)) (node (lf 16577781959) (lf 92361929850908) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 16712106216) (lf 16107044940) (lf 42334217805837)) (node (lf 3154468903) (lf 3506559) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395921) (lf 113254932627472) (lf 53331750395921) (lf 53331750395921)) (node (lf 15772246187) (lf 11274649640) (lf 15772246187) (lf 15772246187))) (node (node (lf 3959660571) (lf 8657969249) (lf 738667308461096972) (lf 3959660571)) (node (lf 7583637521) (lf 136347495268387) (lf 7583637521) (lf 7583637521)) (node (lf 6510256153) (lf 119853210615824) (lf 6510256153) (lf 6510256153)) (node (lf 16175194347) (lf 95662612267052) (lf 16175194347) (lf 16175194347))) (node (node (lf 1026913085091496068) (lf 3162419) (lf 8707601874500905631764) (lf 1026913085091496068)) (node (lf 32439015923739) (lf 136347495104528) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 131948911886360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 132507124957392) (lf 16107044908) (lf 132507124957392) (lf 132507124957392))))) (node (node (node (node (lf 1106053) (lf 16577880243) (lf 131948912148524) (lf 1106053)) (node (lf 96218610196615) (lf 3522875) (lf 765702100364902436) (lf 96218610196615)) (node (lf 516143) (lf 6442680336) (lf 516143) (lf 516143)) (node (lf 958565) (lf 927837185984806936) (lf 958565) (lf 958565))) (node (node (lf 1097860) (lf 16577880247) (lf 136351119769646) (lf 1097860)) (node (lf 1053937981793255562) (lf 3482023) (lf 1062977062656868408) (lf 1053937981793255562)) (node (lf 131405666967755) (lf 6442811408) (lf 131405666967755) (lf 131405666967755)) (node (lf 132506789388457) (lf 5100634140) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3154255887) (lf 14020102025499227619436) (lf 16643981408) (lf 3154255887)) (node (lf 15973343402) (lf 10939105304) (lf 15973343402) (lf 15973343402)) (node (lf 16107839694) (lf 786448) (lf 16107839694) (lf 16107839694)) (node (lf 68726792233005) (lf 1116985074618040360) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 319523) (lf 3293461) (lf 765688906225369100) (lf 319523)) (node (lf 1466533) (lf 1879244816) (lf 1466533) (lf 1466533)) (node (lf 68725718605853) (lf 136347764326416) (lf 68725718605853) (lf 68725718605853)) (node (lf 16040911023) (lf 1116988373152940076) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1138823) (lf 68727597867093) (lf 1117005965339246636) (lf 1138823)) (node (lf 1384489) (lf 3293509) (lf 936838887815708708) (lf 1384489)) (node (lf 178127595208708) (lf 92362869374992) (lf 178127595208708) (lf 178127595208708)) (node (lf 15906676901) (lf 14362001432) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 66528306077753) (lf 1080959575597514798) (lf 2885787659)) (node (lf 7315234859) (lf 3375485) (lf 8707800062571324244042) (lf 7315234859)) (node (lf 53331750412365) (lf 819750793317302288) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742763) (lf 8321859612) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435957261) (lf 2056439) (lf 1080981565830070358) (lf 5435957261)) (node (lf 7583686701) (lf 107213658357800) (lf 7583686701) (lf 7583686701)) (node (lf 7852433429) (lf 136347495530512) (lf 7852433429) (lf 7852433429)) (node (lf 131957302051044) (lf 1080956277062320168) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1368227) (lf 3522845) (lf 1062926485121597452) (lf 1368227)) (node (lf 135252212596902) (lf 3892510736) (lf 135252212596902) (lf 135252212596902)) (node (lf 68725718491165) (lf 95660598984728) (lf 68725718491165) (lf 68725718491165)) (node (lf 7584194665) (lf 5100748844) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 172037) (lf 16712114405) (lf 8322285612) (lf 172037)) (node (lf 15637749927) (lf 3318163) (lf 8707800041680603316260) (lf 15637749927)) (node (lf 1035945575395639430) (lf 92367298560016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1080981565829988376) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 136905708437736) (lf 131948912312378) (lf 24740957921293)) (node (lf 7315234829) (lf 3359103) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412305) (lf 1116988373152940048) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726059) (lf 783718697226567720) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981046450943836164) (lf 8658067553) (lf 127550328660024) (lf 10182981046450943836164)) (node (lf 3020234769) (lf 13087014956) (lf 3020234769) (lf 3020234769)) (node (lf 8120967255) (lf 116554675683344) (lf 8120967255) (lf 8120967255)) (node (lf 1957999) (lf 819750793317302316) (lf 1957999) (lf 1957999))) (node (node (lf 88255274378863047984037892) (lf 3162407) (lf 8707800028486463782924) (lf 88255274378863047984037892)) (node (lf 66524279136297) (lf 117653515730960) (lf 66524279136297) (lf 66524279136297)) (node (lf 13060808272824844976162) (lf 113254932512792) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 132507192107241) (lf 14227767340) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4765048839) (lf 16712130803) (lf 819750796135940142) (lf 4765048839)) (node (lf 32438747504683) (lf 3514795) (lf 1062942977796014122) (lf 32438747504683)) (node (lf 5167996941) (lf 360464) (lf 5167996941) (lf 5167996941)) (node (lf 16577781927) (lf 1080956277062172700) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 8389615675) (lf 13825212494) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 10939105296) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843418129) (lf 6442926096) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941613) (lf 927833887449907240) (lf 1941613) (lf 1941613))) (node (node (lf 1279072873654468628) (lf 3162371) (lf 7674584201973245181964) (lf 1279072873654468628)) (node (lf 1466419) (lf 11678277678) (lf 1466419) (lf 1466419)) (node (lf 8120868889) (lf 131948912312336) (lf 8120868889) (lf 8120868889)) (node (lf 16175194343) (lf 927837185984806956) (lf 16175194343) (lf 16175194343))) (node (node (lf 1368103) (lf 3309875) (lf 1044916484390191124) (lf 1368103)) (node (lf 11585104751532957909018) (lf 8321695760) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 136347495268376) (lf 1876069) (lf 1876069)) (node (lf 132506990739664) (lf 16643981356) (lf 132506990739664) (lf 132506990739664))))) (node (node (node (node (lf 1138821) (lf 16846315731) (lf 8322121772) (lf 1138821)) (node (lf 8486285992611741450374) (lf 3350935) (lf 7674611236765148987428) (lf 8486285992611741450374)) (node (lf 1630403) (lf 136347495137296) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 95663954444312) (lf 15906709733) (lf 15906709733))) (node (node (lf 1376390) (lf 16577781943) (lf 927837185985052718) (lf 1376390)) (node (lf 128654337392778) (lf 3178869) (lf 1099005860212703288) (lf 128654337392778)) (node (lf 130855844045002) (lf 131948911886352) (lf 130855844045002) (lf 130855844045002)) (node (lf 136904835899561) (lf 6442811420) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301739535) (lf 14020102025499227619420) (lf 136355548954736) (lf 5301739535)) (node (lf 15973343398) (lf 13086588952) (lf 15973343398) (lf 15973343398)) (node (lf 1966289) (lf 16107044880) (lf 1966289) (lf 1966289)) (node (lf 110016382146554406048989228) (lf 92367298592808) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 352291) (lf 3326229) (lf 7674611223571009454092) (lf 352291)) (node (lf 2007219) (lf 92361661284368) (lf 2007219) (lf 2007219)) (node (lf 68725987057741) (lf 2953019416) (lf 68725987057741) (lf 68725987057741)) (node (lf 16040714415) (lf 95665833492524) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1335431) (lf 13724918087124272316500) (lf 1080980466318344236) (lf 1335431)) (node (lf 2751782949) (lf 3342661) (lf 1044925280483213348) (lf 2751782949)) (node (lf 1459221260487196676) (lf 11274616848) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16443547813) (lf 786456) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 8121131065) (lf 95665833902126) (lf 5033517067)) (node (lf 59926403964941) (lf 3391869) (lf 8707908152260916215888) (lf 59926403964941)) (node (lf 62127843434573) (lf 11677319184) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040960235) (lf 95662612267036) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250851340) (lf 2023663) (lf 9150666042126304673878) (lf 1225023080250851340)) (node (lf 3154452497) (lf 95660598984739) (lf 3154452497) (lf 3154452497)) (node (lf 14430126278) (lf 113256140750864) (lf 14430126278) (lf 14430126278)) (node (lf 16108069098) (lf 8855364989270316662824) (lf 16108069098) (lf 16108069098))) (node (node (lf 1400995) (lf 3490079) (lf 7674755338759085572108) (lf 1400995)) (node (lf 16510279858) (lf 196624) (lf 16510279858) (lf 16510279858)) (node (lf 794719) (lf 3892674584) (lf 794719) (lf 794719)) (node (lf 8657969261) (lf 6442926124) (lf 8657969261) (lf 8657969261)))) (node (node (node (lf 1155205) (lf 16712114389) (lf 1117024657037197356) (lf 1155205)) (node (lf 15637749925) (lf 3375457) (lf 1044926379994841126) (lf 15637749925)) (node (lf 12175328513094859710474) (lf 95660598984720) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 15638257831) (lf 131948912312344) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143965709) (lf 16712122612) (lf 13825065036) (lf 42333143965709)) (node (lf 59926403915789) (lf 3383707) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434513) (lf 100062001020944) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943787) (lf 819747494782402600) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691192343) (lf 8658034801) (lf 127550328922168) (lf 3691192343)) (node (lf 7583670313) (lf 131952334995500) (lf 7583670313) (lf 7583670313)) (node (lf 6510272537) (lf 117654187327504) (lf 6510272537) (lf 6510272537)) (node (lf 7584211047) (lf 95661404307500) (lf 7584211047) (lf 7584211047))) (node (node (lf 10773348923200854310916) (lf 3162411) (lf 9002947933666353479692) (lf 10773348923200854310916)) (node (lf 66524279136281) (lf 6442647568) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 117653515894808) (lf 1892581) (lf 1892581)) (node (lf 132507057856721) (lf 14362001452) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1368199) (lf 16712130775) (lf 8855256906177794457646) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 3539297) (lf 8560226092389193351210) (lf 90068884478223274941366282)) (node (lf 7315496973) (lf 5100634128) (lf 7315496973) (lf 7315496973)) (node (lf 66528037642281) (lf 95660598984732) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9463480452) (lf 16846315739) (lf 14362083414) (lf 9463480452)) (node (lf 131403384971431) (lf 13086588944) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192721) (lf 136347495383056) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727060930667) (lf 954855485616783400) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1279072873654468620) (lf 3293453) (lf 8560027917512914272268) (lf 1279072873654468620)) (node (lf 11289920813158002606098) (lf 107214061436974) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120967193) (lf 136347495694352) (lf 8120967193) (lf 8120967193)) (node (lf 16175194319) (lf 954858784151683116) (lf 16175194319) (lf 16175194319))) (node (node (lf 56628540137479) (lf 3359035) (lf 8707908119275567382548) (lf 56628540137479)) (node (lf 11585104751532957843482) (lf 92361661317136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258149) (lf 8321859608) (lf 7047258149) (lf 7047258149)) (node (lf 7852679219) (lf 1015852) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1335429) (lf 16846315699) (lf 113256140750892) (lf 1335429)) (node (lf 8486322021408760414342) (lf 3547567) (lf 8560054952304818077732) (lf 8486322021408760414342)) (node (lf 1663171) (lf 92361929850896) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1080959575597105176) (lf 16443580645) (lf 16443580645))) (node (node (lf 1376388) (lf 16577650871) (lf 95663954690094) (lf 1376388)) (node (lf 3020251173) (lf 3309941) (lf 1099008059235991608) (lf 3020251173)) (node (lf 130855776895174) (lf 136347495268368) (lf 130855776895174) (lf 130855776895174)) (node (lf 136905372803241) (lf 131948911886364) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301985295) (lf 14020102025499227553884) (lf 1080977167783559246) (lf 5301985295)) (node (lf 3154485289) (lf 1597464) (lf 3154485289) (lf 3154485289)) (node (lf 133605092925651) (lf 16643981328) (lf 133605092925651) (lf 133605092925651)) (node (lf 131957302051044) (lf 95668786282536) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 417827) (lf 3375389) (lf 8560054939110678544396) (lf 417827)) (node (lf 1351829) (lf 2952986640) (lf 1351829) (lf 1351829)) (node (lf 53332555702301) (lf 95660598853656) (lf 53332555702301) (lf 53332555702301)) (node (lf 8855513644349823500462) (lf 100062001020972) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1597579) (lf 136905641320661) (lf 131948912312364) (lf 1597579)) (node (lf 7046766629) (lf 3162443) (lf 1062939679261130788) (lf 7046766629)) (node (lf 1630279) (lf 92365419511824) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611172) (lf 16107044888) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 11476770955) (lf 8121032761) (lf 9150666020136072118318) (lf 11476770955)) (node (lf 3020201997) (lf 3416479) (lf 9003074085033454960744) (lf 3020201997)) (node (lf 44535523155985) (lf 95663954444304) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846266603) (lf 95663954444316) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 16779231470) (lf 1117024657037197408) (lf 3422724115)) (node (lf 7583686697) (lf 360483) (lf 7583686697) (lf 7583686697)) (node (lf 16510542022) (lf 1117005965339246608) (lf 16510542022) (lf 16510542022)) (node (lf 15906717924) (lf 1080956277062631464) (lf 15906717924) (lf 15906717924))) (node (node (lf 1466531) (lf 3178789) (lf 8560199054298754662412) (lf 1466531)) (node (lf 16510279846) (lf 5100470288) (lf 16510279846) (lf 16510279846)) (node (lf 778319) (lf 360472) (lf 778319) (lf 778319)) (node (lf 7584194641) (lf 131948912001068) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1220741) (lf 8121147447) (lf 131949717749804) (lf 1220741)) (node (lf 127554691580068) (lf 3408225) (lf 8560226090190170095654) (lf 127554691580068)) (node (lf 1053955576127045770) (lf 100059182366736) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911015) (lf 1117024657037197336) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 16712122600) (lf 786508) (lf 42334217707533)) (node (lf 1433647) (lf 3408255) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1080963973643681808) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846250155) (lf 92362869407784) (lf 16846250155) (lf 16846250155))) (node (node (lf 3825410069) (lf 8658034785) (lf 6272631652368769122316) (lf 3825410069)) (node (lf 7583670289) (lf 131954482479148) (lf 7583670289) (lf 7583670289)) (node (lf 8120885273) (lf 1117010363385823248) (lf 8120885273) (lf 8120885273)) (node (lf 7449927727) (lf 11677319212) (lf 7449927727) (lf 7449927727))) (node (node (lf 15369314469) (lf 3359023) (lf 8707908114877520871436) (lf 15369314469)) (node (lf 66524279021593) (lf 131948911722512) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 6442811416) (lf 1925349) (lf 1925349)) (node (lf 132507124990184) (lf 786476) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1630343) (lf 16712130743) (lf 95663954542638) (lf 1630343)) (node (lf 95668988559498) (lf 3162467) (lf 1044932977064607794) (lf 95668988559498)) (node (lf 1695823) (lf 113254932512784) (lf 1695823) (lf 1695823)) (node (lf 136904835915945) (lf 3892674588) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155210) (lf 68727732084845) (lf 136353804124246) (lf 1155210)) (node (lf 11745444006) (lf 10939531280) (lf 11745444006) (lf 11745444006)) (node (lf 1712334) (lf 622608) (lf 1712334) (lf 1712334)) (node (lf 68727060930637) (lf 92365419544616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10551960982613441822734) (lf 3457297) (lf 8707601870102859120652) (lf 10551960982613441822734)) (node (lf 11289920815357025861650) (lf 14362894422) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 137453719216338) (lf 8322285584) (lf 137453719216338) (lf 137453719216338)) (node (lf 16175194287) (lf 95663954444332) (lf 16175194287) (lf 16175194287))) (node (node (lf 88859811084653856798556166) (lf 3391803) (lf 747687701855387684) (lf 88859811084653856798556166)) (node (lf 516155) (lf 2953019408) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 95661404307480) (lf 7852630117) (lf 7852630117)) (node (lf 16577896691) (lf 113254932774956) (lf 16577896691) (lf 16577896691))))))
set_option maxRecDepth 524288 in
private def p9609 : Prog := (q (q (ReplayFast.packedGroup 6 0x60e17e80d70731005e073801707820c9406683e0800305dc000800300ee00fc0788005014905ce227839702aa1132055c0ab0905043621780c906c103de1268213046503c607880f681cf039c06b80cb01aa0c22059c4930166116a07cc44502ba110207bc4890152117a078c0b30156115a073c0e70622031c19840e78192034c1e440dd85ee03241c340cf849a08da05ac21700aa0a42000c00107f1023e0a9837480cf0c8c06c83be80af0ef406c8320802f005c06780d9062900a602481e50281005e18380d1076500060008177049a019c0148017012603bc02b81ef011e00140b680df016a03d405cc2e701a20daa05ac3d301a20c5a002c00504c9023e245847f0286079406f80a1090602e403ec36b02ba0f7a02bc48f090201f40f280a100ae122405c836a80fb04b40a1849280af037c05080f5091202e41e9404f83ca012618d80d107ad005e04b8049003a005c0f781eb092200740ba824d028607940c7808901ca03b200bc01705ce0db41be836500ae0dda00bc023002e013a033c3b901b20c6a02bc23b0419013e02b84788093123c0f5848c8053093410981a5046500060c681890002093411980f10829000607c808f03120634126823300ee039c071814b01da014400080f700270b9c06c8368800306fc0de817702f6074c252847b093e01241048013021a019c02780b5014a0a2424a8029030605cc000807d01b903de07a80f70769012622984a508aa11ec24f80490931052e149832681f309ac04740f1881e05741bc408f811e06240c6824d046612bc0bd8077049a128c07380e308fa12840768013029603c41da83c301ea0da2047c08f031a0624126823304521052047c189031a01dc1268233011e0f0c1df815d06d1037e19380d107c5023e06c819d064d017e06c82fe80bb0b9c029c15d064501461e280d90651012602781fd035601940f681ef0296004c0df8241047e0434144828d030607540b9823d011e037c14a82670432014c02880f900fe096c02a805d00be0124191426b83d60fe2132c00b0045098e00f8110810b05dc0ba80bd010a002c05140b5817a0282056c01101690276056809c8013001c00481d8813b00ac0d5809c841b05a40bf417d805e030a047c1fd01b901ce008817d015e023c039419b83660292031c20d0335006e00d80628327064c0884047808e096a05ac0b500e5045613a8114841b055c0ae835483370d5c17c815506b9011e0b7804700bd03ce153843b025e0d0a04ac01f0225010604a8019008103c60fe804f01e2037413d818304c60a94132805081e303c4079805104d6083207fc0ff0476066a103c1a703ed080e1038202857308ec12341c78366071a07dc059047603ea04dc09b01f90ade0b4805c82d705ac0ed42b582d2076a159c0b301621162116c46b015e123a114c229094608b42574229845208bc2534277871a09dc21e42b1856210fc0ae838a8563054c0aa8390855308ec15442af855e0d74095834e855f04e40978448855b06cc05142a7825604e41a042a183ca0312149c0d901ae0f0a142c253054d049609282850535076e02c823b03b60172101c203049d091602d81d782d2094c03f40fd80b208ec07e41c5836602820c0c0af08c905fe12c8293030105b605f80c503c20292090c0470241016e11d805901fe05a4129816d052a0a5c1368069051603f407d805b00ba091c122817f005606ac0fe804f006a07141508273030605cc04e80dd0432075c0cd41d5830605cc06e821903aa066a08dc45b014e1192083c1070235076e12381db05610aa6129816503860a9e149807e80f3060403c805c853f016402e429d83be030a14dc1e501850a4e123828b052d0a4602f825a850f077c060428385060a720bfc24502fe091a03ac0b500e905c600a803c80a7004c029409d80ca027203fc16d02e1018e031807e8177040c05d407180c201c206fc06701bd0a0e143828280bf0a6c02f42618536098212ec29304b90a2e15782ac84ff0abc13f419b856a066a13ec2b5052109b615a827c82e70aa40b9400185520002124c2b70491096e15c824883370acc1244173853e05ca02fc26d00bd000612d800081f703fc07d40fd81fe03f2090c16f0241045e036819a813f01b404f40a380da028a050c06d0141021e0358086811301ac04440a580da0292089c105022504460828110820f041c08b428580da0a12135c263054d076e143826a83b3076c0ec81788337041c0dc8178832f066c0cb824e81bb019c06e4285837200c4052427983c607840bc427782ae0554221424b849608da134c2930515098e149826284cb03dc106423d850a09920c0c16d04b204f40b84075830206ac032802b00ea0274139826e83070aa413c4041831201020afc2b504ed01e614b8069855e09a2020c06900f100fe01f80050081021603580848237057c08d811908e5057e255811d08d9052611e814902bd014e0a5804f00a501d60308011016a01d2086c1830026052c08642318462093a151c0c5049a03ba013c1df01890096017803c8007009c0018024824b0794092428f83ca049a13ac2a9051d09ce154827484bf0aa413941d18546097a0e6c1d102ee073221cc27d056a0aaa1a2c0b1015e029c234407380c201ca096c345025a10dc09e833e868b10e42208139068904b609b812d0875) (ReplayFast.packedGroup 6 0x7741c18133006605a40eb829700d20a7c1bf40098012004c00d8029819200a41b14037813610e415c4029860a0d2c0e1835d02ca094c01c81db0679006e00480170845003e038832c801300240ae800f03ba004c06481030002074c126835f05820afc1a6825103b205bc181833b013608ec026827f066a085c124400f82ba006c00b80488013006c00b800901ea000401d800f02ba106a007c24d00ca01340ec815d05b9002600d8017001205741d740098012074c01d81dd02ba0cbc21684290836107c128823b02de01140808036801300ec0098001049a00a403280ed009a038c00481d9001e00f4025403b82ba10aa00dc017003500a60da80a0803700ec0ae8028802f006c00b81df072a006c00b801301ae0bd200dc1df002e006c227801301ae006c00b835c8037006c00b81df03ca074c02e83b1088e11441ad804f02de094402284310202085c02a80530865006e00980d7002e006c15f80508037006c02782550026035c00b81e503a60d3419a816f042e0c0c1af833b01fe070411d82ab0486091c105816102c60d4c0a4835880a3004c06b801700020b0413c401b802603540288017802e077c009801b072e035c17c401b83be005c00d838e802f077c07c815d002d011e159822c8037004c06b81e502ba0bc409882e305d60bec0e081828027011c00d8013034e033a009c01307ae0c6c06683b88037006c1fc40478036011c20a82d9064e0dec20881dd081604cc1d483f10832016c04540478036004c00081d3049a017c20783df05a20b4c1bb81dd02060764203816f074a0fb4209805904a208ec02683e700aa085c023405f80be057412b801b002600041bc82e706d60b0c162836503ba07641b98133011e051c033829500fe059c1b8406783a6093413e8121021e0542032c06b00de03aa030c1ad0395006e00d8061049a085411a401b8026006c01d4061802602e40308159005101861ee80d10641017e1fd836f02b60fca02bc24d042208ca009c01307ee0dbc0aa83f480a708ec02c8290809f0204151401383ca004c0f1824d029e0444005808302d9013607080ec8027013c126804d0026083c11a401383be004c029404f83be07840f18001009e015c06c82d505ae09e202bc2bd057605e2027c2c9059609e2009c1df00260574027404d83be014c02681df02b2004e009837880a7019c207404f82961052026c0570819010e0ae8422806f016405a4035868a03c2000c00100c2068c01a8037025207ec0dd807903ba010c029805f009e0944032804d007205aa032c33b02560ce202fc34902ba0bba029c2af0695013e1a8812b06bd0136181812b0601010e18f831d02560c8a01bc03500c2000403c8037009a0d2c021835c809b00dc030803f0002068c0ef817702ea093403b8097003a022405080ed00960394026804e80870cf41548362806f00040308079006a0b9c0298326806b000403081dd03be05dc01a80c900ee0284021803f006e046c026c1dd027d010e0218427025e10a2021c1330272109201bc03700660eb201ac00100c2068c0ee81df02ea0934039807700be025c03d801d011203b406d803500fa101c0978400806b010c042803501160df40eb8364806b010c0ee81e903a60a5414b829902be0a2c0e880bb009a04fc03281fb0376023401a83ab073e059415c8251075102361d183eb00b61012045c15d0832075c1d44085874a100420983ed006a03ec0268261050101f6099813907fd01e60d180ce80e700040ee81df07b60b340f483d9025e0e741ef83d5048a0f92030c00103be01840398075865a031c1864073800201840ef80c900e3034c1e3406180020ee418d81df019a0f5a02fc1a101ed017602e83ce8027004c06a80d705c900060e6800080930124207405d86b6034c2074051861e035c1df404f809e02bc0548484809f11c411584748097012c22c80a708c5012e05780a9090501261ad80c9085500ee06f802d8196035c199402b8196035c19540298052035c06883de80530cbc0658322802f0d1c06b83fa80230fdc1b7815d07f500060008017007e05dc01481e5002202841a24029800200fc0148001002e00fc008c3f900220d140bb802b03ca0282015c011005302bc058812d028611ca00dc07d01a20172008c01101260014027817702ea05b40f34011811605ec014802d002202b4137827104e6097c12e814503d607bc002817700360794051849d00560274068811d0075006e0bb817503ce098c05b84a9013a127405e801b092d00b60f581ef000a022c0bb817b08e2050c08f81e50246028c2378467005a06a4038826f02320452014c02908ee0c6c024804b03ca050c2564029805201cc13882690022001402481e503e205040bb817b020e042a014c1f1005211ca00dc1910035005e000803f00f2023400b80b1068a02bc0428460802f014400b81e500c20c94204840f02660e9c19283ef048a105a028c079002e079405b80d501b20c7c02f832302620c640288059047605a40eb8285052a0a5c136806901fa01d415b4079802e079400b80b70312017c03c80b1015e035c185830f0626096415a4079860e04d41df83b700a205a40eb805904760a5403c817f04da01d407e4135860e04d41dd418987820f3418883d107960e6c1e780b10266060e11d81690509017e0c180d500bd)) (q (ReplayFast.packedGroup 5 0x6540378203001200dc0764009802a00340038005004e06540c281b300de0024006800503e6069c0058051003500560e28004801707d4092802080130294013819500150016001801d007e00d40068009034a067c002802300f207941508083009e08d410d821d022e0132004c01d000a008c006800901260a8403c40098012016c002c023001a010400a8005007e00d403c80570062005c093805d049d005600680930082008c00a8019008d0056011800d0126010400a802500ea0066016806901ea00ac02280188047008c006809305420104014802f050d00a609f80390079008e006803f008200d4002809e803f00a4011815d003d00a617680c90701008e1a180c908410076020800d800600fc011800d00be0194011400d8066003400e8005055a018c019801f8052108a00ec00d0066008c04b801d00850036011809100b2062c00481f9001a007c0e7813f0362049a021c053012d008e01180330472015412580e9012e007403540238066008c07c80dc8047032c01980430045015e0db80a0808700cc021805680eb01d424d80a7091d01d605880aa80c7018c117804a80c701d405380af08cd00ae015806280d3037406b80cb05d1018e19b80c90839015e21080cb088100ce0198002809b044c147403380660a7401981df03ee00140cd4033806602dc034807700ae02440624037844a088c0374033839a025c0418037009a01e200cc03301ae018c00c4079828604b401e406d825a050c0364075890e02a422e405f819e081a02bc00900ae017a030c061018101ce0c281c680e3033c0fc4053834e092c029806b832e0222017c02f02e1008e1c080cb06dd006617a82f302a60be2006c0190005001e0068007004500c601881b90145013e0ca806b030e08c402781b700dd017e02f827880df017c0bc402d805a0432036c06d014e0602036c4850152116a034c2db00da01ac05f4067827a04dc18e4065801207da02fc2e100be0554163405f85be0424082814c80a7087c029405d8332087404a405b82fa05c202cc0e90471000600080608033008c00c809680ab087c11b4053834e08da01cc03901e610dc09984348017002c043802680a30884127820502a100860c98021004d013e10081ff049d01360a28124809306bc0e44045844e03ba01ec0b3016211cc05780b28077075c14180fc807303cc19f4037802a008a019c173006e00cc1ca403782ba055c225403382a60e4a00dc2b104ed003e00780c900e9005e0da80a28013005c004801301920bec17182f50012004c00b80c905f20bbc0b48251038600dc1754017802e00241c282e90026035c1c3838906ce) (q (ReplayFast.packedGroup 3 0x4b40008005001a0e8406180990025001e000800d000e0fdc1fe83a105360264008401387fa004601d83e8801f0fdc1d083e9048a0ff2006c00107ae0c6c06883f88017069c004c0010021001e003800900ce04e41924009864604ec20740078806019c200400580260006004800b000e001407380010185002e0068005000e002c049818500120182005c00d000e00140c281c70082003c01f800b00020724024824f03620174093400f800e00340028185038e024c0208019007e012a005c00700d90026002800d00e6001e0048007053a003a004c007001a0a740d3801e800f005400281b3001a07cc0c28007004e) (ReplayFast.packedGroup 1 0x60004002800b001201c409481e9059e003c18d4005800a00041fb4005800e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9609 : (runProg 5 (evenMask 217) (s9609,get4 s9609 0) p9609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h44 h68 h86 h88 h90 h92 h96 h100 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1654 u88 88) u92 92) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96) u128 128)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u77 := (R u80 (R u79 Z742 79) 80)
  have u75 := (R u80 (R u79 Z743 79) 80)
  have u71 := (R u80 (R u79 Z744 79) 80)
  have u111 := (R u80 (R u79 Z746 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u96 (R u80 (R u79 Z787 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z790 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z792 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u90 Z1527 90) 94) 96)
  have u126 := (R u96 (R u94 (R u90 Z1539 90) 94) 96)
  have good : Claims4 f s9609 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u113 Z2943 113),(R (R (R Z5386 u86 86) u102 102) u112 112),(R (R u1 Z18 1) u33 33)⟩,⟨Z948,Z3595,Z7186,Z948⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4760 u72 72) u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z130 65),(R u127 Z3056 127),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u65 Z130 65)⟩,⟨(R (R Z1071 u86 86) u93 93),Z3810,Z7630,(R (R Z1071 u86 86) u93 93)⟩,⟨Z2002,(R (R Z4792 u72 72) u86 86),Z2002,Z2002⟩,⟨Z2684,(R (R (R (R Z5078 u36 36) u78 78) u86 86) u100 100),Z2684,Z2684⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z3194,(R (R (R Z5783 u36 36) u100 100) u112 112),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4036 u72 72) u112 112),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z4860 u36 36) u72 72) u100 100),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2768,(R Z5205 u86 86),Z2768,Z2768⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z3397,Z6930,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u90 Z1265 90),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2348,(R Z4901 u72 72),Z2348,Z2348⟩,⟨(R u127 Z2847 127),(R Z5324 u86 86),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2966,(R Z5394 u86 86),(R u65 Z23 65)⟩,⟨Z969,Z3632,Z7200,Z969⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4769 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2571 113),(R (R Z4965 u76 76) u126 126),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z194,(R u44 Z3085 44),(R Z5484 u112 112),Z194⟩,⟨(R u24 Z1079 24),Z3866,Z7779,(R u24 Z1079 24)⟩,⟨Z2030,(R (R (R Z4798 u72 72) u86 86) u126 126),Z2030,Z2030⟩,⟨(R u49 Z2706 49),(R (R Z5086 u78 78) u86 86),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u24 Z356 24),(R u63 Z3247 63),(R Z5833 u112 112),(R u24 Z356 24)⟩,⟨(R u24 Z1185 24),(R Z4190 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2115,(R (R (R Z4872 u72 72) u102 102) u112 112),Z2115,Z2115⟩,⟨(R (R Z2801 u86 86) u126 126),Z5219,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z3452,Z6944,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z4736 u72 72) u76 76),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2364,(R (R Z4921 u76 76) u86 86),Z2364,Z2364⟩,⟨Z2859,(R (R (R (R Z5353 u36 36) u86 86) u93 93) u100 100),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u90 Z2995 90),(R (R Z5413 u86 86) u112 112),(R u1 Z41 1)⟩,⟨(R u68 Z999 68),Z3680,Z7275,(R u68 Z999 68)⟩,⟨(R Z1814 u100 100),(R Z4781 u72 72),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3099,(R Z5647 u112 112),(R u65 Z239 65)⟩,⟨(R u24 Z1089 24),Z3879,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2038,(R Z4810 u72 72),Z2038,Z2038⟩,⟨(R u113 Z2732 113),(R (R Z5187 u78 78) u112 112),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z483 u26 26),(R u63 Z3265 63),(R (R Z5870 u112 112) u126 126),(R Z483 u26 26)⟩,⟨(R u24 Z1192 24),(R (R Z4298 u86 86) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2241 u75 75) u111 111),(R (R Z4882 u72 72) u126 126),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R Z5311 u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R Z886 u26 26),Z3495,Z7019,(R Z886 u26 26)⟩,⟨Z1402,(R (R Z4743 u72 72) u76 76),Z1402,Z1402⟩,⟨(R Z2478 u16 16),(R (R (R Z4943 u76 76) u86 86) u102 102),(R Z2478 u16 16),(R Z2478 u16 16)⟩,⟨(R u24 Z2878 24),(R (R Z5361 u86 86) u93 93),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u63 Z3036 63),(R (R Z5417 u86 86) u126 126),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z3761,(R Z7431 u92 92),Z1023⟩,⟨(R u34 Z1930 34),(R (R (R Z4787 u72 72) u86 86) u93 93),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2634 113),(R (R Z5057 u78 78) u86 86),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z267,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z5758 u36 36) u100 100) u102 102),Z267⟩,⟨(R u24 Z1130 24),Z3885,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2045,(R (R Z4841 u72 72) u93 93),Z2045,Z2045⟩,⟨(R u113 Z2745 113),(R (R (R Z5198 u36 36) u86 86) u100 100),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z621 15),(R u63 Z3272 63),(R Z6905 u92 92),(R u15 Z621 15)⟩,⟨(R u24 Z1201 24),(R Z4305 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 Z2255 44),(R (R Z4894 u72 72) u112 112),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z2834 127),(R (R Z5318 u86 86) u102 102),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z913 u86 86),Z3553,Z7051,(R Z913 u86 86)⟩,⟨Z1464,(R (R Z4749 u72 72) u76 76),Z1464,Z1464⟩,⟨(R u113 Z2540 113),(R (R Z4949 u76 76) u86 86),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R (R Z2910 u88 88) u128 128),(R (R (R Z5379 u36 36) u86 86) u100 100),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2953 113),(R (R Z5387 u86 86) u102 102),(R u65 Z19 65)⟩,⟨Z949,Z3596,(R Z7190 u92 92),Z949⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z4764 u72 72) u78 78) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z4958 u76 76),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100),(R u127 Z3057 127),(R (R Z5471 u36 36) u100 100),(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100)⟩,⟨(R Z1072 u86 86),Z3830,(R Z7685 u92 92),(R Z1072 u86 86)⟩,⟨Z2006,(R (R (R Z4795 u72 72) u86 86) u112 112),Z2006,Z2006⟩,⟨Z2686,(R (R (R Z5079 u78 78) u86 86) u102 102),Z2686,Z2686⟩⟩,⟨⟨(R u15 Z308 15),(R Z3199 u30 30),(R (R (R Z5784 u36 36) u100 100) u112 112),(R u15 Z308 15)⟩,⟨(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R Z4058 u76 76) u86 86),(R (R (R Z1179 u71 71) u88 88) u95 95),(R (R (R Z1179 u71 71) u88 88) u95 95)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R (R Z4864 u36 36) u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨Z2773,(R Z5206 u86 86),Z2773,Z2773⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z3418,(R Z6934 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z4733 u72 72) u76 76) u78 78),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2358,(R (R Z4903 u72 72) u126 126),Z2358,Z2358⟩,⟨(R u127 Z2850 127),(R Z5325 u86 86),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2977,(R Z5395 u86 86),(R u65 Z24 65)⟩,⟨Z970,Z3639,(R Z7231 u92 92),Z970⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R Z4772 u72 72) u93 93),(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨(R u113 Z2574 113),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3086,(R Z5503 u112 112),(R u1 Z200 1)⟩,⟨(R u24 Z1080 24),Z3873,Z7801,(R u24 Z1080 24)⟩,⟨Z2032,(R Z4800 u72 72),Z2032,Z2032⟩,⟨(R u49 Z2707 49),(R (R (R Z5087 u78 78) u86 86) u126 126),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u24 Z369 24),(R u127 Z3253 127),(R Z5857 u112 112),(R u24 Z369 24)⟩,⟨(R u24 Z1186 24),(R Z4192 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u34 Z2156 34),(R (R Z4874 u72 72) u102 102),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z5255 u93 93),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z3458,(R Z6980 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R (R Z4739 u72 72) u76 76) u93 93),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2368,(R (R Z4937 u76 76) u86 86),Z2368,Z2368⟩,⟨(R u24 Z2872 24),(R (R (R Z5354 u86 86) u93 93) u102 102),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u90 Z3006 90),(R (R (R Z5414 u86 86) u112 112) u126 126),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u68 Z1006 68),Z3756,Z7276,(R u68 Z1006 68)⟩,⟨(R Z1815 u100 100),(R (R Z4783 u72 72) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2623 113),(R Z5044 u76 76),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z261,(R (R Z3119 u92 92) u128 128),(R (R Z5702 u93 93) u112 112),Z261⟩,⟨(R u24 Z1092 24),Z3880,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2039,(R Z4811 u72 72),Z2039,Z2039⟩,⟨(R u113 Z2733 113),(R Z5193 u86 86),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z484 u26 26),(R u63 Z3267 63),(R Z6481 u92 92),(R Z484 u26 26)⟩,⟨(R u24 Z1194 24),(R (R Z4300 u86 86) u112 112),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u44 Z2248 44),(R (R Z4885 u72 72) u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2806,(R Z5314 u86 86),Z2806,Z2806⟩⟩,⟨⟨Z887,Z3498,Z7020,Z887⟩,⟨Z1403,(R (R Z4745 u72 72) u76 76),Z1403,Z1403⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z4944 u76 76) u86 86),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z2886,(R (R (R Z5375 u36 36) u86 86) u100 100),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3045 127),(R Z5439 u112 112),(R u1 Z104 1)⟩,⟨Z1025,Z3763,(R Z7432 u92 92),Z1025⟩,⟨(R u34 Z1931 34),(R (R (R (R Z4789 u36 36) u72 72) u86 86) u100 100),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2635 113),(R Z5070 u78 78),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z270,(R u63 Z3128 63),(R (R (R Z5764 u36 36) u100 100) u112 112),Z270⟩,⟨Z1155,(R (R Z3986 u72 72) u86 86),Z1155,Z1155⟩,⟨Z2046,(R (R (R Z4845 u72 72) u93 93) u112 112),Z2046,Z2046⟩,⟨Z2753,(R Z5200 u86 86),Z2753,Z2753⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z3317,Z6910,(R (R Z694 u16 16) u30 30)⟩,⟨Z1235,(R (R Z4330 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u44 Z2258 44),(R (R Z4898 u72 72) u112 112),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z2837 127),(R Z5319 u86 86),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z917,Z3560,(R Z7115 u92 92),Z917⟩,⟨(R Z1470 u30 30),(R (R (R Z4750 u72 72) u76 76) u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2541,(R (R Z4950 u76 76) u86 86),Z2541,Z2541⟩,⟨(R (R Z2911 u88 88) u128 128),(R (R (R Z5380 u36 36) u86 86) u100 100),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2955 113),(R (R (R Z5389 u86 86) u102 102) u126 126),(R u65 Z20 65)⟩,⟨Z966,Z3613,Z7195,Z966⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4766 u72 72) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),(R (R Z4962 u76 76) u112 112),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100),(R u127 Z3062 127),(R Z5473 u102 102),(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100)⟩,⟨(R (R Z1074 u86 86) u93 93),Z3842,(R Z7686 u92 92),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2027 u71 71) u111 111),(R (R Z4796 u72 72) u86 86),(R (R Z2027 u71 71) u111 111),(R (R Z2027 u71 71) u111 111)⟩,⟨Z2688,(R (R (R Z5084 u78 78) u86 86) u112 112),Z2688,Z2688⟩⟩,⟨⟨(R u15 Z309 15),(R Z3200 u30 30),(R (R Z5786 u36 36) u100 100),(R u15 Z309 15)⟩,⟨(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R Z4060 u76 76) u86 86),(R (R (R Z1180 u71 71) u88 88) u95 95),(R (R (R Z1180 u71 71) u88 88) u95 95)⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R Z4865 u36 36) u72 72) u100 100),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z2776,(R (R Z5207 u86 86) u126 126),Z2776,Z2776⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z3420,Z6939,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z4734 u72 72) u76 76),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2362,(R (R (R Z4905 u76 76) u78 78) u86 86),Z2362,Z2362⟩,⟨(R u127 Z2852 127),(R (R Z5326 u86 86) u126 126),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2989 u26 26),(R Z5400 u86 86),(R u65 Z26 65)⟩,⟨(R u24 Z971 24),Z3641,(R Z7235 u92 92),(R u24 Z971 24)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R (R Z4774 u36 36) u72 72) u100 100),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2576 113),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z213 1),(R u44 Z3087 44),(R (R Z5505 u112 112) u126 126),(R u1 Z213 1)⟩,⟨Z1086,Z3874,Z7830,Z1086⟩,⟨Z2033,(R (R (R Z4803 u36 36) u72 72) u100 100),Z2033,Z2033⟩,⟨(R u113 Z2727 113),(R (R Z5093 u78 78) u102 102),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R u127 Z3257 127),Z5860,(R (R Z375 u4 4) u16 16)⟩,⟨(R u24 Z1188 24),(R Z4253 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R Z4879 u72 72) u112 112),(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),Z5289,(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z3465,Z7009,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1390 u75 75) u92 92) u95 95),(R (R (R (R Z4741 u36 36) u72 72) u76 76) u100 100),(R (R (R Z1390 u75 75) u92 92) u95 95),(R (R (R Z1390 u75 75) u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z4940 u76 76) u86 86) u93 93),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u24 Z2874 24),(R (R (R Z5359 u86 86) u93 93) u112 112),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u90 Z3007 90),(R Z5415 u86 86),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z3758,(R Z7340 u92 92),(R u68 Z1012 68)⟩,⟨(R Z1894 u33 33),(R (R Z4784 u72 72) u86 86),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2624 113),(R (R Z5051 u76 76) u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z262,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z5753 u36 36) u100 100) u102 102),Z262⟩,⟨Z1095,Z3881,Z1095,Z1095⟩,⟨Z2040,(R (R Z4834 u72 72) u112 112),Z2040,Z2040⟩,⟨(R u113 Z2739 113),(R Z5195 u86 86),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z518 15),(R u63 Z3269 63),(R Z6483 u92 92),(R u15 Z518 15)⟩,⟨(R u24 Z1195 24),(R Z4302 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u44 Z2249 44),(R (R Z4890 u72 72) u112 112),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z2811 63),(R (R Z5315 u86 86) u93 93),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z889 u26 26),Z3517,Z7021,(R Z889 u26 26)⟩,⟨Z1404,(R (R (R Z4747 u72 72) u76 76) u112 112),Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R (R Z4946 u76 76) u86 86),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z2897,(R (R (R Z5376 u36 36) u86 86) u100 100),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u127 Z3050 127),Z5440,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1046,Z3764,Z7471,Z1046⟩,⟨(R u34 Z1943 34),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2665,(R (R Z5073 u78 78) u86 86),Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R u127 Z3162 127),(R (R (R Z5775 u36 36) u100 100) u112 112),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1168,(R (R Z3988 u72 72) u86 86),Z1168,Z1168⟩,⟨Z2050,(R (R Z4847 u72 72) u93 93),Z2050,Z2050⟩,⟨Z2755,(R Z5201 u86 86),Z2755,Z2755⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z3378,Z6914,(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1259 u26 26),(R Z4356 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2261 44),(R (R Z4899 u72 72) u112 112),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z2840 127),(R Z5320 u86 86),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z937,Z3589,Z7170,Z937⟩,⟨(R Z1471 u30 30),(R (R Z4751 u72 72) u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2545 49),(R (R (R Z4951 u76 76) u86 86) u126 126),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u49 Z2921 49),(R (R (R (R Z5381 u36 36) u86 86) u100 100) u126 126),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2956 113),(R (R Z5393 u86 86) u112 112),(R u65 Z22 65)⟩,⟨Z967,Z3620,Z7199,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4768 u72 72) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),(R Z4963 u76 76),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100),(R u127 Z3063 127),(R (R Z5477 u102 102) u112 112),(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1077 24),Z3848,(R Z7687 u92 92),(R u24 Z1077 24)⟩,⟨(R (R Z2029 u71 71) u111 111),(R (R Z4797 u72 72) u86 86),(R (R Z2029 u71 71) u111 111),(R (R Z2029 u71 71) u111 111)⟩,⟨Z2691,(R (R Z5085 u78 78) u86 86),Z2691,Z2691⟩⟩,⟨⟨(R u15 Z320 15),(R Z3201 u30 30),(R Z5832 u112 112),(R u15 Z320 15)⟩,⟨(R u24 Z1183 24),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2112,(R (R (R Z4866 u36 36) u72 72) u100 100),Z2112,Z2112⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z5212 u36 36) u100 100),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z3451,Z6943,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R (R Z4735 u72 72) u76 76) u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2363,(R (R Z4906 u76 76) u78 78),Z2363,Z2363⟩,⟨Z2855,(R (R Z5348 u86 86) u112 112),Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2994,(R (R Z5412 u86 86) u112 112),(R u65 Z30 65)⟩,⟨(R u24 Z983 24),Z3661,(R Z7236 u92 92),(R u24 Z983 24)⟩,⟨Z1765,(R (R Z4780 u72 72) u112 112),Z1765,Z1765⟩,⟨(R Z2593 u98 98),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u65 Z226 65),(R u44 Z3091 44),Z5506,(R u65 Z226 65)⟩,⟨(R u24 Z1088 24),Z3875,Z7852,(R u24 Z1088 24)⟩,⟨Z2034,(R (R Z4809 u72 72) u112 112),Z2034,Z2034⟩,⟨(R u113 Z2731 113),(R (R Z5098 u78 78) u112 112),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z5869 u112 112),(R u1 Z414 1)⟩,⟨(R u24 Z1189 24),(R (R (R Z4273 u36 36) u86 86) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),(R Z4881 u72 72),(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R Z5307 u112 112),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z3488,Z7013,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1392 u75 75) u92 92) u95 95),(R (R (R Z4742 u72 72) u76 76) u102 102),(R (R (R Z1392 u75 75) u92 92) u95 95),(R (R (R Z1392 u75 75) u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u24 Z2875 24),(R (R Z5360 u86 86) u93 93),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u63 Z3025 63),(R (R Z5416 u86 86) u126 126),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1018 u88 88) u92 92),Z3759,Z7380,(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z1920 u102 102),(R (R Z4786 u72 72) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2633 113),(R Z5054 u76 76),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z263,(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),Z263⟩,⟨Z1129,Z3882,Z1129,Z1129⟩,⟨Z2044,(R Z4835 u72 72),Z2044,Z2044⟩,⟨(R u113 Z2744 113),(R (R Z5196 u86 86) u93 93),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u44 Z581 44),(R u63 Z3270 63),Z6902,(R u44 Z581 44)⟩,⟨(R u24 Z1198 24),(R Z4304 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u44 Z2252 44),(R Z4892 u72 72),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z2824 63),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u90 Z905 90),Z3536,Z7034,(R u90 Z905 90)⟩,⟨Z1414,(R (R Z4748 u72 72) u76 76),Z1414,Z1414⟩,⟨(R u113 Z2526 113),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u127 Z3051 127),(R (R Z5450 u93 93) u112 112),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),Z3765,(R Z7575 u92 92),(R (R Z1070 u86 86) u93 93)⟩,⟨Z1977,(R (R Z4791 u72 72) u86 86),Z1977,Z1977⟩,⟨Z2682,(R (R (R Z5076 u78 78) u86 86) u93 93),Z2682,Z2682⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z3182,(R (R Z5777 u36 36) u100 100),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R Z4034 u72 72) u112 112),(R (R (R Z1176 u71 71) u88 88) u95 95),(R (R (R Z1176 u71 71) u88 88) u95 95)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z4859 u36 36) u72 72) u100 100) u102 102),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z2767,(R (R Z5204 u86 86) u112 112),Z2767,Z2767⟩⟩,⟨⟨(R (R u15 Z741 15) u16 16),Z3395,Z6915,(R (R u15 Z741 15) u16 16)⟩,⟨(R Z1260 u26 26),(R (R Z4568 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2344 u77 77) u111 111),(R (R (R Z4900 u72 72) u112 112) u126 126),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R u127 Z2841 127),(R (R Z5323 u86 86) u112 112),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z940,Z3591,(R Z7176 u92 92),Z940⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z4752 u72 72) u78 78) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z4954 u76 76) u93 93),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u113 Z2940 113),(R (R Z5382 u86 86) u102 102),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9609 ok9609)
