import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s28884 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086654480) (lf 1098987168514900038) (lf 57349)) (node (lf 130853629149326) (lf 1134992876326158364) (lf 130853629149326) (lf 130853629149326)) (node (lf 66526426882133) (lf 1135023662652096588) (lf 66526426882133) (lf 66526426882133)) (node (lf 112434676557187077582389332) (lf 801717702841434120) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624369291) (lf 123158389325868) (lf 13624369291) (lf 13624369291)) (node (lf 12027664488512367419398) (lf 927837185984806952) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 139103053717661) (lf 115455096930312) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056863) (lf 6051198665889813790732) (lf 1056863) (lf 1056863))) (node (node (lf 14295408773) (lf 138551552344140) (lf 14295408773) (lf 14295408773)) (node (lf 59928551710733) (lf 113254932578348) (lf 59928551710733) (lf 59928551710733)) (node (lf 1099008067021611172) (lf 1004411579561197604) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326247) (lf 7305649324896429572116) (lf 3326247) (lf 3326247))) (node (node (lf 6509830161) (lf 123151745122320) (lf 6509830161) (lf 6509830161)) (node (lf 63228026216531) (lf 1008901980485681198) (lf 63228026216531) (lf 63228026216531)) (node (lf 110016382146554406048989228) (lf 1044957722384859206) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277145) (lf 8707800041680603316260) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 13087211536) (lf 9003074072938827055186) (lf 1204363)) (node (lf 92487031319405306755432466) (lf 900805692213329948) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357961242) (lf 8265105228598277226574) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 801730896981164040) (lf 16577781975) (lf 16577781975))) (node (node (lf 10470137994) (lf 13086851124) (lf 10470137994) (lf 10470137994)) (node (lf 5436416071) (lf 954865381221548072) (lf 5436416071) (lf 5436416071)) (node (lf 1843297) (lf 1004393985764278284) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 6567788564747913576460) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 1008923975214694486) (lf 6107144219) (lf 6107144219)) (node (lf 114912858300559) (lf 138546787041324) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577781927) (lf 1004396186532397094) (lf 16577781927) (lf 16577781927)) (node (lf 3473719) (lf 8560090972305744085012) (lf 3473719) (lf 3473719))) (node (node (lf 15302172834) (lf 1135002771930857488) (lf 15302172834) (lf 15302172834)) (node (lf 1744981) (lf 981901273039798324) (lf 1744981) (lf 1744981)) (node (lf 16175194319) (lf 1062972121162809418) (lf 16175194319) (lf 16175194319)) (node (lf 3195235) (lf 8707664934791293583398) (lf 3195235) (lf 3195235)))) (node (node (node (lf 303109) (lf 1080971123422527516) (lf 303109) (lf 303109)) (node (lf 1531963) (lf 1134992876326453276) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 1080980466855444564) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 1062940778772611080) (lf 8255135803) (lf 8255135803))) (node (node (lf 2214731785) (lf 963872585778118714) (lf 2214731785) (lf 2214731785)) (node (lf 57730333810761) (lf 1008922871206674472) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925349) (lf 1004423672578670604) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 9002812825677532119052) (lf 3293453) (lf 3293453))) (node (node (lf 10478164982626875818004) (lf 138551552344184) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535523155985) (lf 113254932774956) (lf 44535523155985) (lf 44535523155985)) (node (lf 108807751488355205353373736) (lf 1004413778987139114) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162439) (lf 7305658340891777351716) (lf 3162439) (lf 3162439))) (node (node (lf 2751766537) (lf 131948912148496) (lf 2751766537) (lf 2751766537)) (node (lf 7852499029) (lf 1008916274136842312) (lf 7852499029) (lf 7852499029)) (node (lf 111225898279995991999184976) (lf 990907373118521426) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3457393) (lf 8707800044979138199594) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740061023700435124228) (lf 123158389325864) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 516151) (lf 102258474057768) (lf 516151) (lf 516151)) (node (lf 53332555702301) (lf 76972189384712) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020102025499227619420) (lf 1098987168514752520) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161240211) (lf 113262784528460) (lf 14161240211) (lf 14161240211)) (node (lf 12175328519691929477130) (lf 95661135872044) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7315726437) (lf 945837291984273428) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 8707800028486463782924) (lf 3490077) (lf 3490077))) (node (node (lf 270359) (lf 117653515862032) (lf 270359) (lf 270359)) (node (lf 62128917192721) (lf 1080980466318344236) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846266603) (lf 1004423675128807474) (lf 16846266603) (lf 16846266603)) (node (lf 3490127) (lf 7748434241857140441124) (lf 3490127) (lf 3490127))) (node (node (lf 24741897609229) (lf 1080983764853276688) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426915254355) (lf 963880279473832008) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846332147) (lf 1044956066809110620) (lf 16846332147) (lf 16846332147)) (node (lf 3391869) (lf 990889780731117618) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 90119) (lf 10939367440) (lf 8707800062571324244042) (lf 90119)) (node (lf 3154485265) (lf 837755296490553372) (lf 3154485265) (lf 3154485265)) (node (lf 53332287332425) (lf 1008926169741606988) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461525) (lf 76971719622664) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15944059559947) (lf 13087211564) (lf 15944059559947) (lf 15944059559947)) (node (lf 127007486189767) (lf 1080959575597105192) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135030266232520860) (lf 120952655151112) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909407) (lf 8707529812508821061644) (lf 909407) (lf 909407))) (node (node (lf 5838921751) (lf 1008919577168183374) (lf 5838921751) (lf 5838921751)) (node (lf 7315628109) (lf 131948911951916) (lf 7315628109) (lf 7315628109)) (node (lf 7047274567) (lf 945846088077295652) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 8707601874500905631764) (lf 3326251) (lf 3326251))) (node (node (lf 417827) (lf 95661001654288) (lf 417827) (lf 417827)) (node (lf 12470512451469814947858) (lf 109956263641140) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1135039063399416036) (lf 1099000917913403462) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539291) (lf 990882084149723172) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597587) (lf 107212853116956) (lf 9003074078436385194076) (lf 1597587)) (node (lf 1089973376418857106) (lf 837755297698627612) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439131) (lf 1008919574282502222) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077785) (lf 990882084149297160) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154255887) (lf 131954482479156) (lf 3154255887) (lf 3154255887)) (node (lf 48933703852103) (lf 1080973869248479272) (lf 48933703852103) (lf 48933703852103)) (node (lf 106390194929471083827036192) (lf 891789696731439116) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3219847) (lf 6567806579146423091212) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 117655797940259) (lf 10537361555) (lf 10537361555)) (node (lf 113813078204559) (lf 1008908577555300396) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454243881) (lf 1004418176765280294) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391803) (lf 9002902902068126203924) (lf 3391803) (lf 3391803))) (node (node (lf 30239724216359) (lf 8053489680) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933972369429) (lf 1008923970718318644) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911055) (lf 1004418179583852624) (lf 16040911055) (lf 16040911055)) (node (lf 3178857) (lf 8560226090190170095654) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1105927) (lf 10939105320) (lf 1105927) (lf 1105927)) (node (lf 12550824091) (lf 8043735265026314502172) (lf 12550824091) (lf 12550824091)) (node (lf 68725987057755) (lf 8855446079352376918102) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 1062942977795899400) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 109964249628744) (lf 3422724115) (lf 3422724115)) (node (lf 99135754527527676485877768) (lf 1008923970718318632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925351) (lf 1062972117002059788) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 8560181039900245147660) (lf 3457297) (lf 3457297))) (node (node (lf 86322065875085) (lf 900805692213133328) (lf 86322065875085) (lf 86322065875085)) (node (lf 62128917192783) (lf 123151745384492) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957033582820) (lf 990885382885965866) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293511) (lf 8560036937906308562980) (lf 3293511) (lf 3293511))) (node (node (lf 32438747504683) (lf 1080977167783411728) (lf 32438747504683) (lf 32438747504683)) (node (lf 134705007206611) (lf 7896134315027861192776) (lf 134705007206611) (lf 134705007206611)) (node (lf 132507057856721) (lf 1062964968028889170) (lf 132507057856721) (lf 132507057856721)) (node (lf 3277173) (lf 8707908131370195288106) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9740205152083120300036) (lf 138551552344104) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1728707) (lf 116553870049320) (lf 1728707) (lf 1728707)) (node (lf 68725718491165) (lf 90166329114632) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067245789) (lf 1044949469739221000) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 29139004465171) (lf 117653516156963) (lf 29139004465171) (lf 29139004465171)) (node (lf 129207314768011) (lf 927837185984806956) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852630117) (lf 990873288258060308) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 990868890010189836) (lf 3440927) (lf 3440927))) (node (node (lf 778267) (lf 8053391376) (lf 778267) (lf 778267)) (node (lf 132505178595529) (lf 1080981565829988396) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040943787) (lf 1099000916571226162) (lf 16040943787) (lf 16040943787)) (node (lf 3244369) (lf 9002812838871671652388) (lf 3244369) (lf 3244369))) (node (node (lf 7315234853) (lf 131949449314320) (lf 7315234853) (lf 7315234853)) (node (lf 103367511432038939215151126) (lf 1008916275747618888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 1098999263142862940) (lf 16577880243) (lf 16577880243)) (node (lf 3539325) (lf 9003056040948131495986) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 116559171977232) (lf 8560280153176907939914) (lf 1106053)) (node (lf 7583686673) (lf 963856087935975452) (lf 7583686673) (lf 7583686673)) (node (lf 103972048137830297584173128) (lf 1080987063388209228) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 134706416615636) (lf 738671705165299720) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 42333143965709) (lf 837765199141748782) (lf 42333143965709) (lf 42333143965709)) (node (lf 127008023109831) (lf 5100699688) (lf 127008023109831) (lf 127008023109831)) (node (lf 794719) (lf 129749620613128) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 6567779557548658819084) (lf 2056415) (lf 2056415))) (node (node (lf 14429642899) (lf 963886881576763476) (lf 14429642899) (lf 14429642899)) (node (lf 1695823) (lf 109955995058220) (lf 1695823) (lf 1695823)) (node (lf 6912794663) (lf 990882084351082532) (lf 6912794663) (lf 6912794663)) (node (lf 3326257) (lf 9002758786880050085908) (lf 3326257) (lf 3326257))) (node (node (lf 1466531) (lf 95662612267024) (lf 1466531) (lf 1466531)) (node (lf 133605092925651) (lf 1008916274136809524) (lf 133605092925651) (lf 133605092925651)) (node (lf 138554371817700) (lf 1004418179181199434) (lf 138554371817700) (lf 138554371817700)) (node (lf 3375457) (lf 9003001990056021557284) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 927831143905607708) (lf 1409359877) (lf 1409359877)) (node (lf 64324987297813) (lf 8855337961075482624028) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855819) (lf 8265105231896812109908) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872496543863466164312) (lf 765703198936973320) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13892706443) (lf 116559171977270) (lf 13892706443) (lf 13892706443)) (node (lf 48933166964745) (lf 119852807847976) (lf 48933166964745) (lf 48933166964745)) (node (lf 843877) (lf 909804096918732812) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8707628891700623392780) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 1008926176385433690) (lf 12550627467) (lf 12550627467)) (node (lf 8191291231262545068174) (lf 927851479636181036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528037642341) (lf 1044957720237375526) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 945837291514511380) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583015338118) (lf 963880277192015888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704933397) (lf 1008926169741606966) (lf 5704933397) (lf 5704933397)) (node (lf 62129856946281) (lf 1004423677142073424) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309929) (lf 8707908129171172032550) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79187223900077411688054791) (lf 13086670888) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 16845856923) (lf 8043744272225569259548) (lf 16845856923) (lf 16845856923)) (node (lf 51133398294557) (lf 1008926171352268890) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 990889780730806280) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 963880284506996808) (lf 5570453523) (lf 5570453523)) (node (lf 15570903238) (lf 1135026961187029032) (lf 15570903238) (lf 15570903238)) (node (lf 1990891) (lf 1004393986301149204) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 909804096448970764) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230797) (lf 95660598951952) (lf 121506572230797) (lf 121506572230797)) (node (lf 62127843418185) (lf 963883575726948396) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957033566408) (lf 1062972119015325738) (lf 131957033566408) (lf 131957033566408)) (node (lf 3195211) (lf 7305676355290286866468) (lf 3195211) (lf 3195211))) (node (node (lf 837765199679471754) (lf 1080980466318344208) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 134155184283858) (lf 7896161336625625464904) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507124957392) (lf 120952655151192) (lf 132507124957392) (lf 132507124957392)) (node (lf 3408249) (lf 891810588660383794) (lf 3408249) (lf 3408249)))) (node (node (node (lf 5033517067) (lf 10939367468) (lf 5033517067) (lf 5033517067)) (node (lf 1459221259950292996) (lf 131948911886376) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 139103322218715) (lf 97862910623752) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599005) (lf 120952453791752) (lf 16980599005) (lf 16980599005))) (node (node (lf 10182981059645553156114) (lf 119859854393420) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1053962173196812426) (lf 1008901980485435436) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852564517) (lf 1062930883168428052) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 8560280119092047478796) (lf 3195173) (lf 3195173))) (node (node (lf 1269903) (lf 3624239120) (lf 1269903) (lf 1269903)) (node (lf 123159329751240) (lf 119854821228588) (lf 123159329751240) (lf 123159329751240)) (node (lf 9224444023324234301610) (lf 1004417079401119814) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227987) (lf 8560181053094384680996) (lf 3227987) (lf 3227987))) (node (node (lf 3154468903) (lf 783712100156768284) (lf 3154468903) (lf 3154468903)) (node (lf 135804116066455) (lf 963883575726948428) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 1099005860212703327) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3441023) (lf 909835982286176326) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 123156241842192) (lf 990907372917162066) (lf 1597573)) (node (lf 7583637521) (lf 85769960390684) (lf 7583637521) (lf 7583637521)) (node (lf 1794139) (lf 138546787582028) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 1044916484389896200) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017453136196747268) (lf 963877534318641198) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8486430125394151096454) (lf 123151745187880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1843423) (lf 666609717040283660) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 8117306059743079727116) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 1080980471888609364) (lf 1269787) (lf 1269787)) (node (lf 100949364644900102929465358) (lf 119852807667756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638257831) (lf 1062939679261450276) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 7305712375291212873748) (lf 3424565) (lf 3424565))) (node (node (lf 88255274378863047984037892) (lf 981880382318559248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8043744303020015894674) (lf 123151745384500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584210991) (lf 1004423676739420234) (lf 7584210991) (lf 7584210991)) (node (lf 3490145) (lf 8560054953404329705510) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 963859940924637212) (lf 2483134469) (lf 2483134469)) (node (lf 1387172460461588500) (lf 981870486714155036) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956933029675210) (lf 981901275053113428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615723) (lf 936839987327189000) (lf 8389615723) (lf 8389615723))) (node (node (lf 927837190347636870) (lf 900827140340645946) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 5436416009) (lf 138546787221544) (lf 5436416009) (lf 5436416009)) (node (lf 942183) (lf 1004418175020449804) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 801717705391882252) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 1080987068958376032) (lf 1286173) (lf 1286173)) (node (lf 1712209) (lf 1008916274136809516) (lf 1712209) (lf 1712209)) (node (lf 66527500509225) (lf 1099000915765919782) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227973) (lf 9003056024455457079316) (lf 3227973) (lf 3227973))) (node (node (lf 57727112241189) (lf 113254932774928) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133264076821) (lf 981886981401952314) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129722695761) (lf 1062972121565462608) (lf 62129722695761) (lf 62129722695761)) (node (lf 3309933) (lf 9002812842170206535722) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355901063) (lf 13086851112) (lf 13355901063) (lf 13355901063)) (node (lf 16980074653) (lf 9298167905236374257692) (lf 16980074653) (lf 16980074653)) (node (lf 53332555767885) (lf 122606552866852) (lf 53332555767885) (lf 53332555767885)) (node (lf 68727732084845) (lf 936857579513495560) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161191059) (lf 1080973874818842696) (lf 14161191059) (lf 14161191059)) (node (lf 58829979639883) (lf 131949449314344) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990819) (lf 1004411578487455764) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 7748569336651822268428) (lf 3375389) (lf 3375389))) (node (node (lf 14832345237) (lf 109955994943504) (lf 14832345237) (lf 14832345237)) (node (lf 62127843418129) (lf 113257751363628) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315742763) (lf 1004413779524010034) (lf 7315742763) (lf 7315742763)) (node (lf 3359055) (lf 8707628904894762926116) (lf 3359055) (lf 3359055))) (node (node (lf 8633913991695749628042) (lf 1008923970718318608) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1098999269653364884) (lf 9298113886230101524552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852679219) (lf 129749620613208) (lf 7852679219) (lf 7852679219)) (node (lf 3506553) (lf 8117477217419641045042) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13624254603) (lf 117660831105068) (lf 13624254603) (lf 13624254603)) (node (lf 47834058006599) (lf 95661135872040) (lf 47834058006599) (lf 47834058006599)) (node (lf 139103053766813) (lf 111057050353672) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980484317) (lf 1098999263142838280) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537312403) (lf 131952334995532) (lf 10537312403) (lf 10537312403)) (node (lf 7315497035) (lf 3624304684) (lf 7315497035) (lf 7315497035)) (node (lf 15638241445) (lf 1004393987374891044) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 9003056020057410568204) (lf 3326245) (lf 3326245))) (node (node (lf 1826959) (lf 113254932512784) (lf 1826959) (lf 1826959)) (node (lf 131956429430984) (lf 131949449314348) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722466349) (lf 122608834773062) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424599) (lf 8707773020082839044132) (lf 3424599) (lf 3424599))) (node (node (lf 131403384971407) (lf 981870486713860124) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553853078) (lf 963886874261880908) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306044981) (lf 666609712007053320) (lf 66528306044981) (lf 66528306044981)) (node (lf 10939072528) (lf 8560226107782356140102) (lf 10939072528) (lf 10939072528)))))) (node (node (node (node (node (lf 90117) (lf 13086670864) (lf 9003056051943247773766) (lf 90117)) (node (lf 130853629116558) (lf 783712100156801052) (lf 130853629116558) (lf 130853629116558)) (node (lf 53332287348809) (lf 981902372551442508) (lf 53332287348809) (lf 53332287348809)) (node (lf 112434528969722038816768052) (lf 891789696731021320) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624500363) (lf 131952334995500) (lf 13624500363) (lf 13624500363)) (node (lf 12027736546106405347334) (lf 954858784151683112) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1135030266232520916) (lf 122609640030216) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1007735) (lf 7453151215494289850380) (lf 1007735) (lf 1007735))) (node (node (lf 954848892909928580) (lf 954876381639639118) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6241787981) (lf 116553870114860) (lf 6241787981) (lf 6241787981)) (node (lf 1892455) (lf 909817291058266148) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 7453223277486374420500) (lf 3162411) (lf 3162411))) (node (node (lf 303139) (lf 131948911886352) (lf 303139) (lf 303139)) (node (lf 50033618214931) (lf 954858786567913518) (lf 50033618214931) (lf 50033618214931)) (node (lf 110016824868412175078228012) (lf 1062958370959122502) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3359067) (lf 9002947946860493013028) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 138551552344080) (lf 1098999263142838360) (lf 1335435)) (node (lf 102266595197074) (lf 85767007666204) (lf 102266595197074) (lf 102266595197074)) (node (lf 104576584825608357357895706) (lf 963883578008715342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 135805928259798) (lf 891802890870751240) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 85771370446980) (lf 116561319460916) (lf 85771370446980) (lf 85771370446980)) (node (lf 5973286983) (lf 1080966172666970152) (lf 5973286983) (lf 5973286983)) (node (lf 106390194929471084095537232) (lf 765688908842614796) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657969249) (lf 8560036924712169029644) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959644179) (lf 1008923977362178134) (lf 3959644179) (lf 3959644179)) (node (lf 131405666967751) (lf 900822184887795756) (lf 131405666967751) (lf 131405666967751)) (node (lf 15503777959) (lf 1004400584578973734) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 8707664924895688933396) (lf 3506487) (lf 3506487))) (node (node (lf 125355399856260) (lf 109955995041808) (lf 125355399856260) (lf 125355399856260)) (node (lf 51133264076883) (lf 1008922871206674484) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194287) (lf 1098989367538212938) (lf 16175194287) (lf 16175194287)) (node (lf 3228003) (lf 9002812839971183280166) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10000375941) (lf 107212853674012) (lf 10000375941) (lf 10000375941)) (node (lf 11585104751532957909034) (lf 7896134290838605381660) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 9298239993616737894484) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 1098969576328445960) (lf 16980599027) (lf 16980599027))) (node (node (lf 5435957257) (lf 963877535123947578) (lf 5435957257) (lf 5435957257)) (node (lf 48933703852041) (lf 1080980466318344232) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990885) (lf 1044912086343999500) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 7453376395475658784780) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875817996) (lf 85764591550480) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 53331750412361) (lf 116553870311468) (lf 53331750412361) (lf 53331750412361)) (node (lf 132506789404873) (lf 936842187357421610) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211591) (lf 7674593222366639472676) (lf 3211591) (lf 3211591))) (node (node (lf 7046766629) (lf 963883575726948368) (lf 7046766629) (lf 7046766629)) (node (lf 6241820693) (lf 1080973869248512072) (lf 6241820693) (lf 6241820693)) (node (lf 132507192107241) (lf 1004423677276291154) (lf 132507192107241) (lf 132507192107241)) (node (lf 3482023) (lf 9002947950159027896362) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 131952334995496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 516143) (lf 109955994976296) (lf 516143) (lf 516143)) (node (lf 68725987057693) (lf 122604941836296) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227553884) (lf 111056580591624) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161436819) (lf 116553870311459) (lf 14161436819) (lf 14161436819)) (node (lf 12175328519692063694858) (lf 837765192095219756) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7852597349) (lf 1004418175557320724) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 945832893468000268) (lf 3522845) (lf 3522845))) (node (node (lf 778273) (lf 119852807553040) (lf 778273) (lf 778273)) (node (lf 101553901350691461298487368) (lf 116556286296108) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 15906726091) (lf 1044957721042681906) (lf 15906726091) (lf 15906726091)) (node (lf 3539279) (lf 801730899531415588) (lf 3539279) (lf 3539279))) (node (node (lf 59926403964965) (lf 1080987063388209168) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106587159) (lf 8265123239698251857992) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662547) (lf 1044957723861254236) (lf 16443662547) (lf 16443662547)) (node (lf 3416479) (lf 1044932977064869938) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 13086851088) (lf 8707809069770579001418) (lf 155655)) (node (lf 7583686701) (lf 900805692213264412) (lf 7583686701) (lf 7583686701)) (node (lf 66526963769429) (lf 1080983764853276748) (lf 66526963769429) (lf 66526963769429)) (node (lf 1135041812513980628) (lf 1044912086343319560) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 42333143932939) (lf 138551552344108) (lf 42333143932939) (lf 42333143932939)) (node (lf 113812943986823) (lf 95665565057064) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135028616763703452) (lf 122610311200776) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138689183988937637950) (lf 9002677717688710758412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237139) (lf 1008919579315667022) (lf 1237139) (lf 1237139)) (node (lf 6241755149) (lf 8053489708) (lf 6241755149) (lf 6241755149)) (node (lf 7047274535) (lf 1004418176631062564) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 9002749779680795328532) (lf 3359023) (lf 3359023))) (node (node (lf 1351843) (lf 95661135872016) (lf 1351843) (lf 1351843)) (node (lf 12470512453668838203410) (lf 954873077803057204) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1135039063399416036) (lf 936859779543466058) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3244381) (lf 1044925280483475492) (lf 3244381) (lf 3244381)))) (node (node (node (lf 7158066364012550996100) (lf 900827138327379996) (lf 9003074085033454960744) (lf 7158066364012550996100)) (node (lf 29140480991253) (lf 900805692481929244) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139083) (lf 9298167932724164952142) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950943320) (lf 1044925280483049480) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301739535) (lf 138551552344116) (lf 5301739535) (lf 5301739535)) (node (lf 57729796874311) (lf 109959216431144) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101313244) (lf 891789698409218060) (lf 15101313244) (lf 15101313244)) (node (lf 3285391) (lf 7674611223571009454092) (lf 3285391) (lf 3285391))) (node (node (lf 10537361547) (lf 117660831383638) (lf 10537361547) (lf 10537361547)) (node (lf 131405532717199) (lf 1080966172666970156) (lf 131405532717199) (lf 131405532717199)) (node (lf 66527500755017) (lf 91265841168422) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440955) (lf 8707773011286746021908) (lf 3440955) (lf 3440955))) (node (node (lf 88859811084653856798556166) (lf 138546787024912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241820755) (lf 1008926169741606964) (lf 6241820755) (lf 6241820755)) (node (lf 16040911023) (lf 114355585351760) (lf 16040911023) (lf 16040911023)) (node (lf 3211625) (lf 9002947947960004640806) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617319431) (lf 13086588968) (lf 2617319431) (lf 2617319431)) (node (lf 16845856947) (lf 8265096193911231774748) (lf 16845856947) (lf 16845856947)) (node (lf 53332555816989) (lf 1008923972329013334) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 891810587452260360) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 927851487487967304) (lf 5570207763) (lf 5570207763)) (node (lf 128107132035271) (lf 1080981565829988392) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 1098955282677751820) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 8707754992490189996044) (lf 3490065) (lf 3490065))) (node (node (lf 10537361557) (lf 1008892084880637968) (lf 10537361557) (lf 10537361557)) (node (lf 53331750412305) (lf 131948912148524) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080992019110461640) (lf 1004423674591936554) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342663) (lf 8707610890496253411364) (lf 3342663) (lf 3342663))) (node (node (lf 90068884478223274941366282) (lf 113257751363600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330785941) (lf 8043708267617806041160) (lf 121510330785941) (lf 121510330785941)) (node (lf 1085498367919587536) (lf 1062972121699680338) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3309941) (lf 9003074050948594499626) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1138699) (lf 95668450738220) (lf 1138699) (lf 1138699)) (node (lf 5704884297) (lf 117653515894824) (lf 5704884297) (lf 5704884297)) (node (lf 105181121531399715726983244) (lf 122606552645640) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599029) (lf 1062963868517138440) (lf 16980599029) (lf 16980599029))) (node (node (lf 29139004465157) (lf 117658683621452) (lf 29139004465157) (lf 29139004465157)) (node (lf 1053962173398212802) (lf 954858784151683116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 893029) (lf 1004423673115541524) (lf 893029) (lf 893029)) (node (lf 3490079) (lf 1044912086343942156) (lf 3490079) (lf 3490079))) (node (node (lf 778263) (lf 138546786926608) (lf 778263) (lf 778263)) (node (lf 132506252353743) (lf 117655797940268) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846250187) (lf 909835982755938374) (lf 16846250187) (lf 16846250187)) (node (lf 3293521) (lf 7453376408669798318116) (lf 3293521) (lf 3293521))) (node (node (lf 7315234829) (lf 1135039055815114768) (lf 7315234829) (lf 7315234829)) (node (lf 103367511432038939215052822) (lf 1080973869785677896) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315731) (lf 1099000919389798492) (lf 16846315731) (lf 16846315731)) (node (lf 3359103) (lf 9003074055346641010738) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 116561319460880) (lf 8707854105766852788298) (lf 1138821)) (node (lf 3020234769) (lf 981870486713892892) (lf 3020234769) (lf 3020234769)) (node (lf 12691792317210438565960) (lf 123153356161100) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1135041812513980628) (lf 747678904554258440) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 42334217707533) (lf 900827139535339566) (lf 42334217707533) (lf 42334217707533)) (node (lf 118211393151111) (lf 116553870114856) (lf 118211393151111) (lf 118211393151111)) (node (lf 778331) (lf 129757338238984) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 7453223273088327909388) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 981901280086278228) (lf 14429642887) (lf 14429642887)) (node (lf 44535523139655) (lf 5100716076) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040927463) (lf 1004423674189283364) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 6567806583544469602324) (lf 3162419) (lf 3162419))) (node (node (lf 1351717) (lf 927837185984806928) (lf 1351717) (lf 1351717)) (node (lf 133605361361107) (lf 1135017065582231604) (lf 133605361361107) (lf 133605361361107)) (node (lf 138554573168868) (lf 111057050468426) (lf 138554573168868) (lf 138554573168868)) (node (lf 3408225) (lf 8707908128071660404772) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 927848736091652124) (lf 2483101701) (lf 2483101701)) (node (lf 1387137825643986964) (lf 927827290380402716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410684874907) (lf 963886876543598676) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259417176) (lf 801731996492808200) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 11745222791) (lf 117660831105078) (lf 11745222791) (lf 11745222791)) (node (lf 57729259986953) (lf 123151745384488) (lf 57729259986953) (lf 57729259986953)) (node (lf 876645) (lf 1004413776973873164) (lf 876645) (lf 876645)) (node (lf 3457287) (lf 9002776796880513089548) (lf 3457287) (lf 3457287))) (node (node (lf 14698111115) (lf 1080983770423492698) (lf 14698111115) (lf 14698111115)) (node (lf 8781650092566125297806) (lf 954873077803057196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528037642313) (lf 1062940778773078054) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 9002956945263654748180) (lf 3547567) (lf 3547567))) (node (node (lf 126455045701766) (lf 981894675969933328) (lf 126455045701766) (lf 126455045701766)) (node (lf 64327135158293) (lf 981886979388571706) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584211053) (lf 1044949469739343952) (lf 7584211053) (lf 7584211053)) (node (lf 3342697) (lf 9003056034351061729318) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208351879) (lf 107214866432040) (lf 11208351879) (lf 11208351879)) (node (lf 1126002723126591642) (lf 8265105201110486532124) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605901) (lf 9298167939321234718810) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846119099) (lf 1044932977064558600) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 981894683016511560) (lf 10134659219) (lf 10134659219)) (node (lf 15570960585) (lf 1080987063388209192) (lf 15570960585) (lf 15570960585)) (node (lf 1925315) (lf 1004396185324437524) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 8117477196528920117260) (lf 3277077) (lf 3277077))) (node (node (lf 14832345243) (lf 3489988624) (lf 14832345243) (lf 14832345243)) (node (lf 44535388905489) (lf 981897974504865836) (lf 44535388905489) (lf 44535388905489)) (node (lf 1925227) (lf 1098971775352168490) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 7674611236765148987428) (lf 3244363) (lf 3244363))) (node (node (lf 1053944579064422562) (lf 116556286296080) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120960574963860) (lf 8043735289215570313288) (lf 120960574963860) (lf 120960574963860)) (node (lf 132506990739664) (lf 122610311200856) (lf 132506990739664) (lf 132506990739664)) (node (lf 3424633) (lf 8117459203021131530290) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9597722763) (lf 13086851116) (lf 9597722763) (lf 9597722763)) (node (lf 1459221260487163908) (lf 8053424168) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 123709890977949) (lf 122607492284424) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527069) (lf 127550328864776) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182981059645083369476) (lf 123156241842252) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8634058124478159274122) (lf 1080959575597105196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 827429) (lf 1062972117538930708) (lf 827429) (lf 827429)) (node (lf 3227941) (lf 8707854071681992327180) (lf 3227941) (lf 3227941))) (node (node (lf 1826971) (lf 102258474057744) (lf 1826971) (lf 1826971)) (node (lf 131955422773448) (lf 1080987063388209196) (lf 131955422773448) (lf 131955422773448)) (node (lf 1941613) (lf 945864779774967878) (lf 1941613) (lf 1941613)) (node (lf 3277139) (lf 8707755005684329529380) (lf 3277139) (lf 3277139))) (node (node (lf 91277957943849737030778894) (lf 85765396955164) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553951430) (lf 981897974504865868) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 1099005867393450088) (lf 2007157) (lf 2007157)) (node (lf 3506559) (lf 8560199086184591867974) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138823) (lf 123158389325840) (lf 1062964968028831826) (lf 1138823)) (node (lf 1369155862459154472) (lf 1134992876326191132) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 51133398278219) (lf 7896161339924160348238) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147447) (lf 1098959680723648520) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771370446980) (lf 981891932828155950) (lf 85771370446980) (lf 85771370446980)) (node (lf 8486466154191170060422) (lf 131948911951912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1827035) (lf 1004384090159480844) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 8560027917512914272268) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946378259) (lf 116561319755860) (lf 1946378259) (lf 1946378259)) (node (lf 100949364644900102929432590) (lf 123151745204268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911047) (lf 1062972118612672548) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 7674647256766074994708) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414891845003001860) (lf 1008901980485435408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8929188018558074372242) (lf 138546787221556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449731119) (lf 1044946171204460618) (lf 7449731119) (lf 7449731119)) (node (lf 3514795) (lf 7305712385186817523750) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 963877533110681628) (lf 106501) (lf 106501)) (node (lf 11437512784544503578662) (lf 1008892084881031196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8191345281055680184474) (lf 8855446078252865290324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 91265370996744) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140957193) (lf 102265520750650) (lf 1140957193) (lf 1140957193)) (node (lf 7047159881) (lf 1080977167783411752) (lf 7047159881) (lf 7047159881)) (node (lf 942187) (lf 76972190007308) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 8117369110137863028748) (lf 3326217) (lf 3326217))) (node (node (lf 51129237020685) (lf 123158389522528) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535523156041) (lf 1080973869248479276) (lf 44535523156041) (lf 44535523156041)) (node (lf 108807751488355205487820872) (lf 1004400584847409194) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260741) (lf 9003074038853966594068) (lf 3260741) (lf 3260741))) (node (node (lf 2751782921) (lf 117653516156944) (lf 2751782921) (lf 2751782921)) (node (lf 7852466261) (lf 927851479636213832) (lf 7852466261) (lf 7852466261)) (node (lf 7584194665) (lf 1098992666073096272) (lf 7584194665) (lf 7584194665)) (node (lf 3342701) (lf 8707755008982864412714) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13356032135) (lf 113262784528424) (lf 13356032135) (lf 13356032135)) (node (lf 2072733) (lf 95660598984744) (lf 2072733) (lf 2072733)) (node (lf 68725987057749) (lf 122607492390962) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 108857557303304) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 109964249989192) (lf 12013723795) (lf 12013723795)) (node (lf 12175328519692063703115) (lf 1135039055815114792) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1597603) (lf 909808494965243924) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 936825694213242892) (lf 3391773) (lf 3391773))) (node (node (lf 14832345229) (lf 5100601360) (lf 14832345229) (lf 14832345229)) (node (lf 62128917192777) (lf 963886874261880876) (lf 62128917192777) (lf 62128917192777)) (node (lf 8255266891) (lf 1004418177570586674) (lf 8255266891) (lf 8255266891)) (node (lf 3408207) (lf 9002776810074652622884) (lf 3408207) (lf 3408207))) (node (node (lf 3020251173) (lf 1080981565829988368) (lf 3020251173) (lf 3020251173)) (node (lf 134155184283796) (lf 8043744296414825070664) (lf 134155184283796) (lf 134155184283796)) (node (lf 7718199347) (lf 129757338239064) (lf 7718199347) (lf 7718199347)) (node (lf 3187075) (lf 9002920932959310135346) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 119857706909740) (lf 11476787339) (lf 11476787339)) (node (lf 56630151028807) (lf 837765192095219752) (lf 56630151028807) (lf 56630151028807)) (node (lf 139103322218709) (lf 122609103093768) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054703836) (lf 1062977062656868360) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14295408787) (lf 131954482479180) (lf 14295408787) (lf 14295408787)) (node (lf 5167996941) (lf 102258474123308) (lf 5167996941) (lf 5167996941)) (node (lf 16443613413) (lf 1004396186398179364) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 9003074034455920082956) (lf 3162407) (lf 3162407))) (node (node (lf 122056126677134) (lf 116553870049296) (lf 122056126677134) (lf 122056126677134)) (node (lf 1728595) (lf 1135039055815114796) (lf 1728595) (lf 1728595)) (node (lf 68726792233005) (lf 990900776048754758) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490135) (lf 9002920925262728740900) (lf 3490135) (lf 3490135))) (node (node (lf 131403384938639) (lf 1008892084880736284) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 981901273039798348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305913909) (lf 738667307118723080) (lf 66528305913909) (lf 66528305913909)) (node (lf 13086556176) (lf 945864779305205830) (lf 13086556176) (lf 13086556176)))))) (node (node (node (node (node (lf 155653) (lf 107214866432016) (lf 9003074066341757288518) (lf 155653)) (node (lf 1071952929991475342) (lf 85765396987932) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 66526963769431) (lf 1008923970718318668) (lf 66526963769431) (lf 66526963769431)) (node (lf 112434676543674628493180980) (lf 909804095508938760) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7453250302387237781643) (lf 131954482479148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12027736550504451858438) (lf 963865983540641832) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1008927827197329564) (lf 6376062984) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007711) (lf 7748299120674179547148) (lf 1007711) (lf 1007711))) (node (node (lf 1237015) (lf 954876383787122766) (lf 1237015) (lf 1237015)) (node (lf 7315529805) (lf 119852807651372) (lf 7315529805) (lf 7315529805)) (node (lf 7449944167) (lf 1004413778584485924) (lf 7449944167) (lf 7449944167)) (node (lf 3195179) (lf 738671708655091732) (lf 3195179) (lf 3195179))) (node (node (lf 319523) (lf 8053424144) (lf 319523) (lf 319523)) (node (lf 12470512453668972429395) (lf 8265123225404600696878) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104396091627) (lf 1062972120894373958) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391835) (lf 945846087607533604) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 107212853018652) (lf 1099005860212703320) (lf 1597579)) (node (lf 133053390676130) (lf 963856087936040988) (lf 133053390676130) (lf 133053390676130)) (node (lf 121510733439179) (lf 8265123242996786741326) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926621122665) (lf 936838887815544840) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10470137988) (lf 117660831105076) (lf 10470137988) (lf 10470137988)) (node (lf 7047028807) (lf 963880277192015912) (lf 7047028807) (lf 7047028807)) (node (lf 106390194929471084095537184) (lf 1004396184787566604) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162371) (lf 8707610877302113878028) (lf 3162371) (lf 3162371))) (node (node (lf 3959644171) (lf 1080981569252753494) (lf 3959644171) (lf 3959644171)) (node (lf 114912858267791) (lf 102259682132012) (lf 114912858267791) (lf 114912858267791)) (node (lf 1908841) (lf 1004411579695415334) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 9002812830075578630164) (lf 3522871) (lf 3522871))) (node (node (lf 125355399856260) (lf 116553870114832) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973385299) (lf 1080980466318344244) (lf 5973385299) (lf 5973385299)) (node (lf 16040943823) (lf 1099000918181838922) (lf 16040943823) (lf 16040943823)) (node (lf 3309923) (lf 7748542329347709157414) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074117765) (lf 1135014318951071772) (lf 11074117765) (lf 11074117765)) (node (lf 11585104751532957909018) (lf 8043708243428550230044) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555817045) (lf 1135023662652391508) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 93464394285064) (lf 16980599019) (lf 16980599019))) (node (node (lf 82209907356971112272592904) (lf 1008913531397734458) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 57729796874249) (lf 116556286296104) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 1044957718492545036) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 7674737324360576057356) (lf 3375377) (lf 3375377))) (node (node (lf 10478164980977407000588) (lf 85764859985936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 62127843434569) (lf 117653516156972) (lf 62127843434569) (lf 62127843434569)) (node (lf 132506789388489) (lf 1004418177033715754) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227975) (lf 747687704002871332) (lf 3227975) (lf 3227975))) (node (node (lf 57727112224777) (lf 981897974504865808) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045589) (lf 109959216463944) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192107217) (lf 1044950569250971730) (lf 132507192107217) (lf 132507192107217)) (node (lf 3539315) (lf 1062942977796276266) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79791760605864921497911300) (lf 131954482479144) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1630403) (lf 5100634152) (lf 1630403) (lf 1630403)) (node (lf 51132995575837) (lf 81370235961352) (lf 51132995575837) (lf 51132995575837)) (node (lf 14020088513050675347548) (lf 1062960569982205960) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7748434236364146507923) (lf 116559171977292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129207314800843) (lf 900815587817930796) (lf 129207314800843) (lf 129207314800843)) (node (lf 860261) (lf 81370236518420) (lf 860261) (lf 860261)) (node (lf 3359007) (lf 8707809035685718540300) (lf 3359007) (lf 3359007))) (node (node (lf 221207) (lf 123151745089552) (lf 221207) (lf 221207)) (node (lf 101553310987325458780586000) (lf 1135023662652096556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906726059) (lf 1062947375842844722) (lf 15906726059) (lf 15906726059)) (node (lf 3178833) (lf 8560090981101837107236) (lf 3178833) (lf 3178833))) (node (node (lf 59926403964941) (lf 123153356161040) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426915254295) (lf 8855419050058031251528) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 1062970465587028060) (lf 16443662515) (lf 16443662515)) (node (lf 3441021) (lf 1098976173398622258) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 113260637044752) (lf 9002956974950468698186) (lf 155659)) (node (lf 3154452497) (lf 85767007600668) (lf 3154452497) (lf 3154452497)) (node (lf 66526426865737) (lf 119854821228620) (lf 66526426865737) (lf 66526426865737)) (node (lf 138554908754148) (lf 1062926485121237000) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 15944059559941) (lf 95668450787374) (lf 15944059559941) (lf 15944059559941)) (node (lf 127008023060679) (lf 1135002771930857512) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135030266232471708) (lf 127550328922120) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056439) (lf 6125057699778824273932) (lf 2056439) (lf 2056439))) (node (node (lf 1237127) (lf 1080977171206242382) (lf 1237127) (lf 1237127)) (node (lf 7315496973) (lf 138546787024940) (lf 7315496973) (lf 7315496973)) (node (lf 7449927751) (lf 90166329540644) (lf 7449927751) (lf 7449927751)) (node (lf 3211569) (lf 6567788569145960087572) (lf 3211569) (lf 3211569))) (node (node (lf 1368227) (lf 837765192095219728) (lf 1368227) (lf 1368227)) (node (lf 12470512453668972421138) (lf 963880277192015924) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 131957302051044) (lf 1004417079669555274) (lf 131957302051044) (lf 131957302051044)) (node (lf 3277149) (lf 1062939679261392932) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1089541) (lf 89620667269148) (lf 1089541) (lf 1089541)) (node (lf 64324987412517) (lf 7896107269240841109532) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733373595) (lf 1080977168320561230) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515496) (lf 1062939679260966920) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301985295) (lf 10939367478) (lf 5301985295) (lf 5301985295)) (node (lf 44535120453641) (lf 1135017065582231592) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709958095056) (lf 1004411577950584844) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293443) (lf 765688908372852748) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 1135024766928781398) (lf 14698127515) (lf 14698127515)) (node (lf 131405532684431) (lf 102262634922028) (lf 131405532684431) (lf 131405532684431)) (node (lf 66527500754985) (lf 122606687289382) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506491) (lf 9002920916466635718676) (lf 3506491) (lf 3506491))) (node (node (lf 95668720124038) (lf 109956263641104) (lf 95668720124038) (lf 95668720124038)) (node (lf 64327672045651) (lf 1135039055815114804) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040714415) (lf 122609505861712) (lf 16040714415) (lf 16040714415)) (node (lf 3228009) (lf 1044926379995103270) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4764803079) (lf 95660598951971) (lf 4764803079) (lf 4764803079)) (node (lf 12550758555) (lf 954848890963263516) (lf 12550758555) (lf 12550758555)) (node (lf 51133398294605) (lf 9298167937122211463254) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315707) (lf 945853783786012680) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570224147) (lf 954873083104755784) (lf 5570224147) (lf 5570224147)) (node (lf 127557309112518) (lf 117655797940264) (lf 127557309112518) (lf 127557309112518)) (node (lf 1892547) (lf 1099000914021089292) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 7674755338759085572108) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230805) (lf 1080949679992307728) (lf 121506572230805) (lf 121506572230805)) (node (lf 62127843434513) (lf 8053686316) (lf 62127843434513) (lf 62127843434513)) (node (lf 128108541542600) (lf 1044957720505810986) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375433) (lf 9002758795676143108132) (lf 3375433) (lf 3375433))) (node (node (lf 90068884532266470469812234) (lf 963886874261880848) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704470319253) (lf 8265069196502723313736) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507124990184) (lf 1098993765584724050) (lf 132507124990184) (lf 132507124990184)) (node (lf 3252619) (lf 7453376416366379712562) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2885787659) (lf 107214061027372) (lf 2885787659) (lf 2885787659)) (node (lf 1459221260487196744) (lf 119852807585832) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 105180088500219139439820828) (lf 122606686879752) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139105067180253) (lf 115454627168264) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46732801187861) (lf 117660831105100) (lf 46732801187861) (lf 46732801187861)) (node (lf 981897982089117834) (lf 963865983540641836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693605) (lf 1044916484390510612) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 1062926485121859596) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614215221262) (lf 95660598984720) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 132506252353737) (lf 1008926169741606956) (lf 132506252353737) (lf 132506252353737)) (node (lf 16846250155) (lf 1004413780866187334) (lf 16846250155) (lf 16846250155)) (node (lf 3162451) (lf 7674737337554715590692) (lf 3162451) (lf 3162451))) (node (node (lf 59926403915789) (lf 138546787581968) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 1135017065582624840) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315699) (lf 1062977062656868447) (lf 16846315699) (lf 16846315699)) (node (lf 3383707) (lf 7674755370644922777670) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 117660831105040) (lf 9003074068540780544074) (lf 1204357)) (node (lf 7583670313) (lf 1008892084880769052) (lf 7583670313) (lf 7583670313)) (node (lf 12691900403601495457864) (lf 1135030259721961548) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 138554908639444) (lf 801722100888010760) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 42334217805837) (lf 107214061273134) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486466157489772093634) (lf 117653515960360) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 778327) (lf 134148203995144) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 7674584201973245181964) (lf 1958111) (lf 1958111))) (node (node (lf 1237141) (lf 1008922875703066708) (lf 1237141) (lf 1237141)) (node (lf 44535523106831) (lf 113254932594732) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577798375) (lf 1044925280483532836) (lf 16577798375) (lf 16577798375)) (node (lf 3375413) (lf 8707628896098669903892) (lf 3375413) (lf 3375413))) (node (node (lf 29140078370853) (lf 954858784151683088) (lf 29140078370853) (lf 29140078370853)) (node (lf 133605361377491) (lf 116553870311476) (lf 133605361377491) (lf 133605361377491)) (node (lf 1957999) (lf 122609103208522) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 9003056033251550101540) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73733) (lf 954852741669879836) (lf 73733) (lf 73733)) (node (lf 1387172460461703204) (lf 954848888547278876) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 138003407855771) (lf 9298122900026426048596) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710125199448) (lf 891803990382395400) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 13892706439) (lf 123158389325878) (lf 13892706439) (lf 13892706439)) (node (lf 5973352521) (lf 131948912148520) (lf 5973352521) (lf 5973352521)) (node (lf 942181) (lf 936825694683004940) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 7305712370893166362636) (lf 3178761) (lf 3178761))) (node (node (lf 14698373275) (lf 119859854639194) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092566125265038) (lf 963880277192015916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528037642281) (lf 1062972118746890278) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 1098959680724205588) (lf 3178821) (lf 3178821))) (node (node (lf 2751782949) (lf 1008916274136809488) (lf 2751782949) (lf 2751782949)) (node (lf 6241853525) (lf 1008908577555447866) (lf 6241853525) (lf 6241853525)) (node (lf 7584211049) (lf 1044957723055947856) (lf 7584211049) (lf 7584211049)) (node (lf 3178861) (lf 9003074048749571244070) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355835527) (lf 109964249595944) (lf 13355835527) (lf 13355835527)) (node (lf 1532061) (lf 8265123215508996046876) (lf 1532061) (lf 1532061)) (node (lf 51133398229021) (lf 9298240000213807661152) (lf 51133398229021) (lf 51133398229021)) (node (lf 9298289549712696230074) (lf 1062947375842476040) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 1008916278633300040) (lf 10403094675) (lf 10403094675)) (node (lf 1663051) (lf 123153356161064) (lf 1663051) (lf 1663051)) (node (lf 1925283) (lf 1004400583371014164) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 8707773006888699510796) (lf 3293461) (lf 3293461))) (node (node (lf 10537312397) (lf 3624206352) (lf 10537312397) (lf 10537312397)) (node (lf 62128917192781) (lf 1008919572671741996) (lf 62128917192781) (lf 62128917192781)) (node (lf 8255283307) (lf 1099000916034355242) (lf 8255283307) (lf 8255283307)) (node (lf 3260747) (lf 765702102512386084) (lf 3260747) (lf 3260747))) (node (node (lf 1053937981793255562) (lf 1135023662652096528) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098999269653364884) (lf 8265096218100487585864) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1990771) (lf 127550328922200) (lf 1990771) (lf 1990771)) (node (lf 3449251) (lf 9002902918560800620594) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403029131) (lf 113262784528428) (lf 10403029131) (lf 10403029131)) (node (lf 1459221260487196676) (lf 138546786959400) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 139103053766869) (lf 108858027065352) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980549869) (lf 129749620555784) (lf 16980549869) (lf 16980549869))) (node (node (lf 83418980840616371454885892) (lf 123158389325900) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 5436448843) (lf 95665565057068) (lf 5436448843) (lf 5436448843)) (node (lf 15906709733) (lf 1098959680724262932) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 9003001976861882023948) (lf 3260709) (lf 3260709))) (node (node (lf 1237135) (lf 109955994976272) (lf 1237135) (lf 1237135)) (node (lf 131956429430990) (lf 123153356161068) (lf 131956429430990) (lf 131956429430990)) (node (lf 68727060930637) (lf 1004418178912763974) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342675) (lf 9002902910864219226148) (lf 3342675) (lf 3342675))) (node (node (lf 96218744414351) (lf 85767007567900) (lf 96218744414351) (lf 96218744414351)) (node (lf 999917328870719638) (lf 1008919572671742028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727597867093) (lf 1099008059235991647) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539327) (lf 8707773038774536716358) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 131952334995472) (lf 1098993765584666706) (lf 1204359)) (node (lf 1466419) (lf 783712102170083356) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 8265096221399022469198) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986667575) (lf 747687700647411720) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771370446980) (lf 1008913530592428078) (lf 85771370446980) (lf 85771370446980)) (node (lf 8486466157489704943750) (lf 8053489704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1827031) (lf 738667311078342668) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 8707601870102859120652) (lf 8658067553) (lf 8658067553))) (node (node (lf 1946378251) (lf 1135023667417153620) (lf 1946378251) (lf 1946378251)) (node (lf 114912858300615) (lf 131948911968300) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911015) (lf 1098968476817285156) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 7748434233061047418900) (lf 3408183) (lf 3408183))) (node (node (lf 88255274414894044026257412) (lf 1080959575597105168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8929206032956583854226) (lf 1008919572671742004) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194347) (lf 1044957722653294666) (lf 16175194347) (lf 16175194347)) (node (lf 3539297) (lf 7453286337776762372134) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483200005) (lf 981891931620196380) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544503578646) (lf 1080949679992700956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675162) (lf 1008922872817385556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 990883183660941320) (lf 8389615675) (lf 8389615675))) (node (node (lf 44531361882121) (lf 927843788759089210) (lf 44531361882121) (lf 44531361882121)) (node (lf 5973286921) (lf 1135020364117164072) (lf 5973286921) (lf 5973286921)) (node (lf 13060808272824844976162) (lf 122604942458892) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3178765) (lf 8560090967907697573900) (lf 3178765) (lf 3178765))) (node (node (lf 10477894764999764770828) (lf 131954482544752) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 53331750412365) (lf 109959216431148) (lf 53331750412365) (lf 53331750412365)) (node (lf 108807456308923179341512744) (lf 891806191083634730) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293509) (lf 6272640672762163413028) (lf 3293509) (lf 3293509))) (node (node (lf 7046766631) (lf 119852807847952) (lf 7046766631) (lf 7046766631)) (node (lf 5973385237) (lf 954873077803089992) (lf 5973385237) (lf 5973385237)) (node (lf 7584194641) (lf 115455096979538) (lf 7584194641) (lf 7584194641)) (node (lf 3285391) (lf 7748542331546732412970) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133315338247) (lf 117660831105064) (lf 40133315338247) (lf 40133315338247)) (node (lf 16912957596) (lf 3490021416) (lf 16912957596) (lf 16912957596)) (node (lf 53332555767837) (lf 14965997631) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 1044943972181000200) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161207443) (lf 1135017070347386952) (lf 14161207443) (lf 14161207443)) (node (lf 12175256455500821782538) (lf 138546787581992) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8929278100447367282850) (lf 1004413777510744084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 8117504218126684389388) (lf 3440925) (lf 3440925))) (node (node (lf 990878240020267148) (lf 113254932480016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 53331750363153) (lf 981901273039798316) (lf 53331750363153) (lf 53331750363153)) (node (lf 7181262891) (lf 97862910935090) (lf 7181262891) (lf 7181262891)) (node (lf 3440975) (lf 7305712384087305895972) (lf 3440975) (lf 3440975))) (node (node (lf 3020251149) (lf 117655797940240) (lf 3020251149) (lf 3020251149)) (node (lf 1761367) (lf 8265105225299742343240) (lf 1761367) (lf 1761367)) (node (lf 111830139851395719213236274) (lf 134148203995224) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3219847) (lf 9002947954557074407474) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624270987) (lf 123151745122339) (lf 13624270987) (lf 13624270987)) (node (lf 47834057990151) (lf 900815587817930792) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709890928797) (lf 114355585286152) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056891) (lf 1099005860212703240) (lf 1056891) (lf 1056891))) (node (node (lf 10537312389) (lf 13087211596) (lf 10537312389) (lf 10537312389)) (node (lf 59929625469003) (lf 109955995041836) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906676901) (lf 1004400584444756004) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 6125057704176870785044) (lf 3211559) (lf 3211559))) (node (node (lf 2214830097) (lf 117653515894800) (lf 2214830097) (lf 2214830097)) (node (lf 50033618231379) (lf 138546787581996) (lf 50033618231379) (lf 50033618231379)) (node (lf 110016824881924623630630988) (lf 1004423676470984774) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3178841) (lf 936838888352776228) (lf 3178841) (lf 3178841))) (node (node (lf 96218677297294) (lf 1080949679992406044) (lf 96218677297294) (lf 96218677297294)) (node (lf 53332287348821) (lf 1008922871206674508) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329300533) (lf 747674506507681800) (lf 68727329300533) (lf 68727329300533)) (node (lf 10939105296) (lf 1044943972181147718) (lf 10939105296) (lf 10939105296)))))) (node (node (node (node (node (lf 286725) (lf 109964249595920) (lf 8117504252211544850506) (lf 286725)) (node (lf 3154485289) (lf 85765531205660) (lf 3154485289) (lf 3154485289)) (node (lf 66526426882121) (lf 117655797940300) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664576213) (lf 936825693675814920) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1155085) (lf 10939727916) (lf 1155085) (lf 1155085)) (node (lf 118211393167559) (lf 1008901980485435432) (lf 118211393167559) (lf 118211393167559)) (node (lf 9298167940976811344028) (lf 14965997576) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974959) (lf 8559955859918876213260) (lf 974959) (lf 974959))) (node (node (lf 3691175955) (lf 963883580894396494) (lf 3691175955) (lf 3691175955)) (node (lf 5436448781) (lf 123151745187884) (lf 5436448781) (lf 5436448781)) (node (lf 7986815079) (lf 936838888822538276) (lf 7986815079) (lf 7986815079)) (node (lf 3309867) (lf 8560027921910960783380) (lf 3309867) (lf 3309867))) (node (node (lf 352291) (lf 138546786959376) (lf 352291) (lf 352291)) (node (lf 12470404365078758055954) (lf 9298167915131978907694) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 139104396091621) (lf 1098987168514957382) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490139) (lf 9002956954059747770404) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 878297595318222876) (lf 1099008059235991640) (lf 1335443)) (node (lf 133052920774802) (lf 85767007682588) (lf 133052920774802) (lf 133052920774802)) (node (lf 138003542139091) (lf 8855446074954330406990) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926621122649) (lf 90165859352584) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1171471) (lf 123158389325876) (lf 1171471) (lf 1171471)) (node (lf 4899528713) (lf 1008916274136809512) (lf 4899528713) (lf 4899528713)) (node (lf 106390194929471084095471648) (lf 1004400582834143244) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3187075) (lf 9002758782482003574796) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 1080981571400237142) (lf 6107389979) (lf 6107389979)) (node (lf 131405532717255) (lf 954865381221548076) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528037642343) (lf 1004413778718703654) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 7453376399873705295892) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 131948911951888) (lf 1368103) (lf 1368103)) (node (lf 64327403610195) (lf 981902372551442484) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040943791) (lf 945870277333106768) (lf 16040943791) (lf 16040943791)) (node (lf 3342691) (lf 8560199068592405823526) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11074183301) (lf 2953117731) (lf 11074183301) (lf 11074183301)) (node (lf 12550824107) (lf 927827293198991388) (lf 12550824107) (lf 12550824107)) (node (lf 53332555817037) (lf 8265123247394833252438) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599003) (lf 1044928579017981960) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 109962102145096) (lf 1204243) (lf 1204243)) (node (lf 57730333745161) (lf 1135023662652096552) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 1062926485121916940) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 7748524300655548481548) (lf 3408145) (lf 3408145))) (node (node (lf 10478164982626875768844) (lf 783712100156669968) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535523123217) (lf 119852807847980) (lf 44535523123217) (lf 44535523123217)) (node (lf 1080992019110461640) (lf 122606955724842) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260743) (lf 8117315080136474017828) (lf 3260743) (lf 3260743))) (node (node (lf 7046766601) (lf 1008919572671741968) (lf 7046766601) (lf 7046766601)) (node (lf 7852433429) (lf 7822347338732888768584) (lf 7852433429) (lf 7852433429)) (node (lf 132507192074449) (lf 1044957723190165586) (lf 132507192074449) (lf 132507192074449)) (node (lf 3178869) (lf 1098971775352111146) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9740205152082650513412) (lf 13087211560) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1663171) (lf 113254932512808) (lf 1663171) (lf 1663171)) (node (lf 68725718556701) (lf 122605478772744) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025498824900700) (lf 114355115524104) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1220629) (lf 116561319460940) (lf 1220629) (lf 1220629)) (node (lf 120410416439435) (lf 95662612267052) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047258149) (lf 122605479329812) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 9002956940865608237068) (lf 3408159) (lf 3408159))) (node (node (lf 221199) (lf 131948911853584) (lf 221199) (lf 221199)) (node (lf 123709085573321) (lf 1008923970718318636) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943819) (lf 1062972119552196658) (lf 16040943819) (lf 16040943819)) (node (lf 3211601) (lf 8707664933691781955620) (lf 3211601) (lf 3211601))) (node (node (lf 3020201997) (lf 1135030259721961488) (lf 3020201997) (lf 3020201997)) (node (lf 47834326425623) (lf 8855446071655795523656) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880275) (lf 1062972122370768988) (lf 16577880275) (lf 16577880275)) (node (lf 3506557) (lf 9003001997752602951730) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 9518673074317735018500) (lf 113262784528400) (lf 1062960569982320714) (lf 9518673074317735018500)) (node (lf 7583686697) (lf 954848888547016732) (lf 7583686697) (lf 7583686697)) (node (lf 66526963769417) (lf 1135026961187029068) (lf 66526963769417) (lf 66526963769417)) (node (lf 138554908754132) (lf 1098955282677071880) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 24740957921293) (lf 95668450803758) (lf 24740957921293) (lf 24740957921293)) (node (lf 118210990497927) (lf 109955995041832) (lf 118210990497927) (lf 118210990497927)) (node (lf 1826911) (lf 127558314950664) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 6272631652368769122316) (lf 2056431) (lf 2056431))) (node (node (lf 1761431) (lf 113262784872526) (lf 1761431) (lf 1761431)) (node (lf 59929625468941) (lf 102258474139692) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986798663) (lf 122606553071652) (lf 7986798663) (lf 7986798663)) (node (lf 3244337) (lf 8560036929110215540756) (lf 3244337) (lf 3244337))) (node (node (lf 1400995) (lf 900815587817930768) (lf 1400995) (lf 1400995)) (node (lf 120410953392339) (lf 981894675969933364) (lf 120410953392339) (lf 120410953392339)) (node (lf 138554573168874) (lf 945866978798223434) (lf 138554573168874) (lf 138554573168874)) (node (lf 3318163) (lf 1098968476817227812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 107212853313564) (lf 872488965) (lf 872488965)) (node (lf 64324987412501) (lf 8043681221830785957916) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139035) (lf 8043744303011894837332) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259515480) (lf 1098968476816801800) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 11745222795) (lf 113260637044790) (lf 11745222795) (lf 11745222795)) (node (lf 57730333745223) (lf 116553870311464) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101313232) (lf 909804095509356556) (lf 15101313232) (lf 15101313232)) (node (lf 3326211) (lf 8560054939110678544396) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 1008926174237950042) (lf 14698111123) (lf 14698111123)) (node (lf 8781650092566125297862) (lf 109956263641132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 57731273269289) (lf 1004423674323501094) (lf 57731273269289) (lf 57731273269289)) (node (lf 3522875) (lf 9002947938064399990804) (lf 3522875) (lf 3522875))) (node (node (lf 126455515504802) (lf 927851479636181008) (lf 126455515504802) (lf 126455515504802)) (node (lf 7852433491) (lf 123151745384502) (lf 7852433491) (lf 7852433491)) (node (lf 1974385) (lf 990906273606893648) (lf 1974385) (lf 1974385)) (node (lf 3260777) (lf 1098969576328855590) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4765048839) (lf 95668450738216) (lf 4765048839) (lf 4765048839)) (node (lf 16845856939) (lf 9298113862040845713436) (lf 16845856939) (lf 16845856939)) (node (lf 68725718605909) (lf 8855446081551400173658) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 97862440861704) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570256915) (lf 954873085252239432) (lf 5570256915) (lf 5570256915)) (node (lf 13960290502) (lf 1008926169741606952) (lf 13960290502) (lf 13960290502)) (node (lf 1892515) (lf 1004392886789505044) (lf 1892515) (lf 1892515)) (node (lf 3195157) (lf 7748542315054057996300) (lf 3195157) (lf 3195157))) (node (node (lf 10537361549) (lf 2953117712) (lf 10537361549) (lf 10537361549)) (node (lf 53331750395977) (lf 138546787221548) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957033582792) (lf 1062942977796333610) (lf 131957033582792) (lf 131957033582792)) (node (lf 3162443) (lf 6567806592340562624548) (lf 3162443) (lf 3162443))) (node (node (lf 102816082649227) (lf 1008922871206674448) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206549) (lf 8855365006862502707272) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507124990160) (lf 1099000918718709842) (lf 132507124990160) (lf 132507124990160)) (node (lf 3375481) (lf 7748524321546269409330) (lf 3375481) (lf 3375481)))) (node (node (node (lf 5033271307) (lf 13086654508) (lf 5033271307) (lf 5033271307)) (node (lf 1459212463857270788) (lf 123151745122344) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 123709890978005) (lf 93464864047112) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599021) (lf 1098993765584617480) (lf 16980599021) (lf 16980599021))) (node (node (lf 10182981046450943836164) (lf 119857706909772) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1053955576127045770) (lf 981880382318559276) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 958565) (lf 1044957719029415956) (lf 958565) (lf 958565)) (node (lf 3178789) (lf 1098955282677694476) (lf 3178789) (lf 3178789))) (node (node (lf 1269911) (lf 3490021392) (lf 1269911) (lf 1269911)) (node (lf 1080987069898670280) (lf 1080983764853276716) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 15772246187) (lf 936857580520210502) (lf 15772246187) (lf 15772246187)) (node (lf 3195219) (lf 891802892078989348) (lf 3195219) (lf 3195219))) (node (node (lf 1433647) (lf 85764860084252) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 954876376337989708) (lf 118211661586583) (lf 118211661586583)) (node (lf 16309182643) (lf 1062977070374420584) (lf 16309182643) (lf 16309182643)) (node (lf 3408255) (lf 7748542346939895201862) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 119859854393360) (lf 1044949469739286608) (lf 1335429)) (node (lf 7583670289) (lf 1080949679992438812) (lf 7583670289) (lf 7583670289)) (node (lf 12691900407449987498056) (lf 131949449314380) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023543) (lf 945837291111350280) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 954870335063883822) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7896134315035445444742) (lf 119852807651368) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 778319) (lf 134155384815624) (lf 778319) (lf 778319)) (node (lf 137455464202462) (lf 738667310608580620) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 1228948) (lf 1008922877850550356) (lf 1228948) (lf 1228948)) (node (lf 61028197556295) (lf 116553870131244) (lf 61028197556295) (lf 61028197556295)) (node (lf 15638257863) (lf 1044957720103157796) (lf 15638257863) (lf 15638257863)) (node (lf 3391797) (lf 9002776801278559600660) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414894044227608610) (lf 963865983540641808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8929206034056162730178) (lf 119852807847988) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584211023) (lf 990902975072010314) (lf 7584211023) (lf 7584211023)) (node (lf 3473761) (lf 9003074047650059616292) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409392645) (lf 954870333855924252) (lf 1409392645) (lf 1409392645)) (node (lf 1387172460461703188) (lf 963856087936237596) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 138003407790235) (lf 8265123246295321624660) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615731) (lf 909818389160312840) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892968591) (lf 13087211574) (lf 13892968591) (lf 13892968591)) (node (lf 7047094345) (lf 8053686312) (lf 7047094345) (lf 7047094345)) (node (lf 876647) (lf 945832893937762316) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 7748434228663000907788) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 1080987066810892384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8781650092016033906830) (lf 981894675969933356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129453998121) (lf 1098969576328912934) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 9003001981259928535060) (lf 3195205) (lf 3195205))) (node (node (lf 22542605918217) (lf 1080973869248479248) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672078421) (lf 8265105217603160948794) (lf 64327672078421) (lf 64327672078421)) (node (lf 70926084186217) (lf 1062963868517261392) (lf 70926084186217) (lf 70926084186217)) (node (lf 3244397) (lf 8707664936990316838954) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208417415) (lf 10939367464) (lf 11208417415) (lf 11208417415)) (node (lf 2072763) (lf 9298140883638609985564) (lf 2072763) (lf 2072763)) (node (lf 68725718605853) (lf 1135039055815180400) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 1098976173398310920) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 1008916280780783688) (lf 12013707411) (lf 12013707411)) (node (lf 50033081294923) (lf 1135030259721961512) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990851) (lf 891794096455729172) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 9002920912068589207564) (lf 3326229) (lf 3326229))) (node (node (lf 121506572181645) (lf 102258474024976) (lf 121506572181645) (lf 121506572181645)) (node (lf 53331750395921) (lf 1080977167783411756) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315742795) (lf 1004411580500721714) (lf 7315742795) (lf 7315742795)) (node (lf 3342667) (lf 8560054952304818077732) (lf 3342667) (lf 3342667))) (node (node (lf 1053944578863022218) (lf 981902372551442448) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134154714497172) (lf 954873080219074632) (lf 134154714497172) (lf 134154714497172)) (node (lf 7852679251) (lf 127558314950744) (lf 7852679251) (lf 7852679251)) (node (lf 3473785) (lf 7748542335944778924082) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11476770955) (lf 116561319460908) (lf 11476770955) (lf 11476770955)) (node (lf 1630279) (lf 95661001654312) (lf 1630279) (lf 1630279)) (node (lf 121510733455517) (lf 122608834625544) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980549853) (lf 134148203937800) (lf 16980549853) (lf 16980549853))) (node (node (lf 10182981059645553156100) (lf 131948912148515) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 6241755211) (lf 1135002771930857516) (lf 6241755211) (lf 6241755211)) (node (lf 16443580645) (lf 1099000914557960212) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 8707908114877520871436) (lf 3309861) (lf 3309861))) (node (node (lf 1826967) (lf 5100634128) (lf 1826967) (lf 1826967)) (node (lf 1080987069898670280) (lf 1135030259721961516) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 68727060930605) (lf 108858027212870) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359063) (lf 7748542328248197529636) (lf 3359063) (lf 3359063))) (node (node (lf 131403384971431) (lf 954848888546983964) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951382) (lf 1135020364117164108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727597867061) (lf 1099008066416705644) (lf 68727597867061) (lf 68727597867061)) (node (lf 107212852920336) (lf 936857580050448454) (lf 107212852920336) (lf 107212852920336))))) (node (node (node (node (lf 1597575) (lf 131954482479120) (lf 9003002015344788996178) (lf 1597575)) (node (lf 32439284441139) (lf 8264925057125391384604) (lf 32439284441139) (lf 32439284441139)) (node (lf 104575551798932480008470554) (lf 8043744299713359953998) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577880279) (lf 765702099425329160) (lf 16577880279) (lf 16577880279))) (node (node (lf 9463480452) (lf 107214061633582) (lf 9463480452) (lf 9463480452)) (node (lf 1646665) (lf 138546787024936) (lf 1646665) (lf 1646665)) (node (lf 1827023) (lf 1004392886252634124) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 9002749775282748817420) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 981902379597906006) (lf 3959660571) (lf 3959660571)) (node (lf 131405666967755) (lf 8053506092) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577781959) (lf 1099000915631702052) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 801722103438393364) (lf 3424567) (lf 3424567))) (node (node (lf 11074289796) (lf 95665565057040) (lf 11074289796) (lf 11074289796)) (node (lf 8929206034056095482002) (lf 963886874261880884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194343) (lf 1062960569982378058) (lf 16175194343) (lf 16175194343)) (node (lf 3162467) (lf 8560090982201348735014) (lf 3162467) (lf 3162467)))) (node (node (node (lf 172037) (lf 1008913529384468508) (lf 172037) (lf 172037)) (node (lf 11437512784544503480342) (lf 85769960652828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956933029609626) (lf 9298167936022699835476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332443) (lf 1044926379994693640) (lf 8255332443) (lf 8255332443))) (node (node (lf 5435957261) (lf 954870335869190202) (lf 5435957261) (lf 5435957261)) (node (lf 7047028745) (lf 963886874261880872) (lf 7047028745) (lf 7047028745)) (node (lf 1892581) (lf 990868890211549196) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 8707664920497642422284) (lf 3244301) (lf 3244301))) (node (node (lf 85837127537679366701088780) (lf 1135039060579942512) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 62127843434573) (lf 1135017065582231596) (lf 62127843434573) (lf 62127843434573)) (node (lf 108807751456828358694338600) (lf 1004411579963850794) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342661) (lf 6567788577942053109796) (lf 3342661) (lf 3342661))) (node (node (lf 57727112241161) (lf 123151745384464) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327403610133) (lf 981894675969966152) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584161873) (lf 122609640079442) (lf 7584161873) (lf 7584161873)) (node (lf 3408241) (lf 936842186887659562) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40134926016521) (lf 119859854393384) (lf 40134926016521) (lf 40134926016521)) (node (lf 516155) (lf 3624239144) (lf 516155) (lf 516155)) (node (lf 68725987057741) (lf 127558314950719) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227619436) (lf 1062958370958917640) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12013756563) (lf 113260637044812) (lf 12013756563) (lf 12013756563)) (node (lf 12175328513094859710474) (lf 95661001654316) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1876069) (lf 936830092729516052) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 8560226075896518934540) (lf 3473693) (lf 3473693))) (node (node (lf 270363) (lf 116553870016528) (lf 270363) (lf 270363)) (node (lf 62127843385361) (lf 1008922871206674476) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040960235) (lf 122607492595762) (lf 16040960235) (lf 16040960235)) (node (lf 3457359) (lf 7453286336677250744356) (lf 3457359) (lf 3457359))) (node (node (lf 7315234859) (lf 1008926169741606928) (lf 7315234859) (lf 7315234859)) (node (lf 48934106587207) (lf 8855401035659521736776) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896691) (lf 134155384815704) (lf 16577896691) (lf 16577896691)) (node (lf 3375485) (lf 9002956961756329164850) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11476885643) (lf 123156241842220) (lf 11476885643) (lf 11476885643)) (node (lf 12027736550504854519879) (lf 95662612267048) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 139103322218653) (lf 122609505796104) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 1099008059235991560) (lf 1056887) (lf 1056887))) (node (node (lf 14295474325) (lf 138546787221539) (lf 14295474325) (lf 14295474325)) (node (lf 51132458688525) (lf 5100699692) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443547813) (lf 891802892548751396) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 6272631656766815633428) (lf 3309863) (lf 3309863))) (node (node (lf 6509830173) (lf 119852807585808) (lf 6509830173) (lf 6509830173)) (node (lf 47834460741651) (lf 954858784151732270) (lf 47834460741651) (lf 47834460741651)) (node (lf 110016824881924623630630956) (lf 1044943972181205062) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3211609) (lf 8560226089090658467876) (lf 3211609) (lf 3211609))) (node (node (lf 130853629149350) (lf 85769960357916) (lf 130853629149350) (lf 130853629149350)) (node (lf 48934106603593) (lf 116556286296140) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329169461) (lf 765688905285599240) (lf 68727329169461) (lf 68727329169461)) (node (lf 13086588944) (lf 1062958370959065158) (lf 13086588944) (lf 13086588944)))))))
set_option maxRecDepth 524288 in
private def p28884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c0ea41d3831e074a21cc49b08710bce13382f285db099c17642eb84ce0baa30ac1910c290cc624f8330865f127c1974335893e0cd21cbc269072d06ce0c681b2835f06340d741d7831e075a111c1910445089e0c88226873f09a41cf439984d20e620d6c18d03590a6e132829a87f712741fd43f9893a0fe21fbc49d07ed08960c882248453064411441d9831e076214ec26505390a661328298852b099414a429784ca0a5a177c26705dd0bc613382f0873b09a41ce43f3893a0fca1fac49d07e9110624d8440887b126c21e443b893610ea21fc49b087d12b624c84aca26b099489a511589fa42f2887c269221d44060c7910089b7136c88a50a589fe068a828c19121492c2e0c69050953b168c2e849a996162a7410989a8a29f06b40d9851d0401453681e81b30a320b42373c6e702d9452e01f8272a29313dc2a49147899618328a2c10f022d1dee3cd877a8e3f1f5438f47cb8f96180a8a1c5a30b99450630182730f971cf43e5513f8192437289ec6d50f9544ee2c2858709b944e602d82d0a26f1a5c0fd817aa26b016c291829ca26702cc057802aa26300642629044a25f133400f81b0895711ec25550b986aa42e2798c3bb075e0f1c7985119821e4462896c4f50a9944ae350840b08ba447c894c17f0f3a0504371c7330dc5449e093864106fa1082254c4910951449620584011591448e2cf859d09b918ae0bf845d09221a8486b862b22431e543e9c7d50fa5447e248817f08ba129288ec2f9061a3b5a86ec03f01e64374139511b84d20f5a88cc49d0c420a341fc511784ce15bc26e5115899a007c0d95113893212aa384c7310e11444606c839ca21f126c24e8396a21b148428e8696873709a406c839aa21709a41cd51098a120134883c53f00ce44163d886b98f1e1ae2881c18d0a3206ba880c56f0106075a87fc6990bee19820d2c18b09fe069287ec4e50a7d43ee2d585a709b943e61ef8414839b061c03681cc895f0db425750f385a60b44191829c945726b4515808f165d1c0e0f287029ffb0afc1538ffc9de743cc87c82f91de543e617b90f2a1ef0afc87ac4e504e543ce76a83091da53a8e0e381bb1d4543c672081bd1cf543be08783f6a1db00ec87250eb82de045a874c18700e20732873c60f0bc60f4a872c4eb04e91c0e18684eb0ab2061c036803b039a1c0c13a473d8f1e1cf2871c4ff0c191b563c786d4833f01140cf50e189f619d430650df861604ec83580f521bb1cfc36bc7310dad436e26484cb0ca9436626084c30ca940f6291903ca1af102c25247bf8fc21f8c3df50d589221a8c1b084a6a1a70c142758270a1a31c4c36650cf84ca127c24e829ca19b01c40e547138fb61c4a865d0cb0aee15e460a50cb969215d45bb41a38316011c0d150c981c60e7a11ec2610479431e01a827100c61ade35b8736a18b13e482250c3806a09c2860c26500aa02dc14e50bf89f242f60229044a17701e417650b986c20d244dc470b8fda1c2a09fc491094e04fc36dc7930c871f8c36d40a58c8a190c26e40a18142004c05241b1831a06c285bc07905dd40f60c6903ca013402417d82f91dc14026804830d1d9942d627b8548a167048421150b180f20bc23ccc79b0f3142be3208127048942b632890ab8b3a1a5a854c49908fa12aa853c1a3008e0f6a852c5ef01c6089a851c5df0c2141ee25e907b0b0503d611783c7019203d2850c4e70335427e288804f050942760db81992137019484cc6f10d6f1f7435b50978b46173a84ac0430139424e00d809ca123010c0aa80a4a11f010c0ab80a4a11b0dec1e8508b842214f2844c7b70de5421e0218157013942160e28198a107196c1878582a1031a9c39a507f8cf2163a83ec1c303b6066283dc7b50fb61e7a83cc5570b011b4e2ac81e50b011aae39d86ab0da603ba83bc24d02f541d613890738b0641b639c87b78f9a1eda381d06d0e0541c60e18198a0df0134141474f8e9e41b63ed8734a0d713bc01f83c704e941a62e18696a0cf13c4118819ca0cb05fc0b684a50dca1fb43c8506384321602363c7e10fc61b1a830c6f520bf1ef4369505d82da1e143f186e6a0b716842e750598b46080a82bc4f90341415682a81e903ce383282acdfb03d638b2829c499095d035613380d4a0a3146402b81b2a09f04540bd504d8aae0bf42c140d58ade020c17740d381aa034c0bd50498316067a37dd0490df540de24f85ad066d1c060c890368667127c19946b18d621c023a4c78f0e911d063ed874e8d4f1a9c3a04007800e000428581aaa0971d04824c7db0f511eae3ed87028ee7043c0bd47438d561dca354c6a90f551c1635487428dfb1bf43ee8704a08f1f6c37d504583160692821c7970d931f0c36445938222044c015458f8b2613042c75041821a042c015503f8b9e13d42e8503d80b606ca81dc7270fda1f7a30ac0d7044d183e30a84c30c1d3ac60f481e703b63ac281ccf8d03d63a5a4e7cf9703d63a7a4e6c9d3139e10144e6503781ae17941135035854a0afc15d8e5a8333060c0cc433fa06a0cfc81b8bc106c226b281bc35b068a2fd281ad035182227041ae8bc2a06b40cc5f38357136d40ce1a783530676271a19fc35106aa0cfc5e6503180a6015c0bd502f8086040a816c3bd04dd37e68168df9005e00cc7404df9a05a384401c8df8a05b00c401b803d1bf5) (ReplayFast.packedGroup 6 0x48862f1921f89ee184290ec157205d486e339860ea433178c90bc6730c25485631489a8a42701dc0e8506181e641843c75211856614240268284a41f0a9428490fca41b145c14d520b8bb603441c452098c061ef437a52078bc64442902c36b20a5480e12f863d0f414806020826d23ff460c0cc51fd831e06340ff45e98bda17a28fdc61b043e08ea8fcc09102fa050a8fbc5650b1147d60b78440a32b02b48ca51f386ea0b4a8f8c6930b9947be350813ea387112431d869d02fe470c8c751cd830202ac8e684a8a3db012c01a80670d6e09ba8e2c1350ca610f208ec69d2389022e045811d028547ae08f863d048947a61b99052a3cf06041ae84a8a3cb1874084823ea3c709548c347298e521e9a876c4f304e5432e87686668d0f1e543cb87d30f8218cc34385c08f3b1c943ce4c5598aa432c5b951e183d607a474d51b79f26079c77b4c55a19631542bd8c10a07340e40f481e71dd943de31d90f6a07f186431750139de60bec186901281bb038406e817aa01f403c17d8eec94af117c230844714ad30b61c783f2949f117c2308459149d272e00890928ca319444f2833d139519461ab8341185119363268651207e137260bc5ad016e0cd25e2c109236d26be03b856503a9154619e8357069e26ba1aac355182e0cf4616435586aa0d6c5e2454f8a9e12fc2a851df821218740b687230479477607d81010055476e1c783f6a3b313ec30651b98b5a46e28ebc56d03ad473e8e791d3a3a625a410a8984a3ab05fc1aa918ea3a7471c8e751d18c76198a396c72d0281473e4f48b7904262b628e6c3190ebf1d7c3cb51cb843e42ba8e0c1092381472606b8222a38f086410b8a72a38b12948e1d0ed0cc1470624a825f0c3a087c11e91bf8e4a1a2a87bc69d21ed46f68998202a37709a4133843aa37302dc10151b78c3a08f23b1c6e50ec546d621f91b382e20cca5dcc63d0c762ee28d8c7e902851cb6370872ca35f043c84e51ad82e210fa3cfc6a90f3d454e05b915282371b0c39f40e981d2046a8d5c6a90e6d46a6143832ea34f147c14d47318e62048431d816d07c610828d2c4ff0341468e14382cca343460c139519f821e0fe28cec7850eb5466e04c85830d861eea8ccc61f0d2d465e16b91958b360c622f4c5e90d2d464e35486f0a3231e64254518f88c61a74253518d8aca074a755c1e71d551dce24e8772a31703f407c802aa3130e3c877518783fa080c2d381d6a30b066c8c1c6f90e7d460623891128847190416b8422a2ff02b418d517d8ca6110208dc11b028145ee220843f071e12328b4c5750d3611a4090863b05ae198c8b48422a2f31e0c36c46e78c861b9a3f4c6e30fd145de0f68eaaa2eb05d408b50f7a1ee129a8b9c47f095945c627e81a0a2df04b421f516d8b2e0c628b5c523053545a639887e6a2cf04d4329843ea2cb11fc8895163821e45860738116a2bf047c0a1515d80f2028a8adc1430db6129a8acc647087d455e3528734859309e416446c58eb21b128aac5a30401454e2d68200a29f1d6418d514d8d921b7a893c7430e75442607f8116a1ef198c876c7c50f25437e39e86e88e131c2437550d78d5e1e42356c6ad0dd1433628b90b389ea1522855c16d0f49429e2779140a14316842e5509d850e0fe2841c63b0f8541f62d181fea0cf1cbc3ce50658366045c816c011003a040a3fac49120c91fce0c6914e8fe306348a647ef8566442209fc17f027d1fb6019909c8fd7062c853462b881618aa3f1c6a121ad1f8627490828957126425547dd8926449a3edc30d21d91f5601a90f68c8b191485547cd807e437a3e4c55d21991f0e24990b28f3700f4833478f8306428207ac03f01e91e1e273907c8397061c0e544a78922129a11fc261047d06ae0c281aa8477098411d424384be090a0f9c26303e5066e0c1819a832f060c0cb419d83060672110c18904411cce01f902c883f124c20f44238926108a18cc49706311b9639986e48e5f1ccc39747258e661c920b6c79b02d91b863cd86e08ec31e6c3b047318f361e1a365c79b0d95003e398800e8e231cc438846f98e621be2361c7310d851aee39886ba8d5b1e3c356476b8f1e1daa360c78f0d8101463e180508f831f0c3e0475f8f861d7a38cc7d50e311de63ea87788f8b1f8c3f047858fc61e12394c7e30e511c5e3f187168f431fb43d046af8fda1aba3c1c7ed0f051dde3f687768eb31fb43ac47278fda1c9a38dc7ed0e351ef63de87c88f1b1ef43c647818f7a1e023c5c7cd0f151da63e687688ea71f343a9470f8f9a1c3a35fc7cd0d7d1dfe3ee877e8ecf1f743b3470d8fba1c32376c7db0dd91a963ed86a48edb1f6c3b6468b8fea1a2a3d3c7ef0d151e963f9868a8f471fc434547a18fd61a2a2eec7c50bb912f63d184bc8f3f1e8425e46ed8f3e12f2375c7a709791ba63d284bc82db1bac0b646e58dda05b2359c6e902d91abe372816c80a31acc028400f8d5e003a356c6ad001d1a96352800e848b097c1224421892610821f4c49507d10fae24a83ea8637125c18d44a589221292251c491094512be24c84aea1df12748775117831e445a888c2692221067e0c5819ea1ab060486a50e98aba43a285dc267217543262f790c8a163099c85850af84be42ba82bc18b20ad42de13390b6a2a3011c82441a18316068219bc49f066d07460c781d083ab)) (q (ReplayFast.packedGroup 6 0xec277822d184709d48c1819c8d7b1af46118dc6a33707949364c23893a126c24f82ed05d60084268839e8d7b126c24f86bd217633123f0c6570c191af69858d4d260e33bc96e8def0d7a07946118de323361f848528df30cb60eb45b247e19a9a0e840f28559214a37cc3f092bf8f721cf43ed519ba60e33bc96e8c230d7a1a44852867a98474c1c6778499093605648cd84850cae0e84611519b8932126c24446bd8d7a345a474c6571bde04e497b919a8d7b4b746f7830d00724b746f781ed09da4c2c6a6806d0112127424f86bd0272026436086f70332375c64783df11d11af601c92dd1bde07b4276930b1a9a01b42ac92bf0d7a1b0c36087ab0f761bdc0e58581041e0662985c49b093e020c2b782f2a57f00e496e8def03da493424c849b257e0e841d583af1bc637cc984c677090d4afe0368559007207b427687db0e6a1cfc3d586f9257e072a983c0e725f94c1624c849b0cae12221aac35517d14c0e15e8c8ea5ef37bc97b82f91b394c063de8600a5ff13fc85e52fb893a126c97351ef893a126c24f8295052e132400d82f29b6b36d46475157808247fc13a5073861609d26dac1b723d9317e88a8d169847126c24f90bb05d6035496e8cc50aa635346f781e509d64bdc83987da980f104c4ddc77f0e6d23a66c081b7226a34c2357cc8f057a375a046c6950b99022624c849d0936127c0448c21188e301416b92f71b3902260bb8089022e127424f8bf113764bfc6eb808d25d24c0460d408d81ce126c24f849d183e111c07f8a43024202448f78c22811326ec0c0849f09324bfc6da8371053e317c24e848f093602ac97d8c0311d2323c97e80e726062fe407f8a37089604846f183cb05a2371c60391350d4234c4253813f0f22022435780cd011a09bc0259156a607375c1d092e926030e946e352fd82ee045a97dc177022e4bec6f1844725f94bee97b8d9d05f6423c66252f78936127c97b49bb893e127424d89bb13864bec4eb52ff8932127424f92ff13b226ec19e89c2a5ff127424f92ff06960d5c5f852ff8932127424f8c210682301297ec49d09361264623845908c230bc07f8a50a5f70b5c6ce92f7a1764b74662830d1bdd4b8e320872923954b5e10c821714d549ce01780bb03ce01a691d8068a493126424e92491593101c2078ac8a493375c15f8c868bdf127424f8cc509ca4b5465e85ef25ae4b8c97a92f704e61cfc35d8c63249232b489a927319414be60f881aaa5ef00d463152f587420e949748cb8a5c7331485292e2a5af32f46628ccd077618a496b52ef893a126c2ea85d719724b9606c839ea5af4b9496b87b10e7a1f5463145ef997a331464d85ef199a18a44d4823125dd17be2f78cc4a5e716bc2c552f18456329a2f7cc9b007e4b542728cbd077a09cc39f86d7193617bc07990e10bca329c11592efa2e2327a2f7c49d0936031c06580c91972329c2f7839ea5db19cc24152e9893a126c97452eb8bc6443a974c0d907314b9e13490c8a5cb45c4971c1c3193d4a4629e929100c94b86656913519414b7e27e81a2a5bb126c24f92db8ac60baa96cc499093619e424152d789ca127424f920f195a44d4650850b0a7e4b5615f8c62a5a712c413952d18aae4a0e2759282a2d7016c8b552cf8922116c2fa87e3259b448431750d18192176411780f321a208828d5d1ab0a79491e0e39246a59709040eb52c9809e06aa963c5190365418e83192a8a11301bc17f90889c2b07b43cd4e119c2a08b41178e109c2b38541188e20a58b090411452c38a2e0a62960c38900160a1295fc20d03314ae61bd844325714af633c92b4a577191c21c52b98872106c17f8bfaa56f106c5fd52b58aca1642959c5650b194ac631084dca55f158c17752ad8c0215d429d52ab8ade0bc2954c06f0602025a953c483091a4a960968440a54301bc2ab92a0a0df1424159906ea54715640f281cca5430c0416f529f821e0fd294ec30d04e14a6e26084bf063a0a6494cc01b05dd0676020819ca52f06d40cc5295884a4442949c0d10bb60e2a948c2110355486627d9218a51f0c24872528d89821344305528ba08e06aa944c0150042027a943c01b013d4a1600a802101394a0e13a9281a0da160293fc27324fb449c1c4527b8cf21642874c4f521d149e615c925ea4ef031c86e527583e2086a939c04b00cd49c637c8786a4df07b40cc526d8ab21f82844c41b05c1065e0cb90890b01413604c8457209949ae2df853ca4d3142429e52678f721b0492652658bc6442a931c19b230609c2930c1550145497e01a82730d6e0192874c5c90a8d1c262ae870921d1497626485908d671c7c359525b8992162292cc4fb0c1613442c452578ac642da90bc4fb242d44fe1e3913ea4ab134430652538bc603641e6910aa4a346840cd524f809a019a0ecc07703b149360368096a4971edc9165245a48a09c2924c04d248948e60269238a48f16ec29e52458e7e490e35d80668f1f00cc116878ea4831e7c29f523fa32614f284cd099033148f62ac86eca32346443915099a132019a91dd09903311fbe27186290fdd4186064822b20c148e635a80668aa315448198bcd068226d291bc563216148d618e80d4a467142413f5231884a42c2917c30d245b16ec2c0522b80da0262914c15722b9489e32b8612a44b1afc379522389e60662904d2090335) (ReplayFast.packedGroup 6 0x106c17f86912572126424d808588ba3022007c087011205cc1d0800f19d633740ae808519e6139401d9073191e1cd2662c41b2525323e33a876d0e820e8412e8c8f19c6106c84492930aba33541238cd2991f178c87041cd8d5214ea042c06f05fe0e84044849d093613842ab808519c6178c1cf803b04ea005439a873f0e721d0436187b705c233140f681a5199d02162ab83a121121d0439a87da801f0e84043808902f205cc1e68d31010a34ec0078c8f039a17941208702839b13840368187079a0e840e6830f19de36446ac85db007609d439a873f0eda371a677c30f007609d439a873f0e721d0436187b719dd07360f28d9905f600ec2dd92d0801f02241d083cd1a6234ec03681871ac6374c6e18d990aba139401d82fb04ea1cd439f87ab0eda07342f28d6101a2176c1c4800f0dda0f7c0248d9d8a06433c6be41cd8482073496f81e11a25358e04483a1079a34c469d806d030e021c0b98179010a36746c88d9509ca00ec18582750e6a1cfc3b68db50976371c6b18d589b8f0f346c88d95074203441c4800f07be01246b690cf04ca133c8ee4db58eda1eac03681871b6a17946ac80d10bb60e2400786ed07be012428190cf1ad936d612081cd25be07846824d9d8aba0bfc272803b04ea1cd439f87410df2422485287871a1517962f28d8181ae08a269dcd411a8a352c272803b05f6106c97b87350e7e1ce43a0876d0d861edc9498cef1a7635446b1c5e521c135360dc90fc9a630f341d088e9191e02246988dd3057635348528d129a9b366418687db0aae1ce43db873f0d8600ec27081ed20c64802698c7db0e721edc39f86c30e6a1d04186803b011213846778d950576345c8528d050386480268bc1ed214a3412677c06f0aae42241708cc503da42946854cc580de4132647c499093a126c6d08de71bb6372c17d841b180630242028c0c91d313ec4744b5d8576374a474c67525690676279819c8d7b126c24f90ba8d5f1f4c3d14283893212745ee834917bd03ce02785110505031e890863281131af46ce80c70aae0be40448de301e6371c20d83ab0ee21abc6f985d70716003400282e10e9e4392357c0f31b8e02246f186bd1b3a106c1d580c70ee24a4c6b186af0e0233ba3b8c2f90aae1dc43a187530e760b8400190e48d5f02246f180f31b8e0eac35e8d9d0836031c17c8557007e032c87287350e821db41709293071601c46b185d51a9a0dfe123822481e702246f180c70d7a367417c849d093609a48648d6306fe33bc01f83c30192439439f86d701de03cc09d822f045633146f992ff1a2d0dfe24e849b04d243246b180891bc6031c27586bd1b3a0be497480fb079a0e841cf8df31bae1754261865b260609b439d87bd0c0a08b40d18d1681131af46ce808900de3314035837f260e33bc07f810101390eb626081d6811305dc08b86bd1b3a031c2ab82f9075a1cd43a082e106fe02241e58dc71bae0e0c5ae8035191d0eb61bf83a1018e13ac35e8d9d05f21abc136437f8932126c242837f02b633121bfc49b0932121424180c709d61af46ce85570ae601bc01d81eb11d103d692186ea818f1abc6eb8177022e03d406383a106fe33146f786bd1b3a022424e849f079e0f346f191151b8e0bdc68b83df1b0244d46da8d3081eb0dfc6628def0932126c07a8de3075a055c62fc67909110eb66f984ef018e0e841bf8cc51bde127424d8cef075a317c13490c91ac6375c064930321b9317e1eb80c6944712fc92e43ad8462317a07ac443018e0dfc6628def0d7a367424c849b05ee03d407f91151a2e0eb41e2cb991446112c5cb43ad9be608b46b192fb07a103d66f983a1093a126c67783d9007e41ac13490c90e7e358c36b80c9045e03ca063c49d09360eb46e3826921924ba41cc910f25d6358c67780c7003a132c2ea8df3045e433c6c080f51bc60f1435e8d9d0112127c27782f721ba09e45f740f5845e126424d83c70906121432b813909de181489e80f4875b37bc1d692d91bc50eb682f8df30d7a3674044841b075a49b282fcdef0d7a367424d91831bc6106c6eb83a320bd460e24c849b25d9417e17b8bfa86ff37bc35e8d9d09360dfc8c18de305fe417c9758dc708360eac5fd505f80761af46ce91831bc60bfc24e849b07424c346e3826921920f346b18cef1bae032409d80ef20be1cec981826ea61b460c1d0803b0d7a36746f182ff08364c346eb930304de1cd43b692930e02358a986c37b07a5460e97e87cd8ce6126424d83cf09050dfe35e8d9d00de37cc3e68de325fa460c9748dc706fe0ebc01d84ef25ee1cd45ae8dd6a5ef0bec13a437fa5d2371c044837f070649b624c849b186e375c2028c38a3074bf46f986bd1b3a01bc044849b07420f2c6e38dd705f600ec27782750e6a2d741c18c0d0932126c2028c0896bb127c24e808907be360489a8d31030a1a940258c8e8f9b37cc35e8d9d00de37bc17f803b0f9a2d74677813b01321b0c39f926c96bb00ec3e686bd1b3a0bfc2218df309360f048c18dc708360f445ae47cd9be6127424d87cd261a371c06c839f0986068c97b530d88860dec1e886bd1b3a37cc1e0869125711f363e68ceea5ef079c68b47cd878a04ec35e8d9d05fe1f348358d630e7e4bec36b8dc7019603ba936c6bd1b3a0bfc8355183893a126c13490c91ac64ba496f83a11a2e))) (q (q (ReplayFast.packedGroup 6 0x180e044930b0c061754524904d214a375e6ef8dd71bd5180e3f0808909c2429482f86030745417e2ac81870d7e1bb46f58dd30e6a0eec3ed46bf861a00ec2ac81e5030e12f4376907b0d7e1cd491584670fb541362ac818709c237cc1d18dc3075e175c86f87da8fc34c2c04487e10c52351c6e98df387824afc8cd47e1a61602243f08d471bbe079401d830d1be60a7c15291ef1af137ce2ac84e120ea37bc32b85d521c51f8604484e1261641346a58deb03ca156401d830d057613fc83a8df30fc14136044930b214a375a6f9c5d500760aec6f7c559030e138413887350e721bb43db85270b01375e18784e11aaa00ec15d827103ca15649258738988717ec6214db9801e33cc3dc8d1b0936127c17584c10345354624e849f0a16142469a47ed80961fb266cc1ed03c235423dcc00f25ba003c34a85cd0112367437987b703ce139c24c849b093e0bb4175801b0aa6132486783750d2a17340448499093e0b3419f922f1b71003e04484990936003c97e87b909ce00e46f981e71b3a1bdc3608cd91bae3684242806f02720bec04c4de38932126c8264dd78112139c01c81e71b3a378c6eb4cd98dee1cf469d83a1079e33626f1c3010aae01bc6f183a11bdd37ce96c808907420f3c01c84e71a76336439f86f91b3b00e427381e720e1336613982bb19b11ee601d92fd0f7236748a88d1a9b3b003c97e84990936056462f4c7b86ea363208dc4990936120c24483a1027209d408d80988f734bf400780890d2a15cc2e68df30f720e841e78da5060216ec0f592d08f7331ec180855700de138424c849b03d648b43dc86c120bd31ee69d849d093636442dd8c7b017636726f9c6950ae61734044800f25fa34ec6f981eb20c636442dd83af16c1418e04484e10aae0c0483186c30f7648b2831c30100de126424d905f813204e424245838932126c39f87390d86160a826c159090937ce04483a1209a07ac6f945418c0215dc2a0504d89c212dc2ab8d950b761f6c31482bb039a1cda6f9c3a1011213842dd830d25021f6a6f7c6f70e7a4bda6f1c49909361bdc37986c10b071edc04c85830272195c2434dd79a76364437b873d0fb60e946ca4dc7857e430a6dac50b009606fc0d54d9d93a227841be89da9b03139c8424d6d893a127c026804b1a6b361489a8d349acf056424c849b079e4c226b1c56503ad34ee1e592e89a6315743764d178a161424677ccf9226a340266ccd951bbe36fc1d792f68313062437685db0bb2338c1e48cf699a318a49204c8f8b7615f2471c2bf18cd09f633b8612801f021c0b9800f04fa33ac66e815d11c5291e24e849f0a161424668913519b1238e17f8cf701121264673862911c628fc2258c1291c7126c60647eb893a127c28585091a4e44d46b647638ec60c62189c4bb096e4b0216cc04b220d09f6007827d0112126424f84e500761fac83987350e6e1a9c3548a4705b218a4189850b190e06fc02588e32492497c05e83711b59238e04484e5053e238c16943138112127424f8d2d226a0b445268d95190e41bc1898dad1873126424f837085b300ec27287eb20e61cdc354860305b1293624e849f1a5a44d46bc4a478112291c28585090705291e0448ddf057600ec27287eb20e61cd46d287370d521cfc35d82d9148e292426584c3149a068c68f8c97185f07149274a4da08e02241c18d89219e012464b81bf2521291e6ef8499093a126c1e88dcf083630dc2028c2e8fd70f041da8dde8c0700ec2728499093612e428585090706180c1e083d120e630e461e873b08924c02301c03b093a126c24f826921924ba41d090730e761ef430086030cb61fac89a8d851aae4b7c1168d008fd734d469192df045a33e21c1c49d093e34e489a8d8885b30c2c01d84e5093a126c1c18da51bbe0ed483987350e821fac526826921924ba46b481890dda303424c849f05b230a422580ff148d293624d83d11b9e106c61c4a49893a126c97247eb893a126c25d85d521124b946e743838076139424c849b078241cc39d87bd07060f4461c8c3d0892112c3008c45149a17542ec85d704b236046ad43838782139424e849b04d2432406c839f0baa134426186010c06195c32d81a30fd608b46b383831abd1fae2728d1b1a1e0e0e15d92f30a7509f60078089093a126c6f584e304fa0e841c18a491b8609a486480d91ac2374c1cf85d9057618a42619141045a1fac6894a49801e423413e48e38932127c228c53d0b5e0dd213ec27d070700bc645427d9bd64ba46e185d70112138c6cc806f11c611441d782fb093a126c24f8bf917f62fbc13a838305b209f439a48e3a5d2370c6f383011bd602246e983a70c522ffa228c18325be344a1d1c49d093e142c28483819a5e44d46be400f8112003c1d18a4908a20e0216fc04b191509f63a0827d05bd0e0617d803b011213949758dc300de127424d849f191e2fe45fd8bef11c609d41c0838305b21cd413ec6a50dda012413e8d9c991f4bac6e183a51ba51146524869109ca345c6778c8e810b126424d8451010933be97583b51b7d323e17f92eb19de323c6e54d1787564ae2524d2eb1b22366418583ab14923684647c49909362fec5fe84490cea3002524d2eb1b2236641d5830b1a2e2d0a1d1d2eb010e05cc24d8ceb19ba0574671841b191e29241d18ce6991f337467592eb19c6) (ReplayFast.packedGroup 6 0x18946929093219d1ad602182d980ee027a07ac0890bca4bf41b7800f01ea333416c86b51a711c0e10189ae8d6b06e424d92371b4a139c0c18c970066012c03386b5208e06ac0f78615135e17546988d5485b3126c91b8da50112139c0c181a705b20e0c30a8d550baa15743768c970d6a0714019924e81eb179407a8625a5fa127c24e91352122003c0448c63195a071401987ef19790b6630a84d10c0503d62f292fd001e022416c81c30c4a03d2374c1ab0c03411c35a40f5893648dc04484e703064bec07a8d291a4e348469685d70aba334207ac49b246e0224273818325f618043148d471b2a36fc643855d0bae00cc02580f48c03022429f87af0f7a035c30a85d509a2130c0aa902f0742180432b859085b3139c6508cbd18c606e431482d88dc7134426185908d7f010492845e5a5fa0dbc046800f0112327c68f85ef0bca18962b2860380ee091c0eb45ef893a127c68b45e5893648dc6828cfb0aba061c27192fb1a16175c06b86ed0f521f1c0aa902f0742343c314853b0c0216bc32b858e86df4bf4046800f0112126c1aa836f1a16327c91b87cd1a0a344c27282f7075609b439a876d198a1c0467e458380ee07521b7d2fd01120dbc3e6804106aa370c27384fb1ba60e94139873f0df219d43c392b51a950dbe04484e725fa003c2f7836f0b0601041d582730e7e1be424d923709f619d43c392b51a810dbe24d923708860224273835506de0104138873f0df202241aa84fb0cea1e1c95a8d448b6f055481745838836022424d81c305ee2ac216cc03305b112f635d874a87cf0eac17b92b686df370c17b8d9086ab0f34974431583860222189c4e7038649aa187c49b093e01e4179408d861e4bfc04c830f011a4454679408d813202244718099093e0c3c24d8cf7217633742ab83130112138c52382f906aa02342dd88f7062902362b9808c86ab02641878cf70ae60c4c04484e30d2a173424f849b217633742ab8a470b7623dc3cf853a862b12f437487b70e7a15f42fa826c8627127424d85d70bb2338c9738cd481330c3c88a8099061e055c24c849b090a026469d830f01121a5424c849f079e160c18a85cb0626373c6df8da90c520aec1aa431381320c3c2c1831501120c4c1b783e7056e35c21f3c583093a127c1f3458382ae011416890bd014612fc00d90ce86df0f3c0448695093a127c18a85cb06de0f9e14a84bf21790dbe6b88d851b1235e42dc862917d50c4e04c83cf061e055c22180890d2a09dc16882a505060f9c1ef8ddf1bb60c542e58dad062616e43128bea862b1a5424c849f0b9a0dba189cddb18ba022434a84990936127c2e58dad0b7228c45e78be717ca048418a87f48507003c34a8499093a126c24f8be1145a2f245ed8bdd0d42048409f83390b960a0a187c099001e022464d85ef199213841898cad214a33349778583197a18a42dd830e8b0742946668089062632b469d8cb9093a32f431483df074e30ca189c5ef199202241898d6719990c4e24f849d226a32842db84e11a7632e497783130b061f1c2f286010c5232f22f2c4990936195c0ac84868b6f142c27083a1079e32f466692d50c524bbc2c187350f521f1c956826c8b07142c0c284e10dda0bf42ab84bb994a4c2c6594313874e32f2187c5091a7632e424e83a1197a4b541ef853b12521ea4353876d06261bb217ec18709c248f20c4c22704a502668a880988237368420d8dca8133026400780890d22127424d849f1936291c6798ceb09c2046c67b867b0cb642ec66e855705fa23fc4808c0f0836338c8648cd50bb212f43db8c8e8237003c97f8c9a8133003c96f91151935003e00792dd0132339c04c8db9001e0224348811b19ee18a40c48ceb0cf60c3c32d8c18831333dc9858cd30ab2291c270826709760e8424e849b07ae1f6c86487350312335225dd30b19a6138401d88e30b060eec139411b801e02640448db909764c2c669855903ca01b4270803b061a238c08d450787924baa25dc7b90132333c27f849d093612ec67185e3073e005482244bb813233ac1bd83d31b720c3c3dc8099199e13fc007930b19a615640f28089148e138401d88e30d7e41d42ea9226813336e43dc800f2616022425d8cfb0a0e344c6878df31a3e00ec187855903ca01b4270849909360aec1da907504e21c0c39a873f04821db436185e5013233f422b8463252630dc1e68d0a8a0f4c2c67d855903ca01b4270803b061a343c15d811a897702240078db90c0612ec6eb8d3b2616141c2db83a51a8916de98590a51aaa138401d830d057609c439d87bd0932126c31486010cae05642444507811236e4270803b061a003c3018dd7057609c439c87b70e7e1b0c39a87ab0976110c247849b030e01b40f285591bde4a8c04b907524561604376825f04822ee408f817d0b6216dc28381410dc61a2a25dcdd71a76138498584bb0baa00ec18682bb04e21cd43d5904d0bae176c8528d691aaa035c96292a2a09b138401d830d2616351403681e5023741d432b811a9baf34ec6eb8dbf0bae42946ef4dd7a616351c69d84e1030e15646df90a51bbe0ebc3ed87350dda1f8628585091499160e2ac81e500da0c3401d85828c07022498587e10c06351c01d8d4b061e138415d83b504e21cec3de8dd7209a42946aa504d8cb618026ebc5d51492351485285d71bad)) (q (ReplayFast.packedGroup 6 0x411c39e800704e139662ec80c9044138568d582708253130425f81289be7012c39a873f0e6e411c35d86a9252104a60fb81b100360752072c12901c901860198060832f13b40cb4def892a477a326c68f0c99375e27590748a5701042954dcb838249ca666c6991999371e17c92d09b7f13849234db9889243da6d4c03d20c136461a591cc9b0b47848db4d2f9a6234ba690c3bb1a4128c60bf8a308fc3112c3f0452d89ce14b26c0c03924dd35d601d92f68afb13942be4d6d830638526aac03b20e5108e0569196824f049c21147e389221f8a69cc4f31a71349e0f28d269aa30f2490c4d4580663602042c46501091f260bf918e830f061c3e4479b83061e6a04cc0e7013134fe1e692069a7301041384d35817e030c6fd42ab85820aac7b74d31841a08244244d2f8ff2081c3fe4d2989ca371a471c4f30786238a693c06d0ab2072a691c2bd077a09ca690c4ef057a09ca68bc42505e133be0ac810299a7034c0814cd18a26145434b4ccd88164b3a653c477194d08f630d823c998b01dc03982008ebf129c3af831a994f0e3c6534cad8d4615d486591d4994f04b421e4ca58d261a3c2f89122994313342628546991f0ae41508e5a984f323c650834706be309a650cc8f138e0d144f14c8f86ba0d6c1a189c898c7146c14c41138d26127408983f918bb01540bd49b9a06626e44df834717e926e61ae8343137130be617835d06b60d3c4e04c2f985e278c1a889be985f0d7c1a98c1097432e84611c0c3017e38225d0ce6701763b6a560cac105722e825f5c50b03552f6e5ed822b04623f725edcf2f045a3c6a5e7cbcf045a08ac7944bcf9e3208c47ea4bb997723fa41188f20977308b41158f3897430afc1538ff895832b0473482a51cb12b0615b82a11cb901860db923b00c12afe88690310365291e2f482289463112c25247af880a1eba11bc21f046d28b62d284dc92531a3c19948ff81560d342cb831a91ef020421682f091c7010461147f580ee075a3f7c68f0cf51fae08f86a102fe112c25287950f221e4c3e987270c8618d4857822f02811f8609081428f9b05fc0a0414382fe050a3d7c6a1207d1e3e6d2930b1aa91896118822f19f915f6152914a86ab127424d84610896300a187c499093a126c51b8a51088e294a141c0f50746126c24f8525054a1394983800f011a4bf41b783550c4a0a0c65e8d0f1bb636fc6af81830082176c18786ed0e6a09c417c853ba1763652187c5530aae0c3c6ca42838c4a149498392fd06aa023400784e501ea0a941418ca71972327c97a85db01a20f7c020927e85071894292930725fa0d5407a82a506de09dc1688525011a03d4152828319fa342c2be83df0bb603441d2927c8507149497e808d09ca01043c787350e7e1cdc3b686bb0d5214ec1418c2f190631cc3a4c3df24150a0e97e83b50e9210040ab82828f1f126424d82730742238c3a4457d98d6342c1d287d48a7713941d1920f0a7616ec2be4749874a0ed46e146258e024bf22f7cabf080a2b022f2c49d0936178c1cf457d9a3607146494541800209ca297c27705a114a63a486f681eb03d428185250af9140e24e849f19dd03d63dc80f5058e293207ac50307061ee401984e7074614942f285410a5214b4312823101ea14ba294c50307061ee40e284e707461bc435485290a7d179601984e7248e07a43d986f91b01150624e849f1a69140e3dc8033038a139c1d18525260e140c52682c706de1f5439f87370d761be43548d810a7a491c10b8d6d00c914a63148a4c8a07149400785e525fa126424e849b093e0e8497487cd0a0644d41d588e31af9140e29292fd07424ba43e6800f0bca126424d83ab11c634ba1d1c50b0a121ee429283a3038a15f42f743a38a1614242a0852f0fc20b1c3fa8529096214942be85ef045608b497e8503070635446b383a3061207a4900457d82ee4584046454182ee45843f082c70a12142c29292fd0a06150438083828a83149404685ef006635443f082c70fea18a43ea84b109721cfc39d87370df21ef43548541033114be24e849f0fd514a6284850b0a522932296c1c5033514ae25884b90a564504139852d230914ae25884b90a5614bc90445298a161424294878f070514a63fa85090a1612c424e849b0a521f341aa85e3148e0e7c15d92768a531fd425882bb0a5215f41e788ff148d15f6294837b0fea142428584b10a4a0f4c073808d0bde1fbc0e287b88a530aec3fa85090a1612c425b84990936149447b83a31252003c04685030bca17bc6a880410fde2e8c5d087af061214a422487390f6e15f2494c4b111fd23de47b88ff8196437247bc4990936003c97e85e511c7055c24247f58a12142c1d087f507064bac1d287cc8feb142428583a7076e1f341d18d3b25f91fbe02082bb24a11fae6ab91351a451f3624e849f1a5244d46ba47b9893a127c63b913518d91ebe258849b093e09c417c90bb0fd51e3e284850b242a2932312c1c50f1d140e07a836f25fa023400780890a06142c28485ef070617943128d25219e006c3cfc04324c118960218089093a127c89a862500ee4982312c5091aae08b4348817304a634fc24c849b02aa097433c83a303b62c14583844b1409179624e849f25c103d60078089093a127c07a850b0a124b8404480f50a160dbc28483830a06179497e804302aa) (ReplayFast.packedGroup 6 0x3e0438e81eb0fea3a528a0c0af2281489e26084df1c4a3dfc9008f43038e1bee2858db50df614f290cce2d242b077c70f520f83d6077c747520b9c2238ba900cf810e3a07ac0fb85831d293db625f8e251efe1c7415981290dfa3db28c3c33d13811c767c081df1ea51ace38e86b309f2030425f918705a144fe347913ea30f45448a29186a31f17dc8c751cd8c3617ec8c7d2cd095144f689e899ca30f41244ce80110b5a0a72621c5f718851c7635980c10e3a414c1b985ad1339461681a8e729a6b05c48c281fc951304d4096825c933b2a244b3820713392a26104821315111e8e5548213136d1c7606086b30e391c6638c86dc8e3b13e425f904900221e8c4b389b7040e1c744ce47a38412084c5448aa90e3b16b41bb829915811ace35980c08dff16b434a829d2182006c8c346fd8b5a1bf2359c2150416085c27c84c5097e454482480110d66451487946b3a092004427c84bf12a225642d6829906e62b02119c6990bee18ba0fdcf8b037a3d120b6cb0b02f5030606081fb0d662c245bc854f053e29c427b8983041a2bcc2d68b57092e02ac37f82cb02da463c119416d963a098434786950d26069c5858abf07f2045c08c8b69029604248f28a170e4605f40b646ff93061bfc8308e2f01863e0a37fcd351d2a02ec71246e9802243ca359cb7914e212fc347869513061acc59d86e91c5606ec05d8f491d3606cc55f814f13951ba625f81bd038e387489c81b28d6714e402f8e2a818307ec06091cc8b7b260410c8a6e846713dc71786e903763d32060c6ff09ee130c75e869f241e16f490082cb1e3616b4060821912de25c44bc861b092e08cc0dd8e2f0bf617dc905897a846725c44b7823302ea2c2c08a80db0cb33d3477e822f1e7d08ce13085950d26045c1fc80e712fa479438e871f0e2e1e8c11c82330cb2087c831825712e5030678d85ad03de0b2c75e84f7053e29744a78a67092e02ac90a8e2f0dd2030435952159e3616b42fd85f714d2482e83184ab06e91ba627b8f751e9a00d4026924f0a221ba2359ca5f04c21a3c34a8693034e2c2c55f83f9023229ac8f281090d6548067128f83240206ec9058f42a40329744a785f701764804831520f89ee0a7c7168f97006a483c1658f8d1ee63484026873f0d76493c10c8062a41f38b47c080c3129e06ec7a5920ba07a0b3a904ca690e0f08644bd46ff9e3607bc2d6829f1d7a1c1c37f85bb1c563d240dd8a67129e297c30d869f0a020b442f982770c5a23fc3b087d88dff0a7c7c98e2d1e9648248678db500961bfc35c8067006242447844707897e1a3c34a8129157e06cc00880490036478490485bb1c563d5c74d80bb005e349c03186b90e0d48267c98e2d1d3a438c8184f1b9e36083c10c896ca40f0be486151cd8a9e47328c3c059230e41dc0fe520186023a5237ecc63052a006c0598113230e09340fe41ab8dfa06aa8f7d2d712f947360fd91cca3bf07c452d51cda3be16ec71584bf239a16b40d78f4903763c6a8e6c37323de16f48e651ef9f2616fc7c047778eee0af41518e22a3c3053c05151df9f2638b40e38a63058e3e328eace25057a3df2720cf931c8238b28e6c5bb1efd46de531821912e946ae05d89768eef389c1538f6e8e9b38941538f6c87d7013492f42c984f20b241f587770e99466e1538b2ea32f030c93c5185849a01fc8c34e87849a075a720c2b31ee507ee0fd8e4109fe13e45848b7922a229c4824819f002200548c28983041a2bcc2d68e871cfa39a48c7c55506e946164c180bf018639f48308e0aa3073be405d8e7c8aab1a3c2aa4e4183f6390206dc695044e089412480db02f545860bf90c8a28301dc0fe4e4189f213fc26191512092067c00880151c823af47438e7d1c3217dc11790631ca643f612b82289d7b471c4c24e87898612fc0d982271d0e02ec4a781bb20e23c3c1178f9e9d0f3be4743822f1d79390652e87ad843225ba31fc165027907ee72081fa8aab17ec2fb8b61227e2dea284c69916f60c0612d80a085c3155405580c506320c6c180806f0a1216043da87410dda18fc17047a98aaa02ac2dd80c3063614241598dbf0f521eb437687b70c6e15fa720c5bb161213fc8a88a71209206f40e38011002a130c25f81b3044e384c721822f1c6507ee0fd8e40a0c31a3c2fb90fd16f53bde83087d69c8313e425f9049033e004477b8e7b0176253c0dd81b31f6107ee0fd8e40a20b44140324e41897e390289fc47b0cf539065389049037a071c00881b31c81001e1a080c3000e390289ec5ad06e939ae77080bb1cd5443e08f813ea20f2c0c5b285f716c543f633d90f782b602823f9c0dd073d07ee27c84bf209200440fd81b1219e3c6a0fdc4ff22a2067c82480110026130487190df20c6095c0eb81fb22ea461a0fdc1fb0fe5438e10c85351309437e52e8a73129e17dc77d80bb1cfd3c6e78d8a5aa19f071c87850c9881e031e06384a8a1271b04954508d84322512844c61b0c652c8630d8b20a0f700d483d508586962d5a83dc0650d6e430a83ad121095141ce2ba8a64a0e33ecc0dd8e7ca0c729d410c8986a0c31f042e0505f9f6206ec73d504d861a0be47495033a02a0bec77d4601806a0afc0258db50c020192818c0bb129d3fe65388ab50af62b6a790c31f216d3c6e108894e9e3308bc89f40078a160adc29e87a90f62)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6455d479d800e3c6c2d68bdb1eda085410c8979038206d40e184c312de1e742f984f71d7a25c4653869f0c36095c31690630fb23d143cc898106921f223cec219042a070c0da897912de3db475e89710d3e186c3ce89811e8a32b43164f458fb21f3c370871b047608fc115816102ca050422191128f3b186c34f868f02fe0d24735906304ae19ec4b9844323f61e742534e6b8bee1f24890862c995b17dc2fd9063227e25ea5edc007042a3c6c2d6821912f2125c0da859504aa096c4b9906312de18f434d8bda994f25bc4b98971044a087c7294bdb84be3af44b88abb8c361b668df91fa800f3c6c0c986d917b629c40f48eb1025234d40fc84f71b0a259c2d68abb03de131426f84bf0d2a05ec3b9810d000e39ac879837297b71b6427b8f1b03de064c6538bdb0db23c6c2d68a67136e3db46568a6f1f96418c7db860e995b29cc65682570c122984534811f01da44aa656c5f3195a418a5edc6d91e36130c260869504aa26dc5ed8a7103d23ac40f3812903f2075c69a802102f608a475f822b022a3a225edc4f70b5a07bc0c98bdb194f07a475881e7042e36140948ea50c0241525edc25b04aa1a3c2ca8a6714c2418c24b825f0c7a1a6c3078ca714e52a8e22f8a649537024453246d9936e2a6c36c8a70953707a475881e71536091c77d822d1d7d1b665518f6d136e3c6c2d684c30d1e253c7fc817d14be40ec83182570cf629841128443023e2f6c0a086d90c861c9c3c991cb21aa29b42388a6e97b7039c0768bdb1e8a29a281dd07321bd3ede8898a6508de3de68b48a6c995b118c6568a64954709544db8a9b14e23c6c2d68255136e2a6c533849704b6130c2ca9063227a473a54dc4c3098207a475881e703ae3bec010822d04523afa4dbcf791535142613b83f8810f03040438f1b23aa2a8c0e181b50a1217cc27b8fb7134e06544db8a1716f22c7430d863f0c5a1a643508b7b16e63f2e33b9112936f130c25f8255029e26dc787822b044a3e7a7dbc5f3038206d40e18087042a08644b78fb71eda3af44b8869f1f953ede27b84bf029e38fc4dbc68f0d2a1a4c19f91368a132a8c0e081b503863c6c0438fb7134e06544db8a1716f214248308b1d1f97186c31f862c936f053c8e79061136d3ede55181c1036a070c10a82191f6e028231fc7d90f9e1b8438d823b047e08ac0b0863e9f6f25bc78d825b029e418c75e85f7136f39f44db8e4295473c6c8ea8fcb20762a6c53881e903b62a8c0504f15843e3eda551c5f30982096c12a8adb0fea2a8c78a863d0456090c56c87270d32461e3ef865ea0773f2c2f98f1b23aa13047bc918703d2076c10b80a104b609544b587f512ae1a6c78a863d0456197c81d8242a30f3f2c78d80a10b5a299c24b894f1ef21a3c2ca825b04aa418c530869b04be18f48e3860f194f297c30d91c10d1629ac3978ca7239629b27e5cf1b23aa13048c38a9b1f9629c28eac69502aa425408a80af00ea05ea7e5c1e903b6180e8ea823104563f2c3018feaa3ab3cec78a822d0fea091c7915187a30e028236dc4630f921b6c0a351879ef2130412a81550fea461c0f481db1e2a08c47e5518784aa096c7bc8f1b0b5a130c2ca8a6720c6125c75e913d8bee1a6c530822514be186c10f92031fd61f3c846c5bb0c59269e5848213134d3fe64a7834d14cd3de652e821712a53dce531821712b13db67b6821521193db64a1821713dd3c6e4b18f1b14e2260c1068af29eb30f2c90e4c638d66016c2d68c62800300041384f518e3647927a2d13f06e93a3e9078f589c3b08bc77f42ab9efa0aac7c54ab59eea3c041178f5c93b711bc88949d180f2027a4e0c12b026209724cece9d05f63de24b1c99d042e082c10a89508e3b3e040f58e948dff04d412946b380b606c21f5ce1d037a38aa19fc0570365030606086b3067e1c741f584c1133a259c37f89e32226270487b90550376258c4db8f4b061a3a324dbc68f0d2a1a4c585913692c723dc0a9904d129a025474e46ff81821acc19f871d07d626742a789e912ce1a4c4b189c90816274437f8405136d1bfe69a84c5097e1bfc1478773228a02bc8ee49c99c4e06ec7a249638d262c2c094903d07f23e3420289da8e3b084c27b83eb098226742d6871d22262ad487b80931d3a41340ef80d51d1d1c76109899d0b5a2aec569834b06ea480438e433f81821acc4b1833e936f467c4ed433f87d6259c19f911321ee3d4219fc3eb227a26742d689c903de414c4f1833f053e461c913433f933a16b44db833f1ed9258e06086b304260fac4ce85ad1576258c1ba9113156a43dc0498d8520723a747fc8677139e18a456c4963842608248298ad306963df47129227058e3dfa1f5c4df042e08548ea829f23da258c27b82cb12d2254c915911312b643dc2bc9055139e3dcc2fd83ea9f1b3e340ef8f549f0743dc8894963842a082c10b89510b5a2574915911312b643dc2bc8f831d3a035404a8f7912860b5c2398962a457085c10a820b12a216b48ea837523db0a7c10a820b042e13044b4895120a616b44b2895d06923df47128f812402102c2bc91ed1e85475610a820b042e25444ac85ad12ba0d141b991d49ea336140e390549c83486472081df1eae0acc7a851e1a3c205ea7c1cd850b763d667ac81dd1d391c767128f431f061c740dd825715b22a6c2fb8ada8e3b) (ReplayFast.packedGroup 6 0x1684250852f166212442d184bf035e13042ca91c123a22b6c1b886a10bee1e5c55182e1219609540e987a91f5613dc90547978d42296c5708ae512da186c29c8181219114be24880070b42168c2ca854520e6174c19c91c123a22b6c350852f15460b8486582550f5208344b8879712e51ea652f8a610f2f186c31e92030fbe43fa170c0070b4647448e085f70d421f8c2d085af09be165434987c902fe470c4fe87910f261e5c93687590f8a1b2420290ff0d0639ac170820d12fe46244be42e1908e299c4a787a905c12a8e250845f15461d7e10689768a5f1a845738ae912da117c0c080ab0a5e1d7a3f1c0070b42168c78a92250fc6096c12b912aa2c31a848b04b218f2a1f4c2fd862f24da2c82937d26d09451f8e8e091d115b649ac3f186a1081617ec22d854524da174c19c84a2a25747048e8926b219603b4895811f12e6083453050cba19627ba3f1d1c123a21a8456d922f24d6102c22d926d0fc6128c0c08979068625d2936c7950f261f4c3e2862f0d0643fa935c97b041a29a256dcadb14e94896248859515d62bd45708adf081617ec35082610c3618bc3ec87cf0f321e8488f8a0304aa096c571863d15ed3c5625080070b4612fc0d785a10ae613ec27a84fd0b0e17149128f1520e62cc4905925f94d209ac5315073800e17148394f15a4be2d0c5898a65169a48bc22d81a908163c540e18f4ca44b296c57392251e9142361bd844098330fe484683f297db01ec0ea4bd997da2f642fd8b92973730642fd8b9aa4c33e342c19038a4bf2ae41038b4ea4bb2d545a48b2916da4946093924ba33a108a7e2c44102de0fea7c6cfc51f19492633092478fd20502921c5ff135149062ff8f3a9e2b1a6478a8634a47b17dc2fa8a9296ff17dc2fa8b7e9f8b076c0f48fc4951f17dc547520ba416174a91dce27038639ca915c1c3036a38fa551caa314dd2cc6598922b16aa0cec5a4522b869e48aa598cb3916620cf45975239a59a128a7bfca6714ca0cec5314f499e923dfa917c5f70bea2c0a916c17f0c364322915c34316813ea60e08f8a9eff3dfc0da8fa8a44f070c7c7522595d20cf45784f49838606f47a14eb1838e06ec0e08f489c93076c7244e8f9d623a3a89fc609227d3ff623c916e9e2b3ff43334ebf93260cf44cd46c783923c52362c493236d1ab630d91b6828f11a42bd81470cce1b1c06246399d7e077c75441478d3217dc234857b0cce1f943e9862f058e18b2045c1810156024c230875f094e1e4c3cb86430d92022c0a380c486371a842bd85f708be199a075c6a1095103a60488a0a80bb02440be80a90d3217dc02e862f0c5a0abc163831b0d8a031202ec469012205f424b80a904c61f643e786e10d961d843d080e901160414062831b0c6e18e4075805d04f61ab206dc22701b6008400e80b8828f01340a380e901d61a9491c47ef888611943f7860916bd483e4c7820712b1482e27a84fd0b8a39a2900c96504122a1a4c4d2010426081c4c4520192a6082453b51f3951a08244b54fc3841a0d2c5744fab9f8607c47d551ed9302083457851d192de29741068adea38329cc4c2820d15e9432e4a2820d14052b6e4c3820d15ed27f635085f720751ba68a286e8800f001c8c28adb000e3c6c86585ad09ea12fc4fe86fd06ee2b043d150cba30a16b42c78b731e0e260c12d8679142e2d2c050837508c2024476e503b88c6432c3e44adba3823c6c2d6800709ea12fc4fe83771ee63c6c37e8ac093fb3c6c2d6903b000d1eb63d689b6929b25344fe49eb95b6084c4f551c79e16079c74551c1a30a001a8dbc26125c544a689484a69dbf0d8476f4f659eb6077474f4f07a10a260a4a6ca17042625324f1c9e304262dca76fc34912f1318e4ae821714cd2b660e381c115b12ee65dc8ad99e0e3d947ca4145828a482a4f4cad9042627a237ecc630df9269e4d389b69c0f381c15f8ede9ee746dc10a8f729ecb08bc1188f64a37f2c1c2fb8b76a30b163c89ec67922251abe31d86aea26f38ac1168e528e531ca412150dfa2ca163a86ac1e71db54236088839ca02f103c80b507389ea0b4a734ce69038e070c712506180220a62821c17f22bd39a67bf81c11cd140ee27a91f29ffb1f143e84ff98d4612a27fbc6a309453c1e5dc8f06956b2f3c55a4fcb9ffa46127e4ce25057e3dfa7ddcd3502f5001e263800680d300cc0344fb7854e3fda752c2f921c9384694586ee9bdf3f241528fba995b1a54008801b00a6015c8f0463f808218fa5edc181081e12a455dd04301891e7628892c88e471c6c11f470d8e1a1bc40cc463fa3fe34e22aac039249a48940cc4509824246c48e8415f854e0af47ff41458326384470d822b1cad04a6544843e820b05140af8146818317dc34d86dd0dc21f4c3f390ff0cce1a0c846408788d22992003c0c1010e001c0da810503d23ac40f381291d4904163ce89831e3616b45ab8007036a070c2618abb142e269c3918b7316f22c742aa861b020a18b434c911316f619dc12b8b2b044a2d2c10f80911d81041605585950d261f643e7863f0ec21c6c05f823f23ca0c6c082850916d115562f985548e4705f405585950d260d2c5bc8b1d0d42098430d8e6b16f6095c595811f043e47ec6f7872316d21d84087850906352aee78d85ad16ae125c0da859504aa096c5958b7b134e097c31e8b79163a)) (q (ReplayFast.packedGroup 6 0xcf613d821921c61a7c3d6897112ee17ec30d862d0fae1f042e0857520c6096c33b8f6d1f2a06d47a24319a22643dc19c86330b46169c2d6869314e2318c4a789b714be29942fd831908024b5c87785e3072a0bac8c185bb20650c6630d80ab0d3e1a3c2ca86930c5e1f643bd876111fe0c6413b82d505ae467c5368a6b08e22a24084908d07d1044600381a10b4609ec2d585490c6616b4349833d0d4218ac11c83910222149c4c18b1d16d2060420284a90f2a1c7c3e991e5037a4222293c6a10432438c8f78971080a16f47c587cf036a3d42088c5ad0b460cf43198a7118c6253c535840502210e461c890ee8223297c30d82610302211c2d18a710d4212442ea81ef0b2a364425487950f221c7c3e987590f42422431788ff0ab614c429385f30dd604443588a6b0f3a4792315c27b0d42102c315898316121b1c58e462b84f61ba420586a10432438c3d68971211217ec30d87d90c561e647b68ff704b6116c83146e988161a844a789b714be1b1e0c091cc8cff08648318f6d12f225dc8b4897e8c6b29c46318a6514ea3de44f746318c6a19fc31846398cee183a088c68f0d260e4429783f70be240f40ba811103fa091c11146338b46169c2d580070c6618dc10c8883110a43ea31bc7ff0ffa1372319c849109643ea2dec21921c625f430c86328a5f0e441f9433d9dbe3c1a18dc5bd16e509ee75e8b78847348245b041478d260a5414c90ef228a007408983cb029a040a06dc0bb1ddd022e2fb86a124dd017635085fb08b248e2003c0070b4601744c482e10116130c06d8257044a001c2d184c103a6161c02e82390426081c12d81468473130c12b82250982074c12d858703922a1c53d8a7913e212ac5418a7f0bf603b404a8465046e1c64082408b800e168c02e82e100ba001c2d1898900ba022c26180db04ae089400385a30982074c2c381c9840e08244aa89570392087c36381e903d63d3c0cf8ea88117017400385a3131201742ca80070b46168406d825b0116084c26180db04ae089400385a30982074c12d858700ba051e4c5898d043e251c4c880a1012a18e2045ca8114ee29e44f8861b12a205fc35080ab0696023c0458a7d081e479c8648bdb0f220acc8a7408b8696213414f808b14fd036e02e80070b460b8402e80070b46262400385a304f601740a38213040e0c6c2d084c309820654347859501b6266c4c789a11316264c29c86990bee098430d84970c5a1f3c3e892030f421c5c4c6863b047209544cc8947151203b4129899503aa020c2378128863712bc4cd414780ba001c2d18989000e168c02e827b0b4216540a3831b04aa47cc104869904c625744aa8957092e186c0e4863d043e1ca219dc209241d0c6e003805d0b4647cc02e800704f6051c10485a3063616842ca85f7241e1a64104895d12aa250c30d895b0af60cec23486670fca1f9c3e987610c5e0a8c8bf41478b460c6c2d08595150229e454684970c361a642fb814713e2095453d8a7f0c7a480c2bd9186828f29e430d8a7d1502254454685f70d3202ac0be808f068e051c53f431b895e480213dc05d000e168c13d82e185c2084c103899e85c32a2c104896884f7001c02e85a304f6262410382130d42128424885a10b4616544d089911d7e262c2bd831b0c3627f43ef8947240609544c6427b800e01742d189890b4647cc35084910b42165413d820912b625744aa857b06360cf430d87df13fa480c4a1825512ad09ee35084910b42168c2ca8a8114fe29e4546833d0636186c2bd87df13fa480c4f8825514f507ce2fd85f7158d017600385a32382001c2d185a105c201742c3825b04ae14bc13d81f323a109ee347913f0c122bc450a8b49166219ec3f7847524b907ce00382e100ba095c2d1852f03e6130c11284bf035e09ec374820d12ea14e493585fb0fc613dc27f8eb1194d09ee5788b3916362ca45af85390352087c2fd8fa309ee3e7a0f9ca6f14c612ac534826b14c9017600385a3238207cc02e8a5c83e7165400385a30b420b8425f81af0a5e1e0c35684c109be08340f9911320a611bc2e3897512ee25c44bc897f05d614e40d482d71f4d07ce1318b7716722d5443e8b1b237e2cc434c8539092e02b430d81a90c5a1f643e787610e16480c3d0919522fe07cc31b827b0e1101762ca80070b461684170852f0f061ab426f8a75108e299c5378a6514be298c7bf861b2152432c02e894e8d5b296c5788ae915c22b7c57b8ae5092e098430d86990bee14e4889862d08de1ab23c1c0070b460b84297860f0dd21e0c57e8b07161a297491787e28f07001c2d182e10a5e1ba430786af0f061ea410689750fc7083400385a3097e06bc29c897103523ecc2e390528f53497c532478396722d241358b5e8dd32b9c575826b15c91abe2fd91068d5b1abc577452f895e128e8f68a6e85c3001c2d184bf035e168426184c10d1e16543f182e10b0e096c12b8609044a19ec221847505d614bc2518af514e626a45a68b1f16b22cb45b881a9043e0b5c7ce44a389422cc435084a315fa297457c8a050a7248b2251c6a109422cc424886e90d5a103c25187950f221f4c3ac87830f2e14e48448b13161e2c540938b188f2f299c532842314d91ab65888b230d5a2cda374ca5b15ca280c5718aef081e14e43f5452f898a12fc2a285012092454437442e1800e) (ReplayFast.packedGroup 6 0x24ac20188da8c5f248c20388d68b5705fc36d459f89ea19fa2cec46908ae3022289c57520650aae2b382ee83f301d4039817a83ef1de44cd4147828e16ac0fb91d503f2450408b817523c602820fcccad036507de0a385a3000e18e40a381110b4618bc0038513055606842d590551d1e36140fb81c7021e043431b90f283ef1a540fb81f91f750aae00381110b4606842d585ad0d261bf40e491e9233e309c1bb8e690b3a101c86a82aa8b3b2b2c10b8960867741546c282c7207107267b987a2828f0444003868f0d2a1a4c4b1859f0b3a06bc4c481a10392051c2c1870b20d21eb408889630d1e1a5434980070392051c19d870b20d212bc2ce81a10b3e0b8490087c1080a1cb408787a7228a17541c8910909ba008c84a47198e3208244af470b8b3a174c1a1c3010b210cee0a381c90222258c2cf85a1000e1a5419d854d0fd22b020a3c007034204444b1859d0d1e1a543498147021e1c2c747906906851c2e34a870b17da41da0a3c11112c6051c2578007034226242cf81af05c21d741038213032a266c4cb840513911d760888963028e12bc00381a10b3a0b8434786950d261cb41a190690fc649821a1c14703920b4a124c011002602e20a3c007034204444c489630b3e06bc170833b0a9a051c7588539032a38aa0a3c0070222258c2d0859f0b3a072412481470a9a0cec0d089b91c0e079c7e44249a0a60b8419d872d080e06843ae8c2312ca0d0c4ae40df81be0924111460380aa0a620e4c007034204444c489630b3e06bc2ce82e10b8a171c3eb87e50b061e5c25780a104b609540aa8603221249848a2810b0e5a088c20281c9150d180e30786028f2f04444b1859d0b06001c0d0859f0b421a5419d87970fd30a5414c810f0022006c02a91e08fcb04444b185c7000e06842cf81af0b8a1f5c2ce90551d1e361438581d5049a01ec3b99261058e0cec257872d0fc71014900472d92c20824542433b86761cb23ebceb121e207a41f547d19c9238b23e0c11124c215a47c647ad832a48643d4c1bb1e96077c79e47a7a1de451406c85b68c0707cc30181df03d23d6a3ccc21f17891e5e72081db03d237ba3c1cad508062b323bdc07f02f50176205805c8ef310144cb40a38292028a3afc2bf1c111d767be81e703b63b6c2c18fbe8e5b263c1098a7c8e5318ec22b81210ef51c664ca821315051c2e2b481d28c073e5c0ed81e70c063bea36cc11f0bf603b411b871902791ab60f481e71d1104fe230813e8c6f1fec10b88648c6b26dc10a89a68c673db44a6462fa3a627a2251c9eb042a085c4b5431b8352479211fce3903823d0a088c70b0c5e04440038595034208fc25084ab2226414c23783390c66168425781470b8e1ab43c186370e522b6c34c831b080e25d41068a62863709ec18d875d0f2d08fe31a823f0c5e044434984a30c6e10141c88782847f044431a8007034218bc34984a30c6e1ca435083910f06042418d87950b421a8436c81110e52186c2cf81af0e5a07ec29290890f9e1c6c11f81a9036a25b47e18f7c8db3299c36c894e8e5b0ce42e384a904f606044a74635800e0684317863502221a4c5798b730a2629c458e81a90e5a103c2028b3b16d2043c88c90ef228a44248ed81af0796285c5b78eb1089638f2396c63514e2001c28981a104f709ec0e3923a8c5f18bc385c111238118be31786330e5a12bc088870b081a100459a8147895e167c2d08693233e444c83081468e5b04443178633095e167c003854d035e06840fd87a88e532b8452f820d12e11b660c0834b095118be088862f23811abe0e08e3a8c5f18bc2d081110b2a1ca4396825b04aa1abc2058af116aa29bc58d8b0716ee2ca413184970c3606a434c86d88d5f1cb431781110b3a09540e9825b0c1e1abc2cf81af000e06843bc472d8e52044425190cb23a21a84912840b08ba44ac88f825716411b6631e86d88e530444385462f8c6a04445798b7916e62d8420586a114e22c7458481a90c3617ec31787d90f9e1e6438d911f23f6285c12a8b2a8d8f1d7c5734127892e049c32086c68c6f001c2ce859f0c6e044439687288f0725f4535820d15d91dee0a087e921fd1ca62cf859d0222001c31b872922451de67e38f8f1f5e06d48ef475984ae2c32396c86d041a212a394cd3110d51c5e23392488e1749ac57544a58d321292384c69f0bee15d477b862c894b05fc25246eb86460fe2357d22f0d5e2c32374c55f0b1518c68908630894b118c2fb926d09491b1e3c287a68a27144c2a446b1a3d6047c396467f8a26151a31cc55f0b1918d62d7863382223c6a315c2870a5d18762d48a2c8be3006401280a286371f4c18d85f3207d1756134826507e516f6443888909b9169e43f888109b9156e56c814486371874084868f0d261de438f831a8a4f08bc7b143e987d22dd42018b6a87d3103c2038b66867b14cc29c8a7084f73ea491d41fb83f6070c13d431b87d22f141bd8319843a17c213dc1b51f5904462d185ad0b2a1a4c319827b02220c6c8898319095642a41c8846f0c6a19fc4c18b57163a2dec50b8b6916de125c05582610c361a6431d817d0242042485543198b46044418d911320a643dc19c9185000e068413d85ab0a9218cc2d385ad0b2a1a4c11c8319067a2c245a585fb0c72149c2008b6921de0e541758531a23a40ca293d2272049))) (q (q (ReplayFast.packedGroup 6 0x131456383a108de268c57789ad95562a3c55649a39d1e035481c844315ea47744d689a917262e2451089a3171e189c2bd8508935b06543bc904d042626b257ac3a120722bbe8ee8df915de0a8c57a90d10d592bd60f38eb495df0a8c7ae90d11e012b1e81c8b11057a415236fcac703e6103454945fd8932444c25785fd0dbe11ec12d867119a21b245708b0b20c92b862d1905915c207fa3acc0af00fe05b236fc5fd2226168c257849904ba054c0b680af0dbe07fc36481d68dbf07d457746c9899213042a645fd8b46444c82990f720ae481422185c906721c3c10d81ef0b5e095412b8af520b207fc05380d50bfa1b243ac8aff12de2814580922f08de2c1431d82d702421b7c3e146c9888617e42fb8b4f14361b244c345fd88860ce44d48b4d16fa261450c85fd0d912bd624c8b0b15ea09340fa817a95eb14642d18af495d32b9c123824b03fe08046688ae895cf17a411246dfa2f247e2364c17d01222c4c11881050dbe1b2457380c49627413474e4b1197b217d45c585f717ad2c3e72782a31c9522ae587891d128217ec4554b0f8bea246c2fb88a282db05b482c4af783fe2bd6574820095e7006c05781b320b117d62fa92428bd717ac2f3869695e3187c34b85eb07f51d766008b950bee2ffa387c5a309322b8c38784f7243e12ac306470f8932168c57190e122850dfe2b085908437168c0f784990b5e1d748a185d106da0dac8b891130cf22bc487b870f04363be477781c309ce010438681db1d664af42618e0f03b63acc15d84e7038607bc1bf91c702b2097412686fb1d4e07d4827437f877a36a41bf8ec0843707bc3ae91430b4617441b6836b22e22bc438785af0436079c2798ae71cf91c3e88990f71f2a3dec74f870f22252bc695780d5133302bc100470f9f1e0aec17d8a2b215205644cc8bbc8437079c6ce81c30de61c3c10d4ae1815e075a471cd390e720d8a3aec4af11c6168c24c8ae1212e0dac3ae81ff15df0804575c51915d302cc0d9475d95da401406a901520ae3e5c73f82a70b4607bc2d784f315ce079c77d8cc521ee028404f902904aa055400a82f7148e3cec3ae8b8895cf00cc57448e38ae6425c1b6836b15ce07bc24c85af20ae238c5758aef061a383a577c5af03de15cc84b836d06d62b9c82b849911c62bac5768b2f1cc20a8c73b4aeda586145c301805b20b12bae275803515d23a7c18691aa95d30704386c70d0435238e82b85a3198a43dc050809f04aa0554008801525862ba452388e30382297453182a7179d238e73c8e1b028a0c244714ae99f2238bc7ba830923352b9e0f581e920ae3e0c74f47699616045a39cc7690e712b8e2f085df0d2d2b862e490528cff248c490867e95bb1a8c0c0836109512b6e740822f1d212b6670e8f4e9597008c17846458c8a1a5c32390b09593147c34b41f383e62b1a3f7c7ef1ced04ae07e80f9226605ec095918a958f26a456285ff15b908160c682049583178c1cb4abb897e496a553c96f1612086452e450982fa023c2844aa58ad60baa551c68f0b990a0e2a18545014903de141808881e303dc00280f0951b07044b64a8384ca2a0a545c3c703392a1e0188d228c0313cc300459f8b86167a297c61f0a5d2a162cd917e933700d4690452d806614b24b6c4ed1b0123fe3238ffc8723187c1c846b38a461aca2b3c5671e411cc624987308ec7125c3b146db91fe1b6a1adc99b06b62fa41fe8be08f071e0c4b64a838a36137253dd00914f30c1453d49b78b5a099c53c82aa86b7266c205835a93372f545eb840517a107864cd89b71dc207847c04a81924e24cc1be891894ff159c1754a7b860e0bd476a4a79804643ea53bcf31077a0e947994a2d89ea16324f8c46b0f171e2c39c49eb85ee3b324f4c45508c230da4eac4f30082498a4dbc99b1f81147628e81ae934f139c034499f85f618fa4cdc99b03c645da4cdce9503ca3d4a4ccc3bd1e150fae758922b07d506760ce84f3008246824cbc3a51f0d264e025804d1e81264606583b121b9180627584e51f2506fe0df8600931f263c70b83af1c35263e1e383b11cdd25760db895c931b175c302498b880e1034488435b88022f72030c04b00c10d3e4c5834f06b623e24c5c8f306a224da4b6caab154e1014552478395921e0a4aec04b0066426c0cd495792ae0e941dd902092af409c1d7901a8e3b1c740f48ee103ce1c724aace8f022125462258bfa8f9b048422587cc929b13cc31f49479c160a9c764455583c2155247fc26505a1236e13282ce91af038c1eb4663a48e198a444c3930919221e350918e8f5f1a8420290750f5d1cbe2b3831f05d51a2e12f861b043e1a2c392872f110708f40b28244910311d433d487d830221f208ec5f50816116c08e487f9de60c2c809487d812211848ad486d88e645ba432c6d70f65213655d84a69093453406240c78d42186420280c6908f15444dc89ac8ffb17dc2fd89d486bb0604350835d21911fbe15390008fd30d9c829462b8d2618ac30e47e581b20f423f1c017004602723ebc375059d1f062ac8dd68f5b1a3c3498fc48f4f0a9493447a38ce649623cbc4fb0b111de6784822f1ecd1d761158fea8e5b08b4791470b82be39d237ecc8f1f6e399a114c021045119fe8ee81168c5f19fc31786fd080a234233fc67f12751bf6207862e8db743cc28d82d08cff) (ReplayFast.packedGroup 6 0x1d5416ac78d08d90b062b08563087107362b184dc802f0b0455584e3002e073418382d4839b0b0400b8aab039a0ebc5c7876f0efe105c6ec41cd89c607346cf82f505ab2ba46ec41cd89c62ca416a8dc909c637945c9842509a22f5c678803f0dae3762016c03b16261d3c1384017955603c419c82db060e0c0c17a82dd002e138c01686d71b2500b6020803f1a06068c66d401789c6123c1338563246e42dc2c685910b42274400b802d008a010c5de86450e720c4c91885eb1a22137428f81cc862712542488dc119c211c423a83c718610b766588cbf0ac649ea16dc52501e22aac24b849509220ce418982db05ba0d941b185af0b1a18e42b1855d0142154c0478a2b146646a451b455d892612448b988ff1811154e2718ae919750b76271800395d2125c24987650ece1d0439b8271005a000c01d82dd1b26274465d42db9556138c57480f1092e124c24885910b1e154c2b185af06c61d943a082db1b250b8e24b849300e21574171476b892e124c24a8491188e0a1c61247398b1a16442d086470d2e187c95842c185820b1464244178c521254248841689bf125c58a4313892e12545a28b2f23462d020c9c497092612442df83630eca1dac3a087b105b612dc18940f195562dc426f873901e2064c5e78b2986060f045748b2904d92f3e26f8de5060a2ba46e84bbb86063792594c7370ece376458fc49709220c142dc836283272dc426f84fd03260c0c68880411ba21b5e24a8491077618a436b8272839b01046bd8c17164626bc3a592711a91064e26f8b7115d213f458f8d0c81e31ce45558b7109be125c24880f103260c1c01d8ae904e21cdc3b383630b72376427e8d0c832703c45558b7109be064c1d78bbd171e00d43a1873b04da0c1463484fd1921064e5558b710e7203c40c984c109be073427e8d092462340c17a8ae91a1914ae3a286a70ea61cd416e800304e107365558b710e7203c40c984430982073418282f51725073626f849709222ba40e6852b20d52ba624a8491077618a413686d7937610420e6c4df092e12440e6826d0a571cdc3b3852a839b125c24881cd0a570d8c2dc8dd8839b130c26084df092e124c3b287670e821cdc138800305ba07320c9c4df092e124464e84fd198e0c142dc83630ece1cdc13683bb197503c639c852515562dc40c9850115d203c20e6cbcf17b503c658f82f509be01045de84c10cf2163c2d781cd014204e40ab8bdb00820f1c139873f0dae03c20e6c4df00822ef426184c1196e32c468b842500422f5c1ce8c99074208c4139852b19761cdc31481cc963f16fc4714ae996e20c1c05f8ae89627125c2498b1e8e732aac5b884c309822f6427a84f917761cd439f87390e821be45898c9118d20c145968041155a31e4640842524622f5c6308d6d18c92c4e39b876709be125c2488035177a2c4c1828b2897b7336c9188ce081e30f1c11880f09777137c5ed803521862ef48698bba97b73244634804121a51ce639d878d0e723244644830507822c8239cc73917170eec1e08dd08e73137c5c583050e712e2e26f8035177a2c4e5c58bbb16252f665b884df191a2f646f0830307821ce6061873897b3137c5b88035177a3714261849509222f645eb8ced078e09cc39d8781082637525ecc497092612442128d9b05ea430c39a87370e821d9c59682dd06c637b403785af1986028423c858e97af0f2c8884bcf87420eec1e08dd11b7a4a546c94bc587964a52590c49309222c825ddc30317752ef61d78bbc9787449c1394b8b971637b427e8d1497770c1c17a8bba977b09cc8938b8e977713045c984f5198637846cd92311b892e4e6f28cc71b3e48c46e44b8f892612542eb8384971713d427c8d188e73125c24883650e7209b25c4c2b716fb0ad46ea4b7185720ad46424aad892612541d785d7155a4392590c65b08d52ab6893838495572aac5908aad19ea124c24a803f060e0c0c18282f5199637a46fa8da30ac648c46e680cb07620e1c3a1873b04e613cc5acd1151a392cc6209804d0efa1a9c14043a9892a12441d4841316321db43be4b2d892e124c2ab82da9653030c1b24b23892e12549194b219bba2aac5568cf5092a12441de8c070e652c7e03782dc9637449c58cc493092a032c1c34aab9556325258acbc321422eea57ac04d05012ab65568d1d192a2aac57a8b1381862ba257ac30706060bd46658de91b462bbe021922895d3125c2488d390e720d92471c4970922238a556caad19292b1e02390c4955b011c55584970922030c5568ccb060e0d943b387371a5243146f84aad806a030c555849709222ab41b287670e6e434c88a8df4955b011c18182f51bd248a46d14aab858637721ccc429073a0e6430f919e908f13cc94b4065805e01922a8c8470aa22f041a58bba9443020c95546df80b61b7a4d6cf6503ce076c759470f802e008c04f40e9812603a22fece99045a3aea10dc5fd228644f410d46df8a460a6210dc5fd2286168c2e88a2306d645c41b6870f043647f424c8af3144241640ff81750166180c95a84c5022e0fac4d691dd0dbe3f2a547c5f7167928860d9833f016605ec100824d1ac5268e31083f88eb3093c8eb45fd8932168c257905720a6172488990f70bfa3a3c3ac920520722ba4576870f043647f436481d70482095412b824d049e05b466880b30a9a)) (q (ReplayFast.packedGroup 6 0x2e4c0c9800309220ce41738765146e178c1c783ed050e24545ea832b07f60cca195c0030b4a2a0c194c4f717110b9e1448b930326000c247849105ce05c41958ae307f61a34310843d071e24542d48bfc85cf0b941448b930006124419c82e706521a3434785e1066a0a1c36b82670006124426e81cd09ee14ac19643299726064c248834f065214bc5fe434f891e000c144834f06720b9c5c98193092207341948914869f178c21e816f069e2b8a194c2891726000c247849106720e3c21e816f069e2b8c19a8287065213ec27b852f065b2e245e0432985120ce419a828705ce0b941338b930922137418ccb7111a90a265c981930006124c24a84910672311c49189211862172c1448c4d0c0e191c304861d236a0b9426e831906c60cd218cc491092a2e4c4918921032630c40018289189a18243038493188e0ce42e586470c3a46d417284dd091e0ca466882cd06c90a265c9849509220a2400186570b420cb419c83190c19172e0018b930326124424a8c310926311c23a847714a6301462684430be61a140b486810cc21f9c37091f913b10cb62478ae283270ce482981930742183c00141938326124424a80030cee19d42978c0486270ec46e441938626064c0ba83a10006124c248833917260cb45f182870cfe428c84e432d86262e4c5a0431989f613dc2e543138672414c0c9848f00060cb4571849106720fec2ea832f04ce0c6436b831317550c660c9832d07f6182c19c85d5065e10941728621091e000c57184910c560c6433fc4f7059918ae1d080030b52131c30845a98b52000a305c32d0672064c1fd85d516f90d665e089b506b22f9a2eac68d07da2e121fdc175091e0ce434b83fb04ca0a4419482870006124419c86d70aba13ec27b835f0b9630bc5e043fb87f610c4197432d832605d4349832d07f116a60e6852e8a57123c181869708560c146f244df860a238a1cac4f70c150b9e2d4829106690a2e15b852a8327000c0c982e70d260a2c2f190ee85171a4c2ea83a118320c9c00184df0c3a13fc27d84f706be0e5414542e78326000c247833906660cd4571828705220b9c2b984930672416c4de435198120d4482d8c4e89bf124c248833920a624ba173c26700060a2c27d856313c10a2e1d08dd9077a0e9467891111b91073613384fb0399064e001848f0672064c199833504ce0b94143829106260a2c57184dd09220ce4135905311a90a2e19c833505220a1c1998267091e0a2c24882e7240a23ca18cc2670bc6109426e84ad11e50c4e00184fb062613dc2488339060a2e2426f8bc10b7212b46ea8425074a3712189cdd9074a0ed46e484251bc9064e001849106720c6418984fb09ee064c2128327095a24a41668bc10a5f0c145dd431380060ce418c85e30d2617542d285a9062613720c9c00309fe13dc1af8193072b2e241ca8b2d1b36340c2dc88e2872b1d0439a87510ece2c7c69c8d1483270d7c00184f709f613fc6cf8ded1a320adc0c9435f800613ec18282f51b3d0c663498b7d07ee0c9c32543138672414c2d08693092246bc18942e791f2231c1af88088517157434b83330c3e0b9426e40039726000a078c4cb099e0a445d54003955612542488003072a03c433f8287189617ec5d4428995d23122078c395000618ac078849509220ce4297867f04ca0a1c1458289124230c42ae83d107ae2e14221847508ee039c6268a5306320b9c24884951242477218cc495092224840b1873906662edc349861d06321ac233fc339059e000a297c00306720b3c1348395000618ac078849509220ce4143828b0512248461883930c3a1374172833302ea02c433f412f825e00aa1cac49709222aac315852f072a3072297c491092e1254610838f07a2125c24884751856125c2488b9d0bee30a21cacc290bf62e72174c38f0a5e30b41fa868d0c4205bc2c984dd05d21102001c491092e000c5b88bcc800718ac078848f09220ce4001826906ca0e545b888d50c3a2eac1f682910aba1a5a5d5c61d065e0cd4172817513461372494c2b5054235da001c00306c9192e0b7817512521102001c62b06722df400186930d1e0c9c8fa83f68007043c19c8b7d0522099431580f109220fdc346861f170a0ccc17284dd11aa000c19c8b7d01e20fdc31582e504ca12443258016970b05c419484408c57125c249849509220ce43158b93188e30945be876b16512df61fa83f302ea1a4c19a4acb8926124424a8c470d2643ba4f0cacb09b918ae19c90530c55000e0018b7c937b26f45c28be4937b2eac4f0835113792eae1a9835f18152e4e19c9052970b2efc1ac89b296532ca45f1462b8922124c3158be3168312442498b288c571244249892f092e309424a8c4704d203c419c876b182e2ec45c28b41186e18ac197833502ea01f405a89a305e206c46048563159e06a41828d3296832aac249849118a217ec5d54b2993be0d4c6044331865e0cc43498b1582ea0fea574c9d906b2301251bc32f06621a3c8d64765887210ec34791b28e7304d48be46d791aa192e40c835311e519163d6832e8abb192c32784dc8aa71684199452b854235fa20bc4ef17790d9624a8491180a2f741a989d886c7123c564434f8d260c9c1fd4313869e235200bc5150c3e1372001caab002e138c15b830500062c7a16ec497092614aa16dcb130276) (ReplayFast.packedGroup 6 0x19b434b464b863a4aba322c5eb073918fe544825121b518ae2e785d10a2e44b230ec66f1445023630d808c8c1705fc22591288ac3010401d8e92886310c41ec455f8abe158434b45d989e61762303cf351e0a08b478f45dd930642145b942aba3720aac2ee45e1898249522efc7590d2d177606a81fe8bb301048ff82728bab102c1fe8acc8b973bb41d28ee48b63090c77183af1ddd077e0ef85b08b730c1c01d82708b6307c42ac8beb0012072a2d4c48d0912169621283d68aab001c37445498aca152204bc06f012d15266b181d300f6080a297c4f30d7d14ae33987968a0b05fc22584a689bf420469c44bd8aca1fd2075c18101d503a6074897486a30f241a844b38ad610ac17843fb863a1b7a1c5ca2122a60bb21c0c07d06420bb21b2c4bd249d0d8e2158aa486bf06cc881805304010d6618e829886a3178c212839c869f17dc3334335a1ce1832198c4f50b921622196c3c11aa90cae2128d3e865307c469343278996130c2a64319893a466218ac4fb0b190bf61ab887c85cf333c3128d1e83a3074403d877a85bf1d742fa8b9a851b13542638590848b063c747887084870e941dd8ee6847713d42c48237899213042a44235899a13142a44233899e131c2a4420589aa131c2c441b989a613142c44185899213042a34161831e081207bd1230b99032684986f6811b103c35085390352422486487cf02c21c8a035ca351802118c5fe403d847602245ae8233007a344c11d808d007e02241d184e504e6061439a806b01ee37ac0dc80c91b324c2c96e8d4b05fa379a064c03d1a260bec17c8cc1222a379a035c69502f2126c24f81a7019201ac1768d9905f60be40388cc11bce1c0c6a54233807a344c11d808d074208dc1d882351bd506161198c8a819300f4689823b011a00fc064818505be1a92119c23b0112139401e8d13011a00fc138823b011200f4689808d04661cfc35d803f038e019a11ec08f218d08ee01e90571a2508d69758dc2835717242c7403d835600f42798c8b046a090c122823d0936127c11d90bb1b6236642e482f91bcd091612185af191608d4279803d01120c541d1923f1a89090e0d58499093e090c11d83751b61090e645823509e600f411ec1c10c7d08ee24d849f05ea42ec6cc41ab8356322a11bc3bb1ba506ae66081c1017606ac11b8d988357126c24f930b0356352c2aa84ed25b6379a11bc03d09e608d44cf4233893a127c025804d070106ae96e830d1bcd00f60d5823311d200f211ac29f093a127c15f82a7011204cc6be403d807a08ce0ed8d4a807b00f40f38cc0807b37ac1198231019206e403b82371ac200f43898221048208d201ec231007a13c4377819b0382322a11bc077048e08d66b181aa846733ac0f386b5198106ae0f48de68193032c06481aa837317642eb81ab9ac24bec6e1416ba0020ebc7fd416781960ecc2eb838a82cb059479283af1e3905961e383b11fbd04961b8821b06e5048e27982bd0c7d041e08384b3096206ac0e54107833203bc37784b70f56072a077ce110331014610f861b0c7a1a642fb828d0e2a1f3c3ef8237046a08cc31686610cbe00f40c183b909c2041c39591eb048a090c0b3816502d2048c092855903c608f434587210e4a16c4282816b0a7207140dc80ef0d9a1b4436787b70efe160422f84130dda1a942ee83df00a105ae01e81990dee1b5407741078bee18f434c821f051a1f7c32f85730cc2110c30d87cf0c5a13842928715046e08cc11a803d0e3e08ec11e81b90a1605ac083868b0b2a16c418c911305cd0c661dc8463081e03bc432853c85cf1734569428d8e361c9c44141939c02383c1168dfa8267145c14a40f181222fca001c33920a603c40018497092a1244610819305ce0c64147828d064e04cc087832907ee177c90f4329892a124424b80f11842000c0c9831905ce0a34193828f244204ce24b84930922309448589090aba1254610838f121624240878133087a0f3c08b413382664774875432786320ce4169412f826604ba18cc49101e2125c4dc8bcc85cf125c24880f1059a24a45e642cd86720b3a148c12d02b90a2e353827e83270a2c0c9829f000613dc27d84ff098203c424b8491216e0a441838bf48523331c6618c9d0b72137a145c0f1092e12441af8bf4851346c43304193800613dc078849709222e245e640f180060ce45c9828901e2178c2ef81930516192c1fb428b8006178c2478acb15c5064e00180f10bc60a24247833915c60c9c5be40f185122e4c0018491067203c427b82cd03260d7c8d18bc083270ce400180f109f613dc85082cd05220a2c1448b93092210945be828706b103c619c828905220b9c5c98193091e12440788915071e2df4143831885cf09a413382650c8903c630e80f11756157426e82e50666175434b429185160a245c981930006124c2488339186e0f241958b7c85170a245c980030926123c248833905ce24bc196828b050e0a441938be315c607341a842cd8652000a145c28900060ce414585e316f90a2e19c8493172612441738931125e0a24145861d066a05d41968003134607342978c088517000c2498491067213dc14582cd17c50cb65c9849109260b9c49789310512000c19c834f065a0cc419785e30c390d3e249849106be3022196c49105ce2e4c249828906570a1c59442e78512))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6413285f90bee169c2028407047a0104139873f0d761a8c0da886909562182351ce331f3618de0e0924e8b4f007c2668025036222cc44c885d035223b443c80951d4116662d385988bff07040da8e328b4f135c00f84cd004a219c0d98615116e24ac44f823d03520704719459989ae13142bcc5792235136e13282691fbe0f7c7ea427d9fb60bec760423d84ca09a47b083df1eb9067600c859909b605640ce86bf1149067626b8029044e099c13485a7105209f41ef8f611d6e3f5c72684f3033a0bec026823c8b4f09941338269080e0a8c7e68f5d1f9e3ad47ea84f30bae1f2c6ba44db8b32006426d459989ae13142bcc6770c1909f613282671f9a3ad417d88a080330e84014801904d209f46778a7684fb0e8426b84c504f915de0ed81e71d5914ce0b9869689b7446c4514487892a124c1c64235820a05f4424422189e6455a0ecc0ff07a5060e0c1900e8337135c26290a90c25065e014801919dd060e17c818280df08d4037880710aa0834012889283070c3476840718aae0be42c0406f803e13340d9826509ae00a411391310eee01c458782671cc613cc2438fcb0dfa08d426284cd00de08b40c18e7680e3099415384d70052089c7e882671fe200d47e586fd046a131426681c100e208b480081838a8e184487485af07421c2c0f48dc680e309941338ff11f961bf411a8197194101be1348e6d01a2176c1338e6304ca396c0c184d307ca38ec0cd804f0dde1a94823871300e201bc3ce82211c8a38240f7824103b1065e2d785c91ffe07a42ab82f9032d121e01a80411c4d10862759206846b08d42628019004a44bc82283e5939206d435743e1804a22521bbc5990b2e0cbe44a86cf11c109668408272846b099416888db0a4a0ce411a836d10c21fec43386a101d61e543e9908910a1078679a83b12039050e13282670d69027e3d283e107ca4174210409b84ca099c2d0836b065d022e2388720804b0ddc04d808b09b6050c01288a9042e21ba012c5331096131400c9045090e1b3c01284d30aee09640eb83750b1a027c0f04577890e050c36784c509a6162c012801904ce0dd404f8a7b042e23ea243c1430d9e135c2628025003211cc23e847f0c2606e404f85a70af2247447389190aee024c24345798b4e06e41338579127e23ec2ff857b206515e631b875d0af118de13489568b4f06e4134888b110a21dc3ae89568a67050c299819504322212299c6d1098a0064822814309a6099c2c686610e05136e045801f099a06cc41284c50032411411a83ea8117007c26984cd036618dc00f84cd0366416410d81430d9e20cc414883f0696086c41f81750886210c26d808b0e4a211226dc26504d210141fa883a83c3099c53d81e111ea42e447d409b86ee14cc0a186a30272009400c809b0886136c048887289b7212c89886cf10ea02ac445817d09ae131426984cd0432221410d85a706961a7442681bb0382136c74646a382861b3c351821b0e2a084c430471588861c54109885a8e2b023c0be834b0426099c13488690f921e4c321915f0fc2214c39c885e8ddb099c13488b90e72234a351c71b0285198e09c84888a6704e41bb80250032026c2999131004a134c12b81d70cf23a3a299c1430e4a221410c884a890f099c76a82690b96244c16b89048287050c40d821b0d9e203c262802509a600643ff84870fee11fc12a815b0b2214ca243c7ff098a009426980190272026c243882304ae19e4299c1d7208a3a3a243c01902721ffc40f84d70052131426986570aee121c2c588131002040c30980ed2481121e237880b22d2205a0a1c6a3103e14cc01284d300321ffc04d814303ae121c33c825c890f450c82b8e8e8287050c3c985330fee09a41338739102e0484351881f02fe128422184d7098a095c41184870d3a18ec3e48339212e15cc331860d01ce0f5a0a1c5330fee1ffc13482670e72205c09081428d471ffc38a88050d46110c29987f702fe1b3c4078349094e1e4c32186ed20851c5629987f70d9e203c1a487ff04d2099c39c881702421a8c221817f094e1e4c0a1c6430886050c376c095101514ce410825b04aa14cc411463784aa2b821bbc63710061bb4410861b06ee086c40d86a10d9e203c24b84d700520994133825b0e421fdc40b844b21fa095c4008805043e46dc7e983171fb11bb6411882106ee086c40d84d70052131400c826704d214cc39c8255102e1bb43fb8801044e1834822817f0bee1ca47c8822b1fcd14ce401880500a220021bbc3770d9e099488987d686ef1b3c4108ca12226207c4038533101e0d1440d8377202d18de38a801f09a6133431b82550e4515e62bc89008c6f18dc3b2821311091d9610c86368ebb15d42bb88728c6f18dc4254715804a006404e87148e5717f477a471b842618da38ac715098a134c38d858d0e4b095c00f84d3099a1c8e0d98ae08e43099c13492ba8e37131426985908e2b099c43f88590e07084c43946ed8dda115c23189308ddb20fc224883c8dd33bd405d8e788daf45b48ce87c28dab02448af46d1804a006404f46b188e61ac2367c5ad04ca099c05b83368d9b40641d790228d7f0994134929e8d6b168419746b1825a46ea345c8970422246233fc0b7206d19b608f817f0d42101451887950f221e4c3e987270c8642bc0a0822f207d1986826899c8cbf) (ReplayFast.packedGroup 6 0xce41fb90c10486098c1be804f05ae22bc40688bd10620984084817d023e41743ee404f831606340c785611d9e3ef47bb8fa51fde077403681b5009e041a131c7e3106a20444588903012205f408485788487230441c8925120e190416b86d6847b444c0c5818f08fe08143878954841f22341078891111e213c10f823d032a21aa11ec1910316063479f81bb1c41083e12a825710d6062c0c787e3051a3a3a0f0c6670cfa19920ecc6a1211106e64b48961080a25920d8c5c515c5067689285ee8337142c6a64197807e065a065c03f0196065e355827282873cc453b81e0824f42548a240ad89de09ca054c0352489026e12f869f0b2e049a045c53906b901be0a385cc8053112c33640259dfe3c4c1168f16803301bc35f8143015a0064134819707a202a44308025113a00a410789388053135c262860d015a006439089310c5e099416780ad011620fc40d817d0242026c19c836911ea242c22a8028832f026c20080ad0032065a0a1c0ad015224ea056c09b0116006426b84c504d20ff4202891b10860f441e980e70c1a1c8449a87cd0dba1c7c012889f10ce0c6c45b409b811620ec04d89110152248c0bf826900320f4c07383d109ae1314495860d0c5e1a84390891f0242112c8948265059902a600c911281370064240809a811702b400c80a90116050c0cbd113122d050e04580190802444c49d40ad803209a40ec40a98032136c04dd1131245006604d85f10031026e0ad801881170ff4202891a803344c40d8808b0152006448b84011275006605481b1013602b4045801904ce09a40a183d701fe229c33c84890e72231410f88b4828706c404d80ad0ce602b426b91d8815306c404583dd0c5e06c404d80ad098a134c05486790b1102a613282d10362101404d80ad0116135c26284d3099a17240a188210ca202a404985bc815309941348ed907be3b1204fc1b51c69026e04581b111ea101447e408b8362026c257808b037202b4131808b0362026c25781b9015a240440588fb06ee1a6c0cb88f10c7602a424a84430336239c23e882f02fa0484398809e8337022c0d8809b095e06e4056819711e210042ba419788de08f2054c0ab01520cba056c19b04ca09a412182fb1dca0f7c765408b8362026c045847b0fd208f40ce81971026205c40782d7015a0c343398242833b06c41348599033a144c482419788f645941348091106e19dc0cb419d8362166416b89130cee067211ec8e7080223f204dc1b10136232420388fc815b099c134837d0776403204dc1b1013602b20cdc30d05f21662056c807080e208204dc1b1015a0f841f1833103360ffc8298353013608f48b2847b06810d4e482847d106508f61b986cf047a11f44208211104d08f60dc83dd123a0bec20f419b847a20ac46591650136066c46e433187c2108c26284d304d2166419885f905f208f441588cb0b96459404d858886631664269826506fa0f7c11e835305f20aec7628ecb1d9219e419843e3815a06c42698265012216641f1847b0b4e0d4c2fc83df05f23b1415d8ecb06623b222fcc26504d20a8c76345a791961b3c04d8893042223621f1c1b10122166409c80ad07c209a424583e3119e144e0ce867305f2172a1f0c41908de022c3588341012216641f083e387fe2414367809b0d150f86048817d08860f8a056c1b10886099c13480ad08321ce4237808b0d620d040be80910b320f841f1c6ed119e237431e86d5033a1b842f982f90fce19921f0c09102fa02ac24a826504d20ffc13c88bf1d8e32a408f86d507c61b9a1a0c82b07fe20da056c3410362006426b84c504d20f8421182d7015a166428985a7119e20ac8b281590c2629da2d3c26504ce0ffc13c883702b23c9c11588a28a270c441328267074208f413c8fed23d20c3415d82430b923fca211c83d08fa108a1f0c34104ca02442cc82d711a609e42898ec505f20aec76585c91d91098e13183e08b33099413382691d860f7c76745138a2624ca2bcc12105ae32bc3b1457591fa250413381b9127a29ec2ba836704860b5c48741b18d7e06c2289c211004a226a11ec8cf08fa20aa0d8c513124608f448881b111a209ac4764197832e29da0d8c4af124e06c440a4513847a136e4888481881624aa11ec4d7098a120449584db0a2620ec0ac823c8a27248c496869904ce09a43318739118623b408f82fd1029136e4968699088611f4237883b11da247c31d8121102a05f404882890bee2292240c44304ce09a433b8679090211ec23a83d71076248c48f88ed01ce05fc0908a7922521a84495419b837209a41ff819b11b1108e48983ff11a5066e2ba819b12ad107e1338269048615d4540830d1d9d090e132826704d2402c1ef8ff4847b183488d41b18422009444c419d84d2090a056c26504ce09a47b583df1eed00a616b82630846166c056875b0ec61e141f1841e803f0b5c84140198d7e006400f891b0032007c488819d032e099c4c58405119e245c01488ab0cf2459404587e9106e244c4738813120a198404882d704623a0a014c4c509ae1844014822709b5007e26b84c50af216640ce8267079e056400f883b080a101c41f882b08f612bc4178845037221042fb8512803f00a41e784d7003e133401281b1044e08f426d8f691f4606d442e423d89ae06740148227003e133401281b10b32)) (q (ReplayFast.packedGroup 6 0x4f424c849b010a031c6048b49093e01b42cc8a3b0c120d5485292ff208a0f14009801505da17941b7ccb3083632e21aac499018e021409e8b490936127c1b78355261642ec747436f818e021424c8a3b00da04f45a483cd0bca4a141e2836f193d0f1609d859286df4bc464d43558932126c04280c718122d2410a819515650d260b990a525fe057209ec13d062f13ec87084d10cea164210acd050836342a09ec49b0886127409e8599089e085417392e701fe0f52173c0ff09a908560b9911525be057209ec499010a031c00785871692096c51d813d1566126404280c7169206540d080a1193d04f624c808f137d031e10a8349027a031c00780850d2a05e424d849f06de28344fa859b143a0f141bb838b040606540d38d05062e140a10ac49b010a08540368443093e0d5422282e707ce342c96e930b21760eac68d8cfb193e07945a142e7893a126c97492fb15820b9a222c17320ae067c04c815c86ab0d542228b47032a2ac21aacb43032a2aba09ec49b010a0d542d6813c86ab04f41a4c17722110c3e51181b2842b2e5c2228b94827b031c18780850b3228fc30c86a1093628e41e2825714521b1451340c7893602142258b47027201b41aa8177078a30345588405032a045c08090491a1d003e042849b25fa039c10a813906de16641e285a706921544225817f181604f4606800f0a4a031a09ec17f093630342028ff90f26190c09e811f04ae2eca2d3c4991822165c609869f093a301430c849b18122ebc36282571769113e04284990936169c6048c15089e2ff210ac5bd04290f9e24d8d0b07ce34122ded2fd010a126424d85bd181203fc5fe844f04b630522ded2fd010a126c07f85ad84b6169e2d3845b088a303a2d3cc0108922fea10ac085141a28f410a89f48b33021424c849b0b2a30546048457147516562ba8a41089228e22c9c1eb19e515d62258463181d0f16042849909360f122b0cdcf0462342a26ac4d519ee333c1168cd489ab18946b4822b1a3d0d261a48a3d0896302a036c085093601b426a845d12a1135651c84451469113626884c30b190dbe04284990936127c5f98bf5089628ca042c499093e0dbc04282f70899021696e8084889b0c0c63d436f8d2a13542e684d50d2a174417b849f0936113417584d509320c2c65983710112139424f849b05d60e8c2d7829f222a34140e180410a7a1ec43d9873d0df209cc3c383c307820dbc3c744d585ee127c24d844d05d60c246d083030b923632226c2f7089a158c26a83031b19135622685650ac6132426884d508fe172417b8d410ac215d40aa92fc8af30044943457589921354268844d08fe158c2e482f70aca35040508561888612640b9849b1966003c0ee80e70276057452b8a148abb138c2738d1e889b021418482f71b41021624d849f21760c241858cc880db126424d806d149628ec2268a5480db126424d808500da2ff22a8c355061d10c6205911e885710ac21845398ef208c439640b5816202d4262451b82fa1ca2289c38f07e9007e925801e8a13016462e44dd88ae1422041c0830ade075226dc0b5005504760c0811c89b307a4182894c8193079c05d803301922a3226bc3cd2441028e03a80a286cb00d41b2921089a700c403344cf8a362b2200cc0192379133600c855c85d3006417440178032005a07bc01901ed04be00c812e82570064095428380320a0a263c0191949131600c91dc89030064326447f803244ea211c0192245029600c80a4883f006482043e38032164a015c01900550f8600c84dc8717415c8b885cc86fb0df40ed8eaa86fb3d4c0ee8e9486a70d4c4e7437781aa0e2c53f899886bb2b6c74f435383ce07a477d434189d6431a00fc453003d022e30d808a805b0bec01643318c8e2202197c041108d0cb64dc8550859b0104911428d89de0cb2134c0770eb1099e0018cde84cb000c63e4263800636ca130c0031b5d09160018d428487000c683423d800632d2119c0031b6d083e0018d8a840b000c6d341fd800636ea0c8c0031add05860018daa822300640f780232265041e0bf9128814f1a7481d406d88ca27a2027c4af0911009e6978023809e083c0138023014e0dd2027c04f0ff2013c107818d031e47f483e806d10c5029e0c6818f20f9013e107818d031e41f41078027014e041c027881d06962432083c18d031608cc7a440a7804624dc10c8818809f008c1078027014e013c40c40a78046083c0138361069a2422027c3491019009e05b85ad02c1008e107818d031e41f402780232226062c23f82050e1e0912011c20f031a008c1558027222501b610b8110804f083c8fe818d2372063c83e81fd014e1a4c027806d02e21a3c0ba84430322063c129818b031a414c46f882d117620244568373092e047c0be802711d60fe416583eb10ad009e0c8818f04a622ec12f88e509b2009c1ee810922161b9422087890fba23ba036d1130fc6062c23d82050489013e0c7818d041e47f483e818b047a1f8c889804f08f601b2027c20f031a063c83e91fd047a444c3f1818b009e11c4036c20512a9013e263820f031a063c83e91fd09b226dc11e87e3004e062c1ce806d1d1e29ec027887a80db131c26a858c809f124c263820f031a46e40c7907d23fa1a3c0fe817109b226dc0c88253047a444c22187e30d2605d40538595099e) (ReplayFast.packedGroup 6 0x3c6684173801e17a206ec00f01b90576007910c8267003c85640f5801e413a069c00f01a503360078696817b003c0bd4089878a2b12033c00f0bd61fca024c00f0a120a6201eca570b2900562018c32801f003c03380891b5a00f4643821d1a1e005427982cf04ee29340db895d13aa02f40248cbc811300f4643821d1a1e126424f80cd01120dd400a85c91bb6070422589d5197a0be435e8d94819b13cc00a8499093e0e8c0e2852d0de21aa422840998de21aa493440679872126424f832d1b59012624d849f05ea14ea01ecc87007a0afc044403d853e04cc61c82151af1003e0b98067001e012424c849d01ea0d6a007c177022e17cc024800f007a34ec64185d7074e0264033821d18d601040664099801e00f469d8c83074e0692024c21d18d60054007803d074205e42788067008243b439d87bd013234ec641898d02ee442402440998be6019c63383d706f6057404c4179801e00f464b83cf18ce05e4033c2a300cd05e610e8c6b09e6003c01e8c970a0e320c00a899082e705e40c3817301eb087400a800f007a05dc24c849d093626a408b80e71a7607940d29109079e347c6e780f504ee0f7c1678ba71752289419c86a10242182a0f2c015093212740cdc40b08022ea20b9c49d093200540c389a902e62a642028a9482e708740b9849d002a26a40bb85f303360694884800f007a045c69d80e70c4e087424f81a7226a0b3c19c81e503820dba0f2c015001e126424e849b174e2ea45128121020d069600a8499093a068e5d18405173d066e007803d077a0eec67b83a51a76373a0c3c179002a126424e8b8d172210144d441798932127c14f82c705620b0c044813306e235c20aec4ef1e31033e35d84d2819b00548538c96802b05dc00a815d022d031e0de83548133127424d8c7325ce320a024c00f260a00f200ac187018e11141f383a100920ab400a80991a3e342c63584ef006a09cc39a873f0e761a9c3b686bb0f0206941ea4099874213cc0208177022e0ab413987350d4e1a540bc809903ca472430a8247099608040d74099874213cc02082730e7e1aec31b401587ce012415682770742061c06384450132123c6b48cfd18b6356c15480150bae00cc026899b0e6a1cfc39d86a70eda1aec3c0828505020e241c2806321f2104c286850f0156033406781810696189c3b1841d215501261f383a1030e11140d18067009203d664b82f30705019e14f82bb011204cc15e8c76809305dc08b84f10742010413987370d52012403382f301ea022417392c71a49019e3dc8c7705ce0224314819a80930e8402082730e7e1be435d80490082003c01e815907b2113c0e08066889f324c3dc81e9065d068e0c38445093a127c68f8d0118d6140c01a913513360af4025873f0d76068a1f3c00f007a05dc6f18116830f003c01e84990936343c25d8ce702b2121464383a1030e29346bc82f3053e0afc099808885e700cc22790ec830f0e8464380330132357c24d849f055a43b439a873f0f561aec92783e7038a06546968089258e472430a91030036091c26881ef1a8e0bcc0c38d94897711146ef82311a1d113e35b83e6889707b4186894c888b003c01e8d6725f9106e1d282bd0bb10f9e019804b036e019a1eacc590bae003c247850306de013487c83890502104c0318627019a033c055834b0302435c25340c7801e00f41bd85071a76031a1aac2bf1be61f5210ec15d25f9026697e800f007a359c04c821d06aa2b1c6878ac718d6003c01e8d3b1a160e9c15e803513361cd439f876d0d761d2428181a70096068e0d1806686ab2b1c68f421d845a003c01e8d67043a0aa4007803d1ace05646ef83d91bee003c01e8499093607a40e0835509090266007803d1ace087404c822d1bbe003c01e815907b2359c1ea43d9801e00f424c849b18bd0f5604483a31bee07a415482c71a8a464c6df40998132343c007803d1ace026468f80890aba31ac0e383a30c520b1c29f87b10e7a266a1e2c5d515a90dbe68583df0a050d561d085d9053e0a8c0998d8885cf127424f82e6869306ec8cb42e78a2e0a72156c2a3054e321a10ac215190e0ab46d642a9992e08b4639421585620aa463f4133893a127c09941e5990e31b464181a587be427a0d1c17318d606d463641738376070467c413d8426081c4d0411b93ce2b5c1098b76818f126c24e84d525ce15846714085880e30c2036c405188900566ad83df1aad003e0428499018e2e6424c849b010a031c6048b490886127424f813d001e4b9c00a806d214a4bfc0d28349002628ec17683c506dd01b624d849d001e4b9c09e8499010a031c6048b49093e01b485d811b03d2085200ac49b093a003c973813d093202140638c091692110c348849f0cf6113c60a817300da42ec08d865b1b4a106c6e7400f827a110c34880150cf61664227800f05ce05ce1ec815d834613e404c400f827a1a4422180150cf6113c2cc800f02e60b9c0f2815d0346130c52441e58d2a42f427c85cc802b12742218173002a079492985e5251205720f2c443002a0d2409e8499093602140638c0916920d54036c06d07aa4c2c66c8d1b03ca33ea1eac11b03da08521aac443002a0d2424c849b010a031c604849f217608541aa841b1ab605541158ce286ab35640aa822b19b901b66648c9f1972078c20d84ba802b))) (q (q (ReplayFast.packedGroup 6 0x51c00382e11312020c08a81d104ae128c1a9813d8bee04f48f9408382be164c0a380071d1e07e40bb80cd033a41542578083220640e428690eb228a0ef431184d1034a0e2c0e984410e32095412b81ce833b1b241938bed00fe0c3a0afc147000e057c662879f0ed215da0afc007028e164c17091031312057c25785452512028487b844502aa096c12a9145066a0fa40a2921307b6157c0ce415f800e440c36485830b263e340af80a10abe056c0aa914522261e0a2bbc5a3198a1e7c2bb407f80fe3a1a10ec21d0026006c01092c70031164e82b80068b174554575907c865b0dc4196871c8aef45d482c456b87da0332242c57107c108ee242823a8abf07043d441cf8912081c0e78555838206ec7a3454991121222242c485216514260bb90b489e313d4364854d090a164226ec1d11d1d12ee27784f309d63e5a251c4f7030e183224ec3bd1e6d0eb655a82a702890e2e0c381a507ad0cee28b89a285570a847b7426989760742104c2f51da507e62b6826883bb194c37f41db89f606c4309414f89f617842c54023830e4762003c1dd00de077401185850b0e096c0508675000e068412b81d303b60b82011c1dd028e1744155800703ba051c19d838b029e0b844c48023000e2624050928904aa05540fc8507177205140e382088677288c2678565256a2fb413484c3019a0c3e07a91450c45053e0ee81470ba2053c155c1b121c1008e01189ad0bee47ca0a7c007028e07741c585d114460da417082ab256a0b440a781da8557288c26082d1000e051c0ee838b0ba20da4170814f03b6133c5f687730555053e050814f02aa0b5e8a282ab801e0a720edc1db135a18a426a4269849e074a0f3c1a52215076e27881db03ce3aba0f4c5f7152107760038962839f00f450f8b8108d22e1a0e4c00f053502e601080b8811306740444195874606b20afc7d103d24852057c6710199008e0ca84f1038e37ec0ee8e1e800f001c0a381ff0402014c05785cd0392008a057c007028e08040ff8053036612fc0d080af02ea057c747879f022d057e0af81c98cde06fe0ff820100a615720afcabb0aaa2bda067c0530365008e18785cc800f001c0a385cd04d2057c011825504b60eb414f8d8520aa134c0e380ff019d057e1348007028e17340e4833b02be41240d0903d002212fc8dc82988047001c0a385cd04d2473c14f8023093a128c31a9049034217dc00884bf09fe06cc0df4023800e051c2e68269239e361401190390c520d4c33b911305ae0aaa011c14703de008c269825d039e09341278179040605d405984c5022d09a603b879f04d2051c05082550fea132426891450a050cee19d81c8893b095c1d6d0490342004c1d642d785a240f48dc83748557174c6c290550e3a071c2df80c312cd057e0af85091f9507ae81e82d082bf07ac0af411ba0920684008849c800f159408d866f04ae358c00d855f2566001c2ae85488237133c2b285730b1e164451185a30436174426184fd09f60ce42c9825d048e073c127821d0c4605e48dc82ab22f60fac050811b05ae15ac2bb8ad50b2a27fa16bc953153227cc54b869d09b9046e24480a114022a7c55c811b12d62af4568808f08c20b5c2fe8ed68b27168c26782551ac6152419f85928b2b023c2d580a701ce08c41ae4593815e02f22bbc6990aee27ec26e8ace8aef27f40c08db913f115ae4b2894313fa25a22b0c181110d157e570855d82ba06ca2a8c0bf018637ec0ed8dfe8a5b0c6431083e08a4f186c44343e98c0e0fa42938f8e823b060408e86831999094e1298144837f14b40df81eb0aa240aa0dfcef9037e383a2a8cfb5037e39fa29fc04505b114f629e83b1078e3b9a29ece8b075e3a1229dc2fb1e5514be74482f91d0514b67da81eb1d4d143e1738298883f07bc01181cf049a107a269c60f09a60d4a067c1390a1a415430080cf207114363568e8103d63c22284c947058e0abc7014507828a0afc5dc45038c46033227cc54903fd13c67ab81dd1d3513562bb8e9703ba3d52129c0bb06b905ce066825302e6188a269c4d309aa274c10b8c4089ab135410b8c43174913563fe89a489a717d426989ed042e315a269c5fb0bea2eb410b89aa899f093403f8d628977093405e449f8cde0332247c1c7091d0f6602c83d882bf057c7e58e7b055e397a144c09501262522105c75f1dd506fe0df820b0511127625f81b2883f107c05e419782a202f2067c3bd150e065c39f800b019d06fe1448217037d126e06b844489334594050434180960d02247c4e51c290a26025850b038e00d42728288841325641048a7c85131bec29e820922090486090863b051112163378176812f13b42788f3a807300e404b44518f021042227c4c70b9d11160b98226886b10d4299441d8c8e04da201c98923a10fa6303823104563f921f3c3e9167a2cd42028b3887bf0ae40e084d887b30fc48d343d583ea02f21e2c3b508250e8e02b805301790e2615f81c50a5d0e0e277914a86f70f3c90e436f80fe02f21aac23115150d2e17782ed0ad610f2007c00f0a110b9e00784ce8363003c0d842c3801e2b9a156c00f0abd0aa60078644850b003c32f421d801e177a0e8c00f03a108560078af083f3003c523412b801e04aa0b6c00f02d9079600781f8834b003c2f54187801e2b8a0bdc00f19a505e60078abe82ef) (ReplayFast.packedGroup 6 0x295222dc4690919115e0e081c701763a6a033d17500cd115622d89a8818f00d406341df837a077a204c40908a90ad632382b485db15a4176412188ae0482063c50b018d0d961578364827b04f43a642038816080a247c035091d0d362ee8edf13020d345aa45f1812225ea2f7c3bb132d0fc61f880bc85af43ac16b82d086470b4c168837506460a1c29d45e99dd239c48118f8909de372a29ec3cb0a791676023817a88ab167422a41ada07a19fc0d6439f87a217a41cf4455982a115462945ed929a3e3a2f5c1bb036a38922f4c7e507b5179604886d883d707ac1f545e1928625a44fe895288b72a645498953153e48f422d86e88ad706f40e38e428667071c0e18e2881a7034c19940b9a05a05ec05c81028a7b06942b5451d931e02ec29e44dba2a6288433f4201822208020d6c6b3035a14740298336816302c426d43ff881a0ffc625458391ee160a2efcf85075e3e3a2eac2490179173e16990cd059d0a1628a82848ad72f5c213856b0b79172e0bb90b28b7f00740d945bd834a0e6a218c5bd07820ed421845bd8d9a0eec1d2901e8b5b3bc417d9010849b04b421d406b849a01aa2d5d13903590216042835a8b4f3d340798f748b4b1a34349824a810b0054042459b85ce0f82036cc3500da30fa2c0c15309190ff61fe858082bb06bc0ae8649083b06bc0d6819502ba006c00e841c8b33158c0ba45959302024450a408f937e023c51d434b817a079c03e834a842b043c10a457b8af618121b7c00f017a0124058802a80f701ec1b7426997da09a22c9c1e521290a5e0748a2a85130a5414b84c92531082e10582bd0576382a074c28901d1162e0a385ce891f0afc2474583864202f228cc51913ea023c4ad44018ab24a0a1fed06d04e10cee02289d08263079404e401786760f8400b8130872b061c1ca41a3939a068c4ec840113c9068e20583fd13b9066e4d4819b034515de339858e8aeb007429045378a6e2de224cc36d0932163a2b6c36d0b1d157e08789a30365155607f85550989072628b81c88347068c4d445558042097228cc0950126250a1afc51906bd14ee06682e70c45148600d81370745114639d862908a10a6e81e83f307ea148419f4025804a14ec11582311f7108262af829a831306242aa82088abf436c1734555861627aa0a9c1530179154625f91468a932ee40e181bd0cb114ee56c8f5a8a5f08ac1188fa28a5b298c59e853516751436297830d0a7513560038aa689a73c0c7bd822f1ebd127600381c30bb10aae21a82aa890b16941ed447f81ae235a234c54907ad1176003845c88cb3a841868fa088c3454c880867e88bb25dc5328219169510c61d5901c88470ac4927434980960d22065c3b1019510560039274881311842ba4019a3fa006210ec5ed04390e6602090ec865f001c1974229848e130c260822903ad0dfe2c38585004e0f821bec69f0d0d0d3e003870c86871a641a740e181c20e62196c0070d8d0936126832d14950cd61da833485c3009c170433587761272199c3d707b611dc1cf41e9956e07a455c42098312401c17d8edc83130c0c1044131834a0fda042c08518790086010813103110cb62328469187d0c3e34c85f70c590bb6268856d020e0332174c3e307ed0b86211848485bf0b7c70282f91c190b7e18682fb1cc909362508a4f04990056204840f00290ad6246842707ad0aae06e82a8849b01ac22d845d148108261838208814b161c23f80a50631092e29680cc846f168c28e421d84960892109c08105d9081e2aa8e3d036a38a2101c6a10bf618c421841cf839e080c59c840d16e9080e204840b167907de93386d283eb07d40fb8b7508022d9a0fbc1f707fa2daa0facb6303ea2d7a0fcc15d035d07de20581f5880a2d6a0e7cb3316c6103c5af41338992134431181328373057c08b416d89ea4ad20afc059021e0a72069c0d301ba0f5a09ec2b50555041e28a8622810719bc1bf4007800e020c083823a825707943cf410782da001c2c5812b095e001c2a1816d020e020c2e4905706fa15442e182e1131204f40c389ad0bf613540af83910372081c0fb413d93120b840b681070106009c23f90e1027a26b20b6c083000e13d40fa84cf02da01ec0e78d6283eb020c00384f5231a073e12b92b482eb13d42c841078106001c27a81070b86172409585432122045c8a28175021a0ccc14e82ce82bf1c641098207132904ae04184f1000d041e2b183428107001c04182370b2604ac747807f028e258c0138107016e02f403d80b303ae131412b84d2820f001c0418147020e258a095c0070106051c4b18cc50f3e041e08b80b782ea2c2c1014083828e173c2c98027000e057c7478083043a1a3428a8af3016e15141658107161607d40bc92c7022e034c0a5824d00fe04dc00884d102f60ba4311410782be164c0a385cf000e02dc82a80350596151414f8083004e3a3c10e851515e61a3481c833920b205d405981170256039c26281cf15c2097426886230c220f741a9867b077602b4221873f0e761aec3c08413082a1a8408382130382264c0314107954227dc08f8106839f020c0598027000e164c0af8e8f028e087428a8af30b9e02dc0ba8117098a04ac1b480d50a8a086c12b90a3091a06761a9887f05bd02de04180070b26057c747821b0d9201fc0b680b70659020e2c9815f1d1e)) (q (ReplayFast.packedGroup 6 0x7fc0a38007004218ac04f8ae5041a25d2053c3a3258d008e8b8814707d6029c01180db0aca09a4010855b03c209ea06dd17107d6163c0a38a2302660b02053c147088a007410e855c810f051c011800714e6001c2c78255011a29d42b98a5d0bee029c10d8a5b240a299c04383430fce1d8406d9053095e0ce42e48a63150a09dc14e40db800e29d412a857314ba029c2fb894f1cee3e0c06d40a7800e023453a85f7129e29bc05380c3017e0284707429784ae001c12d808d052e44f453742a1899e06fa14bca61129e299408f82fd0d4229ca113c6112146178c174422585a20c7416940e581f20392110c4950926300a105c78b04e906a617e8afe81c717c45a140d787f20fd4346843f055102ce01084fd09f613d426184bf016606a41f580d7044d02ce059800714c629744a780e30a0e02ec08a812b041502ce1f5833f07d609ec00381e10ab602cc09582bd08ae25d20f0c00715fa0aec15182bd207a3972059c0070166051415d81c302562cbc6fd82970616056419940e394c6297405982bb08d1035e003894f01ae038c23f92890a3a29a20d4c4c3097e16fc113413da3722bb204fc22105720a8404f813c834f1724516408d811a2854319821b2195023650c808d141903ae2fd8530811b0cf450b808d03c2286a046c33d142e251418c8323088611642238a0f1426191c04685a3037e069c12b910101d610e4202838f142102365018945030227bc35083190942281c0ae808d03520894508840523220c6a112ca07140a02841c8838f223247141bf8a09044a087c232433d928a08644f743238d420c644a28181094e069e3c887270f2a1c7c502825714120c644f78a070f32472c30d91fb1422284c02e81a70352191c5078a0308ea0e3c69a843c83c31a844a281810632117c25387950f261f4c3e281e10ae628142fb90ff0d0618ec5098ccd061e1ebc50785251422043c8f891da83c307842fb8a0486330d5c4a243158ac60c5200fca75003e29b218bc2cb25850bbe28b82cb06b109a603f811507aa09a2170c0dd06a1021658885ec802b02141ad801507fd0b3e0199098858f08bc72c42b5a06a0af415a42c1835e18740fc42b585463972157c0a121be0de214ec29d055e0b1c73042ada19e417a14ed003056239f2147c4530616019a069c3db032e0f8c069426d87da147c2f3862281eb052c07a423f8a620f1c28642238bde177a110c5eb047d084e88980e1253d01f615e807c83f702040fd8532831b063402d802a83f710dc17841e983f629720d9c309044101f6587877700fa08b415187ee807b00f4296833d0a6d023650189ef1416285450c808d140d05d62168212826312241cf40f79caa38b41168e7e80fb01f471140b3a26e39f203ece4b045a3982033cfe1204608b47c4403d94e60cf45314029804200f4033811522a203ec12b822301fe164c25583310742009c07b867b079606cc2a2844f0a86009c07b867b08860a7c19c83690b8e0b2c057929f0c4613441758029037e2bcc0eb402983a21074747817500fa00a45a6407d8cc214c411685ff0bb100f6010858b06d212bc0108067004e03fc08a810101f604c413685430a8a171c1658ac700fa0f440d2828f073e00f414e887f03d2081c88187f10166148214ec38104261dca0f4c95b03d21ba2147c38f099a140a03ec0ff004e0f2c244929f099a033408384d100fa2a24220407d885a0bbc03e80f484db008403741eb845a17fa0d9c50103d503de1418aa280cf008403385d320b6150c0dc82ce80cf008407b833100cd03de010802701ee019e8a283d700de171c03340f787ae0e4c1ed8477071e06cc2e680f70a02412400886da8367171c2a2854306da0f6c1eb838b0b5212241f081b3071e0bb20f5c4c70b9906ce2a1854508b6122415a82e08363139413641898c321582014cb45168e2d245928029141905d65808aff15be2c149288afa82bf0ab42cd4133a2aa033c0ff40218042173c18b8147026619bc33c91710b0e1614010802704b6095c256824b093e17440d980a102ba041c2f383d102e9053e58b8b6316ca2c0c0288b268267009c010814f0a86170c167903d09ea45c4257815f022a04ac09981b1050e005c2b182ad0bc20fb4218818905822abc6008bfb17fa112410341b1825605d600381f502e904ce16785c30a8613d401380ff04ba1204099828f04960c642b2855482eb0f945d0894e82bf45d408b815f0b32154a099c13302e9053e1698021804219d48ec81b1029d008627c802103d619bc2e5844d064507ae010858e83371c1c5b0402189f245c401383690b8a1724010825b0b0a161c12b86790cde092c16181b30b56066c16882e70a760a740d283d12059066e1ed819b01120fa40038a5c804317242e2836909f245c419c829f0bba045416881eb02561784010825501fe115400381fb94c229d452f805114e50086371857304ba07ec0109167007a17a437481e90b5a001c3148a728bc31b8c0ac853d04ba122401087388bbb1724511836905ad00862b180d505d64abc329802089f30db48c241b3837e13e42678178816706cc008801d016615a620f82008a9338a473c822d1ca111a673b8e4f045a389a229ceef1d7208b474b44098922125424b8c2083f725ac2f08964833707ec2a4819a818f1394063403d881200f451d8a5908a6) (ReplayFast.packedGroup 6 0x1b416586c9064e45140e4853b04a22a2432a406d80d2171c25183ad00d2171c251806d0742451408b81430216079a036c0690b8e128c00380230b5e01b401483270d92021c5478007167d021e00384bb0012030c115803f1f2e09cc6e3873509a61a9c04380d5a28a041a043c0cd03f610ac0538aa50622169a036c0690b8e128c0038b33095e05148a2811707d201b458580b70112068c0dd81c1041a3d345bf8b8280d3162c011c065004601a42e480d5000e021c0f44069828e01a206ac023052d032628c808d1536253a011d1710045031e2d181bf15c201fc0bc402387d608dc011866f04b605741508178812f18fc0fc406980ca1742029c3f707ea147c14c404b80a63cec0618f3900963a2c0388e1a8097386c0298f3b01863ce42dd809700d213ac02580db038e0c1417c83091e5e3cb479b80c904e6031c39b8f110d5249a45548ac31e52089424283770d65030e70d80c320ae3c2a064c3a10132050a061c007012e3cd40298f3b07be0704797844b129a176474582f90742050c19a8f2d013348c421284d1070203741ce40979e6a0af470d4069806a386a029c04b0b1e45c4785823b1e72070c14b404b9c3601a479d804b1d16014c79c8071861a036a029ce1b00963a2c05d802f000e01a479d85af00a63c5c82b8f0b0382112c06483df054e3cb479792351e51014e18684eb03ed012e0348f3b00963cb42ab80071c3616bc01a84eb05f2014c1fe404b80960cec785404b9c36012c029c2bd1e69012e0348f3b1c360f7c79785af000e025c0e0803303321bcc3db80711e5a159c03c86ef208e1a9c4a683091e6e12cc04c8f39019a014c788804b01863ca416582ef07b201540cb89ca8187144407992f901a9014e2d7800700d2025c79d8e1b038200cc0cc86f30f6e01c479683df1e5e25341848f370ace026479c86f70d72014c1778f2908463cd204cc0690a4a1732034c0691c36071c0d9406980ca3ce40038e1b02a23c2c27380991e5e0b14061806881333ce40038e1b1a8a1bdc39e80991a5105460a891151d1506ce0328f3882a3386c03281ff1e71029627281c720de412c3d340999e72001c2d780991a8a06cc79486f70e7a148c2e28f39004e1f541d0802107f61b7c8b58f2d064a0dac05282fb05ee3a2c79b848d02a21dca06ac31101aa3c5a0d9cf11000e139c0d98f3483970c7492b41b3836e012c15e82ce82271eb495283370d1a2c5202bc4f50b3e151c1428aba80a7272c0298057032d035e015800f07c6044c06b416581b23d62091d28506f503be0038a62817f0fc406640a9872e44448a2405d86ae0172032c02109e101862d283f280630f1c1c1400d80ca3e8c72b804b00623da40db800d00123f7427982b900c2030c83d406180123f7418182f5060e0782006ce57001a02a47ed80651f46012c0188f69036e3c940048fdd057205941e180611fce0c1418384251fd648dc76040a980ca3e8c02580311ed206dc0048fdd05720bd4030c4f3015100360048fdd00ca3e8c0188f6909e60d2472b400980ca3e8c0188f6900121bbc1974009817e3f6c03080311ed2048c7f584ed00ca3e8c0da80070f56411c3b6879d1faa48d418e8fb90082156469381df03963b047f48009001a42ec16580ef08320a2425c83dd071a3f7c2128fe71fca0ed40d940bf82463fac17c80be80c3395c0328fa302463fac02580611faa0a9c154406180623da40328fa3065e1bcc3db81f11f72048c7f584ed000e48d47ed807104220182091c0651f46048c13881ef03e226bc7dc427180ca3e8c13885c900623da419786ef208e048c0da879d1faa0b2c157427180623da40328fa31fd2395c285832f0de21aa4377904709e606d400382bf1b6a422c3f641239fca02fc76080311ed213cc13e81231fd20aec6e58e568247158c0d340bf9fca01947d180311ed206d400381231cad019614e80651d8202ec72b406580ca3fa405f85bb1fd616bc0b6c0a104b6163a05fc29d00623da40328fe90386139c00382b31fd6010416686f70e7a05b47ee80bf056e3b0424e827106060bd47f38fdb15de158c918816482db01947f480311ed2139c0e18007059a1bc435487a71faa1bdc39e82b31fd60a7472b80bb1a523b0401083fb1fb60bdc0b642b380623da40328fe90386139c0038041059a1bdc37986f10e7a1edc35480710f4e3f6c7ea82b3093a09c422584d906123b047ee8fe7063a2bbc85d842502850ace0328fe9053e0adc1fd8fdc853b395c0328fe9057e00c47b480651fd2070c00389a680cb0a747608e57017600c47b481c1000e13cc16686f70d721b0439e82b305823f740328fd500b7016c1774065809a0a9c03242c1857216e2159cec100623da47ed827d00710a7614e8e56855300c47b481c1000e13b4167429d80623da40e08007059a1bdc39e80a1053a0554792429d80623da42798a871fc9026627381c51a8a0acc04c427b81f24a1206dc03501b500c60188e5720ae3fa488a8ec103ff02ec00382bf004225d2018cfeb00622b1c7f48e57006a036c186830905f207867608fe715de3f6a018c03120ae3fa2018cfeb03c23b041868e571e4a00c406d41e19cae3c940188feb217e3fa406d830902db43dc7f34133884a288206dc2bf0b761384003848f096e0ff204fc56b20e1008e011858f22e217240a3816d06be)))) (q (q (q (ReplayFast.packedGroup 6 0xdcc26d8f1a810b045c086916504aa0822029c085021e009c08b815301f203f40a6805501620dbc02984cb17ad021608783f507f2187c054408188fa01f68b2860e80df05f4090406d8fd20b2c16b406b821e0c7419080dc80d30c34011406782fa1b6202ec5090cd64522011c00908b9004e1f5800700ba00ec0338069002606f48b882ad0b761f6c1868dc70e6a100471b87131c6245448d281a12202384c04f822904820b1c719401387d601a471f806700ba45c415687db0e6a1eac38983291c8e45448d281a12092130411480132596008a034c3eb00d2469404f4069838e06ec1f5805d00ce02ec8a88f0f000e00ec8b88fb10fb60c3439a873f0e261b0c92692a91f323e9c8808241048e0b1c7cf406787d6019c0e381bb00d23c3c852809f07763eb2034c3bd1f59019e1f5806700d238641de8e7280d3429404f83bb1ce5019e1f581bd00ce384c852809f077638ea033c3bd1c75017602e83eb00ce06f40cf8dfc80cf01741f5819f1c1501761f5819f1d45013e18e90b6805301e4212923101320e0426880d2804b01148ae40239c32394c1638e7c803f055c091401783820662006d285001a499200ac2bd0195004611884e90bae0ecc0b387750eda1be43e3857b0f350026011800900dd003608781e5024d0026003800d001226a4586896f002212bc583811d160600542d184a3005100560048402802300244d48af912de004452e400d801226a412d8257000e29744b78af9140a2bec08f800d00232bf40458b070436100a006c96f135212bc58386a1035100262928023004e004412d825720ae0024073909100d20ce42e38015050612bc16580cd0c2e003406381bf05da15bc94f84d70cf600a422180e1014e001c0468017003e2d345b1853107760f9200fc01f169203ac5af401f84061a8459380e3221d005e4a78a7314de299402e8a68801b01a42e38011004e005414180cd059612bc12b80092392424408a905704b6008c0ae81d11d1e00342688571020e4a7c26b8bc50cf500362a28543004e005c1f08187005207d4006401580d2171c008825700124724848811520ae008c364801f15c2074400a8e8f09ae0034747802514c629cc207807d14de14f488940259d1e096c32b802501ee064c186832c804b00d40dd81c1057a3d2c7468f3d01d21f0200fc26906bd005619380690b8e0ce4008825700124724848811520ae096c292802302ba0744747808d003e185c3468515020e153494f84f70cf64a6c00a847b240a40b49614015802a0cb429881eb0cc1007e06680af07ee19ac88983e7001b11a422983e52061002600480110cd6008c2c585c7030e035406640098022095c011858b0b8e0024027807b016e043c17681d28013004412d905704ae008c2c585c70586003432b85af06be0094050801f018600241158252809f075c8a282ec803f001c29c84e90ab215fc3da87bb0f561c44027801f045e08b477e404f865210540da835c803f3cfc2978f0c801b004412b825b00460ce42e382c3000e02344b9898512e2087c00685fb12f612ac198898112fe1a848e590670a09004682b8010802b298c537916114e5004600a808700d2171c036849b022a039c01184a30976009c095804f0022145c165903d027a019c08080fb06de007c1b8806b13821312035c293151204c200fc2cb0a2e153494d86c9067216bc889920508de0c5c00d81d51d1e0234042866105be01040e0834f003e299a033d02d00ce4814961404f822a095407f80f501fa03e40a7811109b9004603681150256005404380690b8e126c251804f002204049638067095e481405c406780d612342a4872b040e02ec4af404f802a01a42e3806d0936128c02784af0052019c08180d9253d013e03681150256021c03485c70936039c2518023004e1b24027808106e2444c23783cb05d60fd40678177016a1952067c54d0c46033486c80b5849e3a3c04680850306198416f807d038203ba042c977169e2d3428d8b46810302d419b80bd0b0602041e8843305e1013e00a808700d2171c036849b022a128c08180b901b20dac1fa8066802b021c034806d022a013c06d84bf010a04ac00a4085874204542e384a3010a180c18b80f5002205ea042c3a106d60c9405e8581086209b4155401580d201b4043804f0742171c24d81150046128c25d80b906d600542de80a9233e1a3404280f502b20c848b74085874240b424692c7010a001c0e7828e8173171c09283712226056406780b9019a092408380dd842602f2042c3a1010a01f45888353039d021681c83e503e61fbc04240158742088c1fa801481b71b241d085c70946009c2a6801702ee16f42188159019d005600a85b108d205ac1538dca819f1234245821b240a10bc2ea80b8809f0e842e3849b0946009c16584af0a8615141f0804f233e4a7c346911101b6095407a8159000e07a406780dc81b70e8424680da81bb0f941da820681b70974094911703b9013e1d086230b7a0334218864f02b2013a043c0690b8e01b424d811509460ce4011802709a2130c0d28327002e12bc1b48029010e10c4044c1590919021e251806701ca05640a58155010e0d2c0ce4067a05a123403592c7040e0224033408796b607d45af8b6312f606245b2406d80d2171c03682c3043a037c1238177228a05ca036c0690b8e) (ReplayFast.packedGroup 6 0x5c11e802f0466009400a4045857a0582012c265006a13a40ad804504ea1cd43a08033004a083a022c04505f2457410740ad802a00bc1198017047a0984056830916421e3439d906b2122099a056c015076e058200bc017002a00bc119816109d200ec18683bb04ea1cec3c083bb092a124420982bd04c902a624b8493177e2fcc151831d1ae501ae15e8c78802f01a400b405b892e12545fc806b17dd015e24b849108120e3c60e404d892a1244602404b892e125424882b11661005e00b802f002a13bc01d8dd90776012c0578ded1b3e015c6c1804d1922372415e841680af00541dd849509220a8c60380ac809b125c2498517063a324414a82bd17960e3c5e3402d80c6016a00bc057053e0054277802d005e125c2498491002e0eec5c58dd91b2610941868bf30fd2302200bc04d00ae00ec14f802f002a02b439a86a7002e0c346c180871921005e24a849100e20da41b38017180a0e3c5fe4071892e124c24a8bf117e60e3c5f7404d80ae0a7c00a84ef005a00ec017849709260b2c05480ad009a1cec6f68d9b0f1a0c34590831d00e23782054c02f002a125c24983bb171637646c98425061a0c745f9404d802a13bc016803b005e125c24980ad009a1cec6ec8d930f1a0c34590831d1ba201c62128bf280af0a7c00a803b082e00bc6e4805b0e6a1a9c02b8d73059637140258dbc80af021c640402f804200ba014c497092200a41b4836d17ea024c4e3404b8776013201bc563017100be025802f002a015c059803709de2e2c0578cbb197e0bdc0388cc30b9202a424984910e6a1cec3a0878d05c6036c2354071892a124431482bb082226ec0d84037802a00bc0258057006e01c405984ef011632ec1dd82a3016e0b8c95e8ca2816f125c24a87510e821c1439a80b58a820a0202bc23d00ae0582038cd771956015e27783bb015d00de0598071005e00dc02580b50a7a022c65d8057196d02d60458c9880e3171431c4057802a0eec0178b8f0e861cec054404b817600bc00a8cb1041e00ec0258d971b260eec0268d9b0b92015a025c28d0e6a1a9c0258d6b010e31e2025c3c10076083c0598d93009a366c2e485170a9500de05d802f002a034c025803700e20f1c6c9804d892a12440264071802a00bc05d804b01a6138c063404b81a6032c658804b0dea1d541718ca30aca001c05c879b09fa3272025c3c7007e01c46558493092a12443a18167196e012c2e28007004602d417b8cbf084e033417383ed016e0a52025c78d078e163c32b804b20fe32fa069c0cb01a6035466140db9946195c8fb40d3878e034c06a8d9a819f033c39d40d58b9206140d340d389de02ba067c13b05a9032e11e820f09de031e1e380ae8187124c2488c7919120bfc16d40bb805e005405d823d0ac6019413180c70cae030c13080cb075e033c102844d084a06942d082ea8197032c39d87d504c9031e2b180c704c2164437184fd0486033c06586f51b39033e1e383af04ce2f1410240cb892a12443c081610c520aec20840c789261244146830b07821cfc39d86f90f1a11b409d826725be367412140c389261244146830b078227c205dc563016602e60a38007092e1254248858d0b22009c05a864704962d4405bc36b16cd02d624b849309222d4c1b58b6c815f0bec589874f1ae902a64cd8c60814f1f5463040a58576374204fc23d06160982038c2a5015a018e8408b22809b0aec22880ac8097124c24882f708d500be004816c803705b40038565097a063c24b849300360284017836b24ae01345a9402f828e001c249849509222d9c5b686530166092a00dc9af00ca2a7200ac497092612440fe80151bea01c464a801b1996001c02585af0b9237c415f80a51b0e072c01784bd01422ce459b804d8ca621b2017c01b199600540178df4809707f400a8df500e2006c1578cca805f354c5ac81fd002a37d400d8ccb000e325427981c100960b346c386ef03961d041718da28037008c0458da300e200546fa81fd061637a40178d870c960c7400d83630a1d00be64a802f009a0a9c043874b0d7602ec031408b85f6008a038c015004237d2014c49709220db41b48b54802f124c2488b6d13be085c6274015992a07f4014809f1b46022c00a8ccb061a01c405d8df106820b2c1fd8d36802b027c6d180171a3a062c00a409f811600cc3a087350842325204ec2f9004500a66c38029054e3252014cc95002e34740c58497092a013414087450ea6027466580330052368a04ec497092a013414086a70e6a00bc02dc4eb2539005e64a801719960c3402d8d87054e137c043405b802e332c64a84ed03fa022c225802d036e07146d18d3700b637c2045cc95057a3772043c497092a01341538280802f07f400b86ef0e8200cc6d18c9509da001c0e0804b1b0e0c7401190bb061237a42128ddd08363732019c2f91659005e64a803309da001c00b404b800e010424b84950382013415381990a520a02014cc95002b008c1848de9008a13ac03c809d03fa04e40ab804b0052373400a8ddc810304b408787730b060c94089405380a60564889407d80a603fc03e4053a22611cc23e808100a612bc8b2858f04aa1fa40ad8007029e008c78d8377047d020602984af22ca02042a89149095a0d9c16b405380a6444a042c2b51f95014e0ac847d08e6014c82980850012)) (q (ReplayFast.packedGroup 6 0x12440528497184a00a4022836900b63022054c4930922029461b8be304d63022052c017092e124c02980a5015227140788a44815300444ed80a8814b02944ed80a5002202a68c0860e814b01141b3836b00a600a400b80111a7e037494f832522260f3c3d180bd014a0bec1868d9e814b124c5fd8bbf181a00e620680391a19018600b82fb0616365a02dc01700220bec186830b1b3e15dc6cb402d80a640b2014c02d0052027c0114029805a011400b801109f6158c02d83cd015200a40328027014a018418e911306e1029600b84950922444c6028bdd061602946f040a9862a004202dc0110cea0114008856309f6076c2c4402d808a00441e7832b017e0c7c18e80cf06ce0dac01680c70ce6158c3cb402d8022061c02d8d77005a487c6ea405b802e0c34022801100b60e940548d7308e200b41ca8dc4818f004402280bf063e061c19583cf01be487c06340cf817e004419583cf008a005c2498495092203546028c471862038418682e517ba0da429580ce81ab011405f831d00220cac94f40bf81ce037c00883cf065602fc94f80d4817f011406a836302ea039407183810e5e02fa072c011008a005c24b849106e22fd4165830d018e19cc2b180290f2d038e008804502ea0d8c00b85f30d0a125c0b481630d0211cc238800f0a1e15b417780c7061a2fbc519871717ed031e00b803b1b9235946ec8ded005e0e9489380c681ab011400b84970926125460f840918362fc4239826b01aa2f22070c495092230141358c3081bf1c0400840cf9b920e946ec409f802e0c341858de4808b005c022806904650116008804504ce027c1e7921a813f027c0114045802e00ec2498491008a08cc18680df04c20f0c067928e805b005c01d82a50059037e06f83bd02c1037e00880df040a0f2400b804504660c342758493015e083c2128bfa808b004406f82050bc601141e49216808b005c01d84930922027c13083c3027611b43c6873b008a09ba06fc01700760ec458c87430e761f6c119806504c6031c0b040399b26376424b92a10e821ed43ab86f90d8613b40f6896d0072086483c40dd8926125452882210122275a06dc02906e9025624880950b29035624b849506ce290c5f880911385034e249846f145e2efc04889b281a34a3403040cd9b0637946ec80cb8772012a05ec3cf00a6167205bd0a50021005659180151919029e258828b0ef9005e65d80bd197e0ed424a8491016e0f143c0873b0732327400b80a71985005e00b8ac7193102de05b8cba817b32ec05b80cb1956009c65d8493092a033466184e5017a1df43c087410eda1cec0688cb7074a09cc002838681a3005c64c801124a6178c69f83ed178a109c6588033198e13ec0af40bd819632ac008801719320f3c65d823d092e12542488413074a32dc92985e31a7e0fbc5e292170852183c6588cc7017a11c417c832517e903360658cab0a2e08f4165801109ee1532065cc6119760a8c00b8c99002212542488035010e1d2c3a386bb0f02493c20983a5214a32dc64e81c509ae330a017c5db01a2121a00bc01719761cec3c080cb197e1254248802e802f032c65f84950922005c3c08cbb005f02dc1e24017805e32c43a38cbb019632fc01f80170742039c0088497092a031c1e98cc30bc602dc137827307320c242588c9d198e09fc0c581cd0a2e32aa065c03f002e0e8400883c9196e32ec58c87430e76031c6618065198e13ac5438c60818f0aec87a402f807e005c1d080110166331c0178cbf00ca0f246618cb7197602ee15d84e517862c62017c2f70045005e0178cbf092a124465d83b9007e005c66180b989ca0aec031cc0704e5005e0178cbf19760ee411e80630596005a031ccbb005e32fc1dc80e7092a318415e914517a100be01783bd197500be0178c60809f018c2be402f802212542488cbb057a0ea465b84130bc61e0439d8a8709d6485c66340179956012c6304015892e125457a4011802e00445c58014802f005c0088035009e4244017403180862742017c011002e00d400a8031017200bc00a80c71ba100c6017801519d200c46784017802200545c58011191200bc00a8017007e00c464840178176005a063c0311bb102ee8488c64802f005c630403189de00c2056c3090045013e00a84ef002e00bc6638cbf00630c241058b20804b31946788cdb010e0be416e4011815a004400a8025190a00d40638ce50176013c20b80311b7a1cd421286a72176021c18e8d76809f0a9c15f8d77009e3752063cc85006a00bc6ec801502ca36f41d780b315de364a04ec035007e3192024c29f057a0a8c6468c75063a145c0ba8048809f0c741778175001d009600a802f004a324404e801509de0eec05a802518ea02b40088c7915de0c7402784c9037100961dd8024816b125c24a84910546104c3be87810d4e1cec05a40bb805e00546ec8ce51b2600fc1e380b281730f1c012c4950922009205bc2bd18c102ce019874f1d4902b600b8cbb002e005424a849107763184012c99b057a301a008c015002202b40128266815b0efc0b04025802e08f400880ad002a00940b28204804b0e9c0b04011815a00540178233002e08f401282430046004410282f9041e10940999231048a13440f18bd704ce0d54022c04504c900460208493171e2ab43b88011041e2bbc1334025815a) (ReplayFast.packedGroup 6 0x104001800f001a0ed48478dc0801b1254248800c801f125424883a5001d005624a8491016e34241d28c69006a0af4007c413092612543be87810eda1cec1c284b504e5001615d84950922001464083a5016e31a4006cc070731001615d84e5092a124401a8063000600441d283b5003e3702000c011092a001400780011b7a32046e2803106ca33840e290a51a1100060078277010a0054353873500060044000816104c6099401887d504ce0ed406c837b04c1000600885e3001e09dc0428039008a00ec2219217001a00c401b80011bb1003601c80450022178c01d9217001e33b4272800c807702740078277010a0054353873500761394139805b008e339201dc00f0075011604e800f04ee021400a86a70e6a00441d083c904e6139401dcdd519da32340658de08073036400883cd0b6e000a018c497092a124415183bd0826029c05a400f801e00c40328232806300c400780391922021c35387350e8a1d4c6ec8003251200ec6cf82e31a9e0b6429f80431a3233c42798a86807709dc001801113a20d4402180cd19e100e60018301035500c6007800500ca3722012c00319b60264674400f8062009427580ad0742003c00280110072027413987350d4e021c64083c9191100e600883cf079a3702018c00f000a00440b0820504ca13ac00085e3010e083c353873521862a1c1848267178a0982012c57300460be418484eb000a00940018c811912026463c4025810e1a9c39a8005000600946de8d8f1b822a1c5778ce0804b021c3538735000600dc543800d1b2e00c4674400d801e000c0088099004a055c00640378006374404c8d928053000c97f8010801f0a9c1518c848017004427f80368003125c24a84eb05f200cc16e874105021cd40004005892e124c24a800f074a0a8c0148387070a00140054029892e12543b787430e0a1cec13f828109621502007c0030022003c1d883ab19ca005e00f8dd0801f003c39a86a70071003e249849500760e1c1c28005096a09cc1538c84800700a40018049001e005c67283b1163200ee3b787050073021c6424017801e000c02480170076125c2498495074a0a8c01c8387070a002e00584b504b20a0201cc00300920a8c00783a5002e00ec24b84950ede1d0c382873b25a609fa007c003009200440228039009e01840148ce11b7a0ef40258c808007011401c804f000600a418e817506c6003c173806d0a1d012600880450072013c0308029002e00ec66b8d77009235cc1de80bb1afd0186212838105c101260148cd7077a012401c80450006005c00884f700c20d9c1b683151b060ea418680711ae50186001804f002e124c0308bd32152034a030c003009e00e4008849508de11c421288cd01a22f42024c039008a013c15d8048809f444c00140478786374201cc029008e013c01c805b877a0ed46744039802e011c030803916261d0439a804f005200ec13782bd0186319201cc04f008e01840148017092612446cb8cdb007204ec236878d0e761ccc15e80c2808f011c027cd930116005a023c0170116005c02380691b3d011e02280030072011c238846f092e15b4027806b178d013e001804708e201141b5858e808f011400b801100460bec1868d9f0ce6013c0239258809f005c027802305f60c346cf804500060044339856d08fa019402d80d2809f013c00b803b1b2602cc0578dd909ca01946ea404f8006005c0088493009e00e417d807d147100e6014803919b5013e1d08011027219dc24540038046013c0018095002d016e15d8d9a809f000c248894b002e12440018a3b01261652026c0910045000e01484930922000c026809f05223022026c0030022124c24884fb0cea1644041856322de02f2001c4930922000c60484910926005c4ef809316d9000e0088003008a11dc3d180478ce6076a001c0470006013c23b80230052011400b849105f60c346cf8cf1063a10946c18313009a2f52027c045002e124c2488c0917c60bec1868d9f063a360c026c2a31bb1000e00880030cee1dac2488493092a311c008848307924a7a001c047008a0da4001805b0045000e23c8477008e01141b4829f0886124418e842518aa00a400885f300061a243428681092233c46c18313009e30ec61f85c10f7e1972023c04506e2036c00b4039877a364a014c017002200a405280bf00720bec18680611b3e19cc0444039802200e42f180bf073602a40528029008a125c2488bf5008e01348ac816f0102178c1cd86930dd502060b8849709222fd419b83ed086901360528491017e2ff407380110be61a140b481630d02305406380110072178c05f839b01b2029424b849117ea23cc054812d0099011e00880390bc602fc1cd80d9014a125c2488bf511e602a42148047091a01363b980fd0161011e05480a5092200a400b88ff011e2d2201cc0bf0152029401480e7002e0044248804d17fa033c04086730cd211040b7849111e6125c5fa83f518260a4c143812f1782011c01c408181ce00a405280a9092202fc5fe80cf092e2fd40268045254e12343278080819f124400885f30d0a05a40b186812576093460a80c78e2e28ea05fc0a9014a00a4008849509220f3c1e68061087210ec346816f23b63012054c0a500520044249849101520f3c05ec061181102a605e80a8805f1d0c01740bd8926))) (q (q (ReplayFast.packedGroup 5 0x544f18255011a260c0be8b7904ae2dec34c8b090bee414c3f4911306722d5c22180a1004602ac048812116de276c329813516c2183c0bc80ed1d4e06ec11a4015800e004400489831e362de45848255011a095c5bd8147094a04742028b6116d2451408080fb022215a2008c009000e0044046825b16f22cac5bd8b0900a22c72008c009000e3c6c8e78b2b1306047c00a8b730d42005c1a68011080a2da4011809122c604fa00bd1b9207a118200ac007130605f4595813909aa097458e84ab004617940054011800e260c0be91cf16e60d3435084a90f2a1c7c3e991cf000e135458e81d9037a47ea007c011207a003c23040118022096c0ae400f835a095c0079153002306bc04b8194801f15bc03f824f02f10036003819a801700240038238800b07040e38f70800300043d040038a32024404640018002003c002800302c2002c6ec802305f2364c2bc82ee80170194000c005000235dc0028161001a00a400280030022375468680151b7a002c672801b0756005a00dc003000a36f40058ce500860afc08a827b05e607940c68d2a802b00140018011002a3394021925301b20f340b2902f021e052401381e513a2035a00ac2bf000a004400d83a10786374401b80151aa2376200dc005071208ac8288d5c801f00140008d76801b0014642400b87622c6c3ea400580060044007800500164bfc68a400b8006004497f80110016145c27b8005001a090a002c00b001e00146468517002213dc132800d85961532002c005077a0af4006400f800a0ef401f8495092202e2005c00118ea00040c88005077a00fc001849509220af4006841319fe1df43c087410e7609cc2758d830036002c69e82e31ad500160018011000a178c00783cd0736007400f8003008600441e6802701b200b4015401f80e601d43b9401d803a000c008802701b234fc021800100e602c4015805700aa0ed48438d7a803b000c02180a300220f342f187730735003e13380050006004463282bd001e007424c8cf1003e110c1e480150049007e0018267001e007424c8cf106ce001402d8ce9061201c200ec00f003a0084678401d8002335c3b58267000a125c248801d0812015c1c783b5004a0be45fa401d8002335c133849509220c741438cdb05f23012007cc65057a4514007401588421d3c019400f84ce125c24a849117ba2f244d8836b17be085c59a4005800a338404e8c65057a003a002c005002a0a7c15e8c81191a000c008801d00f201dc63c8c6f05c61c043aa802f18e100760008c750a2e009c00180430022007427b801f2419007684a8059003a010c0a4836e803f13141134015802a) (ReplayFast.packedGroup 4 0x2400380050b5e473c30d8a5e800b001c00482190b5e473c4b78005130e002c0468971000e014412a89728017001c0048219000a261c4b785af239e000c4c085351e3605fc252846304061014060800d12fa4514073810101f6050408881190ee500160038009043225bc2d791cf0006260429a8f1b028e096c12b808d040600341618005080a25f40879145020203ec088801904021dcc81e807b0a2604da002c0090b5e473c29a8003000e08644c0825b011a080c006825712e625c410f87eb1fc625fc02e823b0661000e0028009000608642d78007239e14d482987e9222625bc4b8833912f2110c011861b0b2e1c244c3825708e225cc04d897e800b002400182190b5e051c003854f007a004c8e7897512e2046c81e800f12f20d14002897d0536157c10a9113228a2f5c21483a2800b186c2038109059209e40024003800e002c53a800914e61a7c029894f14ba02342fb801113b629b4011800300dd0046003800b14ea29cc52e8053011a002453480ed08ce030406481048017001c539825b04ae02340118a6114ba12ac4a7800314be019c0054009800e00440048a708023001c008800916f22c2412a808d04ae2dec58e861b130605f400a854f007a2cec009830f00be003c3ec8b570d9602ac1a3804d0189005600380110012)) (q (ReplayFast.packedGroup 2 0x157c289841f0ae900060028007000229840058005000e253c0018a6f030200242d791cf09aa0d842938a5e8017095c53a40018012001c002894f000629bc2d791cf0d3e000431e8a7504b6023408f82fd00450006005825f0012001c002894f000629bc56e87910b5e0d848e7869f000216cc2da837c8017) (ReplayFast.packedGroup 1 0x485af028e001c0018f1b239e00145378001080a102c5358a69021e4514884810101f600641008111207a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28884 : (runProg 6 (evenMask 217) (s28884,get4 s28884 0) p28884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h68 h72 h76 h86 h88 h90 h96 h98 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s28884 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3996 u72 72) u90 90),(R Z7790 u108 108),(R u1 Z3 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5072 u84 84),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2245,(R Z5801 u102 102),Z2245,Z2245⟩,⟨Z2986,(R Z6718 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z238 65),(R Z4300 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1787 u33 33),(R Z5214 u84 84),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2393,(R Z6007 u68 68),Z2393,Z2393⟩,⟨(R u63 Z3235 63),Z6884,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4620 u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1934,(R (R Z5332 u86 86) u90 90),Z1934,Z1934⟩,⟨(R Z2593 u98 98),Z6200,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3506,Z7044,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4795 u72 72) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2095,(R Z5477 u102 102),Z2095,Z2095⟩,⟨Z2776,Z6592,Z2776,Z2776⟩,⟨Z3729,Z7276,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4044 u72 72) u124 124),Z7842,(R u65 Z28 65)⟩,⟨Z1260,(R Z5105 u90 90),Z1260,Z1260⟩,⟨Z2318,Z5824,Z2318,Z2318⟩,⟨(R u127 Z3061 127),(R Z6751 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z4388 u90 90) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u34 Z1819 34),(R Z5251 u84 84),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2454,Z6040,Z2454,Z2454⟩,⟨(R u63 Z3270 63),Z6919,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4678,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2007,(R (R Z5351 u86 86) u91 91),Z2007,Z2007⟩,⟨(R u113 Z2635 113),Z6236,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3577,Z7104,Z3577,Z3577⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4812 u72 72),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2136,(R Z5567 u90 90),Z2136,Z2136⟩,⟨(R u127 Z2840 127),Z6624,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3767,Z7330,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4180,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1447,(R Z5164 u102 102),Z1447,Z1447⟩,⟨Z2347,(R Z5850 u124 124),Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R Z6777 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u24 Z370 24),Z4490,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1835,(R Z5294 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2526 113),Z6088,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,Z6970,Z3378,Z3378⟩⟩,⟨⟨(R Z694 u30 30),(R Z4732 u124 124),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2034,(R (R Z5382 u86 86) u102 102),Z2034,Z2034⟩,⟨Z2673,Z6320,Z2673,Z2673⟩,⟨Z3642,Z7179,Z3642,Z3642⟩⟩,⟨⟨(R u24 Z982 24),(R (R Z4873 u72 72) u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u34 Z2153 34),(R Z5757 u102 102),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2880,Z6659,Z2880,Z2880⟩,⟨Z3829,Z7472,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4240 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5196 u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2363,(R Z5955 u68 68),Z2363,Z2363⟩,⟨(R Z3200 u30 30),(R Z6855 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4592 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1896 u33 33),(R (R Z5314 u86 86) u91 91),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2542 49),Z6147,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,Z7020,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4778 u72 72) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2050,(R Z5400 u86 86),Z2050,Z2050⟩,⟨(R u113 Z2731 113),Z6436,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3686,Z7221,Z3686,Z3686⟩⟩,⟨⟨Z1082,(R Z4895 u72 72),Z1082,Z1082⟩,⟨Z2192,(R Z5777 u124 124),Z2192,Z2192⟩,⟨(R u113 Z2943 113),Z6691,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3874,(R Z7623 u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4014 u72 72) u102 102),Z7801,(R u1 Z8 1)⟩,⟨(R u24 Z1185 24),(R Z5076 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2253,(R Z5807 u102 102),Z2253,Z2253⟩,⟨Z3008,(R (R Z6726 u68 68) u108 108),Z3008,Z3008⟩⟩,⟨⟨Z249,(R (R Z4308 u86 86) u124 124),Z249,Z249⟩,⟨Z1797,(R Z5219 u84 84),Z1797,Z1797⟩,⟨(R Z2398 u102 102),(R Z6015 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3244 63),Z6899,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4634,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u34 Z1941 34),(R (R Z5337 u86 86) u90 90),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u49 Z2597 49),Z6211,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,Z7051,Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4799 u72 72) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2107 u33 33),(R (R Z5542 u90 90) u102 102),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2800 u102 102),Z6600,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3741,(R Z7283 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4136 u90 90),Z7851,(R u65 Z32 65)⟩,⟨(R Z1286 u90 90),(R Z5129 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2328,(R Z5833 u124 124),Z2328,Z2328⟩,⟨Z3085,(R Z6760 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z308 15),(R Z4412 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1823,(R Z5274 u84 84),Z1823,Z1823⟩,⟨Z2479,Z6065,Z2479,Z2479⟩,⟨Z3320,Z6933,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),(R Z4685 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2016,(R Z5359 u86 86),Z2016,Z2016⟩,⟨Z2654,Z6272,Z2654,Z2654⟩,⟨Z3591,Z7144,Z3591,Z3591⟩⟩,⟨⟨Z922,(R (R (R Z4824 u72 72) u90 90) u124 124),Z922,Z922⟩,⟨Z2140,(R Z5573 u90 90),Z2140,Z2140⟩,⟨(R u127 Z2849 127),Z6632,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3793,Z7380,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4190 u84 84) u86 86),Z88,Z88⟩,⟨(R u94 Z1479 94),Z5173,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2351,Z5857,Z2351,Z2351⟩,⟨(R u127 Z3154 127),(R Z6791 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4556 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1843,(R Z5299 u84 84),Z1843,Z1843⟩,⟨(R u113 Z2530 113),Z6096,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7006,Z3395,Z3395⟩⟩,⟨⟨Z702,(R Z4758 u72 72),Z702,Z702⟩,⟨Z2038,(R (R Z5386 u86 86) u102 102),Z2038,Z2038⟩,⟨(R (R Z2695 u84 84) u124 124),Z6335,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3649,Z7185,Z3649,Z3649⟩⟩,⟨⟨Z1025,(R Z4880 u72 72),Z1025,Z1025⟩,⟨Z2168,Z5762,Z2168,Z2168⟩,⟨Z2897,Z6667,Z2897,Z2897⟩,⟨Z3847,Z7486,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4252 u84 84),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5201 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2368,(R Z5963 u68 68),Z2368,Z2368⟩,⟨Z3209,(R Z6866 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z465,(R Z4597 u102 102),Z465,Z465⟩,⟨Z1917,(R Z5319 u86 86),Z1917,Z1917⟩,⟨(R u49 Z2546 49),Z6155,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R Z7027 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4782 u72 72) u84 84) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2062,(R Z5405 u86 86),Z2062,Z2062⟩,⟨(R u113 Z2739 113),Z6448,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3691,Z7226,Z3691,Z3691⟩⟩,⟨⟨(R u24 Z1089 24),(R (R Z4901 u72 72) u124 124),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2212,(R Z5784 u124 124),Z2212,Z2212⟩,⟨(R u113 Z2953 113),Z6699,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3879,Z7631,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4022 u72 72),Z7812,(R u65 Z19 65)⟩,⟨(R u24 Z1192 24),(R Z5082 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2263,(R Z5811 u102 102),Z2263,Z2263⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6731 u68 68),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z262,Z4322,Z262,Z262⟩,⟨Z1808,(R (R (R Z5226 u84 84) u90 90) u102 102),Z1808,Z1808⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6023 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z6904,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4652,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1977,(R (R Z5342 u86 86) u91 91),Z1977,Z1977⟩,⟨(R u49 Z2610 49),Z6219,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3551,Z7067,Z3551,Z3551⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4804 u72 72) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2112,(R Z5547 u90 90),Z2112,Z2112⟩,⟨(R (R Z2804 u86 86) u102 102),Z6608,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3758,Z7289,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4158,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1308,Z5154,Z1308,Z1308⟩,⟨Z2338,Z5839,Z2338,Z2338⟩,⟨(R Z3095 u28 28),(R Z6764 u68 68),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4442 u91 91),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1827,(R (R Z5280 u84 84) u102 102),Z1827,Z1827⟩,⟨(R u49 Z2509 49),Z6071,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z6944,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),Z4696,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2025,(R Z5374 u86 86),Z2025,Z2025⟩,⟨Z2658,Z6284,Z2658,Z2658⟩,⟨Z3613,(R Z7158 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z966 u84 84),(R Z4862 u72 72),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u34 Z2145 34),(R Z5643 u91 91),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2860,Z6640,Z2860,Z2860⟩,⟨Z3799,Z7395,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z113,(R (R Z4204 u84 84) u91 91),Z113,Z113⟩,⟨(R u94 Z1483 94),Z5178,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2355,(R Z5864 u124 124),Z2355,Z2355⟩,⟨(R u127 Z3165 127),(R Z6814 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4568,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5306 u84 84),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2534 113),Z6108,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,(R Z7011 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z706,(R (R Z4769 u72 72) u84 84),Z706,Z706⟩,⟨Z2042,(R Z5391 u86 86),Z2042,Z2042⟩,⟨(R (R Z2699 u84 84) u124 124),Z6344,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3663,Z7193,Z3663,Z3663⟩⟩,⟨⟨(R Z1070 u86 86),(R Z4886 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5768,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6675 u108 108),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,⟨Z3859,(R Z7600 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4278 u86 86) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5205 u84 84) u86 86),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2377,(R Z5979 u68 68),Z2377,Z2377⟩,⟨(R u94 Z3213 94),(R (R Z6874 u68 68) u108 108),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4604 u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1922 u102 102),(R Z5323 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2550 49),Z6163,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z7031,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4786 u72 72) u86 86) u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R Z5410 u86 86) u124 124),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z2750,Z6576,Z2750,Z2750⟩,⟨Z3701,Z7262,Z3701,Z3701⟩⟩,⟨⟨(R u24 Z1130 24),(R Z5058 u84 84),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2235,(R Z5790 u102 102),Z2235,Z2235⟩,⟨Z2961,Z6707,Z2961,Z2961⟩,⟨Z3883,(R Z7771 u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4034 u72 72),(R Z7833 u108 108),(R u65 Z23 65)⟩,⟨(R u24 Z1201 24),(R (R Z5086 u86 86) u124 124),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2295,(R (R Z5816 u102 102) u124 124),Z2295,Z2295⟩,⟨(R u63 Z3024 63),(R Z6745 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z272,Z4348,Z272,Z272⟩,⟨Z1814,(R (R Z5231 u84 84) u90 90),Z1814,Z1814⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6031,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z6913,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,Z4664,Z618,Z618⟩,⟨Z2001,(R (R Z5347 u86 86) u91 91),Z2001,Z2001⟩,⟨(R u113 Z2624 113),Z6227,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3566,Z7098,Z3566,Z3566⟩⟩,⟨⟨Z887,(R Z4808 u72 72),Z887,Z887⟩,⟨Z2131,(R (R Z5555 u90 90) u102 102),Z2131,Z2131⟩,⟨(R u63 Z2815 63),Z6616,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3762,Z7304,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4166,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5160 u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2342,(R Z5845 u124 124),Z2342,Z2342⟩,⟨(R u63 Z3126 63),(R Z6772 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z349 u72 72),Z4476,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u34 Z1831 34),(R (R Z5284 u84 84) u102 102),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2515 49),Z6080,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R Z6966 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z671,Z4712,Z671,Z671⟩,⟨Z2030,(R Z5378 u86 86),Z2030,Z2030⟩,⟨Z2667,Z6292,Z2667,Z2667⟩,⟨Z3635,Z7171,Z3635,Z3635⟩⟩,⟨⟨Z974,(R (R Z4868 u72 72) u102 102),Z974,Z974⟩,⟨Z2149,(R Z5700 u124 124),Z2149,Z2149⟩,⟨Z2871,Z6648,Z2871,Z2871⟩,⟨Z3816,Z7422,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4220 u84 84) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1536 94),Z5189,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2359,Z5886,Z2359,Z2359⟩,⟨Z3182,(R Z6849 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z441 65),Z4580,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1885,(R (R Z5310 u84 84) u124 124),Z1885,Z1885⟩,⟨(R u113 Z2538 113),Z6136,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,Z7016,Z3451,Z3451⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4774 u72 72) u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2046,(R (R Z5395 u86 86) u124 124),Z2046,Z2046⟩,⟨(R u49 Z2707 49),Z6420,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3680,Z7200,Z3680,Z3680⟩⟩,⟨⟨Z1075,(R Z4890 u72 72),Z1075,Z1075⟩,⟨(R Z2187 u98 98),Z5773,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u49 Z2921 49),(R Z6683 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3863,Z7608,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4292 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1770,(R (R Z5209 u84 84) u91 91),Z1770,Z1770⟩,⟨Z2384,(R Z5999 u68 68),Z2384,Z2384⟩,⟨(R u94 Z3223 94),(R Z6880 u68 68),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4610 u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u34 Z1930 34),(R (R (R Z5327 u86 86) u90 90) u91 91),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2571 113),Z6172,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3496,Z7035,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4791 u72 72) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5415 u86 86) u124 124),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2769,(R Z6584 u108 108),Z2769,Z2769⟩,⟨Z3719,Z7270,Z3719,Z3719⟩⟩,⟨⟨Z1171,(R Z5068 u84 84),Z1171,Z1171⟩,⟨(R Z2240 u108 108),(R Z5796 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2980,(R Z6713 u68 68),Z2980,Z2980⟩,⟨(R (R Z3982 u72 72) u84 84),Z7779,(R (R Z3982 u72 72) u84 84),(R (R Z3982 u72 72) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4000 u72 72) u91 91),Z7795,(R u1 Z4 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5073 u86 86),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2247,(R Z5802 u102 102),Z2247,Z2247⟩,⟨Z2989,(R Z6722 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z239 65),(R Z4302 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1788 u33 33),(R Z5215 u84 84),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2395 u102 102),(R Z6008 u68 68),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3237 63),Z6893,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4622,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u34 Z1935 34),(R (R Z5333 u86 86) u90 90),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2594,Z6203,Z2594,Z2594⟩,⟨Z3517,Z7045,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4796 u72 72) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2096,(R Z5492 u124 124),Z2096,Z2096⟩,⟨Z2778,Z6595,Z2778,Z2778⟩,⟨Z3733,Z7277,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4048 u72 72),(R Z7845 u108 108),(R u65 Z29 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5106 u90 90) u102 102),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2319,(R Z5826 u124 124),Z2319,Z2319⟩,⟨(R (R Z3068 u91 91) u124 124),(R Z6755 u68 68),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4396 u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u34 Z1820 34),(R Z5255 u84 84),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2475,Z6043,Z2475,Z2475⟩,⟨(R u63 Z3272 63),Z6929,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4680,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2009,(R Z5353 u86 86),Z2009,Z2009⟩,⟨(R u113 Z2636 113),Z6244,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,Z7105,Z3578,Z3578⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4816 u72 72) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2137,(R Z5568 u90 90),Z2137,Z2137⟩,⟨(R u127 Z2841 127),Z6627,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3769,Z7331,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4184 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1469 u30 30),Z5166,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,Z5851,Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z6778 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4492,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1836,(R Z5295 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2527 113),Z6091,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,Z7001,Z3380,Z3380⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4751 u72 72) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2035,(R (R Z5383 u86 86) u102 102),Z2035,Z2035⟩,⟨Z2679,Z6323,Z2679,Z2679⟩,⟨Z3644,Z7181,Z3644,Z3644⟩⟩,⟨⟨(R u24 Z983 24),(R Z4877 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u34 Z2154 34),(R Z5758 u102 102),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2886,Z6660,Z2886,Z2886⟩,⟨Z3830,Z7473,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4242 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5198 u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2364,(R Z5956 u68 68),Z2364,Z2364⟩,⟨(R Z3201 u30 30),(R (R Z6858 u68 68) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4593 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1897 u33 33),(R Z5315 u86 86),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2543 49),Z6148,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R Z7022 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4779 u72 72) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2051,(R (R Z5401 u86 86) u124 124),Z2051,Z2051⟩,⟨(R u113 Z2732 113),Z6440,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3688,(R Z7222 u108 108),Z3688,Z3688⟩⟩,⟨⟨Z1083,(R Z4898 u72 72),Z1083,Z1083⟩,⟨Z2193,Z5779,Z2193,Z2193⟩,⟨(R u113 Z2946 113),Z6692,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3875,(R Z7624 u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4016 u72 72) u102 102),Z7806,(R u1 Z9 1)⟩,⟨(R u24 Z1186 24),(R Z5078 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2254,(R Z5808 u102 102),Z2254,Z2254⟩,⟨(R Z3012 u124 124),(R Z6728 u68 68),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z256,(R Z4312 u86 86),Z256,Z256⟩,⟨Z1798,(R (R Z5220 u84 84) u124 124),Z1798,Z1798⟩,⟨(R Z2399 u102 102),(R Z6016 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3247 63),Z6900,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4636,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u34 Z1942 34),(R (R (R Z5338 u86 86) u90 90) u124 124),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u49 Z2598 49),Z6212,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7052,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4800 u72 72) u91 91),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2108 u33 33),(R Z5544 u90 90),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z2801 u86 86),Z6603,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3745,(R Z7284 u108 108),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4152,Z7852,(R u65 Z34 65)⟩,⟨Z1296,(R Z5148 u102 102),Z1296,Z1296⟩,⟨Z2329,Z5834,Z2329,Z2329⟩,⟨Z3092,(R Z6761 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z309 15),(R Z4420 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1824,(R (R Z5275 u84 84) u124 124),Z1824,Z1824⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6067,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3324,Z6939,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z646 79),(R Z4688 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2019,(R Z5360 u86 86),Z2019,Z2019⟩,⟨Z2655,(R Z6275 u108 108),Z2655,Z2655⟩,⟨Z3593,Z7150,Z3593,Z3593⟩⟩,⟨⟨Z940,(R (R Z4825 u72 72) u90 90),Z940,Z940⟩,⟨(R u34 Z2141 34),(R Z5577 u90 90),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z2850 127),(R Z6635 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3794,Z7382,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4192 u84 84) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1480 94),Z5174,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2352,(R Z5858 u124 124),Z2352,Z2352⟩,⟨(R u127 Z3162 127),(R Z6809 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4560,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1850,(R Z5300 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2531 113),Z6099,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z7007,Z3397,Z3397⟩⟩,⟨⟨(R u94 Z703 94),(R Z4764 u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2039,(R (R Z5387 u86 86) u102 102),Z2039,Z2039⟩,⟨(R Z2696 u84 84),Z6336,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3651,Z7186,Z3651,Z3651⟩⟩,⟨⟨Z1046,(R (R Z4881 u72 72) u124 124),Z1046,Z1046⟩,⟨Z2169,Z5763,Z2169,Z2169⟩,⟨(R Z2906 u128 128),Z6668,(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z3848,Z7488,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z194,(R Z4254 u86 86),Z194,Z194⟩,⟨(R u34 Z1723 34),(R (R Z5202 u84 84) u86 86),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2369,(R Z5964 u68 68),Z2369,Z2369⟩,⟨(R u94 Z3210 94),(R Z6867 u68 68),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z476,(R Z4598 u102 102),Z476,Z476⟩,⟨(R Z1918 u102 102),(R Z5320 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6156,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3465,(R Z7028 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4783 u72 72) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2064,(R (R Z5406 u86 86) u124 124),Z2064,Z2064⟩,⟨(R u113 Z2743 113),Z6571,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3694,Z7257,Z3694,Z3694⟩⟩,⟨⟨(R u24 Z1092 24),(R Z4902 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2214,(R Z5786 u124 124),Z2214,Z2214⟩,⟨(R u113 Z2955 113),Z6700,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3880,Z7632,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4024 u72 72),Z7813,(R u65 Z20 65)⟩,⟨(R u24 Z1194 24),(R Z5083 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2264 u12 12),(R (R Z5812 u102 102) u124 124),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3016 u90 90),(R Z6732 u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z263,Z4332,Z263,Z263⟩,⟨Z1809,(R (R Z5228 u84 84) u90 90),Z1809,Z1809⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6024 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6909,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4656,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1978,(R (R (R Z5343 u86 86) u91 91) u102 102),Z1978,Z1978⟩,⟨(R u113 Z2621 113),Z6220,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3553,Z7069,Z3553,Z3553⟩⟩,⟨⟨Z864,(R Z4805 u72 72),Z864,Z864⟩,⟨Z2115,(R Z5550 u90 90),Z2115,Z2115⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6611 u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3759,Z7290,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5157 u102 102),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2339,(R Z5841 u124 124),Z2339,Z2339⟩,⟨(R Z3096 u28 28),(R Z6766 u68 68),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4448 u91 91),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1828,(R (R Z5281 u84 84) u102 102),Z1828,Z1828⟩,⟨(R u49 Z2510 49),Z6072,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3345,Z6945,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z659 79),Z4700,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2027,(R Z5375 u86 86),Z2027,Z2027⟩,⟨Z2664,Z6287,Z2664,Z2664⟩,⟨Z3620,Z7162,Z3620,Z3620⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z4863 u72 72),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2146,(R Z5675 u102 102),Z2146,Z2146⟩,⟨(R u24 Z2863 24),Z6643,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3800,Z7396,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4208 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1499 u95 95),Z5179,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2356,Z5865,Z2356,Z2356⟩,⟨(R u127 Z3166 127),(R Z6815 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4572,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R Z5307 u84 84),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2535 113),Z6112,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7012,Z3417,Z3417⟩⟩,⟨⟨(R u94 Z707 94),(R (R (R Z4770 u72 72) u84 84) u90 90),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2043,(R Z5392 u86 86),Z2043,Z2043⟩,⟨Z2700,Z6347,Z2700,Z2700⟩,⟨Z3665,Z7195,Z3665,Z3665⟩⟩,⟨⟨(R Z1071 u86 86),(R (R Z4887 u72 72) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2184 u98 98) u108 108),Z5769,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z6676 u108 108),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,⟨Z3860,Z7601,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4280 u86 86) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R (R Z5206 u84 84) u86 86) u124 124),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2378,(R Z5980 u68 68),Z2378,Z2378⟩,⟨Z3220,(R (R Z6875 u68 68) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R Z483 u12 12),(R Z4606 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1923,(R Z5324 u86 86),Z1923,Z1923⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6164,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3491,Z7032,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4787 u72 72) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5412 u86 86),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2753,Z6579,Z2753,Z2753⟩,⟨Z3703,Z7263,Z3703,Z3703⟩⟩,⟨⟨Z1155,(R (R Z5059 u84 84) u90 90),Z1155,Z1155⟩,⟨(R Z2236 u108 108),(R Z5791 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2965,Z6708,Z2965,Z2965⟩,⟨Z3885,Z7773,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4036 u72 72),(R Z7835 u108 108),(R u65 Z24 65)⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z5087 u86 86),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2300,Z5817,Z2300,Z2300⟩,⟨(R u63 Z3025 63),(R Z6747 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4352,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1815,(R (R Z5232 u84 84) u90 90),Z1815,Z1815⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6032,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z6914,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4668 u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2002,(R (R Z5348 u86 86) u91 91),Z2002,Z2002⟩,⟨(R u113 Z2632 113),Z6228,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,Z7100,Z3572,Z3572⟩⟩,⟨⟨Z888,(R Z4809 u72 72),Z888,Z888⟩,⟨Z2133,(R (R Z5558 u90 90) u102 102),Z2133,Z2133⟩,⟨(R u63 Z2826 63),Z6619,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3763,Z7323,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4168,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1363 u28 28),(R Z5161 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2343,Z5847,Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R (R Z6774 u68 68) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4478 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u34 Z1832 34),(R Z5289 u84 84),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2518 49),(R Z6083 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,Z6967,Z3359,Z3359⟩⟩,⟨⟨Z689,(R Z4716 u124 124),Z689,Z689⟩,⟨Z2031,(R Z5379 u86 86),Z2031,Z2031⟩,⟨Z2668,Z6300,Z2668,Z2668⟩,⟨Z3637,Z7172,Z3637,Z3637⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4870 u72 72) u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u34 Z2150 34),(R Z5753 u102 102),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u24 Z2872 24),Z6651,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3817,Z7459,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4224 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R Z5193 u84 84) u86 86),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2360,Z5902,Z2360,Z2360⟩,⟨Z3194,(R (R Z6851 u68 68) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),(R Z4584 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1892 u33 33),(R Z5311 u84 84),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2539 113),Z6139,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3452,(R Z7017 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u94 Z717 94),(R (R (R Z4775 u72 72) u84 84) u102 102),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2047,(R Z5397 u86 86),Z2047,Z2047⟩,⟨(R u49 Z2717 49),Z6428,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3682,Z7201,Z3682,Z3682⟩⟩,⟨⟨(R u24 Z1077 24),(R Z4891 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5774,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u49 Z2932 49),(R Z6684 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3866,Z7611,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4294 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1771,(R Z5210 u84 84),Z1771,Z1771⟩,⟨Z2386,(R Z6000 u68 68),Z2386,Z2386⟩,⟨(R Z3224 u128 128),(R Z6881 u68 68),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4612 u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u34 Z1931 34),(R (R Z5328 u86 86) u90 90),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2572 113),Z6176,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3498,Z7036,Z3498,Z3498⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4792 u72 72) u86 86),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2083,(R Z5416 u86 86),Z2083,Z2083⟩,⟨Z2773,Z6587,Z2773,Z2773⟩,⟨Z3722,Z7271,Z3722,Z3722⟩⟩,⟨⟨Z1174,(R Z5069 u84 84),Z1174,Z1174⟩,⟨Z2241,(R Z5797 u102 102),Z2241,Z2241⟩,⟨Z2981,(R Z6714 u68 68),Z2981,Z2981⟩,⟨(R (R Z3984 u72 72) u84 84),(R Z7782 u108 108),(R (R Z3984 u72 72) u84 84),(R (R Z3984 u72 72) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4004 u72 72),Z7796,(R u1 Z5 1)⟩,⟨(R Z1181 u95 95),(R (R Z5074 u86 86) u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2248,(R Z5803 u102 102),Z2248,Z2248⟩,⟨Z2990,(R Z6723 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z244,(R Z4304 u86 86),Z244,Z244⟩,⟨(R Z1789 u33 33),(R Z5216 u84 84),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2396 u102 102),(R (R Z6011 u68 68) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3239 63),Z6895,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z512,Z4624,Z512,Z512⟩,⟨(R u34 Z1936 34),(R (R Z5335 u86 86) u90 90),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u49 Z2595 49),Z6204,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3519,(R Z7048 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4797 u72 72) u86 86) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2104 u33 33),Z5499,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2781,Z6596,Z2781,Z2781⟩,⟨Z3735,(R Z7278 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4124 u84 84),(R Z7847 u108 108),(R u65 Z30 65)⟩,⟨(R (R Z1283 u90 90) u91 91),(R Z5109 u90 90),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨Z2326,Z5828,Z2326,Z2326⟩,⟨Z3082,(R Z6757 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4400 u90 90),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u34 Z1821 34),(R Z5271 u84 84),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2477,Z6044,Z2477,Z2477⟩,⟨Z3317,Z6930,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z632 15),Z4682,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z2010,(R (R Z5354 u86 86) u102 102),Z2010,Z2010⟩,⟨Z2647,Z6260,Z2647,Z2647⟩,⟨Z3579,Z7106,Z3579,Z3579⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4819 u72 72) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u34 Z2138 34),(R Z5569 u90 90),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u127 Z2846 127),Z6628,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3773,Z7371,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4188,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1470 u30 30),Z5167,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2349,(R Z5852 u124 124),Z2349,Z2349⟩,⟨(R u127 Z3152 127),(R (R Z6788 u68 68) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z375,Z4500,Z375,Z375⟩,⟨Z1837,(R (R Z5296 u84 84) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2528 113),Z6092,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,Z7002,Z3392,Z3392⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4752 u72 72) u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2036,(R (R Z5384 u86 86) u102 102),Z2036,Z2036⟩,⟨Z2685,Z6328,Z2685,Z2685⟩,⟨Z3645,(R Z7183 u108 108),Z3645,Z3645⟩⟩,⟨⟨Z986,(R Z4878 u72 72),Z986,Z986⟩,⟨Z2155,(R (R Z5759 u102 102) u124 124),Z2155,Z2155⟩,⟨Z2888,Z6663,Z2888,Z2888⟩,⟨Z3841,(R Z7481 u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z164,(R Z4244 u84 84),Z164,Z164⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2366,(R Z5959 u68 68),Z2366,Z2366⟩,⟨(R Z3202 u30 30),(R Z6861 u68 68),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z455,(R Z4594 u102 102),Z455,Z455⟩,⟨Z1911,(R Z5317 u86 86),Z1911,Z1911⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6151 u108 108),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3460,Z7025,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4780 u72 72) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2052,(R Z5402 u86 86),Z2052,Z2052⟩,⟨(R u113 Z2733 113),Z6443,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3689,Z7224,Z3689,Z3689⟩⟩,⟨⟨Z1086,(R (R Z4899 u72 72) u124 124),Z1086,Z1086⟩,⟨Z2199,Z5780,Z2199,Z2199⟩,⟨(R u113 Z2947 113),Z6695,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3876,(R Z7626 u108 108),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4018 u72 72),Z7807,(R u1 Z12 1)⟩,⟨(R u24 Z1188 24),(R (R Z5079 u86 86) u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2256,(R (R Z5809 u102 102) u124 124),Z2256,Z2256⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6729 u68 68),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z258,(R Z4314 u90 90),Z258,Z258⟩,⟨Z1799,(R Z5221 u84 84),Z1799,Z1799⟩,⟨(R Z2400 u102 102),(R Z6019 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3253 127),Z6901,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4638,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u34 Z1943 34),(R (R Z5339 u86 86) u90 90),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u49 Z2606 49),(R Z6215 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3546,Z7055,Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4801 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2109 u33 33),(R Z5545 u90 90),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6604,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3746,(R Z7285 u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z35,(R Z4154 u102 102),Z35,Z35⟩,⟨Z1297,Z5151,Z1297,Z1297⟩,⟨Z2330,(R Z5835 u124 124),Z2330,Z2330⟩,⟨(R Z3093 u28 28),(R Z6762 u68 68),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4434 u91 91) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1825,(R Z5276 u84 84),Z1825,Z1825⟩,⟨(R (R Z2504 u80 80) u128 128),Z6068,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3325,(R Z6941 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),Z4692,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2022,(R (R Z5361 u86 86) u124 124),Z2022,Z2022⟩,⟨Z2656,(R Z6276 u108 108),Z2656,Z2656⟩,⟨Z3595,Z7151,Z3595,Z3595⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z4859 u72 72) u102 102),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2142,(R Z5585 u90 90),Z2142,Z2142⟩,⟨(R u127 Z2852 127),(R Z6636 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3795,(R Z7389 u108 108),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4193 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1481 94),(R Z5176 u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2353,Z5859,Z2353,Z2353⟩,⟨(R u127 Z3163 127),(R Z6812 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4562,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5301 u84 84) u124 124),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u113 Z2532 113),Z6100,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z7009,Z3412,Z3412⟩⟩,⟨⟨Z704,(R Z4765 u72 72),Z704,Z704⟩,⟨Z2040,(R (R (R Z5388 u86 86) u102 102) u124 124),Z2040,Z2040⟩,⟨(R (R Z2697 u84 84) u124 124),Z6340,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3652,Z7187,Z3652,Z3652⟩⟩,⟨⟨Z1048,(R Z4883 u72 72),Z1048,Z1048⟩,⟨Z2172,Z5764,Z2172,Z2172⟩,⟨(R (R Z2907 u88 88) u128 128),Z6671,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨Z3854,Z7597,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4256 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R Z5203 u84 84) u86 86),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨Z2370,(R Z5968 u68 68),Z2370,Z2370⟩,⟨Z3211,(R (R Z6869 u68 68) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z478,(R Z4600 u102 102),Z478,Z478⟩,⟨(R Z1919 u102 102),(R Z5321 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2548 49),Z6159,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R Z7029 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4784 u72 72) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2073,(R Z5408 u86 86),Z2073,Z2073⟩,⟨(R u113 Z2744 113),Z6572,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3697,Z7258,Z3697,Z3697⟩⟩,⟨⟨Z1095,(R (R Z4903 u72 72) u124 124),Z1095,Z1095⟩,⟨Z2229,(R Z5788 u124 124),Z2229,Z2229⟩,⟨(R u113 Z2956 113),Z6703,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3881,Z7769,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u72 72),Z7817,(R u65 Z21 65)⟩,⟨(R u24 Z1195 24),(R Z5084 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2266 u12 12),(R Z5813 u102 102),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6735 u68 68),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z267,(R Z4336 u102 102),Z267,Z267⟩,⟨Z1812,(R (R Z5229 u84 84) u90 90),Z1812,Z1812⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6027 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z6910,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4658,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1984,(R (R Z5344 u86 86) u91 91),Z1984,Z1984⟩,⟨(R u113 Z2622 113),Z6223,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3563,Z7080,Z3563,Z3563⟩⟩,⟨⟨Z875,(R Z4806 u72 72),Z875,Z875⟩,⟨Z2121,(R (R Z5552 u90 90) u102 102),Z2121,Z2121⟩,⟨Z2806,(R Z6612 u108 108),Z2806,Z2806⟩,⟨Z3760,Z7291,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4162,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5158 u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2340,Z5842,Z2340,Z2340⟩,⟨(R Z3097 u28 28),(R Z6770 u68 68),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4456 u91 91),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u34 Z1829 34),(R (R Z5282 u84 84) u102 102),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2511 49),Z6075,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,Z6962,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z660 79),(R Z4704 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2028,(R Z5376 u86 86),Z2028,Z2028⟩,⟨Z2665,Z6288,Z2665,Z2665⟩,⟨Z3632,(R Z7166 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u24 Z971 24),(R Z4864 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u34 Z2147 34),(R Z5676 u102 102),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u24 Z2866 24),Z6644,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3810,Z7397,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4216 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5183,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2357,Z5870,Z2357,Z2357⟩,⟨Z3175,(R Z6816 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),Z4574,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1871,(R (R Z5308 u84 84) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2536 113),Z6120,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z7014,Z3418,Z3418⟩⟩,⟨⟨(R u94 Z714 94),(R (R (R Z4771 u72 72) u84 84) u91 91),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2044,(R Z5393 u86 86),Z2044,Z2044⟩,⟨(R u49 Z2705 49),Z6348,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3666,(R Z7197 u108 108),Z3666,Z3666⟩⟩,⟨⟨(R Z1072 u86 86),(R Z4888 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2185 u108 108),Z5770,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2912,(R Z6679 u108 108),Z2912,Z2912⟩,⟨Z3861,Z7604,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4284 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z5207 u84 84) u86 86),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2380,(R Z5995 u68 68),Z2380,Z2380⟩,⟨(R u94 Z3221 94),(R (R Z6876 u68 68) u108 108),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z484,(R Z4608 u102 102),Z484,Z484⟩,⟨(R u34 Z1925 34),(R (R Z5325 u86 86) u124 124),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2568 113),Z6167,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3493,Z7033,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4789 u72 72) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5413 u86 86) u124 124),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2767,Z6580,Z2767,Z2767⟩,⟨Z3706,Z7264,Z3706,Z3706⟩⟩,⟨⟨Z1167,(R (R Z5064 u84 84) u102 102),Z1167,Z1167⟩,⟨(R Z2237 u108 108),(R Z5792 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2977,Z6711,Z2977,Z2977⟩,⟨Z3886,Z7774,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4038 u72 72),(R Z7836 u108 108),(R u65 Z25 65)⟩,⟨Z1235,(R Z5093 u102 102),Z1235,Z1235⟩,⟨Z2312,Z5819,Z2312,Z2312⟩,⟨(R u63 Z3037 63),(R Z6748 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4356,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1817,(R (R (R Z5233 u84 84) u90 90) u124 124),Z1817,Z1817⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6035,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z6915,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4672,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2004,(R (R Z5349 u86 86) u91 91),Z2004,Z2004⟩,⟨(R u113 Z2633 113),Z6231,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3574,Z7101,Z3574,Z3574⟩⟩,⟨⟨Z889,(R Z4810 u72 72),Z889,Z889⟩,⟨Z2134,(R Z5562 u90 90),Z2134,Z2134⟩,⟨(R u127 Z2834 127),Z6620,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3764,Z7324,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4172,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1364 u28 28),(R Z5162 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2344,(R Z5848 u124 124),Z2344,Z2344⟩,⟨(R u63 Z3128 63),(R Z6775 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z366,Z4482,Z366,Z366⟩,⟨(R u34 Z1833 34),(R Z5291 u84 84),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6084 u108 108),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3372,Z6968,Z3372,Z3372⟩⟩,⟨⟨(R Z692 u30 30),(R Z4724 u124 124),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2032,(R (R Z5380 u86 86) u124 124),Z2032,Z2032⟩,⟨Z2670,Z6315,Z2670,Z2670⟩,⟨Z3639,Z7173,Z3639,Z3639⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z4871 u72 72) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u34 Z2151 34),(R Z5754 u102 102),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u24 Z2875 24),(R Z6655 u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3823,Z7462,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z148,(R Z4232 u84 84),Z148,Z148⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2361,(R Z5934 u108 108),Z2361,Z2361⟩,⟨Z3198,(R Z6853 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z447 65),Z4588,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1893 u33 33),(R (R Z5312 u84 84) u124 124),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2540 113),Z6140,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3454,Z7018,Z3454,Z3454⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4776 u72 72) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2048,(R Z5398 u86 86),Z2048,Z2048⟩,⟨(R u49 Z2719 49),(R Z6431 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3683,Z7218,Z3683,Z3683⟩⟩,⟨⟨(R u24 Z1079 24),(R (R Z4892 u72 72) u124 124),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2189,Z5775,Z2189,Z2189⟩,⟨Z2935,(R Z6687 u108 108),Z2935,Z2935⟩,⟨Z3868,Z7617,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4297 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1783,(R Z5212 u84 84),Z1783,Z1783⟩,⟨Z2387,(R Z6003 u68 68),Z2387,Z2387⟩,⟨(R u63 Z3232 63),(R Z6882 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4616 u102 102) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1932,(R (R Z5330 u86 86) u90 90),Z1932,Z1932⟩,⟨(R u113 Z2574 113),Z6184,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3500,Z7037,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4793 u72 72) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2084,(R (R Z5417 u86 86) u124 124),Z2084,Z2084⟩,⟨Z2774,Z6588,Z2774,Z2774⟩,⟨Z3725,(R Z7273 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R Z5070 u84 84),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2243,(R Z5798 u102 102),Z2243,Z2243⟩,⟨Z2983,(R Z6715 u68 68),Z2983,Z2983⟩,⟨(R (R Z3986 u72 72) u86 86),(R Z7788 u108 108),(R (R Z3986 u72 72) u86 86),(R (R Z3986 u72 72) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4012 u72 72),Z7799,(R u1 Z6 1)⟩,⟨(R u24 Z1183 24),(R (R Z5075 u86 86) u91 91),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2250,(R (R Z5805 u102 102) u124 124),Z2250,Z2250⟩,⟨Z2997,(R Z6724 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z247,(R (R Z4306 u86 86) u124 124),Z247,Z247⟩,⟨Z1796,(R Z5218 u84 84),Z1796,Z1796⟩,⟨Z2397,(R (R Z6012 u68 68) u108 108),Z2397,Z2397⟩,⟨(R u63 Z3241 63),Z6898,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4626,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u34 Z1937 34),(R (R Z5336 u86 86) u90 90),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u49 Z2596 49),Z6207,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3524,Z7050,Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4798 u72 72) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2105 u33 33),Z5505,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2790,Z6599,Z2790,Z2790⟩,⟨Z3739,Z7282,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4132,(R Z7848 u108 108),(R u65 Z31 65)⟩,⟨(R (R Z1285 u90 90) u91 91),(R (R Z5118 u91 91) u102 102),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨Z2327,Z5832,Z2327,Z2327⟩,⟨Z3083,(R (R Z6759 u68 68) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z300,(R Z4408 u90 90),Z300,Z300⟩,⟨(R u34 Z1822 34),(R Z5273 u84 84),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2478,Z6052,Z2478,Z2478⟩,⟨Z3318,Z6931,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),Z4684,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2015,(R Z5356 u86 86),Z2015,Z2015⟩,⟨Z2652,Z6264,Z2652,Z2652⟩,⟨Z3589,Z7137,Z3589,Z3589⟩⟩,⟨⟨Z917,(R (R Z4823 u72 72) u90 90),Z917,Z917⟩,⟨Z2139,(R Z5572 u90 90),Z2139,Z2139⟩,⟨(R u127 Z2847 127),Z6631,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3774,Z7374,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4189 u84 84) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1478 94),(R Z5170 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2350,Z5853,Z2350,Z2350⟩,⟨(R u127 Z3153 127),(R Z6790 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,(R Z4554 u102 102),Z406,Z406⟩,⟨Z1838,(R Z5297 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2529 113),Z6095,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3393,Z7003,Z3393,Z3393⟩⟩,⟨⟨(R Z697 u30 30),(R Z4753 u72 72),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2037,(R (R Z5385 u86 86) u102 102),Z2037,Z2037⟩,⟨(R Z2694 u124 124),(R Z6332 u108 108),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3647,Z7184,Z3647,Z3647⟩⟩,⟨⟨(R u24 Z989 24),(R Z4879 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u34 Z2156 34),Z5761,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2891,Z6664,Z2891,Z2891⟩,⟨Z3842,(R Z7482 u108 108),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4248 u84 84) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5200 u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2367,(R Z5960 u68 68),Z2367,Z2367⟩,⟨(R Z3203 u30 30),(R (R Z6864 u68 68) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z459,(R Z4596 u102 102),Z459,Z459⟩,⟨Z1912,(R (R Z5318 u86 86) u102 102),Z1912,Z1912⟩,⟨(R u49 Z2545 49),(R Z6152 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,Z7026,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4781 u72 72) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2061,(R Z5404 u86 86),Z2061,Z2061⟩,⟨(R u113 Z2738 113),Z6444,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3690,Z7225,Z3690,Z3690⟩⟩,⟨⟨(R u24 Z1088 24),(R Z4900 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2204,Z5783,Z2204,Z2204⟩,⟨(R u113 Z2952 113),Z6696,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3878,Z7629,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4020 u72 72),(R Z7810 u108 108),(R (R u1 Z18 1) u33 33)⟩,⟨(R u24 Z1189 24),(R Z5081 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2259,(R Z5810 u102 102),Z2259,Z2259⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6730 u68 68),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z261,(R Z4318 u91 91),Z261,Z261⟩,⟨Z1800,(R (R Z5225 u84 84) u90 90),Z1800,Z1800⟩,⟨Z2401,(R Z6020 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z6902,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4644 u124 124),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1944,(R (R Z5340 u86 86) u91 91),Z1944,Z1944⟩,⟨(R u49 Z2608 49),(R Z6216 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3547,Z7065,Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4803 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2110,(R Z5546 u90 90),Z2110,Z2110⟩,⟨(R (R Z2803 u86 86) u102 102),Z6607,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3756,(R Z7286 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4156 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1298,Z5152,Z1298,Z1298⟩,⟨Z2331,Z5838,Z2331,Z2331⟩,⟨(R Z3094 u28 28),(R Z6763 u68 68),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4438 u91 91),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1826,(R (R Z5278 u84 84) u102 102),Z1826,Z1826⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6069,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3327,Z6943,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),Z4694,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2024,(R (R Z5373 u86 86) u102 102),Z2024,Z2024⟩,⟨Z2657,Z6280,Z2657,Z2657⟩,⟨Z3596,Z7157,Z3596,Z3596⟩⟩,⟨⟨(R (R Z965 u84 84) u91 91),(R Z4860 u72 72),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨(R u34 Z2144 34),(R (R Z5621 u91 91) u102 102),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2859,Z6639,Z2859,Z2859⟩,⟨Z3797,(R Z7391 u108 108),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4194 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1482 94),Z5177,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2354,Z5863,Z2354,Z2354⟩,⟨(R u127 Z3164 127),(R (R Z6813 u68 68) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4564,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5303 u84 84),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2533 113),Z6104,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3413,Z7010,Z3413,Z3413⟩⟩,⟨⟨(R u94 Z705 94),(R (R (R Z4768 u72 72) u84 84) u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2041,(R (R Z5389 u86 86) u102 102),Z2041,Z2041⟩,⟨(R (R Z2698 u84 84) u124 124),Z6343,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3661,Z7189,Z3661,Z3661⟩⟩,⟨⟨Z1063,(R Z4885 u72 72),Z1063,Z1063⟩,⟨Z2181,Z5765,Z2181,Z2181⟩,⟨(R (R Z2909 u88 88) u128 128),Z6672,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,⟨Z3858,Z7599,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4260 u86 86) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z5204 u84 84) u86 86),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2375,(R Z5971 u68 68),Z2375,Z2375⟩,⟨(R u94 Z3212 94),(R Z6873 u68 68),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4602 u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1920 u102 102),(R Z5322 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6160,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3488,(R Z7030 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4785 u72 72) u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2077 u102 102),(R Z5409 u86 86),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u113 Z2745 113),Z6575,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3699,(R Z7260 u108 108),Z3699,Z3699⟩⟩,⟨⟨Z1129,(R (R Z5057 u84 84) u86 86),Z1129,Z1129⟩,⟨Z2230,(R Z5789 u102 102),Z2230,Z2230⟩,⟨(R u113 Z2958 113),Z6704,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3882,Z7770,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4032 u72 72),(R Z7824 u108 108),(R u65 Z22 65)⟩,⟨(R u24 Z1198 24),(R Z5085 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2267 u12 12),(R (R Z5814 u102 102) u124 124),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3018,(R Z6742 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z270,Z4344,Z270,Z270⟩,⟨Z1813,(R (R Z5230 u84 84) u90 90),Z1813,Z1813⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6028 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z6912 u108 108),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),Z4660,(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z1989,(R (R Z5345 u86 86) u91 91),Z1989,Z1989⟩,⟨(R u113 Z2623 113),Z6224,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3564,Z7081,Z3564,Z3564⟩⟩,⟨⟨Z886,(R Z4807 u72 72),Z886,Z886⟩,⟨Z2130,(R (R Z5554 u90 90) u102 102),Z2130,Z2130⟩,⟨(R u63 Z2814 63),Z6615,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3761,Z7292,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4164,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5159 u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2341,Z5843,Z2341,Z2341⟩,⟨(R u63 Z3125 63),(R Z6771 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4464 u91 91) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u34 Z1830 34),(R (R (R Z5283 u84 84) u102 102) u124 124),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 Z2514 49),Z6079,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z6965,Z3352,Z3352⟩⟩,⟨⟨Z669,Z4710,Z669,Z669⟩,⟨Z2029,(R Z5377 u86 86),Z2029,Z2029⟩,⟨Z2666,Z6291,Z2666,Z2666⟩,⟨Z3633,Z7169,Z3633,Z3633⟩⟩,⟨⟨Z973,(R Z4865 u72 72),Z973,Z973⟩,⟨Z2148,Z5694,Z2148,Z2148⟩,⟨Z2870,Z6647,Z2870,Z2870⟩,⟨Z3813,Z7421,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4218 u84 84) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5186,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2358,(R Z5872 u124 124),Z2358,Z2358⟩,⟨Z3177,(R Z6817 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),Z4576,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1873,(R Z5309 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2537 113),Z6135,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7015,Z3420,Z3420⟩⟩,⟨⟨Z715,(R (R Z4772 u72 72) u84 84),Z715,Z715⟩,⟨Z2045,(R Z5394 u86 86),Z2045,Z2045⟩,⟨(R u49 Z2706 49),Z6416,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3670,Z7199,Z3670,Z3670⟩⟩,⟨⟨(R Z1074 u86 86),(R Z4889 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5772 u124 124),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u49 Z2920 49),(R Z6680 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3862,Z7606,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4288 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1765,(R (R Z5208 u84 84) u90 90),Z1765,Z1765⟩,⟨Z2381,(R Z5996 u68 68),Z2381,Z2381⟩,⟨(R u94 Z3222 94),(R (R Z6877 u68 68) u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4609 u102 102),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u34 Z1929 34),(R Z5326 u86 86),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2569 113),Z6168,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3495,Z7034,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2081 u72 72),(R Z5414 u86 86),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z2768,(R Z6583 u108 108),Z2768,Z2768⟩,⟨Z3716,Z7266,Z3716,Z3716⟩⟩,⟨⟨Z1168,(R Z5066 u84 84),Z1168,Z1168⟩,⟨(R Z2238 u108 108),(R Z5795 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2978,Z6712,Z2978,Z2978⟩,⟨(R Z3980 u72 72),(R Z7777 u108 108),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4040 u72 72),Z7839,(R u65 Z27 65)⟩,⟨Z1236,Z5098,Z1236,Z1236⟩,⟨Z2317,Z5823,Z2317,Z2317⟩,⟨(R u127 Z3056 127),(R Z6749 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4364 u124 124),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1818,(R (R Z5234 u84 84) u90 90),Z1818,Z1818⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6036,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),Z6916,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4676,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2006,(R (R (R Z5350 u86 86) u91 91) u124 124),Z2006,Z2006⟩,⟨(R u113 Z2634 113),Z6232,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R Z7102 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4811 u72 72) u124 124),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2135,(R Z5566 u90 90),Z2135,Z2135⟩,⟨(R u127 Z2837 127),Z6623,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3765,Z7329,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4176,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1366 u28 28),(R (R Z5163 u102 102) u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2345,Z5849,Z2345,Z2345⟩,⟨(R u63 Z3136 63),(R Z6776 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u24 Z369 24),Z4488,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u34 Z1834 34),(R Z5292 u84 84),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2525 113),Z6087,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,Z6969,Z3375,Z3375⟩⟩,⟨⟨Z693,Z4728,Z693,Z693⟩,⟨Z2033,(R Z5381 u86 86),Z2033,Z2033⟩,⟨Z2671,Z6316,Z2671,Z2671⟩,⟨Z3641,Z7175,Z3641,Z3641⟩⟩,⟨⟨Z980,(R (R Z4872 u72 72) u102 102),Z980,Z980⟩,⟨Z2152,(R Z5756 u102 102),Z2152,Z2152⟩,⟨(R u24 Z2878 24),(R Z6656 u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3827,(R Z7469 u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z160,(R Z4236 u84 84),Z160,Z160⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5195 u84 84) u86 86) u91 91),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2362,Z5942,Z2362,Z2362⟩,⟨(R Z3199 u30 30),(R Z6854 u68 68),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4590 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1894 u33 33),(R (R Z5313 u86 86) u90 90),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2541,Z6143,Z2541,Z2541⟩,⟨Z3455,Z7019,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4777 u72 72) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2049,(R Z5399 u86 86),Z2049,Z2049⟩,⟨(R u113 Z2727 113),(R Z6432 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3684,Z7219,Z3684,Z3684⟩⟩,⟨⟨(R u24 Z1080 24),(R Z4894 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2191,Z5776,Z2191,Z2191⟩,⟨(R u113 Z2940 113),(R Z6688 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3873,Z7622,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4298 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1786 u33 33),(R (R Z5213 u84 84) u102 102),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2390,(R Z6004 u68 68),Z2390,Z2390⟩,⟨(R u63 Z3233 63),(R Z6883 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4617 u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1933,(R (R (R Z5331 u86 86) u90 90) u102 102),Z1933,Z1933⟩,⟨(R u113 Z2576 113),Z6199,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3505,Z7038,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4794 u72 72) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2087,(R Z5424 u90 90),Z2087,Z2087⟩,⟨Z2775,Z6591,Z2775,Z2775⟩,⟨Z3726,Z7275,Z3726,Z3726⟩⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R (R Z5071 u84 84) u124 124),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2244,(R (R Z5800 u102 102) u124 124),Z2244,Z2244⟩,⟨Z2984,(R Z6716 u68 68),Z2984,Z2984⟩,⟨(R (R Z3988 u72 72) u86 86),(R Z7789 u108 108),(R (R Z3988 u72 72) u86 86),(R (R Z3988 u72 72) u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28884 ok28884)
