import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s25897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927831143905607708) (lf 57349) (lf 57349)) (node (lf 135801968418983) (lf 131948912312360) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 1004418178912763974) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 13154058308) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7748434236364146507923) (lf 102265520816186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516143) (lf 16912449620) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 93464394285068) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 1062952873400860732) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 94564442800144) (lf 221199) (lf 221199)) (node (lf 15906611403) (lf 981902372954128470) (lf 15906611403) (lf 15906611403)) (node (lf 16175194287) (lf 909808494495481876) (lf 16175194287) (lf 16175194287)) (lf 3195205)) (node (node (lf 102815948431499) (lf 8855301932278463594524) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135043605) (lf 1099000915765919782) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 127554489745446) (lf 16712130803) (lf 16712130803)) (lf 3244397))) (node (node (node (lf 4630814725) (lf 13087637548) (lf 4630814725) (lf 4630814725)) (node (lf 136352328261814) (lf 819749696624312364) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892581) (lf 1062960569982378058) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345000124) (lf 720976) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159251) (lf 113262784675918) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151776) (lf 9150512902146787754038) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712081641) (lf 103359462211596) (lf 16712081641) (lf 16712081641)) (node (lf 3277077) (lf 8117513256112264724548) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 1116992771199516688) (lf 1564815) (lf 1564815)) (node (lf 131405532684431) (lf 122608834625548) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 12348489764) (lf 132507192107241) (lf 132507192107241)) (lf 3359055)) (node (node (lf 59926403964941) (lf 9298140883638609985564) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798001593970114710) (lf 14966931530) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943320) (lf 107763548586026) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3449251))) (node (node (node (lf 9887652990688889487364) (lf 13087719478) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9224227824150619963546) (lf 11677728814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 127550328922200) (lf 1876069) (lf 1876069)) (node (lf 2105535) (lf 134155183489116) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 119857706958938) (lf 10537361547) (lf 10537361547)) (node (lf 11953940565910645915652) (lf 1116998268757999680) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224444023324234301610) (lf 891794094777729044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309861) (lf 1099005860212703312) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 1080981565829988368) (lf 1368227) (lf 1368227)) (node (lf 63228026216531) (lf 1004418175557320724) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 103359999082532) (lf 16846332147) (lf 16846332147)) (lf 3424599)) (node (node (lf 11142328850567594852366) (lf 11677319208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104575551798932480008470554) (lf 16375513183) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410180968632) (lf 101167015591986) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 1335363))) (node (node (node (lf 1225023081257508878) (lf 16107462768) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 103916399599773) (lf 12885590080) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 1098959680723648524) (lf 1892455) (lf 1892455)) (node (lf 8658034785) (lf 1098979471933440056) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230805) (lf 981870486713761808) (lf 121506572230805) (lf 121506572230805)) (node (lf 15570878660) (lf 1117005965339394126) (lf 15570878660) (lf 15570878660)) (node (lf 16980517101) (lf 103364025614356) (lf 16980517101) (lf 16980517101)) (lf 3227955)) (node (node (lf 126456052375714) (lf 9150359765465805717532) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933972369429) (lf 6376063012) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724936103172250566740) (lf 134148203937828) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3440993)) (node (node (lf 102816619585683) (lf 105558753935400) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 891820484734795844) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 129754720993336) (lf 2072701) (lf 2072701)) (lf 113262784528400)))) (node (node (node (node (lf 155659) (lf 89620667432988) (lf 155659) (lf 155659)) (node (lf 9076653869361651826838) (lf 783720899605282860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555800657) (lf 1004423676470984774) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224719085) (lf 134153572876356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981046450943836164) (lf 1080971125435793466) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 14630518874) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 12616957964) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244301) (lf 9002956967253887303740) (lf 3244301) (lf 3244301))) (node (node (lf 778255) (lf 12482723856) (lf 778255) (lf 778255)) (node (lf 15839346884) (lf 1135026961187078234) (lf 15839346884) (lf 15839346884)) (node (lf 16040911023) (lf 990873288056700948) (lf 16040911023) (lf 16040911023)) (lf 3342661)) (node (node (lf 129205167022219) (lf 8043708243428550230044) (lf 129205167022219) (lf 129205167022219)) (node (lf 1761367) (lf 1044928579018416170) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 9002839861568947552294) (lf 16577880279) (lf 16577880279)) (lf 3375473))) (node (node (node (lf 5033271307) (lf 927836092177694764) (lf 5033271307) (lf 5033271307)) (node (lf 94905178124558541550665754) (lf 9298023798844391161900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 122610311200848) (lf 1876131) (lf 1876131)) (node (lf 1056891) (lf 16375513168) (lf 1056891) (lf 1056891))) (node (node (lf 12416376981) (lf 1135020366734786638) (lf 12416376981) (lf 12416376981)) (node (lf 581699) (lf 864793389479493690) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 129749620490252) (lf 7315742763) (lf 7315742763)) (node (lf 3391773) (lf 1062957271447437380) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 105559559241744) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998018190) (lf 6376062988) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507124990184) (lf 13556596772) (lf 132507124990184) (lf 132507124990184)) (lf 3211601)) (node (node (lf 59927477723149) (lf 9298239962830412316700) (lf 59927477723149) (lf 59927477723149)) (node (lf 66526963769429) (lf 1826896) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554793) (lf 127554758180906) (lf 136905775554793) (lf 136905775554793)) (lf 3375485))) (node (node (node (lf 1171471) (lf 13087801408) (lf 1171471) (lf 1171471)) (node (lf 35738222026781) (lf 12214501430) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 1099000919389798492) (lf 7047258149) (lf 7047258149)) (node (lf 2056383) (lf 846777890384609336) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 1135026965952036954) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 963883575726997582) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930605) (lf 81369766330388) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375401) (lf 9003002015344788996178) (lf 3375401) (lf 3375401))) (node (node (lf 55528357437477) (lf 136347495694352) (lf 55528357437477) (lf 55528357437477)) (node (lf 133605361377491) (lf 1062930883168428052) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 107758045659172) (lf 16577880243) (lf 16577880243)) (lf 3277145)) (node (node (lf 131403384971407) (lf 12482723880) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 122607492530226) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255266907) (lf 120958225186866) (lf 8255266907) (lf 8255266907)) (lf 13086556176))) (node (node (node (lf 5570207763) (lf 16644595832) (lf 5570207763) (lf 5570207763)) (node (lf 139101174472877) (lf 131954281152576) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047274535) (lf 101158828146700) (lf 7047274535) (lf 7047274535)) (node (lf 8657838145) (lf 8560280143281303289912) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719763613) (lf 327696) (lf 121508719763613) (lf 121508719763613)) (node (lf 12175328513094792527882) (lf 981902372551442516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906676909) (lf 9932832788) (lf 15906676909) (lf 15906676909)) (lf 3326265)) (node (node (lf 57728185999399) (lf 10469670940) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135158341) (lf 129749620613156) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 1099008059235991588) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539297)) (node (node (lf 837769598262853778) (lf 113255335444520) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718556701) (lf 945863680263340100) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558109) (lf 111063291478076) (lf 70926889558109) (lf 70926889558109)) (lf 119857706909712)))) (node (node (node (node (lf 1335443) (lf 107214061027368) (lf 1335443) (lf 1335443)) (node (lf 66524816023607) (lf 113261241024556) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095471648) (lf 1099000917913403462) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224653501) (lf 127556637229126) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1243039678521843716) (lf 981890282822516800) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 96718788228421268288241696) (lf 16107044960) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044840) (lf 720908) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375377) (lf 1098981670956761148) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 14362001424) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 127556167467103) (lf 1695823) (lf 1695823)) (node (lf 62129856946257) (lf 91265370996772) (lf 62129856946257) (lf 62129856946257)) (lf 3260743)) (node (node (lf 8633913990596238000266) (lf 981870486714220572) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103367511432038939215151174) (lf 14966734898) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 8560172046994641551398) (lf 16577650871) (lf 16577650871)) (lf 3539313))) (node (node (node (lf 11476885643) (lf 1135001675037114412) (lf 11476885643) (lf 11476885643)) (node (lf 138001394393267) (lf 8855364991469339918380) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 122609640079442) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 129756465823826) (lf 1007735) (lf 1007735))) (node (node (lf 1515669) (lf 13087014996) (lf 1515669) (lf 1515669)) (node (lf 1630403) (lf 9298239979323086733370) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 1044956066809085964) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 945864779305205830) (lf 3359007) (lf 3359007))) (node (node (lf 1319069) (lf 1117005965339246608) (lf 1319069) (lf 1319069)) (node (lf 62127843434513) (lf 134155384815628) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 14764703780) (lf 1990771) (lf 1990771)) (lf 3195219)) (node (node (lf 12617883818) (lf 864785690750451752) (lf 12617883818) (lf 12617883818)) (node (lf 1549304248956297302) (lf 1826904) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956283577) (lf 846770193803214890) (lf 141303956283577) (lf 141303956283577)) (lf 3506557))) (node (node (node (lf 11745222795) (lf 1597524) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860061) (lf 105565599039546) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 9932275724) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 8707709980683172020280) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 138549404860512) (lf 1286173) (lf 1286173)) (node (lf 14430101703) (lf 1117005965339295822) (lf 14430101703) (lf 14430101703)) (node (lf 139104396091627) (lf 91269397528596) (lf 139104396091627) (lf 139104396091627)) (lf 3309867)) (node (node (lf 10773348923200854310916) (lf 774704900767809564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1089990970954113218) (lf 122606955348004) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 108857557303332) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3473755)) (node (node (lf 1071961176664260750) (lf 14630469672) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 1099000916571226162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 107764488110136) (lf 16980599003) (lf 16980599003)) (lf 1335312))) (node (node (node (lf 10403094675) (lf 100066497560630) (lf 10403094675) (lf 10403094675)) (node (lf 1135012671898730668) (lf 13825212494) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040927463) (lf 5369004044) (lf 16040927463) (lf 16040927463)) (node (lf 17249018097) (lf 882808886963765308) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939732) (lf 5637472272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13893197963) (lf 119853210615892) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 134150351650836) (lf 7584211023) (lf 7584211023)) (lf 3350935)) (node (node (lf 32438747504683) (lf 136349911810076) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672078421) (lf 14966636582) (lf 64327672078421) (lf 64327672078421)) (node (lf 138555110105316) (lf 103365233573926) (lf 138555110105316) (lf 138555110105316)) (lf 3342691)) (node (node (lf 1499191) (lf 1135020364117164072) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 990899676537126980) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 120958896275516) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 131952334995472)))) (node (node (node (node (lf 2483134469) (lf 13086916648) (lf 2483134469) (lf 2483134469)) (node (lf 1405189058262908968) (lf 11543511084) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 876647) (lf 122609103208522) (lf 876647) (lf 876647)) (node (lf 139104664395965) (lf 120959835799626) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838921751) (lf 113262784577614) (lf 5838921751) (lf 5838921751)) (node (lf 141300197728441) (lf 138554572243056) (lf 141300197728441) (lf 141300197728441)) (node (lf 16712016103) (lf 16375513100) (lf 16712016103) (lf 16712016103)) (node (lf 3522833) (lf 9003056046445689634876) (lf 3522833) (lf 3522833))) (node (node (lf 1826971) (lf 16643981328) (lf 1826971) (lf 1826971)) (node (lf 100949364644900102929465358) (lf 1564684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 945849385739436068) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3195211)) (node (node (lf 24741897609229) (lf 1134992876326518812) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553951430) (lf 13154902084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077785) (lf 1098969576328855590) (lf 66528306077785) (lf 66528306077785)) (lf 3309941))) (node (node (node (lf 15944059559947) (lf 107214061338670) (lf 15944059559947) (lf 15944059559947)) (node (lf 138001260109995) (lf 8855419034664868462636) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 1062972121699680338) (lf 1990851) (lf 1990851)) (node (lf 2105595) (lf 15838576728) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 117658683703382) (lf 6107144219) (lf 6107144219)) (node (lf 1459221260487139394) (lf 981890277923520576) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943787) (lf 9932406804) (lf 16040943787) (lf 16040943787)) (node (lf 3178789) (lf 1098989367538155594) (lf 3178789) (lf 3178789))) (node (node (lf 303139) (lf 6443139088) (lf 303139) (lf 303139)) (node (lf 1728595) (lf 14966489108) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 101160975794212) (lf 7986896947) (lf 7986896947)) (lf 3424597)) (node (node (lf 15839232173) (lf 981879282806915112) (lf 15839232173) (lf 15839232173)) (node (lf 67626206978123) (lf 15571083368) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812360888) (lf 990885382684606506) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 3408255))) (node (node (node (lf 44531361898509) (lf 14631329882) (lf 44531361898509) (lf 44531361898509)) (node (lf 68723570745373) (lf 131953878499386) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 945837291111350284) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 909828285704781880) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 837755296490422288) (lf 51131384569869) (lf 51131384569869)) (node (lf 15637995717) (lf 9150548944137946316878) (lf 15637995717) (lf 15637995717)) (node (lf 15906726061) (lf 9002758786880050085908) (lf 15906726061) (lf 15906726061)) (lf 3408175)) (node (node (lf 88859811120682653817520134) (lf 85768349745180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 122608700391460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 990907372917112868) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3277149)) (node (node (lf 63225878470707) (lf 927841584031383592) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057755) (lf 1004418178241675324) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 115461069619256) (lf 16846250203) (lf 16846250203)) (lf 102265520603152))) (node (node (node (lf 14161207443) (lf 1080963977066709046) (lf 14161207443) (lf 14161207443)) (node (lf 1135012671898615964) (lf 14630469716) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16040911015) (lf 127550328438796) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 909830484728037436) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 136347495235600) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 131948912312404) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 7748515297854340235284) (lf 7449731119) (lf 7449731119)) (lf 3506497)) (node (node (lf 90068884532266470469812234) (lf 8855274910680699322396) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327403610133) (lf 1004418176765280294) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 11140726822) (lf 8121147479) (lf 8121147479)) (lf 3309929)) (node (node (lf 101717107957927) (lf 136347495596072) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1099000917779185732) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 108864805060676) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 13087506460))))) (node (node (node (node (node (lf 90117) (lf 107212853379100) (lf 90117) (lf 90117)) (node (lf 7010591510958326464662) (lf 136347495694376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 108858027212870) (lf 1827035) (lf 1827035)) (node (lf 139105067180253) (lf 120959433146436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1220629) (lf 107214866645050) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 14362083414) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 990885382684229644) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 1098981670956695612) (lf 3326211) (lf 3326211))) (node (node (lf 778267) (lf 1080958476085461008) (lf 778267) (lf 778267)) (node (lf 15906611397) (lf 1080981565830070358) (lf 15906611397) (lf 15906611397)) (node (lf 16040943823) (lf 945837291514511380) (lf 16040943823) (lf 16040943823)) (lf 3227973)) (node (node (lf 129205167038635) (lf 9150449837458353291292) (lf 129205167038635) (lf 129205167038635)) (node (lf 102762974726248130400632900) (lf 12819185706) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 129753513033766) (lf 16712130791) (lf 16712130791)) (lf 3309933))) (node (node (node (lf 4765048839) (lf 878301994438541356) (lf 4765048839) (lf 4765048839)) (node (lf 1531963) (lf 7084387488397454164012) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1099000918181838922) (lf 1925349) (lf 1925349)) (node (lf 9445872513899808129212) (lf 14764703824) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 1080977171206242382) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231119008) (lf 8855401025763917086774) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117024664621465828) (lf 990895278289027084) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293461) (lf 8707809066472044118084) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627507527822) (lf 864793387331960848) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998051014) (lf 122609103093772) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303419347177) (lf 12616957988) (lf 141303419347177) (lf 141303419347177)) (lf 3490127)) (node (node (lf 33538124849165) (lf 1080949679992864796) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332287348821) (lf 655423) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950812216) (lf 11409162282) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3506553))) (node (node (node (lf 9887652997286160605194) (lf 12483584058) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 9224227823600260169882) (lf 131953073193006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 129757338239064) (lf 7315726437) (lf 7315726437)) (node (lf 2056439) (lf 129757942218856) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 119859854442586) (lf 12550643867) (lf 12550643867)) (node (lf 1876165) (lf 1135012667535917120) (lf 1876165) (lf 1876165)) (node (lf 1941613) (lf 909808493555646484) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 990907372917162066) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 1117010363385823248) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222141603906) (lf 122605479329812) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 990895278289027108) (lf 16443662547) (lf 16443662547)) (lf 3490135)) (node (node (lf 11142328850567594819598) (lf 927837185984806952) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357961242) (lf 16376389748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 107764085456946) (lf 2056315) (lf 2056315)) (lf 117660831105059))) (node (node (node (lf 1225023081257508876) (lf 16107044931) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 139100906021037) (lf 117660629778496) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449944167) (lf 91262015537164) (lf 7449944167) (lf 7449944167)) (node (lf 8658034753) (lf 945857082723811384) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730843) (lf 85768349646864) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663051) (lf 1135020364117311566) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 107762072190996) (lf 139104396091565) (lf 139104396091565)) (lf 3309875)) (node (node (lf 1035927981531652258) (lf 102265050841116) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132995625029) (lf 14965997604) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 1044956066809085988) (lf 139104933028083) (lf 139104933028083)) (lf 3473761)) (node (node (lf 133603213631667) (lf 105559559241768) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057749) (lf 1004411581708681284) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732084845) (lf 134152767569976) (lf 68727732084845) (lf 68727732084845)) (lf 10939432976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212853477404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653868811560468630) (lf 100067101294636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095537232) (lf 1044943972181205062) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304224719069) (lf 13288210502) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1243039678521843730) (lf 1135014320964337722) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1581121) (lf 131956025983066) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487820840) (lf 13153894412) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260685) (lf 990895278289256508) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614215221262) (lf 12885426192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15839494346) (lf 1117024657037197408) (lf 15839494346) (lf 15839494346)) (node (lf 16040714415) (lf 1062930883168370708) (lf 16040714415) (lf 16040714415)) (lf 3162439)) (node (node (lf 6862972516324592599178) (lf 927827291588378652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106587207) (lf 1062942977796333610) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 7231970444888118886438) (lf 16577880247) (lf 16577880247)) (lf 3457393))) (node (node (node (lf 5033517067) (lf 981879287706239020) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550600218) (lf 927836086876094508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 129757338239056) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 14093582418) (lf 1056887) (lf 1056887))) (node (node (lf 1515671) (lf 117660831105108) (lf 1515671) (lf 1515671)) (node (lf 614467) (lf 8855301948771138011194) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 115454627168268) (lf 8255266891) (lf 8255266891)) (node (lf 3473693) (lf 1098986069003272260) (lf 3473693) (lf 3473693))) (node (node (lf 4362346513) (lf 1080969471201902608) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092016033906830) (lf 14965997580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 655396) (lf 140753663541484) (lf 140753663541484)) (lf 3244369)) (node (node (lf 11068532865973856059428) (lf 9298275991627431346204) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12691900407449987498068) (lf 14966997074) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775554745) (lf 129753781469226) (lf 136905775554745) (lf 136905775554745)) (lf 3391869))) (node (node (node (lf 3154255887) (lf 13825761358) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311931) (lf 12214599734) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 1099008066416705644) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 846777890921480248) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 131952334995552) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504854511682) (lf 981897974504915022) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314408036) (lf 990873288056274964) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424553) (lf 9003074072938827055186) (lf 3424553) (lf 3424553))) (node (node (lf 10773348923201055662114) (lf 138546787385360) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 120410953375891) (lf 1062972117538930708) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 1044942872669356068) (lf 16846315731) (lf 16846315731)) (lf 3359067)) (node (node (lf 131403384938639) (lf 12885426216) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675210) (lf 1004418177570586674) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 127555295051826) (lf 8255135803) (lf 8255135803)) (lf 94568939094032))) (node (node (node (lf 3422740499) (lf 16912769148) (lf 3422740499) (lf 3422740499)) (node (lf 139101174472861) (lf 136352327729216) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798663) (lf 103358119837708) (lf 7986798663) (lf 7986798663)) (node (lf 17249050873) (lf 9003002001051137835064) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730837) (lf 100059182333968) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519691862294538) (lf 117654187327572) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484269) (lf 120956211920916) (lf 16980484269) (lf 16980484269)) (lf 3359035)) (node (node (lf 57728185999397) (lf 117658213859356) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734814781461) (lf 129757338239012) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110105330) (lf 93469628776486) (lf 138555110105330) (lf 138555110105330)) (lf 3162467)) (node (node (lf 1089973376620322978) (lf 113256140750888) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12839492374438441861204) (lf 1004418178778546244) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329366109) (lf 12617121852) (lf 68727329366109) (lf 68727329366109)) (lf 119859854393360)))) (node (node (node (node (lf 1597587) (lf 1335336) (lf 1597587) (lf 1597587)) (node (lf 66524279136297) (lf 11543412780) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471083827036192) (lf 122609103142986) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304224522429) (lf 129755660517446) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537312403) (lf 105564055797824) (lf 10537312403) (lf 10537312403)) (node (lf 11806492703664705601568) (lf 16643981408) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860028456) (lf 14764703756) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408145) (lf 8560280145480326545468) (lf 3408145) (lf 3408145))) (node (node (lf 1826977) (lf 14630469648) (lf 1826977) (lf 1826977)) (node (lf 44535523139655) (lf 129755190755423) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856913489) (lf 990883183660941348) (lf 62129856913489) (lf 62129856913489)) (lf 3293511)) (node (node (lf 8633913991695749628042) (lf 85768350105628) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151126) (lf 12819300408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 9002893904764476096550) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3178869))) (node (node (node (lf 13624369291) (lf 11678277678) (lf 13624369291) (lf 13624369291)) (node (lf 103916399583387) (lf 94564443127852) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 1004423677276291154) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 134154512400466) (lf 1007727) (lf 1007727))) (node (node (lf 1515681) (lf 131954482479188) (lf 1515681) (lf 1515681)) (node (lf 1663171) (lf 927847082797678656) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 1098999263142838284) (lf 15906726091) (lf 15906726091)) (node (lf 3473695) (lf 9002956972751445442630) (lf 3473695) (lf 3473695))) (node (node (lf 12953329821) (lf 1135020364117164048) (lf 12953329821) (lf 12953329821)) (node (lf 62128917192721) (lf 122605478903828) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986913395) (lf 15570108452) (lf 7986913395) (lf 7986913395)) (lf 3277139)) (node (node (lf 129754989961386) (lf 927836086473162792) (lf 129754989961386) (lf 129754989961386)) (node (lf 1549304248956297300) (lf 14765514844) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 136905641238713) (lf 8117414162626811232298) (lf 136905641238713) (lf 136905641238713)) (lf 3539325))) (node (node (node (lf 13892706443) (lf 14362632278) (lf 13892706443) (lf 13892706443)) (node (lf 35738221912093) (lf 12482936890) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564517) (lf 891794094777597964) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 9002857885863061717048) (lf 1958079) (lf 1958079))) (node (node (lf 33537050976269) (lf 138551552344160) (lf 33537050976269) (lf 33537050976269)) (node (lf 15503843527) (lf 1135020364117213262) (lf 15503843527) (lf 15503843527)) (node (lf 16175177963) (lf 7231871355800711905300) (lf 16175177963) (lf 16175177963)) (lf 3326251)) (node (node (lf 1368103) (lf 864776894657396764) (lf 1368103) (lf 1368103)) (node (lf 981902380672499858) (lf 1564708) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 111056580591652) (lf 2007157) (lf 2007157)) (lf 3490139)) (node (node (lf 1071961176664227982) (lf 786472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 1004410481391730744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 108863999754296) (lf 16980598971) (lf 16980598971)) (lf 548880))) (node (node (node (lf 12013707411) (lf 107214598209590) (lf 12013707411) (lf 12013707411)) (node (lf 1135012671898730652) (lf 131955220676686) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577798375) (lf 115454224138252) (lf 16577798375) (lf 16577798375)) (node (lf 17249018049) (lf 891816085681651772) (lf 17249018049) (lf 17249018049))) (node (node (lf 990895282853224602) (lf 117653515862032) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 15772377291) (lf 1080983764853276756) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 6936804515414115024916) (lf 7584210991) (lf 7584210991)) (lf 3375425)) (node (node (lf 58827026571307) (lf 138548935098396) (lf 58827026571307) (lf 58827026571307)) (node (lf 51133264076821) (lf 860288695038050342) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 107763280150566) (lf 2023543) (lf 2023543)) (lf 3178857)) (node (node (lf 31339772796967) (lf 117653516222504) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 1004423676336767044) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 127555966140476) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 138549404860432)))) (node (node (node (node (lf 4630618117) (lf 13087014952) (lf 4630618117) (lf 4630618117)) (node (lf 12953526455) (lf 131952938975276) (lf 12953526455) (lf 12953526455)) (node (lf 942183) (lf 990902975072010314) (lf 942183) (lf 942183)) (node (lf 139104127525053) (lf 127556905664586) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1237139) (lf 963883583041880142) (lf 1237139) (lf 1237139)) (node (lf 869299194305118368) (lf 138555109113976) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136905372803301) (lf 846777889042399244) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178773) (lf 891820484265033796) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 16912449552) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929432590) (lf 778252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 93464394285092) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3244363)) (node (node (lf 59926403964965) (lf 963856088607408156) (lf 59926403964965) (lf 59926403964965)) (node (lf 999917328870719638) (lf 13154115652) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 8560280133385698639910) (lf 66528306077753) (lf 66528306077753)) (lf 3342709))) (node (node (node (lf 24740152582155) (lf 963877534318641198) (lf 24740152582155) (lf 24740152582155)) (node (lf 7010609527555859234970) (lf 1080958476085887020) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 1099000918718709842) (lf 1990819) (lf 1990819)) (node (lf 2105591) (lf 16375513176) (lf 2105591) (lf 2105591))) (node (node (lf 3959644179) (lf 117660831187030) (lf 3959644179) (lf 3959644179)) (node (lf 1459212463387459588) (lf 105559559405632) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846250187) (lf 801722100888141844) (lf 16846250187) (lf 16846250187)) (node (lf 3195173) (lf 115454627168336) (lf 3195173) (lf 3195173))) (node (node (lf 319523) (lf 136347495596048) (lf 319523) (lf 319523)) (node (lf 50033618231379) (lf 1004403881905946644) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 990893079265738788) (lf 8255332403) (lf 8255332403)) (lf 3490133)) (node (node (lf 1433647) (lf 94564442800168) (lf 1433647) (lf 1433647)) (node (lf 51133398212635) (lf 15839256684) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284664) (lf 1062942977796276266) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 3441023))) (node (node (node (lf 1224996691971784716) (lf 1335392) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 106115557187757) (lf 136351925076026) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443613413) (lf 81369766199308) (lf 16443613413) (lf 16443613413)) (node (lf 8658067553) (lf 101160975990840) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 864776894657298448) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630405) (lf 981897974907617358) (lf 1630405) (lf 1630405)) (node (lf 139104396091621) (lf 93468420816916) (lf 139104396091621) (lf 139104396091621)) (lf 3457327)) (node (node (lf 127005875364007) (lf 1134992876326158364) (lf 127005875364007) (lf 127005875364007)) (node (lf 51133264076883) (lf 122608834625572) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724936103172250681428) (lf 120952453791780) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3318163)) (node (node (lf 11289920815357227327522) (lf 100062001020968) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53332555816989) (lf 122608163684412) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 12348751928) (lf 16846250171) (lf 16846250171)) (lf 107214866432016))) (node (node (node (lf 12013756563) (lf 864793393975787578) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 786516) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 129749620129804) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 103359999246396) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 11543085072) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 136347495694420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 882786896731209748) (lf 16175194347) (lf 16175194347)) (lf 3522881)) (node (node (lf 102816082665643) (lf 9297996768450533867548) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045637) (lf 122606687289382) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 115459861659686) (lf 8121147447) (lf 8121147447)) (lf 3342697)) (node (node (lf 135802102669491) (lf 138546787287080) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 909835982755938374) (lf 794719) (lf 794719)) (node (lf 114852675792886373586534460) (lf 111063828348996) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 878301993364799516))))) (node (node (node (node (node (lf 155653) (lf 981874339434151964) (lf 155653) (lf 155653)) (node (lf 9076653869361651925158) (lf 1117024657037197352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 122608834773062) (lf 1827031) (lf 1827031)) (node (lf 139105067180221) (lf 127556503011396) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 46731190509573) (lf 102265520914490) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564859) (lf 131955757547606) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 11945787404) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 945859281747066940) (lf 3350935) (lf 3350935))) (node (node (lf 188431) (lf 11677319184) (lf 188431) (lf 188431)) (node (lf 129757137682628) (lf 1117010363385905238) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040943791) (lf 8117513229723985657876) (lf 16040943791) (lf 16040943791)) (lf 3260741)) (node (node (lf 102816082649227) (lf 9298023790048298139676) (lf 102816082649227) (lf 102816082649227)) (node (lf 102762089264516544363790356) (lf 14966669354) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130775) (lf 134151559610406) (lf 16712130775) (lf 16712130775)) (lf 3342701))) (node (node (node (lf 1138699) (lf 837764099630121004) (lf 1138699) (lf 1138699)) (node (lf 33539064487979) (lf 9297996777246626889772) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 122609640030288) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 15570108496) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429905047) (lf 1080977173353726030) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 1080963973644025910) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 1044938474622779404) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 9002956971651933814852) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 927847081589604368) (lf 2214830097) (lf 2214830097)) (node (lf 999912930287337614) (lf 14965932044) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011731837160) (lf 13153894436) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3539279)) (node (node (lf 59927477723173) (lf 1116978477548699676) (lf 59927477723173) (lf 59927477723173)) (node (lf 66526426882133) (lf 1564752) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643491687329514818043960) (lf 11409227818) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 3187075))) (node (node (node (lf 9887652997285959254020) (lf 13087752250) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1548349) (lf 136351119769646) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 134155384815704) (lf 7852597349) (lf 7852597349)) (node (lf 2056431) (lf 134155988795496) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 1080983770423492698) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 9298239982621621616704) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 81369229459476) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309863) (lf 1062964968028831826) (lf 3309863) (lf 3309863))) (node (node (lf 1466531) (lf 119853210615824) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 1004423673115541524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1062952873400696868) (lf 16443662515) (lf 16443662515)) (lf 3178841)) (node (node (lf 96218744414351) (lf 95663149137960) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 1004410480989077554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 11946033202) (lf 8389615707) (lf 8389615707)) (lf 89620666875920))) (node (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (node (lf 139100906021021) (lf 119859653066816) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986815079) (lf 294924) (lf 7986815079) (lf 7986815079)) (node (lf 8657969249) (lf 990893079266000952) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638229) (lf 1080949679992307728) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175328519692063694914) (lf 9150666037728258162766) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177901) (lf 9932767252) (lf 16175177901) (lf 16175177901)) (lf 3326259)) (node (node (lf 31338833174565) (lf 105563585773596) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045651) (lf 122610311200804) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 1098999263142838308) (lf 139104933028069) (lf 139104933028069)) (lf 3490145)) (node (node (lf 133602945163411) (lf 1080969471201902632) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555767837) (lf 1004413780731969604) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084829) (lf 107764756545596) (lf 68727732084829) (lf 68727732084829)) (lf 13086916624)))) (node (node (node (node (lf 1204363) (lf 1134996726765027356) (lf 1204363) (lf 1204363)) (node (lf 1515577) (lf 102266124582956) (lf 1515577) (lf 1515577)) (node (lf 106389051217826615441096736) (lf 1062972120894373958) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 141304224719037) (lf 13288276038) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1243039678052057092) (lf 927847087293972544) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11806208975238779568160) (lf 136354072559706) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282160193960349040680) (lf 655372) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293453) (lf 1044938474623008828) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 13825064976) (lf 1319067) (lf 1319067)) (node (lf 129757137682628) (lf 1135039055815114848) (lf 129757137682628) (lf 129757137682628)) (node (lf 8855513644349823500462) (lf 1098959680724205588) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211591)) (node (node (lf 8633913991695816810658) (lf 8855364982673246896156) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 65426915254343) (lf 1062972119015325738) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781975) (lf 846767995316830246) (lf 16577781975) (lf 16577781975)) (lf 3482023))) (node (node (node (lf 11476787339) (lf 94568939520044) (lf 11476787339) (lf 11476787339)) (node (lf 103916399648939) (lf 7896134299634698403884) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 134155384815696) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 120960372670546) (lf 1056879) (lf 1056879))) (node (node (lf 1319061) (lf 119859854393428) (lf 1319061) (lf 1319061)) (node (lf 680003) (lf 9298023806540972556346) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 120952453791756) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 9003056050843736145988) (lf 3490077) (lf 3490077))) (node (node (lf 6509830161) (lf 1116998268757737488) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192783) (lf 120952655151116) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541480) (lf 14093533220) (lf 140753663541480) (lf 140753663541480)) (lf 3260753)) (node (node (lf 11068532865973856059404) (lf 783720896249823272) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1549291054346977364) (lf 1564760) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775456441) (lf 134151828045866) (lf 136905775456441) (lf 136905775456441)) (lf 3416479))) (node (node (node (lf 5301739535) (lf 13826023502) (lf 5301739535) (lf 5301739535)) (node (lf 33539064438813) (lf 131953610063926) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 81366276538380) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 8117414170323392626744) (lf 2023647) (lf 2023647))) (node (node (lf 14698111115) (lf 131954482479200) (lf 14698111115) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 113256140800078) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429734148749317144620) (lf 1044916484390027284) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162411) (lf 1098999263142838360) (lf 3162411) (lf 3162411))) (node (node (lf 88255274378863047984037892) (lf 1117024657037197328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 133605092909203) (lf 1099000914557960212) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 1062957271447273508) (lf 16846315699) (lf 16846315699)) (lf 3391835)) (node (node (lf 855780147877691534) (lf 13825065000) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191345281055680184474) (lf 1044932977064927282) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 129754318340146) (lf 16980599027) (lf 16980599027)) (lf 107214061027344))) (node (node (node (lf 5570453523) (lf 16913031292) (lf 5570453523) (lf 5570453523)) (node (lf 139100905906333) (lf 138551351017536) (lf 139100905906333) (lf 139100905906333)) (node (lf 7986798631) (lf 108856349065228) (lf 7986798631) (lf 7986798631)) (node (lf 17249050865) (lf 9003074058645175894072) (lf 17249050865) (lf 17249050865))) (node (node (lf 846764701413228692) (lf 105557411561488) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14698537163) (lf 1080981565829988436) (lf 14698537163) (lf 14698537163)) (node (lf 9298240007368016167084) (lf 127553281785876) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391803)) (node (node (lf 1333122668064743462) (lf 10469769244) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 64327135158293) (lf 134155384815652) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885498596) (lf 97867675353126) (lf 136355885498596) (lf 136355885498596)) (lf 3260771)) (node (node (lf 1089971177395601554) (lf 1080977167783411752) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12839492374438441811996) (lf 107758515585092) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329366077) (lf 115461338054716) (lf 68727329366077) (lf 68727329366077)) (lf 10939531280)))) (node (node (node (node (lf 106663500726410) (lf 1597480) (lf 106663500726410) (lf 106663500726410)) (node (lf 66524816023593) (lf 117659287601196) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 1004418179181199434) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 13556645962) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10470203538) (lf 1080969474624847936) (lf 10470203538) (lf 10470203538)) (node (lf 11806492703664705568800) (lf 16912449632) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803303) (lf 15570108428) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 8707854098070271393852) (lf 3457297) (lf 3457297))) (node (node (lf 1269911) (lf 786448) (lf 1269911) (lf 1269911)) (node (lf 61028331806795) (lf 14965571596) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722695761) (lf 11408850980) (lf 62129722695761) (lf 62129722695761)) (lf 3342663)) (node (node (lf 1417261) (lf 1080949679992766492) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215052822) (lf 14966784056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 1098969576328790054) (lf 2039929) (lf 2039929)) (lf 3195253))) (node (node (node (lf 13624500363) (lf 878301994572759086) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393259) (lf 1080958476085788716) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 1044950569250971730) (lf 1925315) (lf 1925315)) (node (lf 909407) (lf 14764703832) (lf 909407) (lf 909407))) (node (node (lf 101165808402580) (lf 138551552344148) (lf 101165808402580) (lf 101165808402580)) (node (lf 1728707) (lf 8855365002464456196160) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 1062977062656868364) (lf 15906726059) (lf 15906726059)) (node (lf 3490079) (lf 1098987168514900038) (lf 3490079) (lf 3490079))) (node (node (lf 1581217) (lf 117653516222480) (lf 1581217) (lf 1581217)) (node (lf 1513271053890756686) (lf 12819005460) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852679251) (lf 15838576676) (lf 7852679251) (lf 7852679251)) (lf 3375445)) (node (node (lf 15839109290) (lf 94563637493800) (lf 15839109290) (lf 15839109290)) (node (lf 1794139) (lf 14967079004) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 882798991359115306) (lf 141303956185273) (lf 141303956185273)) (lf 3359103))) (node (node (node (lf 13892968591) (lf 14362894422) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311917) (lf 117660227125306) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778560549) (lf 909808493555515404) (lf 6778560549) (lf 6778560549)) (node (lf 9445859000902036996286) (lf 7748515317645549535288) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237020685) (lf 1117024662070427760) (lf 51129237020685) (lf 51129237020685)) (node (lf 15503909063) (lf 963883576398102606) (lf 15503909063) (lf 15503909063)) (node (lf 132507057873069) (lf 747678907909849108) (lf 132507057873069) (lf 132507057873069)) (lf 3391789)) (node (node (lf 30239724216359) (lf 85767544438812) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089988771729391762) (lf 778276) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867109) (lf 129749620490276) (lf 68727597867109) (lf 68727597867109)) (lf 3539291)) (node (node (lf 8781505959233624260750) (lf 16107044904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 1004418177973239864) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 111063023042616) (lf 16846315739) (lf 16846315739)) (lf 1597456))) (node (node (node (lf 14161191059) (lf 963870386754863158) (lf 14161191059) (lf 14161191059)) (node (lf 9298023808194401632412) (lf 136353267253326) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15638257831) (lf 5905874956) (lf 15638257831) (lf 15638257831)) (node (lf 17248952513) (lf 891816086218522684) (lf 17248952513) (lf 17248952513))) (node (node (lf 990895282651873428) (lf 6442778640) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14698504331) (lf 1117012562409111636) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 828743700665794580) (lf 7449927759) (lf 7449927759)) (lf 3408193)) (node (node (lf 58827831894059) (lf 7084387479601361141788) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327403610181) (lf 1004410480183771174) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147507) (lf 108862791794726) (lf 8121147507) (lf 8121147507)) (lf 3211625)) (node (node (lf 65424633258023) (lf 6443139112) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353181) (lf 1062972120760156228) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658288700) (lf 129754989428796) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 774708756574732316)))) (node (node (node (node (lf 2483200005) (lf 131954482479144) (lf 2483200005) (lf 2483200005)) (node (lf 16711622839) (lf 136350985551916) (lf 16711622839) (lf 16711622839)) (node (lf 942187) (lf 1004423676739420234) (lf 942187) (lf 942187)) (node (lf 9445872513900345131228) (lf 134153975529546) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1499287) (lf 981897981551394894) (lf 1499287) (lf 1499287)) (node (lf 1153027620231151800) (lf 7600923349557583544374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145189) (lf 101160438923276) (lf 16175145189) (lf 16175145189)) (node (lf 3195157) (lf 909834882774548548) (lf 3195157) (lf 3195157))) (node (node (lf 1564823) (lf 864791188308672528) (lf 1564823) (lf 1564823)) (node (lf 131405532717255) (lf 1826828) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209296) (lf 990885382684229668) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3293515)) (node (node (lf 33538124898317) (lf 9150548916650155622428) (lf 33538124898317) (lf 33538124898317)) (node (lf 1108007568553951382) (lf 14966882372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528305946681) (lf 101166478721066) (lf 66528305946681) (lf 66528305946681)) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 107214061436974) (lf 24740957921293) (lf 24740957921293)) (node (lf 9224227824150620029098) (lf 9298276000423524368428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1597603) (lf 120952655151192) (lf 1597603) (lf 1597603)) (node (lf 2105583) (lf 127558113624156) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 1080981571400237142) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259480481796) (lf 981890278326222912) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 828743699055018004) (lf 16846250155) (lf 16846250155)) (node (lf 3227941) (lf 127550328864848) (lf 3227941) (lf 3227941))) (node (node (lf 352291) (lf 138546787287056) (lf 352291) (lf 352291)) (node (lf 63228026200147) (lf 1004410478975811604) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 1098979471933243428) (lf 7718199347) (lf 7718199347)) (lf 3359063)) (node (node (lf 61026049810471) (lf 1080958476085461032) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626072694859) (lf 15838576735) (lf 67626072694859) (lf 67626072694859)) (node (lf 1121531563521933496) (lf 1098971775352111146) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 3506559))) (node (node (node (lf 1225023080250851340) (lf 1597536) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 106115557187741) (lf 138550948364346) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676933) (lf 1044916484389896204) (lf 15906676933) (lf 15906676933)) (node (lf 8658067521) (lf 990893079265935416) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280076) (lf 927827290380009488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1908935) (lf 8855419053356566134862) (lf 1908935) (lf 1908935)) (node (lf 16175177957) (lf 7231889370199221420052) (lf 16175177957) (lf 16175177957)) (lf 3506479)) (node (node (lf 100067236438178) (lf 94568469331996) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933972369477) (lf 122609103093796) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724918087124272316500) (lf 127550328864804) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3375457)) (node (node (lf 11289920813158002606098) (lf 1080963973643681832) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605909) (lf 1044938474623066172) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 120958627840056) (lf 16846119099) (lf 16846119099)) (lf 105564055535632))) (node (node (node (lf 14161240211) (lf 927843788759089210) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 16107044948) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 11140382732) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 990895278289190972) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 94563637493776) (lf 778273) (lf 778273)) (node (lf 14832722117) (lf 138546787385428) (lf 14832722117) (lf 14832722117)) (node (lf 16175194343) (lf 8117450179329202356244) (lf 16175194343) (lf 16175194343)) (lf 3547567)) (node (node (lf 96218878664843) (lf 864776895999770652) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995510293) (lf 1044926379995160614) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 11140792358) (lf 7986798647) (lf 7986798647)) (lf 3178861)) (node (node (lf 101717107859607) (lf 117654187327528) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 1004413780866187334) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 13153992772) (lf 139105067245805) (lf 139105067245805)) (lf 837759151358033948))))) (node (node (node (node (node (lf 548869) (lf 981891931620196380) (lf 548869) (lf 548869)) (node (lf 9076653869361651925142) (lf 95669054717996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 990900776048754758) (lf 1827023) (lf 1827023)) (node (lf 139105067049149) (lf 129755526299716) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1243008891726479364) (lf 107214866743354) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564855) (lf 136353804124246) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 12348489740) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178765) (lf 8117513251714218213436) (lf 3178765) (lf 3178765))) (node (node (lf 516111) (lf 12214255632) (lf 516111) (lf 516111)) (node (lf 14765605060) (lf 1080983764853325914) (lf 14765605060) (lf 14765605060)) (node (lf 16040911055) (lf 8707809040083765051412) (lf 16040911055) (lf 16040911055)) (lf 3293509)) (node (node (lf 129205167055019) (lf 927827290783072284) (lf 129205167055019) (lf 129205167055019)) (node (lf 102762974726248130400518164) (lf 1004410480452206634) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 8117396146029278461990) (lf 16712130743) (lf 16712130743)) (lf 3285391))) (node (node (node (lf 2885787659) (lf 864785697394393132) (lf 2885787659) (lf 2885787659)) (node (lf 32439015923739) (lf 9150449846254446313516) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 14965997648) (lf 1876163) (lf 1876163)) (node (lf 9445872510601273245884) (lf 15838576720) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1237141) (lf 1117005970372755534) (lf 1237141) (lf 1237141)) (node (lf 565315) (lf 1116992771199860790) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 1098986069003108364) (lf 7315742795) (lf 7315742795)) (node (lf 3375389) (lf 990899676335767620) (lf 3375389) (lf 3375389))) (node (node (lf 4362346525) (lf 105558753935376) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998050958) (lf 122609640030220) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731837160) (lf 13288128548) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3178833)) (node (node (lf 59926403915789) (lf 1134992876326617116) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769431) (lf 778320) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 120957688315946) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 3219847))) (node (node (node (lf 9887652997286160605188) (lf 12886237248) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 35738222026797) (lf 105565330604086) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258181) (lf 1098999263142838335) (lf 7047258181) (lf 7047258181)) (node (lf 2056415) (lf 134156257230956) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 1135026963804553306) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 9298276011418640646208) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930661) (lf 945837291111481364) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326247) (lf 1098993765584666706) (lf 3326247) (lf 3326247))) (node (node (lf 24741763391493) (lf 1135026961187029008) (lf 24741763391493) (lf 24741763391493)) (node (lf 102158438020455122562727954) (lf 1044916484390510612) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 945863679390810148) (lf 16577880275) (lf 16577880275)) (lf 3211609)) (node (node (lf 131403384971431) (lf 12214255656) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 1004411580500721714) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 11946098738) (lf 8389615675) (lf 8389615675)) (lf 107212852920336))) (node (node (node (lf 3422724115) (lf 16644333688) (lf 3422724115) (lf 3422724115)) (node (lf 106115557073053) (lf 12885688384) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047274567) (lf 97859890610188) (lf 7047274567) (lf 7047274567)) (node (lf 8657969217) (lf 1098979471933505592) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682645) (lf 94560953106448) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175256455500754599946) (lf 9298239990318203011150) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484325) (lf 115458653700116) (lf 16980484325) (lf 16980484325)) (lf 3211577)) (node (node (lf 57727112241189) (lf 113260167282716) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995624981) (lf 127550328922148) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 1099005860212703268) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3514795)) (node (node (lf 133603213598867) (lf 1135012667535654952) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057693) (lf 122608700489796) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 108864268189756) (lf 68727732019293) (lf 68727732019293)) (lf 117660831105040)))) (node (node (node (node (lf 1597579) (lf 1135014318951071772) (lf 1597579) (lf 1597579)) (node (lf 35737953558569) (lf 105564659515436) (lf 35737953558569) (lf 35737953558569)) (node (lf 106390194929471084095537184) (lf 1098987168514752575) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224653533) (lf 120959567364166) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182981046450943836164) (lf 927848738507571264) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705601592) (lf 138553095848026) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196222757368004648) (lf 14093533196) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326221) (lf 1062952873400926268) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 688144) (lf 1319063) (lf 1319063)) (node (lf 15839494340) (lf 9298276037806919712880) (lf 15839494340) (lf 15839494340)) (node (lf 1974385) (lf 11140382756) (lf 1974385) (lf 1974385)) (lf 3227975)) (node (node (lf 8633859947400709554314) (lf 963856087936303132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106488855) (lf 12819251250) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 882796792335859750) (lf 16577781943) (lf 16577781943)) (lf 3506545))) (node (node (node (lf 13624270987) (lf 1080958479508570156) (lf 13624270987) (lf 13624270987)) (node (lf 103916399648923) (lf 927836087681400876) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 115455096979538) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 127557442535506) (lf 1056863) (lf 1056863))) (node (node (lf 12416458901) (lf 10939531348) (lf 12416458901) (lf 12416458901)) (node (lf 1614019) (lf 1135009369001033786) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 129749620555788) (lf 16040960235) (lf 16040960235)) (node (lf 3522845) (lf 9003074065242245660740) (lf 3522845) (lf 3522845))) (node (node (lf 6510092321) (lf 963883575726948368) (lf 6510092321) (lf 6510092321)) (node (lf 53331750412305) (lf 129757338238988) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663525096) (lf 720932) (lf 140753663525096) (lf 140753663525096)) (lf 3162451)) (node (node (lf 130304812884139) (lf 11543085096) (lf 130304812884139) (lf 130304812884139)) (node (lf 1549304248486510676) (lf 778328) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141303956283625) (lf 9002839863767970807850) (lf 141303956283625) (lf 141303956283625)) (lf 3441021))) (node (node (node (lf 5301985295) (lf 1335380) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860077) (lf 136351656640566) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 747678904554258444) (lf 7315693605) (lf 7315693605)) (node (lf 2023615) (lf 8560136028093227171896) (lf 2023615) (lf 2023615))) (node (node (lf 14698373275) (lf 136352529055840) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 1080977167783460942) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788191944845590572) (lf 1062930883167944724) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244331) (lf 1099008059235991640) (lf 3244331) (lf 3244331))) (node (node (lf 10773348921001831055364) (lf 1135039055815114768) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361344659) (lf 122606686879780) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 1098986069003108388) (lf 16309182643) (lf 16309182643)) (lf 3440987)) (node (node (lf 1071961176664260774) (lf 688168) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029675162) (lf 1062947375842844722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 103366441533496) (lf 16980599019) (lf 16980599019)) (lf 286736))) (node (node (node (lf 10134659219) (lf 927848737836482614) (lf 10134659219) (lf 10134659219)) (node (lf 864795044787617948) (lf 13825114190) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6912794663) (lf 111055640756236) (lf 6912794663) (lf 6912794663)) (node (lf 17249050817) (lf 7748515319844572790844) (lf 17249050817) (lf 17249050817))) (node (node (lf 990879889489084564) (lf 113254932480016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15772278987) (lf 1117010363385823316) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 129752305074196) (lf 1957999) (lf 1957999)) (lf 3506491)) (node (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (node (lf 51133264076869) (lf 12819152934) (lf 51133264076869) (lf 51133264076869)) (node (lf 138554908754148) (lf 101166210285606) (lf 138554908754148) (lf 138554908754148)) (lf 3309923)) (node (node (lf 1089973376418857106) (lf 1117005965339246632) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16980353243) (lf 122608700555332) (lf 16980353243) (lf 16980353243)) (node (lf 68727329235005) (lf 12617187388) (lf 68727329235005) (lf 68727329235005)) (lf 13087014928)))) (node (node (node (node (lf 1409392645) (lf 113262784528424) (lf 1409392645) (lf 1409392645)) (node (lf 1405189058732695606) (lf 119858310889516) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942181) (lf 111057050468426) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 13556711498) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1237015) (lf 1135012670153392192) (lf 1237015) (lf 1237015)) (node (lf 106115557171361) (lf 136355548954736) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175145191) (lf 15838576652) (lf 16175145191) (lf 16175145191)) (node (lf 3490065) (lf 9003002003250161090620) (lf 3490065) (lf 3490065))) (node (node (lf 1269903) (lf 16107044880) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 122606686879756) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242088) (lf 93463857414180) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162443)) (node (node (lf 33538124898341) (lf 1116978477548601372) (lf 33538124898341) (lf 33538124898341)) (node (lf 118211661586583) (lf 14966816828) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295481) (lf 8560235097389424853030) (lf 66528440295481) (lf 66528440295481)) (lf 3277173))) (node (node (node (lf 909820593553129611) (lf 927848737299611694) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 102816351084699) (lf 8855401020266358947884) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 1062964968028889170) (lf 1925283) (lf 1925283)) (node (lf 115457138689183988937637950) (lf 15570108504) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 981902379597906006) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 9150512907644345892928) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 747678904554389524) (lf 16040943819) (lf 16040943819)) (node (lf 3522847) (lf 9002956974950468698186) (lf 3522847) (lf 3522847))) (node (node (lf 1335331) (lf 119852807913488) (lf 1335331) (lf 1335331)) (node (lf 1513262256791076880) (lf 9932890132) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7852679219) (lf 16375513124) (lf 7852679219) (lf 7852679219)) (lf 3391829)) (node (node (lf 129754989961386) (lf 963864884028997672) (lf 129754989961386) (lf 129754989961386)) (node (lf 51133398278219) (lf 15570821224) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 1062942977796210730) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 3383707))) (node (node (node (lf 113261375774858) (lf 14631067738) (lf 113261375774858) (lf 113261375774858)) (node (lf 68723839311901) (lf 12483035194) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 81369229328396) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 882806687940509752) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 10469212176) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575865442498) (lf 8855401038958056620110) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980484331) (lf 8560036929110215540756) (lf 16980484331) (lf 16980484331)) (lf 3359023)) (node (node (lf 56628003282983) (lf 963856087935942684) (lf 56628003282983) (lf 56628003282983)) (node (lf 1089990970752647314) (lf 1826852) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867093) (lf 115454627168292) (lf 68727597867093) (lf 68727597867093)) (lf 3244381)) (node (node (lf 1466419) (lf 16643981352) (lf 1466419) (lf 1466419)) (node (lf 53332555817045) (lf 1062972119954849848) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 12348686392) (lf 16846315707) (lf 16846315707)) (lf 107214597963792))) (node (node (node (lf 12013723795) (lf 107214598307894) (lf 12013723795) (lf 12013723795)) (node (lf 1135011022429847708) (lf 14362001492) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040911047) (lf 120952453365772) (lf 16040911047) (lf 16040911047)) (node (lf 3162371) (lf 8707755018878469062716) (lf 3162371) (lf 3162371))) (node (node (lf 990895282853224596) (lf 131948911853584) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 15772246155) (lf 1135026961187029076) (lf 15772246155) (lf 15772246155)) (node (lf 7449927727) (lf 846758099712180244) (lf 7449927727) (lf 7449927727)) (lf 3473729)) (node (node (lf 90068884478223274941366282) (lf 837755299040804892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 1004411579695415334) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 111061815083046) (lf 8121147495) (lf 8121147495)) (lf 3228009)) (node (node (lf 65424633159703) (lf 131948912214056) (lf 65424633159703) (lf 65424633159703)) (node (lf 138553297944732) (lf 1098986069003108415) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672121417788) (lf 134153036005436) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 10940022812)))) (node (node (node (node (lf 4630683653) (lf 11544059948) (lf 4630683653) (lf 4630683653)) (node (lf 16711688377) (lf 138550008840236) (lf 16711688377) (lf 16711688377)) (node (lf 106994141370981130044981282) (lf 1044946171204460618) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131196) (lf 14093533264) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1761431) (lf 113260637192270) (lf 1761431) (lf 1761431)) (node (lf 9445602264933595545760) (lf 864791190456238134) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016101) (lf 1098979471933243404) (lf 16712016101) (lf 16712016101)) (node (lf 3227925) (lf 945863679793578052) (lf 3227925) (lf 3227925))) (node (node (lf 1826967) (lf 100061195714576) (lf 1826967) (lf 1826967)) (node (lf 131405532717199) (lf 122608700391436) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132188991568) (lf 11945787428) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3342667)) (node (node (lf 59927477723179) (lf 981870487116922908) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568553853078) (lf 14966898758) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66527500640313) (lf 103365502009386) (lf 66527500640313) (lf 66527500640313)) (lf 3424633))) (node (node (node (lf 24740957888517) (lf 12215148598) (lf 24740957888517) (lf 24740957888517)) (node (lf 9224227824150620029082) (lf 11677630510) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 122610311200856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105567) (lf 129757136912476) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 1135024766928781398) (lf 10537361555) (lf 10537361555)) (node (lf 11953940565910645915652) (lf 1080969471202164800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 846758097832935444) (lf 15772246187) (lf 15772246187)) (node (lf 3260709) (lf 134148203937872) (lf 3260709) (lf 3260709))) (node (node (lf 417827) (lf 117654187327504) (lf 417827) (lf 417827)) (node (lf 63227623530515) (lf 122605479264276) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577896691) (lf 103359462211620) (lf 16577896691) (lf 16577896691)) (lf 3408215)) (node (node (lf 11142328850567594852390) (lf 1135001672419213352) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 104576584825608357357961290) (lf 15839518828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315186360) (lf 9003001993354556440618) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 3539327))) (node (node (node (lf 10035389081661512728588) (lf 16107044899) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 139101174472891) (lf 113262583201856) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547845) (lf 1062930883167813644) (lf 16443547845) (lf 16443547845)) (node (lf 8658034801) (lf 1044936275599687736) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186389) (lf 85767544340496) (lf 103914386186389) (lf 103914386186389)) (node (lf 1908933) (lf 9298140911126400680014) (lf 1908933) (lf 1908933)) (node (lf 132507057823917) (lf 101165002326036) (lf 132507057823917) (lf 132507057823917)) (lf 3162419)) (node (node (lf 126455515504802) (lf 774704903452196892) (lf 126455515504802) (lf 126455515504802)) (node (lf 64327403610195) (lf 122609640030244) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724936101522781798484) (lf 129749620555812) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3408225)) (node (node (lf 11289920815357025861650) (lf 927847081589604392) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398294557) (lf 1062952873400983612) (lf 51133398294557) (lf 51133398294557)) (node (lf 9298289549712696230074) (lf 127555697705016) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 113260637044752))) (node (node (node (lf 14161436819) (lf 927848738104918074) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 16643981396) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 11408850956) (lf 15503777959) (lf 15503777959)) (node (lf 3293443) (lf 1044938474622943292) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 963864884028997648) (lf 221207) (lf 221207)) (node (lf 15906463941) (lf 1117024657037197396) (lf 15906463941) (lf 15906463941)) (node (lf 16175194319) (lf 8707745989688981749780) (lf 16175194319) (lf 16175194319)) (lf 3178821)) (node (node (lf 129204361732267) (lf 864776896805077020) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045589) (lf 1062972118746890278) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 120957419880486) (lf 7986667575) (lf 7986667575)) (lf 3195245)) (node (node (lf 135802102669479) (lf 1117010363385823272) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 122608834707526) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 115461874925636) (lf 139105067245789) (lf 139105067245789)) (lf 864780749122306076))))))
set_option maxRecDepth 524288 in
private def p25897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81e14382069dcf0a1477341eb828a07aa0f7c14503dd064e0a1819285af0ac416b4357856a0d5a1ccc40507310e6e202839a853b0a0c14e429f85060a7a14dc28305353f9e27f8ee887a7100c1e943cf88060f3a1e6c40307990f4620183d09fc30ac47f34fb3843a3f827d3c2b51f4d3e6e0a18f9a887b10f47d94f6f82663dba788c4051e213cfe0a28f3e9e3b0a1c78e41fd828207f26c9c4590ad13366280852c83a315ac53f8d2f19720de469b416182ba058423c81d099a7334c66c8d9906ee364a7fec01f057d3fee0478f7d9efa0afa7fcc459094610b42b446cb8f421b2a3a1c7670e853fde1f38a929e0b3c140ee4ff58a02149a7f9c0c301d93fc62ae82bf1fdf1c1c3cc4fed80ce3efa364cf5b0d913fae09a82a09fd31a8c3cc41cb8caa072c0914fe788fe0b5a7f2c05100290afe15382be9fc710bc0af4fe1850e161c04e82069fbf0fec334840e9fbb33ac6f880d319253f6e7e5852499ab33541af837906ea33e27ecc2491fad335666a836d06d233ea66acd0307023a7a1aac2b506a9334e6698d8f07023352669c37906ea334a7ebc3e51f6d3f5604f8fbc9fa719841ff8fd106761d2c3a687b70f5a1d7439f8f7901f20e4a357c6fd0d5d3ede0978fb69fa302f42e5833b07853f3e2e9823c88270fec2094fcd87520e944fe4fcb89fa13ec21f4fc9850e02741014fc78ec21e7e3d0879e9f8b0fec09483e5081d3f0e23a84a29f8318ec321861c9f7f0a9c00f808d1efa0afa1aac54f06a93ef6202858d05aa0e7a7ddc4051ef605842c6839e9f733824678836b1c650d5603f83549f6f0fec334840f1e920a4a7dac0b906760f027d9c42f02c108fe142823e9f6312a4013841f02ee1dc4369c6f10da53ebe03a83569f5b3e940b04fab86c22d8a6a3cd4706c60d6c6a44d479aae0dbc6a34fa996ca2d7c1ad8b629f4f100c20283509f4b11f423c86549f4705ec11e41dd827e07727d0c1a918c93bfe15a807506a93a1e77f8e869e83174c11f4e879d0e0d847454eff86e60d9c06b8e848daf19b47a04685856a0d5229cceff0dad11b602581c283eb11b429c81f5083e0564342877084830a141204f9f850a174c1204f9d818603ca7cdc4bf006a06420e9c28903a53e66141813305353e5e223848e9f2b073c7c9c5090a0a10fa7c8c38b075d0aee15382ba9f1f190c31c85be9f1b027c1ce4f8b850a15042a282428da30aac25686d11f093e2600d82c09f0f0a142a0854504793e1609e802b02f10b0622682c08e0f1d6c3834f8380d200741b68f131f033c3c04646a38eb61a8a7bfc6190ad53df638486a58de21a927bdc47f1ea93de61d4840e9eef19bc3114f75866604b47b9c04b0d2b1d8c3c6869500c13dc62798281009607027b7c26b0cde0a827b6c4f30992146a7b5c3fb0cca0ccc2084f69854e113415e4f678a6e0de4033808d03ba3d9636f869a9ec73d5c33586548b6b0ac4203840505ad16b62d685b50ca91b7e3d286de9a9b3534229844f1d5d35366a6844b1a9d0d6603f83589e8b09ec7a24f618562015416b4f5f83f23d527a3c27b0cca3d1c7a58f5d8de63d6e3db86d69eb31d7c354c7ad0d511c8677f87209eaf173c2e6843e82bf05040af4f5582820582151c28305453d4e22c85b309453d46080805e9e9f02e41e24f4d89e614727a5c4f302aa070a193c40700aa0c9a7a4c6f90ecb1d9c3b24f4784fe083c7a2c12f05293d0e14285db1e8313ec32a4f3f8a9e01fc0f64f3d8a7e10fc07bc5830ad903d607a810d01ed3cae20f8f2b099d3cee1c08067011d3ce6224814e9e6f11bc01182ce9e6b140429545c1834a05422dec5c10c7616f2799c66d0c393cc63c086bc9e5f19e437f4f2d883e3cae3be87a50ed53ca609c8019034e0542793c1a71e4b145425384cc9e4704c405a4f218466048a78fc7030f031e743c0467d8cfa1e5c2af4f1d8b22029410347178e2e1e9437f4f1b8e2e1e9435c4f19815a029c0914f178a46148432a4f158a9a17740f74f1388a60542788c591014a0e72787c6bf0d431e1c3504f0d8b5216bc32a4f0b89fe14aa784c50103a514be2e883ce83fb11d40fe81608a5314a431e852e9e0f129c267406f80e201bc0914f058dbe1e943c943278a160c9a76dc28903a1189e203850b0655189631286390c4d1c760a28eda800f001c001871c8d8f101c19346858d0a1b1a781c6c50e271d6c3894f018c6e14743da8eff8f6e1e22385c7a50e2d19e633c870a8d9b1e943664efd8e1a1c62374c6850dd11cce33e87329df7001c000846705991dd6247867b8cf61dd277cc48f08361562386c67b0e191c7625382e88da30ba434086d08dc31c5c3d2877c839b0a240e646818d021c72367c6e10f3a1b3a77bc07501293bd63c686949de7028c00a40a181420052778c09b00290a8614182a09ddf174406283ce9ddb012c0304eeb8a56115c2964ee988060bb41934ee784ba04cc1504107820e04042e3822b0bee1bac3db87a8852709ec1494ee580e607b22b8c03d00b515ae2b884250ad53b8e63f81a71b553b866328d350342345276fc1a719313b7649d8939074e24d272acedd06b60dbc72a4edd9cae0d8c7314edb80e615140f64ed9821e04540794ed78222045c079414d8272053276acdf50a2a37ca769c35d06de3412768c2a706ee0aea0cfc19f034a3452148c12f0521) (q (ReplayFast.packedGroup 6 0xf9c01e85d70caa15248088301192540463638327022e014c0c782429fef3fdc2084f51952604b432d824507ce10443af87630d523bd47a8803d20213d467a880dca0c311d40af41018202016a82fc0c507a1413605c83e1208717141e2503b848a2a5c821903b04d629ac3338a93025e0a4c37c876512320ccc7b5841314fe0e8c1b7837106b60f5c5438dfd1c52387c54682c3069215b281dca97048a25c481d8a6b024e2a4c826902920614176546905b85da0f4282cc44f034e3ca482bcf31099d40ee4b89043048a09a412f8a93152e296c05b8919143a00f4814903aa0ab05c46d1503b825240ea824c3ef05da0c2a821c24515362a4c8218a6b025e4124829cfbb206141268268a96a0872a5c54d9049152609141338a1d0992413448c8fbb208541461768326a08719648218f6a820f171c2fb81070f523d6c0e05049952e2a6c32c824512e2412454983e702521044818904314d61324808d0111439413e3c7851ca09b0ccc48c504b85a20c92824ca970a3e2462316c64b073d147e1998a928a33147c3168518a08f04a42085045824e4102821c75f0ec61e5c3c585f70c66146a820c6670525074648c81d1152640dc695503f8d2e1be281ec669052540ee7b590399eb2037281bc32f06662a5c53a903589c23c2a819c4110eca1b72818c669052640be7a48410a05b013418c502b8f161472814c3e514fd409e7f78560a04b17441e850238df61e42810cddb06ea374280fd0170825407605c85c520370cec1e150198822405e3b2878ea02b140476d50138a163b6a808c75f0f2e1d74375824504b6296c05b85c7045617dc0b784c30369403e0308ff19fe21472355cef50d5540363998704a00717141e14ff78bee3e863cb875e96cb1a547b541d1953607448018a6b1f422a4c7dd89d715361974097824505261be43b284111fbe04c443488671fee083c5278287013a02d448c809301d6037c197801516ca29d402981229fef34ec2b58a7f01d634f41bc8cbc9f43400c5358fa104f11b4e36986b69f432a6c4b88ff70cba049c12282930df21d94549841112323dac1978fa0a0171db43ae5009818a2a32803c133054519fe33f86b4a00b115c251500383a2400609a82a29fe31a643c84fd389fe0ca2080c10101b93f462288ff0883f1e1c20f4fc388ae3f0a7ddc3e314fd3ed627f85249f630b441cf4fad8b8a1e727d1c04d00c13e8653a8a971f2b13947854f839a4a114469b4f798cb60f9c2074f6d86d2338a0e8c0b103a13d9e28081ce9e9f01fc2a781ee9e7717d422585f683970a240e54f39827a3ec277cc4451df105860a081609e2715e47e941f5827607d2776c2891f293b460a08fac8f7f04fc7b347bd82823eea3ddc3fd1f691ee63308f788f6f19647b64571824a15c23d6c3fd1fa11b5e2e786d68da300ac36847ab834a3e82236c28108d91e9e1448fa28f4b04e47c142c1854e0b023d0c6750a551e761fe8f4e8f1b0074789476782723ce23adc01f1e750a5613d829483830a040e04179827a05e20bbc13d02ed1d4e0958eec88230fec20842cb85520b2a167c2a9059d056609d815883870a040e142e985560ba20dfc281037d053e09c814e829704e40a54151827205420efc13f03bd076e09f81da852309ec148428f84f60a3a146c27b05190af615382bc8dfb007c76842b9854e0ae21a2c2ad06890b3615482cc86870ab41a143c187fa0f021e2c3fd07890c662008318877f0ff41df46b18dfa1ac237dc6fd0df51a6637e869882171d9c085473b8ece1cea356c7670d591c8e3b387228de31d9c3a946978ece1a5a005c6f100151b0e37886c28d1f1bc434746e58de21b9233fc75b0cfd1a363ad868c8f171e343c546db8f1a1b6a39cc7a10e711d063d087408f2f1eb43d5474d8f5a1d3239bc7ad0e6d1bb63d686ec8dab1eb436a476d8f6e1db2341c7b70d051d2e3db874a8e7b1edc39e46eb8f6e1baa3c3c7870f2d1d663c387588e931e1c3a447578f3a1d5a395c79d0e551c6e3ce871a8d131e7434447478f4e1d1a394c7a70e511b9e3d386e68ed71e943b546778f4a19da397c7a50e5d18de3df86368f6b1ee431b47718f7a18da3b7c7bb0c6d1db63da8636883f1db420f476b8ed6107a35bc771083d1ad63b7841e82171ad408546b38d66042a358c6b702151a0e358810a80171a0c005467f8cfe002a33bc6770015170609c844b0b8108a613e8228845709f411543c387fa0f0a1c8c3ff07210e4e1ff8392872b0ffc1ca431b88020c6a173c2ab05cd0bae15582ea85cb0aac1724347855a0d1a207c3fb081d102e1fd840a881b0fec2064ed386ee3b4a7efc12f1fbd3f3e1428fce8a5f100c2974f8d880a3e327a0c2851e813ebe15a8fae9fff11fc7af4f6b825a3daa7a2c6691e893e162568f8486b3153c1ac4f29889e3ca278ac1451e293cde1548f369e130a247844eef87e63bba0e7c289039d075614481d48657101c195418b8286062a0c7c143031d06360a1818c8797100c1e542fb85660bea772c1451dc90c9620383248647101c1914329880e0ca2102c28704090826143820884170a1c1054351856a0d42121c285048508f6142823c84770a1411d41638282058a0c8c143032107a60a281e883db05140f64353856a0d4a0aec14102b90e8620283a0873f10141cf439d880a0e72101c2870405) (ReplayFast.packedGroup 6 0x293e0808a9307ea2a6c32d83f1151a171453f83d5218629ac0978fb705260e8c37c86f5150e1bc43cb85f506be0efc17189190bda0ccc1978a9714ea13fc522c2d10645275e22c856c8203040448c86ada1861ab24b8c4e30a551ab653585ed15260ccc1978a9714ea19b427084ff218a14941448287092e2914527822102c6275c107815516e5040654d8919152625c48618a6b024e422c37c86f10eca17b4199832f07ce3f7c54b8a7509fe040435650c3a1862462862c5ed00b221a4433832f14ea101c27f84e10a4a125c24e8f570c3e423432a50c3826a147c54b867500b20a8228fc51f0bd9430604e80b4a06304bc81850b3884610cc2b650958e821d82819c74d0ebd1e46026805e8bdb17b43c847b7a0ce0afa3cece27034a34aa3c8ca1d00b240222f6c79d1232430454980591bd629ac2f68a452166296c12587b68bdb29ac3348c8d212a01640258791152e17b433684e30a5606dc277864502de188c0e083d5206517b664690950f222a5c02c8deb1536139471385ed0ad638a2860c9710f3a29ac02c8deb04ae1ede54d805909d606e23cec91900b21e743db8a1d201337ac69581a319191ede02c813321522a5c7b78a930f6e291483f8a5b153640247b5875d0e96388c54d85c700b237ac1f88a8d14fe15ac05e83c31c520da42f68dfd0606389a3cec79d152e016485fc6751fd5420602c84e503711e764b8805912321e7450e8deb04b2420c54d507fa10205ec150810d022241fa847c6451e5d1e764b8908f148a2a4c02c8deb0cca25c464680d91ed61d743b1874b0f161e7453a84f10a36130c0dc479d864e142c02a82e305da3cbc5468a5b0b961e72847c059152637ac3328c8d211e03647b5507d816e41f285ec0bf0182005285dc0c7024541f6128907c8d673bd435950b98f12146a85bc0c31f3d4286279804b0eba1d8c7ad8ef50f163dc4850805ea16b18ec32186228f0b1a3c3c250b382f606c2858c1711b3d42be2c48654a15b13e418c50ab8a921952854c133214f19d415050a589f20702851c1331f3942860d0851aa13f123c84ec67b0d75426e37c87650825426634086b4a12f006c0225095825a2a4a7ddc5db04811e463db8a6b0cca13cc7dd8a1d212a146c3c487911eb61bec7b8819d207942560d481a1207a3d747b84fbb8cca012c02c908f1ed63eec54d90931ee205bc27581b6a1271b74848c69700c11ede7b78a9b0266199402c90091ed61d8c847878b0f6e2872804c05907aa0f6480480f2a11f13cc3ae87631eb61e2c7b8851b02de130c0db508d8a7e15b2845c2570cba0a4a844c125210a15f6128857ca10f012c02f508587ce196c20850838cde3faa840c17b0c7218f412081171e5d41fe7978645048141f62e3822aa0f712d40c646ad8d5a0c8a83cc6750a5941de14985f720eb1e5c37a50358cda40d2839c171045541c634786b6a0df174482dc0c520b5407e80f851aa0cb00f4832506d839a074c2828190a0d71154834c0210572053c833c6c30e114196025817100be3dc4831cf5b0d214176027831aa0a717741e9503b8afe02641ca457d8b8e02dc13e83e70cb604a41fd875d0ebe1bac3548797045608a406d80dd0bee17d479d8027095214dc03384cd0efa1b3436f876b02ee07742be84f70ed940de1999030a05b0274103502989e240b2808c293207e017a7d6c5d7018e079c1214f2f82f63b6a640d0230a351abe35787b283a302f42e5822a828f32040d38dba80b340ec02c866d03a2051c2708fad12e209941368f2e9f5b2a4c8148a930252016481d84e1028e19b40e88245206229ac134825f1e5f28747138f350a56066c27d818d1b45051e81d80590cda2a4c81b891880b30164549814714d604bc54d824520a51b2e17182ed151a17141df85f506be29fa2e1c0930029016602c8a93028e2a6c7978271018624641978a750b860f541ec86ca8b872a4c0a38059048a40ec54d8a6b025e40f4797827112320cbc53a80c3143a1bd43cb86f90d2e196c7db8fad2022130c2fb85c30b8a4172808c4ff0a5238fc16e8d310652069c024805a9f5b091407583f1151a29fc2e285f70bea130c1bc83750a520b7c6714f2f848a2a4c0a38a6b025e016481e86f31eb640ec13084e51e5e14a431e8919065e29d416e832306520bbc1788055032606d202cca93028e2a6c4b8827904e60f9c02c46ad85a22a1c1d18a7e82030b8c1768fad151901661228a9314d604bc81e86f31eb61be435686f10d2e40ec48c832f14ea139427f8529020201640da816f02f60b74522832303820b8c17686330f3a2a327a8c09d04113cbe81d84e50a563cd478584ef148a29d40da804f02de07020a3ca9b028e3d445498f2f1f76388a797c25d14b6099c50e903b0cea0744549824507aa24640968c8d03323cba7a8c147153625c47a889189e5f171c32d83f1151a29fc05e822b0dde1bac3b286f10f52103c1e1835f0be91b2e54685dd20b5051e81d8a9312320cbc53a84ff153619d40e882830cb6275c122886910ce3c2c775852d098613942698497143a10fc0a48147202209740998a5b0546171c10690631f76120c549832f0cb6275c12285f70f5e1b2c16f82dd02da380c707802308de0af479782cca0c7171c26183d507e20c042fb8a8d14fe0c8c3d882d10de21eb45435011943a101c54d897104ee))) (q (q (ReplayFast.packedGroup 6 0xe2c1898ac8a397008c23782cca393101453b51c787ea03c22dacfa7085a16d238dc71b22fd19f633e8704a38b0cb4579499182260464201808301aa03bc1db8367132146e68dc808ca387100c4cc8af707b62bf28e0c22304e546fe2018407006a12fc17d51bd80e646ee2a281eea3731a8438282baa36f18641fb51b58bc20fda37ec6a10e0a1bf22f9d0750be546ce1168270a36310142018358a35f08b413751a3811a3fa42af50a588a23efa027c04f214924be2028407234624bc56b832f128146b63a38700a3570cbc49a51a98ca218fc29351a78cce13c40958331205740ac14a51a58cca0ccc7b590170a3924be2028407065a0ccc49751a3880a101c56a8b03066224fa815d02b0ded468628784eca33f1014201919aa33b150c7d3519b80ea0d4a1acc2b506b1466630d80eb07ed2c5e5908fe1162d465e4cc83d9132146562ee80cf048141de32e85c520ed464e09a821f054546461fd83e30aae1ee47e385a2a31f19c42df4f6580ce14dc0468f6503bd0406080848ca25b1114896518d844606428c5c4751ebd10760d3878c868f10741a351358052129c89a468b8d421a2a898c22d1f353cb67969130a31316641d551878ba20f2a8c2c59909113bf62218efd213b42740a6518384da06e28c0c22d03dd45fe01484a705d145f62e9861ea2f707e40f64f819f023ca2869c59121a545e60c080cb047545de03681df22de05428bad00d057d45ce1da82eaa2e30f1c7d750df8042437a8b7c6df0d7145ae036916aa2db115401081508f6f115401087b6a2d714f41a351698c2a459e22d856ea2cb115401082bca2c712a426751158496283a7cbc45b22291de67cb87790e0e0ae235bc6e50d6d289612b8a24a2c3108c8a4515f895213328aec3690ab9456e0d3814ca2b300a41db82ea9e633cc42664efd88ce14542464b6fa1f62dba0bcc22502f1001e18980071dfa3bea8abc313095a1a1c38582e8a2ab3bf41744f47809e3d1a8a9c5430d09445e88b814c9f0b1c4c35a46d3895a1b4c7c25151a1f214e4236514f8e0a14dc3c3855ca29b0e047f6510b8042442c0a7514b8b3601628a4c4330ad1451e30b856ea2171aec33d910aa28b009c0205141897e00d40c9513b889205ac8a04733888a44ea388c7330e21450e2249141a13e1d9a89fc453029d44f6200804f0215443e033910ea27714dc8965139894216da89bc42b02c544d635c86c10d7a1c2c346878105d2010419884cca2571154010912aa25300a489447b78f6e0542899c467059544c628a84cca25f00ac25682eaa25b16641bc855ca257445c0a851298d821a3402246cf8a86159a344c689008105e6001800502f21b3c0ef5127850a0a2483d5125811a3fa42ae51238a8a07aa890c24914b9447e3c28044a23b009c02246898d121af288dc6170ad544660a791178d821c1c15e51158a8618542b7511392ca258c1258972a223166402c510f811a3c3c3b3510d81aa25a2885c4671f2d44262ce8058a20f14f40368344a20b05442ae87870d7d440e0688272a20314dc2ae50ff8a863eba87ec2dd073d43ee143828902b943e6279851aa1ef09f42e3876ca1eb044408b80eca023199c0959010a0cf008415c906702993376010801d19b943ce0a18141039d43c61a683a0a157153485545f78b8e17da48cc0151fca2462877c1110d8d42b602790aca1db18ec3258526a1d700bc18450e9826a0a6a873c0cf0bba0f3a546c65b1519439681f8294845302dc2e38228a1c7196c1ec8410a1c3099c1504791825a0cbc3c849fb87ce27ea86fc455057d437669a816b1c85436e1f083df15f940e609480b907b640e420750d9992a069c69950d7990e069c69050d59a5e38e40d38c90a1a702941d04a878b8a2a1a868c07d00f2048a867c0f31f3a03040c84eeb850a030c0914ae581860902570c6390bae176c775843e929b2b44197893a926324c4585894d065e2b92498c93106660cc4570493192920cb449850cd8a16015419450cb83322d4a864cd23191206646cf50c7848e07460b881d0a07b05c412385cb017a40f411586ed0de9147e28f82bca18b12d40c750b784ca42da861c12f207941be1f7906ea173030c7a050998a8a15b2840c12b1ee2199c7ad86f3052941fe01e8c64943b172c50e46b38eda42e202fc6b300bd3e867d080c903d1404e22d856894d7142c5354ff7839a046c1054fa19e7e3e840f54fe7897a06427d0c54d079d2dce101858b03dd2a6e03981e8952f02941cf4a93813e0e7a546c40f1f4217d2083c171020d2a1e32d8ff694eb0ad415983cc94d701540e94a1d82e23dc450e822a94b70bd406683d0949f0f4408b86c6943b1bb436c491982fa3b6a434c09f1f61219e08b83d08f430c6c18c846721320baa356c25b20fd192602a90128bdb1c2415e451f891e040633d870080b3246408086ad153604c40808a4f00b2147c7ce8a5a8a3f147c2f68a93065e29d427f8649049e092c50e8a6b0d9713943d04649949e147c549805912321b2c54d866d09c2431432486228d9724640808867022204cc53585ed0a3e2a4c096903d0dea1e5c37c86f10eca196c1978a7509fe3f9c3638a8d07b21b2c7ef48678202293c02c886910ce42f4079451f952e147c48c4a7f85a20ca2527ca4f02020fd454d8a930bda24641998a97218629ac12a90811439) (ReplayFast.packedGroup 6 0x28628c6d0ab03dd45661ed840ea28f09244b6496b849225aa81cc503087d3c9626486590a350c6e026833109e20c6a61fc63d0c8a1872619c66b0b6d2f5e3399192978f04cc14f4b8186c20de41bb8f2517f12dc605c8b70881b0e8c3d6903308192dc609480dc95d314dc0ee499196e2044c08c8483178e46745748b2b18620d0404186bd170203bc2418341187e0354328863f080e26444c9898718320bfc6138525065a26525c0c6510c7e101c24182fd06063064621852517ae309a574cbc7233a2dc4328863f080e120c5748b81164e30cc1a082fd06061af460a8c390a4a30945ebc3130a2a2b3a5c0c4831702020c5eb4b8196e20e2c59c86bd23912ba65b8848317020d6c1c583d5080a044c08c8ae9131e03bc041834115d610245924ae986b60e2c2028ae907b62baa5c0c3d5233a044c08c8483164e0d0406a80830d7a03bc5c08c249f571454189838b15ad2ba6202840307160d6c5744f278716441a4f9c9f3074e27d2792d19d17d53c162a285689dfb069c77e4c49a32e264a600d19d17552fce3309038868f0edc1a39158978f2dc4162848305c12bb628a8aec970310244c94b6d80ce14dc78287328d7b2db48ce86bd06ee0dac61846bd96da467435e8beb06c22fba5b6c6bd16da2fe41bc8bee96db0e041bb8c448d7b2dc45c0830305fa2db435e837906c22f1c8ce8c231662312c0d38f248d7b112460c8b2b184e1af46214bc788922c9c60a8c2518721af618986bd1e4d2db67d58b6316be0de48ce8b6c97032e048ce8bc718920de461f4bc786fe0dcc6224b8197022e7e1b9836718612e066198361187d2dee039809496e32e7c20384051fc22dc25bcc407129a2bea5bbc06906c2023258bc6df027e1dac0ef84a52319106e233846916f6119c234841b228e2e0220dc46708d2106c8ce8b788837476c58b8c0108ce11a420d846105b62ddc7aa8f5f03e22f1c5f9806d03ba1b8c35191d723bf007404651dba3b62c5c600841523bd132e3c084caa3bf475c0348fbe962f119c23491df162e2e028efc46708d20d7c1bc91df16f12c5e2338469090646745bc8361162d300623384690906300458bc341162d477e8cf8b389803047c089808301692de6202840716f23f8460051dd880e29ba8a3c55308ce11a431f864d090616dc8888b7a962f10142038b1697e710142038bf2a28b116c8a3511986b62fba56fcacb07c62b7a796c02122312f5e1a08b1c96ff07e40f54b4b85ae0b8259dc773091128e633c8f36946f07b4121434186822d5a470c3e715e1133e00680948683133c5dc88e123ba0d045a58a39146e467c61c4a39880a101c234846716fd28de2018407089246fc59d8a390cf2006451b814d0d821aec34687070cf6451415e848d17ea0b6c6158c0d06620ccc1658adb06762b3251cd1bf1676006422486b9029a28de0b580b117ad0d0659c91dd099e46fc4708b3b1772194431f8527036a0d048cf8baa868304e422484a9080a101c51b8b9f1fc22dc42348340946f12a4233834197520ab420284030a2a3cb451b8341147147762678b8da37e2e1259dc1a703322e32470c4cf237e23840cc8b8491c300645dc844916761c2415e88e09677100c267840709660bec006802500322ee4224868f0d8601140a680d102d62cec8ebc0b116712cee04a8b3a91c3133c17f8b9c899f238459c8b5723ae00645dc844917422efc0d38f29094e00a426751d780322ee42248303173a0af438486c3233247445cb5199880646628e8c1a323a1427e84f814ca3ab0c4c8e54f25888630b45c08f2506261af63be870b22fd133e20186c10d7a1a343c08045099e46d606891b4a36f167c4984b7f981a3f845bf4fdf81d6100c8db4c29896a064260ec1f316e93026256876a97e711a42338b4f1fc22d6a5a2c54522d12d0e0978669052a3d247ef4af582d626ca470c1130232238457a8b4501de2d345dc863f0c9a2d0c2db859906e230a457d83db132d2bd64708bf3060e475460e919f0c7e193420185b71812475c1db835b15e9475e61d837115f610246124c09880631146188365181130765f988e1060e47548cf84050806475c6228c3b06b630728ebcbb90b3230c41b291d6a3ab467c8ea51db880a101c234846716ea3f845f151cda33e2faa614c40315e92dee202840716f63f846024c1d876e2bc41d38ae8970310142038b811fc23042604c3b715e92fce4708c49233e30cc60e8c0917e630fc1af91cc98130adc18348e19672238418345ed8036011434785ec95bb12d427648e1a33a1014203830b23aa238461f8c331852473456e82db18120e2c1898ad495bb30a461f83a307522b7431f84050c9a101c1898ad9016216fa8e6cc29080a101c16d91cd18112b7616d8c0891c3467420388e1186230942048add23b62b3256ecc2515ba476e18991d985b6300256ec1130232100c2038adb07be0f744c58ae30c2e03ca470c403080e0edc8eb835b184e238416d8c0506262b6c1f1833315be138456e48e1880623841f28944a3af0edc201840715962bc48eb832f126d475e201840515d2309c1c582db17fd47562028c1518323074609835b08122bac1c58bfd85b62ff28e9c3e3151d23860898119080623844a280f307c6185c4a351d1889200640a8516b876e45aa8e7c07303dd46062a291808edf16843cf876ea39b)) (q (ReplayFast.packedGroup 6 0x42e2953cd8102ca34ca952c1671add4a8e23b843e9a2705a40b58d129b0f361c73481671a753b8e934859d0b3e3912770cee11f023b8c0cc8c969d9f059c6c14aa79d9e2a9c65481991aa94a8693e837506ee33c294fc8bd118a0cec4595255a4aa3c4294ec0ab02454a6e69587b71bf949ee1688a969b1b3a346c681671a81409e6978e3702ce35f26d8c1991b6128e651c86fe9e5b11547964fb988a2007c1c0902699cf49ec6738fb8a53332540b38c7c995f32bc6f95297a52e33c41bd8ce2a52f0dfc1be8e089b6f34ac71281671af132be69181671ae1051e0a38cae954f3b3c6db4a9f953e083c10a8aa6a033199480c851a9edb3db4936520188f24802767cecf18e2068468b4f819dc2066c7714dbb80ce3e020a3c1471a36068463a4caf9b7632bc0cc8d5e95833db48204a9f9582084c54f529593c6276c1088a02a13726c484d89baa52705ac6974f6da0463db2764c36106e63b22682c37906e20d7c682529198ca32e406a8d30a04f409c15e528f828606ca6b3c4511acd4a36034836b1f7d4a2e1b48fd0a513114c723528788f2057a942c4692507059c8a14f839f06114c22a8e08872f0e5c1e952818a6e157a93fce3b070233a293ece091c020de4671527b9f720db41c08dfea4f314d42af52778e2e0ba2767c19b1b4527764ee8a04828f066c0a34ecb9d9e0d741ba8eca9d9f3b3c1b48ec4958705145615275834e415a910c54f244149ce2268d4ca4df34ac0d38c8c833f067c93752719a6636a40cd8e429b5736840cd8d24833f067c6d581971a6949be6cf8df50336348a936c667052949ae70091171a5d3db6333851a99cf3db467352699bb638dc2cd8e3aa03f199480f52678cce145c8119040a4933f3c9248f40a4cb06646ad4aaf8af20e424bbcaaf0496095c4bb4aaf955e09244d35263822a046c01b8ef09557194c32884b903262aac0168122a0e3155c1d483e315193af6272925c9247050c0d841598046056246dc5750aee41c246cc8d911b609444914e619f7a10fa46cc24b04ae236272fce5f0b32398272dce5b1d7e166c75e4ac395860052910c07f06ad445e22a911698b7332400c8c5a9587194c328807724412aae0188aaa9553008400e8cfa92ff25fc554825115850b5e23b82d6a4c315140f64ac5a4ae29a255fc6610cc62afa555c4b903252606562898104a22aaa315d2430c55497e0da81b904c2064a92ec1430369495e4b7824914b1489e32986450ca218f492b41c78ca619440e381c9244d3c86329865124a248e4790422f80f608bc0f4525b8972063a92cc0310245495e7d28162a4ab0294920820aa4a7050c0a28891241e21ea928c4b903193fde0a18141028a3fda927c12d065e104a926c42d08661432925c95d04922832102c15f04094926065818ea48f04341505245895e13b27e3c141028a08122d2cfc70b4940e61ff901d0b8a1ed63a687b488e311c42514d078a0e40e22d1c6570aae168a67fcd0706ba33fa921c2b505620e62920c145056a153c21f462b9de60e7a2d3c5430ad916962d3862b0b4948fe0628356a47b04a446d523b87de0f42916c39f245a0e6291cc02d031d1abe2e280b90bea1abc06d5237893a48da1f9c3f320bd48de26e8528a46b0294105523381320e4a918c63d0c9616da917c65b07c6103a916c0a306ad48ae1e883cb01921a12817c669205e0a42914c6650825489e9028122a44b119c8a152238ca61944325820b046e048a910c07b0245487e06780c706ad48760528208829f00840a7521b8f3e168288bc021222d482603d9208a417482c1e84f1b9e360baa90ccbd70ad53d861c087b694e73f847b081cc93cb29cc48b832f152127764f2821113b923de47b88ef242f0cb447a52159e9e082a909c0c1019609da908c3ef0c3919fe033867ea41f033c1214ab5956a0cbc55f520d8af64642902c117240a0732905c0cf018a09da904c22f03dd481e0fe81228d8b1b143898f36a13704bc84d5205846600c483652038466064284dc66921360a42023c4690a3d010e50f80590aae284a001c0470006010a518c32f146148060e3850ca3ff01dc0f649e78dbe077a080c10105791236234848c92a7279c12c895292a326fc4a88257136147f605f80808a3f111c28f51778a7a45da7c0c0191f011b4e15586d2923343cc48c4ae18c8a2b8279cc1a11e713d760958f5c881b0f5c2064efd80323bf2834c44720d147ee00d82bca323195c8c84a8787b22a1a833c45520cd443e00e910ea2a313cc8a8510b888e442a8fcd0d91c853c4e1d38f12a32f43ec768515b88e2465a8acc12922b12dc61ed8b709ffb00648ad441d888e3ff209cc139083947de00d82bea27b0a0489e50db87b6436a81bc12d206d40761ef901c8f770f7c3dd47b987f61ee27a5c2811e9505de0d08176a3eb19d415150f18b1243c2114c2510451422e093908aa10b04a4842505b87e2416a7c4c2a71f111e3609c878c852319a41484eef88063bba8f9c145028647c613891ef84f2030c1214177804e12a40bb51ed88a20afa8f5d06d031547a60758094a3cf10ec21c801480df01bc04a51e585e2014c1924a978b222a5a8f1c47108e61952870c13321c146461d49190a3c303141e751db8c9619142a88fcaa3af045408780eea39312dc17d5197895e115c21f4f5d851a3d742365193865e) (ReplayFast.packedGroup 6 0xb9c01283ff07f60ad417c82b907fe0fec2e0405b85720b9c01283ff07f615c402d85c1055e0ffc1fd82f995d60d2445782f880b70ae402d857106862f02317c3eb15d517061688aea868710041ff82db05be43346058c3506861cc438682cb1e6e11840af8b7c8ae3016c5e085c105be15c22e0cbc1004a0b9c15c82ed0b82016c317863505b20c8c192864b0236014c7d882b9055e0b9c01283ff07f622e4683834f002918d66208379168d18be17682af07fe0fec03a862f07560b4445c80150272296a317c07507e202522ecc2d110d2192c19145c185720b9c169850705da0c8a2b8cc4106be30d21fcc0c900290ec61d8837506e20d7c5f883c717d10ec65f6836906f630bc1e38c3c85f3341c191832905f2046c7f3843e85cf10041fe83ff07f60ec45808adb05ce0fae1cd83990236192c19443b1804a0fec1fe840115b60b9c1ff8b0111820ad48f28ef31fce3ec4325858906460bbc21f43ad86460c94325811b07410eae19183250c8a219a19ad1351e510b96067905285730fec2008a7083b70fbc1e541398baa176421f410387fa0fec54440fd88e6162421f405b978203f4081851508020fec0ed82e500b604e419a913305721c3a19acbe105fa2fea02dc51508020fec19a87270e5a19e43ac913300b60dc46014139888a30f409c8c0685731cac19a41db978203f428a81db08020fec19a872d0e9216641ff83fb0761076e5e080fd02060b6c5f641038a2a1114972810316c103f65d780fd178211140818b9a81fb076c5de82ff1652305c07e87190e1a0b6c15c41db977a0c0c17f8bc103b60dc45968c1b01fa1c64386913305b6301a0edcbc103b61d1433c870b22662c6c07e82db17f50cde259843e85cf10041fe83ff07f62c041688ada85cb10041fd82e5066a1ca438c42b9a266300a0edc3ff07f6462209cc46722661664084c679167500961618b9b178200942208baf02070ffc1fd83750b320ae48d683aa81fb10041fe92fe807714dc0ed40259782110401286ff22ca0ae41ba8b60804b1cbc012836906850096012870b05ca1094220803b01fa0ae4081870481fb0dd41bd80fc82071d643a483ff07f60eb402d80fd987a30bc8b88c16807700ec5aa405b87fa0fec981403b804a0cdc972802122ca1c2436185c10e0a1d6435283fd020603f408483fb0076016c34986a90272132459b838107d603740024139a2ca1c24361878d166d00ee09c8b36804b110431a840107fa03f4084862f16ce00845b4833722ca4b9437f87090e161a943618b1108ae30dc0128b490f1a065428b878f0d2e016c2b8803b0332068c3ad82e717162f7c5e79131184100965898429084e10041fe83f900ea005401282e7179a3082588cb6722ca1bfc38486c30d4a1c2c5c48b47088200845b48c3500ea2c448b286ff0e1610a4213840107fa0fe400a802505ce307c5e6c033005e3c625c4c63508020ff407e81090c5e1e340ca85170f1e1a5c02d8571033200ec0d1875b17120b9c5ee8bcd045a3e6c60f4b6986d24c125b3cb6916cd4c1615f900d06870ff41ff853506852da622b8b68a60717ac1f553018e5e1d12172c40107fa129c172513388020ffc89952ff80520b9a971c0750029398615782c31cc10cde20083fb22ca4b8c19b52e588020fec97241dd8a7a077297ec66f05390f261e4835706a64bee2c48a92a5f30d8c3db52f78cca104297ac333066229c2817c12f205d4bce2b185651a0d4bc614385870ca9125624d8495087d3f9e2c6839e9e1308d47f340518a023c2402881cea5df42ac0f5510588a64412976c86d25d62142903d2071e114bae2ab80588a8f152c2a38654a5d3162432a854b07414b9e33a8cd880a301440c852e5a2ca0cd4971c72b0e054b862a0853f0ca94b7e0928259007a037296ec5d304854b6e2e283dd0be14b6612a8292a5af08fc04085dd0bae0d4296ac4f902aa11b25cacb9517263c5a969c5830b0210fa872c12b21c9403e095804d0cce13c4198900ea5a308747a852cf8942463a872d0e500c14b2e24c92caa59b17442e686431866159491682d51ead104e3328412a597127c7ab52c98cd61872963c2d121993d36243865f00963d3429c8f4a882704b41998412a58b158c61952c38b0a0e7a960c34f07a54afe71d8e4106de3822952d2a5254f4a9c0b581691a1d4af625982fa88f711ec32a52bb81260a247f281230182170a95cd0f3002907560a081d4a56f04ac56052a182560a4a787cf0f010d452622d914909d949fe2a18350a4fb4a8493f927ca52f4a5c7018e41070233aa95ac421085613b2808c33120214a966ef92a51a4144565069115143d4ace7178e0506d633b2958ce031c5a0dac67552af896213b290ac6450c72149a8d3c497093a3d5a052c0a5152e3c4495492149dab3b546f54c818c8a18e42954991893612547ab46b5809e42b439186dc851f26445dc40918cce3204147408b8ce214b2002c091000a022a340ca7d14c2243c8d38a6e867f115c21584b10b5a128a156c2ad05d21c7c340800b067e1ad2951c0d501b233824d4c2b1254525fe12589a892ef25dc4bf52ad992a06646d452ab889a47ea81ec12f20793c4e1eb8f12a40312e49005273898649ca55fc65f157d417627c905c9ffb113c7fe43f38ba20fca90ec59124394aa623f815ea1e3028c87850b984ca)))) (q (q (ReplayFast.packedGroup 6 0x3a9a353c013055e0ad46a38e79012a03ac6ad465b802647a22fbc6430c7216ea0acc46f02b115c615782b519aa3aac686836b1d8d13d62618f80820f093c08342a1825a0ccc80c422987ce04a432d83a3203a40cc20741d985620acc899410ba486496440740998656212492a83d50faa026408581d90ff2213443284f106622054114878f0542438442e8673234a121c02c42a190ca213427888211e4a0fd4436422987aa1d947b5885c83b307c43fc8675086a15c4773843d00a1042e04c884903b21fe4114810a84ff07fc7aa422984362102085c133084e10d48fa8cd909da10e4009800f086a3e6412e819103de3b84085882283b319bc7b787fb026a404204cc84924aa0a843ea832b01320134426409996e21ab43ea83d5013210e400981ef1082042e09a821b013a28ec10340998656042c3568099016e2112085c2b1056a0ffc200917111350266356812520da2f5c04c827f0d06042c35386ef108a21b43d9827f065606ec15285c704a22f0483e822903b2213402c86570af617dc79d863709ea3ce2836c27f024a026435848bfa2fa21521cdd17d117d026604c809710aa0ac415a839a96e320843ea832b10ba213401e832f19190a86424925524f24a8c410821b0cde10e4009800f086a10bc0f68f55248e41b40c881111dc2186c15046ab8d562dc2951c66f001e10d414e825f0c3606447708820a4f330dc424527790ee434c45d47d78fae434c3f348d58cc2102c1d3917d0fcd233e93b88cf0cca235293bc65f0cc2233292cd25911a522961978333114949661ed88c8a30f0acc15a9186a48f19bc12f92471e81495615782b3060d490e92183e107ce230a921c80b07b2201a91ad23507d20f9c458523590060f8c40541b782f606da8c4c585248545f615882b522e3027c1cd45f784a217da0edc2b3056a17440ed516f87e229d2195c50b05620acc02a832aa29b0abc15a8ec31d4e0da47665135855e0ad47618ea706d63422899c4ff064529d60628a74a2631e44831804e8c4f0154313472b88a21caa892c87321a622aa890d1bb1e9e01ec297454b8a960d4285dc21d218142be7bd8a6aa14f0fc4077507582623baa832c2572225414e8909112a07f04d433a901184360a8a7f7c24b20e13ec630786030ca93df61308ff29eef086c7e44f4d9e3203ba11ac4bd046a064a7a4c4af09621952774c2d50b224952758c45b17353aa627484d9087d2ac60e290bb185128ee31d82a294633e4c21f84b51db5154631c8550940319ac2df43c7878e0fda4c0c3f7060d25fe1bb87b692f326044bf897904ae2ac24bfc24912fd240e4818a31147527b64f6832f14013a8e30c830e9cf335246ab836b199139d61bb906a9b8316fc335856e9acf150c1ab4d0b8c9618f42df4cff8ac6159421f4cd984ce3e62620c131257602d24ffc3a9074627fa61ec66f22f930de1349082986b161c1054c1b896a306a617c1af21892f7e228914c869b10cc5ef40a385620b54051839d069a10fa4f1c66d0a5923b62a182f891d723b410888ea93b7278c10889da8dfb007c03383770dfa0232610c63b0c9614b260fc4e30365306e614818d005a074a60bc4ff05ad302e7148e2106ea37f2603c09f0b0a0e72601c3f5061d2fee33884a119b12fc61098a4697db13843368ff497d33df400247ab8f5634d40d18c9697c3164491a4bdf82fe3bb25eec1bb02ed2f3e22f856e979b161c968405da07e01725e0c0b704a2037202dc67300b52ef621184330add2ebe0cc912a9737150c2b74b8b878e43fa5c4c28f25c12df620290ae96d30cc45604571826615c2453c53500d24492447d0b9047e175c2b740fb9b3a37041128dce80c7223c40b8215114d017602e80fb00c51cde1b9837119e10e1e20783870e6e1d7a5b3c04d20210f16208903307892d86179922a96ab0cbc6bc4b498cea0a725a3c5d31eed081695a90048317062c0c6800d04092cee210842d0add2cde0c5802d24b12cb61998f4c96531914328863d23c63d4a2e4c3c3078217241744b1b8cca104c19990a0962704948324335889e0cd2102c42b086607bc10241dd80da0772588c06d22de0772580c0eb03712a362238d66866b00640d3833494ff10ac21184a28e531ca474d4a719cea39ec1898e78948b10c421484a283ab050c0ea48b98b0e081a457d0bd01d9219e2278f311ff91d6e338852a8eb301bc0708f188e9b1d346858ea906d63b123a6ccff06ee0d847514745841e05546b7473fa546314406b8c888e630b7c5dc472da4ee4592395c36923ee3fbc93c47299d6a0da4758472787ce04a4546470d88263d24936463587ba1eb21ccc585073118be3a6873e8a130a2428486548b83150c7c6402587f610040128a7087f303341fc457184ce429a1f5c2ed06110ec683a8292872f0b4c1d54337819e0b941aa83368693033c19bc5dd047d016e10f829c804b009402d42e78bba416a081c5851f610096081802505da2912012c0250236192c190839e804b00941738a7f066e150c1a1c2d107d50cde32582d124590be6159845b066d0b9e774864505ce0454176839706490b9e3258fb085731284296405b87fe0fec541402587fe0fec15c802505a22a0a012c2b917820b9c02d802507620ffc1fd8323064a192c08d8fb11505009615c83ff07f6170401282b907fe0fec31740258572) (q (ReplayFast.packedGroup 6 0x2222205c571055e10e421385671d5603e402c82b3056a155c44582e511920cec1cd43958872109c2b382b325da38721b4c66108150a967208e2d06d2380a07cc40d0ff249541ea83f122fa03e2148c5c7025e3fba07cc2910aee01642b880f9054a22ec43788c310ee0cf43178634854b0a442cb80f990ca01642bb86570b8e09f42b883a1116222b44558873062e02f444c80f90df21dc427c88390132092c242429180b215dc32b85c704fa15c415882b521a6219415283a1116222b445580bd062e226407c86f90ee213e441c809904960a4410a881881f31d943a186f1081e102c82180f906260e5218bc5710656076441c87e51166104c279900a854b0ac415a90d310ca01642bb86570b8e10e421382a50ace09f415985570cb622ec43788c30c6a0cec3788eb71d661dc418b86df11420764466465b85620ad4869859790aa016478988588aef0a94206880f22de0a9446982a51192016445a8f13073512161088290881b214421c8427054a159c15782b519ce03443d942a583b60a921e2c5790f6a1eb21d0c05905620ad41d042a5854a138415782b306110a9602c82a5116623344628f1322fa22f2152c859054a217219ec33b24650a9646782a506790e862bc857b22490cf62e583fd04fa016415882b3056a1f9478983d70fce1f5c2bd833d0eda1d7446a832d075a1f8219ec4f109e61f8419587cc854b02f42e583fd04fa01642b8812d0666104c3ae82a50af2103419e42a58ae2104c3ae83fd00b20ac415a82a51156434c439857b067b1db427884f30cb62262152c57108261d743a58333025a0ff42f083d7078a0f0c19e83a10f860a942bd876d09e213cc44d832b10750a962b884130ec61e2c3ae8333025a0a94554876d0a3646942bb84a7090a165c795870d1092026441a43a18ae2104c3b4875d025a0ac415a883715521db42b983a1012e1ac4025804d10812aa627884f3108321041958834906f15c4209875d025a15ec3b684f109e620dc04c82110e1920de15882b3056a0eb441b4a758666146a51dc66122b121260968b1a90430acc15a85c70b8a2114172885883bf0ac415a85790af6077a21acd9d1a420664643400f801e10d451d8099031e21241228439002620841278259108a1fe40618ae5047618e40f6821b178d28ee12a8820916f18ec7a8486f85620ad42bc857b24ed21961ff83fd116d210615882b510de434c44d47d785620ad43eb483585620ad441a90d3107520f67698cfd06c23a823fdc4f116d11dae1ad8cf8868b04c40768115016901b67c8838b00da14f498083448e0346b415d46ef837206d412d81928dcb199c28e46df89e213cc450832b107915c68be85708cb70cac41c457190aa21441d1885c887b0abc15884a105c110be2e2865d0be907ce6978da5033232420efc84121a621520a7c02108aa07ca031c2af00c6053c0ef8d391cae1154010865a83bf214405882af056a10f489a836706fa3a7a0a7c13f0216065400782a5055e10bc15882b3056a053c43281df1a92354c6ab8d511ac201b422886e506d215740f887931eaa3444237876b162e12b468d41df856a053c43286ef027e042c0ca800f086a0a94157842f05620acc2b887011d363a7474f8eab00da114c2ae87930dbe07740ef81f104463d540c88d8f1b6a11bc604470188aa00843804571816215c2380c2b510ca04fc0858195001e10d415282af085e0ac415987fb1d363a7474f8eab00da15743c9879b0dbe07740ef81f104463d540c88d8f0e0236d23fdc2b510ca0afc37f87090dbe1fea432c53d0a6e3b1a3fdc13f021606540078435054a10bc15882b3056a3f4475c8ec71d6a01b40ee81df03e2088c7aa81911b3236f4380c0230056002a377c063055e0ad469c8e571cc6399c010853d2515053e0318ddb016233a415a87010c32016437785b3029e38ac157842f056238047068e372216107481386ff1eaa1b7c0f881dc829f04fc15a8d570a7a053a380cd2f02161a9e6f781a31921196e15782b3056a395c7318e591cca39540f9443d855e0acc15a8cfb1a02340c3fd8d0883e745d48b5414f8d4e0ac46a882b31aa60abc6a4810b032a10e42138435054a196c30c8cc90ad216cc6ae844708ce107437f87010ed619ec25384892342357a031c14f00c6075e69781651af9018e0eb842f05620acc7aa8fe3065602641458e171c1a018c1898e2080c73ecc031414f90ca0ad46978e2b08aa053c35c86df03ba07c40f9843d1af921961578e008dcb114429b81dd0dca1e6c8ae484d8b7a016238bc31323f61c5c8bf4823818608ea3fdc3b706c622b48c38a75246a22d23eace9f06ce33ea377c439084e15bc2b846ada0ca414a085c10b0d5a1bbc13688208ddf10e4213856f10da214442e857107c6196c8a646ad8872004c21380950d5a15bc2b888508d5b042c0098095104221443ea86190ae1042e69782af021639c48b287090d860abc8b68e70821734bc377810b0872004c21382af056a208435681db09d621644288095155215c43a6856d089e46240a888550d820cec38391651d3d1ab63fc82b3056a21b4128884505ca0fda085c6ef1a5e0abc15982b510421fe43ea886d04a22114172810b0d591f5615782b309d60c123d9c01301291bbe69786ef055e0ad48958e9e8ddf49541f8885110b20cec45f46ada256) (ReplayFast.packedGroup 6 0x1fc46988d0f197205541b9843b085215b410e88708fe3050495290270162067c2b386190ff21fbc0b387f11c791fe60a08d7f19a21fc61b9884e8fdf32e40b38cec8fd7067c2b8826d0ff91f9e00e87e58a6e44123f1c21300b115de33885768fc312842c2918e8f9b1914296472d828a0504110872d0f991f6e0a281411869053e1b1814e8dcb13cc3724717889a1c5a356c28b0d591f5e5b78b888ed3194c59441c7838e1da23e6d1f3033d10e606384388f93174491d47c788aa2a323e1c12b24d9032606492c08f6b16049624025804a2e9a3d9c00f0376018c7f246af87c21aba3d4c20d1dc51da625c8f208da704f4369473f86f23b22324c64914e51cb6321820a83af067c13681452172075c394c06310861b9e0b8881e83af03440a081431a2a35ac0b381651b52367416f80b11b4a368466d8cdd08aa0ddc5f4419f80c6050c0cf86e72162075a05ec0bd143918be6f683631bc9165e63f819718c9067e2cb819f1ede18ba373c1450286067c7e788428c5f05140a1819f1f9e210c423824703ad165e2cb819f09d64a3c2cbc81f028a050c0cf8fcf0dce165a29cc4f30cca3dc429c8a748a7b18bc1f3853c8c5f20141ec88088a7b0f84460419f833e165c0eb419f90d6075c0ca819f028a050c12a82590c5e208c3ff41d79246207a0bcc53d02f245da0cfc19f03ae216c02d86c910261f44031886100b22cb441f419f90b6018c2148437028642fc276819f10621f2c417812d06663dcc7b5908521c60f543fa882b0e1b04cc7cc80c5016203c2364c14502823dda0b6c06300b2218441f848702aa3d2c364816c83af050c0eb46e7903e210c12687f68dbf027c96146b18cca13c47f887908d2b050c770466787c61f8a32dc3e50fc5018e40988330282050c7b380628c6b0ea491741d5a5ba09ba031c83303aa196c03186350fe20cbc4514063828236dc5228bd70cb620cc879864b1fee050c0a081cd0092018c3f8889510f219a410790e480c7196c33281411b6e120c4198143039a01246958d7902ca018c87288468cb720cc0ea8141113e232c3f686351a5635e46db8167148a2f5c807889280c720cc0ea87ed0fbe018c3ee46359066075432d86350fd9196e41981d506660cc444f4635865a1f7a317c827112e093c43d45fb82561fea0eac0550a1607522fcc62f0f59168e6d88ca08b2f050c864457b898649722bbc4a11f6915c60a2814304c63f3a2b3c43b085215ba255c1450286098441142af84d2050c60f40cf819e0aba24ac21f0ad5121633490e4887b17ec31485f888730784121442788ea3d52031c12f065a13c40314413801e19c42508fda881b3f344f9440b9a5e0d8469643c388d211240b3848e877b11542238d328743007c7fd439b94f60ccc487439599d21cdc675439182ce443a1b4c78d003a3c3a19ec00f0bae176c24a432b8fee216c1ed8856862f0dc41b7835b1d490ae61ef83e907ca2c2215ac73f1fb90ace1288a6c856304a4093812512510abe0a281430bba090a14fc4ff0ce20ae20efc00f0236014c97180b481332a0412b896880c7199c81540138ce23fd2007c099001e16542b884390026018c0f68dc683b719c489c41d789ca06ca04cc00f043a02642b88dda821715fc19e4099813210f400740998ae2042c04c87c910362074096866510920764408832b102d02662b881d7065602640ed87ef11422334949900e83af15c47f181d683b715c415882b30656383470b8e21114a0c4c3f041d9809a0cbc34a924e836f00f40b88c7e82d31b9c35d40f98c8a1882007c85d001e03e41fa816910a215c421c84270ada45320b4c00f10a2076c1eb885881f3003c0ed80f902d222b440183db116105a60b483d707ca201a0b4c80b07be230a07cc00f03b6016407c816910ba15c433087b91f8a04b43e3416980b215c44568803147622c207cc0f910a103fe09a821b02d103e645f80f9067603fa0b4c66f04be0a7a07cc8bf01f203fe00781db10b103e63b085710e8201642bc839301fe1d743a583c1078612ac07c83910ae20ad475d8d5706261cb40148caa81f315c415782b51d3d003e07c800f11a503e642880590aae076421c84270ace15c475f400f82d215c402c81d910a221b41f183690ebe1e5c976866101f2211441085f50be2091400784c3036d05a62b8805903b2214443683e306d21d843cf816903be168a0b4c57100b20764428886d07c60da43b0879f25da198421c84270ace0c5c2d08fe3102a05a46ca431783be016218ac33b072603fc80141d981f2016415982b5004a07641d08883116a0b9432b88ad0b8a22c418b831511310c5e1958317050220e218ac32f0fc9076618a81d9072a10e4213856701f215c415782b105660ad41fb82e5110e103443f83130e510c562058439084e159c2b8839b062a0d8c8a6439b8872109c2b3857106f645320ecd25525da076218ac2b51c65076621c84270ace0ad40ec85711d8d07661f883950872109c2b38059062a121419d81d8862b0abc15882b30626303c18484c3062a230c19787ea862b0c541de833b0736009432b92db0f521db42bd886f065e1f5a0ecc41303b215da209c4130aef45f444d441385620acc15a83ad0fce104c45d448585620acc15a889d03b20eb446187eb08270ccc94f440b8ae20abc15a840b1d3d10360ec87db0666))) (q (q (ReplayFast.packedGroup 6 0xcbc42d406187c2067c122857b20ed013e0cf824500c6216c3e8805f0a66013a02fc12d00960182027c04f02da1f44157885b025a018c33283fb09e640a418d81d10342017c80c901f07720eec0fb405f80c6012c4328063055604b41ed83b907ae0eec0ec879100be3bd43b1922883b304b4031804b0cca0764162866507f6018c2798281028a05041ab851d1e021e3c3c48573071a44f47ad809703ea070a1abc4830886119c3c98f070efa1e0c3bf86790d1a19ec88e848f00020e9c16742ab825a012c8498f7083430ed442d87d1025a013c33283fb00c610ec00881431092428420883b907ae0eec1db805f03ee069c0d083571a3107de162806309e60a040a2814122a2146c359878f0ae60e3489e809703eb07dc105839f10e9017e0968063009619941fd84f305021e44358805f0d22120c1c78f5b0eda1e4c0e181f7092107463e8804f02da0abc42d81d100c6012c27986dd03860c6c0118f71205200ac332878f21f2147422182ab03ea0cae8b186e1225d07d603184f30cca1e3c28e8443090612a436e81c307f60a040a281370342066c3d08c670f7e14ec0fa8770855f067c03188a9111a09a4135825f10522004589887c83a3018c096804b212105b63e8804f10b6199403184f3009604b40b681d10a3642443c741d183a2018c1f3804b10c90746264806309e6012c33281d1055e413c031804b025a0cac030c7250d320182195c06300960abc03186dd1ee240a401582ab009613cc0e1846909061314263866507f60a0409b886507c60f642f38793225e1e843b887190aea1dd2157c12d212107460cf8801111a099c414416d80c617d442d40b780c613cc0cf8245016d03765228141254e4a9410d816c816f15ec95b404f83a2013c3e880b710b6067c06e82af0656096c421432b911a21ec2b88400855f067c122903107ce0f6c1f28881019e15c446340dd833e09143fe87eb019e096c40687ff0a7a40c205bc7d1009e0744430819f048a050c15780dd016e1fd43ff87fd2062033c29e880d09c22a9a05bc12d033e091403180b707e600f48438ef50ec61bdc84290c3112e21ec2e99252816f067c12283db016e40c441340dd80c6067c122882d110a202401e80cf024a421c460869301721aa419580dc855f1f4402781d1033e018c157882d110a202401e80cf04be049484388c111a21a4c05c853d0d524b7a157c1d10fa2013c0cf8245028604b415787f50ffa033c12f8805101a13d454342af825a018c15783f3007a421c77a8763210a11ac43e8729226111ae0cf80cf04be231a1f9c825019e20aa157c81f016f04b40cf824500c600f43559086809f1f44027819503a2218442d83f3055e02dc3fb43f383a20fcc8e0819e87e7013c43084e324b902de09b886b0f824222027c3f303a2067c12280630f8a1f7c3f687cb025202dc0b8804f0dba1b643b286ed20e618a432d841087e7074403183f3113e20b44048171024a00f40279063210d0fce0e8822300c60fcc3fb8729103e00f489843f380c6050c40081b7105107460e887d110b6067c12e82671086018c0a183f320aa20a21f9c06307e61b74373804e87e704b434b8fa283a321840cf824500c607443ef87ed0fba430c81886f90e4642b417183f30cce1fca1f9c19f00c6099413683f30fb21f2c81e87e883a3067c031846b03a213e4468889f04ca09b4442882d02e21ad402782e30db20fcc37690c7118117d60cf82450a6507460cf824500c6223444b826504da21ec41381710d6a013c17186d907e61bb40e8889089f3067c122853300c511ae0cf824500c611ac449865d09f24a82235c063033e09142358533a18613e637c86970ea511ae096819f048a018c446846b10f6098406788271122438c543875d0ec63d6c77a804f03421e42235c2230bc2067c75e82708803018c27c84010fee0494435819f048a0a0413c8273108e065411180cf0cba422c42b86f90de61bd42e283e120ee1bc43918f5b0eda1e5c2fa844b209a4174027846b0a661b4a443c4590add220e22b84ec90ff127c24c843e90f319948234877907603ba439c035097e063a438c12d20e121be1218123038a057a436c6190a86487c7a04865866604b45b246c58662485a166cf850599124e325863d0b7112463628158882b124c20a849088f711dc23d45f98bf2042a007c00f188121760078a3090b3003c67f4855801e3aa21a6c00f0699214600792e28273003c09c40fd801e03f2427c00f1fb50fe600783f8908b003c4574841801e4ae241dc00f217920e600792ca906f003c9664835801e2642419c00f25a520c600792ba905f003c9794823801e469a410c00f1585207600792629037003c6834819801e476a40bc00f22b5205600789188b87003c2e14811801e3e4a407c00f15c1202e0078fca900f003c7764803801e3d8a3fdc00f1e791fe60078f568143003c05047f1801e3bc23f7c00f1de500560078014887f003c21f47bf8f261fc40a092a51a6e409c1bc87ee8f271e4c3df47ef816232e23dfc141254a1efc05887ee8f7f050495280b119a11e4e0a090270fe2018c0a2879302aa1efc0a28d331a3e2db469b47bf803a059c6e587bf1c891e4e03181450282050c6878d811ada35ac6c2801d0a6e019c39985990fca1e4c0b889e68fe30504952819f00c6159c30c80b1204e) (ReplayFast.packedGroup 6 0x2ee42db84450b32157457d8ad10f2a19ec76e8225009a219208fcbe705ba047c08c83b717f218fc3268bd30b7616745bc411f82322fe40308bb517c60edc8ee831317ca0c045fa844b163e46fc5c38027095204f420280b1167a005c08f91ab15d5047e5f182a702322fe40ab838b058e0b2433f814882330ab458f919d055a2fac08f864d17de046459e834105ba11645f1828f213202c40ee82070dc6109c38982af16e90a3e1568bef233a2fac16e8be3071616cc32692cf125e2f9a08cc2ad17de2e04202919d17d6046416e846b17c504661568bef17720a3c208811902ce2d62208c2ad1772106c147859503b22d62156c061176a467420382db06060bf416f8bb9051e46a420d813b08220d0400b84ab092230146218c19184e008c25384430a2a00a418982ad159d12ae8ec8c15184a30e48ea83130e361c3a248c061176a0b7c8ce82db06060bf45dc91a9082212445fe8bff181a0cd45ad449180c22ed416f919d05b60c0c17e8bb9235210441a08361080a11ae1c58a76882310142038b2b165e2c8c5928b271f562c82200cc4318322cac19a8c2687ff0ea41d28a8287f729ec1d38a7687e7109425143bb96be467c59943b797020edc5fc8b4d06ba467c61d43b797020dd41af91cd167905ce202840317860edc29b853502e50ee61d38058876f2e747e88bc2854f0a9c1548be28503116c140438f801a06421c6c36106a504662028119081a0da64ff8a0286b33f7c5cb435780ce02321a3c70b0e5e0d1a0eecbd3023e19341038bc5084e30740ee435387160abc3889106863706e40da818304e5089620d918482f308940bc4315803e2fa2157c38b1e6d0a7e5a78b6b16b62d6458a8b5f16c63e2414cc38b14710a0625a8617035e13b2135c019220908ae50b8a1907b2287a0dbc453250105ce0ba8b908233101420689f88227264c4c783a7132d018608c811305be01841ad836706822caa089c06106c64462030c061233a05cc0898bea82e701848ce822b02e618fc5a08c310ca219342038c2505be02c45dc89e30b7e46dc5ea417380c246745cf411386de30c2030c22b07aa191c31f84050806101c30e81b7257a0bfc006835300c2044c61d836317f1044e1b2828080c318fc32383d5045618740db840705c6130c270840300c22bc45658af302e624da030c1130c7e191c1ea822b0c3a138427581b705c6101c13583db159a28cc14c806112710a66592803d127109ae26184071326261c4ca817311bd08ae089826b0456470a135c403057209ac1eb83dd134d09ae20182b913420f8c4cf41b7822604641358299036e0a7a155c3d707ba0f7c4d384e113450a7e14f83df05550a66611836505310aae201840713120f9456d41b7862606dc1b2835b18890a6660a919f053106de1558371036e0a62155cc3b0b6a304214fc403080e262c1eb898884d709ac612919f185a0a661bf8b3884d70d94616417389e20cb433290290e4229d208cc113080629ec53c83db12d1044e1ea8113023205cc077422b94f6100c0fac3d914f1076600e928283af1014201806500d20d4c61d41bd8a6214d429b8fa7179505ce0b9829903ae08aa0b9c1f5045606f40b981d783b22ea20dec3d51dc246fc185417383ae09ac0fa822b233e091420184070986138414f8acb157206f40b98af2853f2eac5ab8b1d076e06645c68ba0845729ec1158299a33e075c0fa83d505320d6c1b28b2b188a185c62181a71f510a668cf81d703ea2c9c61883711876185c61c81a716bd08ae1158a9485030dec5f5422b8806089e1ee8a8883eb08ac0eb81f504da28620fac22703ea0f741158a9483eb07d4115c22703ae100c1f183d7151e09b450b4227880629e41138a8103ae09b4509422787b229ea0fbc5b30ad507d62018a8883b3101c0ec83d707b22b4c197893c83b3100c20381d9065e2b7a0ecc93707c6251a0ebc3d50226046407941bd8806101c8e28aca836f467c618417586b22eaa0b9c4f1025e2b020abc5350a6e05265f591b1178904de1d48fc481bb08742c38bcd20c216fa067c66d12e102ee3d886f10f5e1d0418a40b789a6137421f409789ae139c419406b806202cc94e4061865e0cc457c404f88b216cc782403b828605040318813009e207c01d883f02aa35ac687819918f900ee027803b028a05047d986c91f920274396404f80c2013c364883e809f01845eb87d1033e0184409806302aa012c02781410fc635bc06e82991f2901860ca803b10d6204c03187d10096013c0cf82450282211c095865d25421bcc7ad806104e6210c068806b03e21d147a58221053e2182035c6eb007621ac03187d1028a050441f8be110a60ffc0358097037a43dc2b981d0812f00ec43585c71026067c12281431a2a08ac0b280bb1b3a159c0588dad06d2336a035c141028a20fc5f0885307fe3d6c43587c100c6012c140843b085204dc0a18d6b1ada11b40ba822709ee1a0c04b806b0fb601642b48d850a6e2ba42aa86b680c3033c255885700c21fda01dc8130076075c3fb403b809e1f4401d80b703b2218201dc81300c61f443e0819f028a04dc0a08143103e1a5483f803d036e185c0a48c7f18fa321464c817302aa055c29b86b7007502de0cf8269108e02dc199885a83b319b42718f0a83a3027410541a18ba248420b6c6650a39013e3e8804f1096)) (q (ReplayFast.packedGroup 6 0x65c6d14597a192165c0d1819d1a291f2e0ca91270f951f666e78c87034634823e8c4d109b61fe43a947cd8f56348c64481a71be91f2e5c190cb16311f1622792888f83162c10347bf8b1640b23dcc11b022202d21acc28901661ecc1ac41fd823607f40e947af8062480a3d0c187045a1e562c5820a87030e048524133826647d2051d1e7014643c22edc5db0bae21fa3c9c83925911e461638f528f1f114422a92731ad11c7e12185d70e3d1e260b982708e4f192c31e85ba82e70a140a481730e4d1e0e2eb82428eff20cc2db47778c2e116c20d84ec8bbb177490747758cda149a3b8d0c5096a48e4035443789ce135c2c54429886e10a427642f185e21b1a206c6390f9904fe206813e8edb07ec0a44763a4560d423acc4d10cda136c30287538b1605223a2c6430462081a282c27103c61412398c1c50a8d1cb628081bb00c60a24338883302911ca604080148e4f175c21f458d96fa163421f472588660642318c12d10e218c48c847219f5a090c38fc5db087d1c6e7d682430bba0d4238cc2a70d090d3e1a783f6878f0f1c184458b8b1e162c21f47178376018c144818504661fc4091471382720fe41e844038cd606ec03185ab08062162388c5ab0b62052220fc131083d1c3e60d81ce8ddb12d421f46eb9a9233241be8d5a8b27052412182bb0b251b9e11986e3806230a2370c6050c220522369c02d00ad166e369859b1d321674746459b8b36167c74846dd826203b236cced31d160df467b44cb89961dda36bc8330b711b4e7298e4f0b32392a13fc47d04fd1aae35584ec8403054c5b782bb0402106c21f46c98cd6187a35ecf551076028409140f1822e044407846b78c8618e42dc439b873629f235ac95304a609544ad46b183ce10fa355c83303ad1a66304833e8203111c0804697816602ac0914695a49a205a349c28f02c51a468c785bd08b620ca345c83b02451a2603980148d070e8c3dc9095155d19fe22f8b9a8ccf199c63d844318f1199e224844f1969196e33586558ff21872328c7f11e45193669b8edf1c8d191e10880588c7f49bc71343cf87f20f3a1e5c139079518a631d864b0a550d361a6843e8af7388c70a857b1919188686b8de08beb193c32085ba8bcf129c78d45c7806600bc16545b5991a34ac0cc8da28b5b0aec0f644bb89760bea2bdc02901aa005c022868b000915d609c83d0868f0a1419e8148811f01a406a8017068e1a6c047457387f20bd401b457198d234ec06a8cbc879b0bd41e645698196159e06380148aab16ec2c081ec8a8f0a1c04e81228a0b47bc11e40dd843a161c3358a010b76126424f885903ae141406e453d845a3d3a29dc55707d210f2299c07f0a9e45ea292c4551fd90e7e1cf92c3211914762e9825f0c41146e01881228a13171c128872689f304cc061825d01d913de227814a89eb271c02c82111395002e005886e88f7002c23d406b801601aa255c00b25dd12460058ab0883f002c7a6441b80163d22208c00b20e9101e0058fb0801f002c007440580162cda201c00b0a11100600587588777002c97443b7801646321b4c00b10610d6600592068683002c2a3433f80164b8219ac00b067d0ba600592f080df002c03742cb80163c62164c00b1da10b1e00591e28577002c85542ad80163baa153c00b21a1072e00581ca853f002c36b428f80163e92112c00b232d077600585ac83af002c40141bd80163c320bac00b1e2d05ce0058f428293002c32a41238016048a09fc36913f1046610a83a91685018630b82788017002c15b8ba902322c7400d834105ba052403084c316662d6c8cf8717027e3da45ae829f0dfe46fc83086cd17ba2d42030c14916d6052408c8b1d06820b740058ba9003601845da8301027e2d6c5b183bb16ba0aec1c5802906261bfc33c870b0596106417441578b3a3f420a4c119167205240ab8bb08293002c58e81490f6e068c5cb415780162c740a487b7032a06640d381a302ae2e145df8119163a0d04005801b056e01845da86470c9a115c25a861b09da05cc5e1859d01622e520abc06106b22ed20a4c061176a467c0058455163a006c15e87090d8645b479481a302923f7c5ed835d17b105260308bb5233e002c15b83b71d9646645ed413f8232002c1dd835d16c50466005801f023201a41b591b8823304646008bc2823304640a4813f17210526202840302e904fe5ef800a8233002c228928c809b006c7e8400b80c22ed40268303009a01845da82fd001610045b1400b809a0b7c005813f06be052408c863f0c9a2ee42db859916f104fe0058149009a01845da82fd05b60464328863f080a101c6088c4b18460e2c18982df1772149428a8ad6801705240268061176a0bf416d811902ae30446258b31184630ec15483130052467c8d8917f23ba2d345e882df03ae1c7c00b813f1772002c01186bc82af052402681190c7e19340ab919f05be2ee459c85b70b320de45bc4157829201340308bb505fa30e460a8b27066a2d7a0a4c04d00c22ed417e8119185a30ac6098c270896129c0ab81491849055e08c804d185a0b6c5ff838b06be1cc408c8c2d0c7e101432684830b3216dc577414985b62ffc154919f23622cfc0de8bc9184e0b7c09f8bb90836107c896413d866627aa08fc0190d1101365f78119076e2fe40ab80610c7e10143268407023e) (ReplayFast.packedGroup 6 0x69c0d48d3e95d319e48e54ae78b320762570c5df0e212b7e1ba835f1cdd2b5e30485fd0ea5142e28582d6821f02e41e040e9822a043a071c0e901c6048a569c19515992b461fc83d28e43336c65c819b19dd031e0638720959f145471f4acd87362872561c1ef249a0eda4a7c94f161a0cbc57348ab827a251a03bc0771155190632786410b7d2ac622d841b0bfa13b2556c449213d27e60da89f903712aae3d4884c955349842a287f780f601dc3fb81ea954f0e243424a8f9dc208b43e649c788b6271a546cd2320ce37922dcc66b0b712a1e6fe8c0b0f6d29de30b8eb094eb13ac0da81b904c64502539c3f313ad291642c83f6947b116c30b8563033e21fc40d88909477493419f4995932a237c19989928e1b099c3864a399ea619bc2fe82c6946f23a44ea833313a528ce3e689ae946327d44fb833311e126260ca8988897712ec8e482e8944f29ec5a18a60944b254c511c01f003631424f2c323121b279497a890d065a24521e1c3c308924272510ca6f14f60cb453e47d99ba234843ec912a943b37f46958e291ec2339250ac1671b0927fe300899693f717fc4cb49f982f609ca3f2c7e51ad927ce06483f693db09641298a6c93cf15940eb49df864a0c8c866811102362aaa4ecc4bd09721c424d1c7a900b126364d18ce291fb263447e404da4fa01324e3cbbd09d9240e48192f511f51f0693e839a8c5b3e0c3e043bb8c5a0eea36bc66b0dad1d4e143875292e3374469089710f6d268e1b08dfe934342bc866492f804224ba3e0c7c10f6e0afc69b914f1a3d232e0cf803511963e6a4cbc6430c7216da4c8cecf1a69263e31f8946931b28cc1998a34931321cc77043f3885a0fca4c3c3631d8d26166688d7306d635ea4bdcdd119be0dac6ec49759a4a34b41b58cb884d74afc1358e0106f638d24b8d0211bc5232e4658014912319ac448426b86ea0dc4701404d84d6319469b804d1a4909ae8958c8b04d63822205c40b19711cde39b839506f239024b2cd791c1637141a98e1e92c735fc71e81671a61258621284ec91ab235470248f79d4e44ac6ad47a98f5249a46ef85991bc5239669b8dad19322ebc70442f985f20c1a362c98d11ca0cbc4d1413d91ee27b447b86c50279256e40d832892a7322c00b8ce2928f34ac8958dfc9273325469981a31be524be00d8c649247348c8958de49233225c8958df91bf635cc6fe802b1b4123566b981671a49234e7488cf706fe3a2a324d2a908fe1922353c6a71a5d234662d801718e9233e51988fd065e28aa087c10f01d90d1e338834681bb0a1c06e40bb87ba02ea0efc11103bd217601d885c919b067c422436982620da2413c82724951a56290869480bf0ccc02f4837907220da403c03b100d22a64548b92911b153444643cd82523de2066c0cd07991476337851c826f198409b40b7807602da373c331205117560d786e681931754064428f82a60a3a453c36d114d223e061888e9197031c96b48679dd22a5a2c8c1a710cd0f2603e83c8814b16440524335895e0cd2464c3272551231e13c8596918b38dc6978e01020235f2461c02102ad23067068da51c42385c0158d7c82b73c740ad92408fbb1f746f748bf90c2289a45ecd251c0e069c64548bb997233bc0d38c50916b34bc8958e0091670054358c0c70d6122c600f91b8912f349c6948d0f1a5600ac68a48818cea4002035c02d00d51f9e93e88808f8338246e18d250fce338a103c545112d02861038fc70141080e3e08141040522be0da8193036a08b40dc48ad84c6064a358c19f0d620902455c07b024522a65b7816516a5229600680cb146d228e33885b89143027c549864f0775227e533914714ad1ac60c186b1047d0ace1598a50901b194c406489d8fde0e72018c0310325226e55581b491331614500458d8b1a052242bca1f10ae283a15dc2870a46134c05b858b0576082a44bc543010122562809226912720cc619489190661dfc2fe8148911b08c40f5488b9972059c6684889893a10fa442cd230f6e3792440cd2f0f6e380243ec155141521ee13c8dce90eb28840aa8a0890431284410487184a2288a437c33f13ad21ae10a805890c3258412b8a3c90b70924512485784ae2572429c66d13c61384425c6450c4517ce2f9829283ab075413c4275907609d2424c15302c60a3e5b7828e877328641dc8a14908f367c6f58d711bce00ac6f44843907603ca41fcc77033a3472418c1a3032e320a047c367011d20b64fd89549057259412a8972849b09344b2482986aa339a413c24704a6258a2d6c241018e16b411e48259b66328c0cc8d42904319c461085be903f0f941f1895a8557207c15582b9133d207e57e8af107b20f84155899287770eec7f3843e903336e49328cac90271404943480d9042005415388189013276410889de900b326469b81991b59200e94c8c64900320cc1a347ff9a5637f47108ce51cea1ff66958d7902ca375a3fbc28502451fd61eb89a082030084234816702011fa66548d5503463a0213ac56904e912b663881a519410bee01983f905f500ae256802b062645548ea47e38fc61fa44ba824f13091fce58c8bbb034e2d4a27ac4f500b208545f847ed9b56381a3f5c0310322063c063850110811fa6123825512f51f8e1298259049a2ab23efc66d0c3d1f7671c81a51a5d076623481d88fb7))))) (q (q (q (ReplayFast.packedGroup 6 0x19c440047d18cda1f423d0c1430f411dc6893877084030514100415b82b64872418ca9f25291c6e03e871a8feb31243fa899e83eb07d453d40d99bd6323406c8e22904b20c441f8824806f045408d8036966701fc2a78b3291c703e492248dd8d8a0fa425646c58d8a238c19986c511ba238a5a6cd2b1e5a37f25a0c4b311052cfe3958e1e967b33cc72680d519352b7e6f78adf1bed2ce625a924920f5209e5318e208fb729ac91c83248b4734dc6fb81a3193101ee0f681eb00f63e7a0cec19d0fb6168a126c82714a209345074961a446258259bc1c9247117e652b8a89150617e45254831906220920cecc711a2e067469f4b338f66204476d4b318f662172422c1311089193e31d864e965f016472d8e5f0b3a167c7604b2d825a48f2595ce6b1cca1664734491d842a084c48e407780ee07a2090c1210ca61b1a2b9c2d30a0e0c8a16ac43f05aa15ca56dc54f00fe2b6a594c395073517be15a882d0bdd2c9e1598b2386f6243473e45ef8bde37aa2bdc0b105ae065417f8303072a0e6c2bd47379cf639fc2cc8e82811f32246708de91be2023c6f643958e6e0e5471d837f1c692b9e7bd86278c4e05722bdcce51c52388c1bf857a8bdf33947148e230bde0dfc4cc4acb864e4aa45654adb93862b5e40d86c68bdf38a42f78e2294cb0d841bc8e8894c733947148d2b1c4a2b9c6bc4a5594aa005c00e8c7094ab331400c8c5692d729544b58a62948f29445328a470bf2298a566cd091d9a0db476149df838a0572495d23106451da62c48f8c85af0b5c058845705ba065401d8769050630dc10f83351ff203f41ff87e68ed300ec16b8457159a16cc3b4822114fe2b5c7fc47c795b6088218bc3170f8e353c2228d4a85af0b5c1704779888e1de223bc9c306510b5e01d892b08ee12bc32986450c7a192c16b8f8d09d2170492089de85af24ac05980ab007611dc257865309d6142c16b8b2313030c84091883b07f22602583c2b31245277e058892b032a48c493e89df0fcd2b4e1fc83d2925713ac0ca80b1160e2b4c05885b1164e459c19f87d7164a24aa593d1671d621f5c315840b02ce4aca592cbb702ce2d4a569d27d15a50bc600a89c305e12c1e275856b159b0654058927d1599277e4c680590b3238243db8d36931b38146768e4517be372a495d167160e0cfa356c6ad125524a620080ec916706c4459832513be1ac44e1462ba4d6102c88b898c81fb03f454945739f7a48b4315811b0ae51ab6356892896470c7428648b3833e450401a88b28f2317f43048790960f2e648338b5292e71b1c486482d92da235c199896e903f207c416437b92e60dea0e6c7b303992a366f28df7151a0dd46f749f781e63e7401849e18ed64ac471583631c0127164e289e113ee42044784af39a6e44ac7044adb8b160742565d28706452516935894506de2ae61ad8dfe8bf72b2c49b8ab90bf62bca4d3c39b134d2af63d98eda928b34c488b8e02924b3e1c80946ad865a0ccc49242b38d5a0acc88943e187ce0f845838abd15b617ec4a24ab386622aca590d1790029270e029801481f318f407c46d98ed61b6246ec32d11b907460e882208fab1dac3ea44f189e613c44e1409189e602423f7c0a90245039e07380e1024500de01b87ee95370b1c80249a7921e298451f8a7d0256269a2a6ca9b1dca1534572454b8ba2152a58bc0d319610c5e3e3845308923ab2152c3170549261e78a91e083eb07d4540437b94f625a41f384eb15010c5e18b898706f62c5a4c3c317130e3aaa4fac3d723a520b641689f4931704c44c54b1f980e3c441104b1d813e0e7431d8b1c907b20f45334973963e0f941f184eb12e52c7e4b683e909d62a524d3c4f31ed9267e4d383dd133d2c76321864b0b19262e07a8f9d239d0566781815891c71b1447183311315193e321864b0c9e16323fbc7f703d92c6e4e7848714f92c5e1b28e9e962b11ec21f4b139a8632fc06a8c6a95df109c7bd82e092f325e44d744cd95de1332586c421085610b48e787be87a704e41e949ef9ea213d2404c80913dd198633085a084230164530821114912c2e3fc861e9613162c7a84afd97323cb45a9451b805a146a56cc30f15b20c2257cc9af00b2084c50543b780e60eda2f9c65d0be50d1e338803b068e0eda4a6c4a912992bc66438d9d033a373a577cf1f05792b8e2e9826e929b113c798815092930d041a8493f9dba253449f83a512912b6617683f6874f0cbc1d383a907462b624a6c3a90746250a1d3c94d065e0e9c56443ff80b20ffc1fd4ae1865e29ea55fc28f02bd170604f858d0776192c2e089a8952f027c54b8fe71ea92a1e16c8308940b34ac88b8dfc94072a1c69548eb91d623e24bcc86b141d0fee1fd80588afb15f41e648c9858e10fa380c23d14090ebe38083ae8ac338246718f651b85156e43f84bd897212f40de44178ac2105c2ad45a991923f820ebc5af0b52075c19f888692ef15042ff888692c301dc0f7456790360c8a11eca03066623e20c2c23d047e06142b34295a4da0a5455f8b0a8feb0ae41f187f4907b295c1258a9481330264530476b9da620f41b9876a929f16c419f8ae0929733ec68183631a111b6636c8e708fab23dc73c912b0fa924ce1b38e9e91b310cc4b047e992ee25e419988d8895b253c256894b06622b8a256c32d066624ca0d4c7e9095a) (q (ReplayFast.packedGroup 6 0x834340419780a2031c17085e10162013493e8205032e0b445108e291bfa38847128ce50b323ee20cbc0b1032e057c28580b1015643ec3248f5f04fe16a437088ca840b49f4170847f05a6288441340c780a202c405580b3009a4ad410282e1018e08bc1c482d124fa24347148dfd1a5638847128ce50b3200741d7422f8ca60b8401d8b4b063a2602063c051009a081417092b50162031c168822f052f2434413422f816249f47af898d16360162063c051009a081417092b5016200ec5a582f1018e065e3e08826818f02ac05990fb02be124432440518076014422d80c70c9613fc27e85211016150c7c68b4a818f014401d856b0c2e031a028c4e100a1031e336852d092e065c841822080a3014405583fb009a143c01d84d309ba09e41388221082208bc14b840d018d0a5e26e84970a420d2415d422f8ee207143d040c7807608842c591f10a0a07e416a83ff118901461fd821b15de02ac14b8675050602c4026803b09a61374063827700a221dc3b883f1045e3cfc2558b1d09fe13f42908b4a845f2bbc287822f05ba263446280590b322392117c2e1077614844a48ce714260ffc0f940c789ba134c10d8675050600ec0638f3f045e08b44468b1d08720b8460b852c8873125c2908592818f137405582970cea0a0c058804d007610e4170840d0a5a11ec0e380c68873137426980ab0cea0a0c026803b092e148405b880f0682031c03587eb0e51031e12180c7242600521fdc0b1217e0884059804d119a134c26e843903f2219c4148355013213641fd86a689b30ee44cd4439a17e0884059803b0f8e10e42cb87710fd61cc221cca0f143e257412b892287e70ee43f343e192ce25b419788d68693148429184571eaa086c0ff8788840303d43b8826b056a165c4af415b850628e410240fd86ee3392073c4ad0aae2882026c4eb02b6039c02681af032a00ec16f82dd01fa128424c8bd710aa0d2400691e507c2080445543e18e4e15147d9842707a7073434a4349802a3eb413980930ca1080602680e7115200ec0ad845701fa0b7c16e84a1035e126426c8855032a08043fe81d712320c04135839a8403109c83087bf03ca2af207ec15b05ba0b7c22b81950076136407e8201027e49aa100c15b09ca40140738fc30076115c1f982df0ffa3fe4486857310020c040ef82a5073505861008b0882b713ac02684e501ce06bc1a485bd1a1605840ad82db05fe0c0c33f83231676451409e85451f663d5446089651c460d6c70f415b8076039c1a4804d0b7a116c26c883302c2342c32084e5035e06540ad8855140a22ac2a18a3105e218ac4a2809300e20f4a0adc03b02b617ba0b0c0e7069201342de845b1a163e3c3208bd7035e00ec95284d902b60bfc40e8b3b02be003c55e8273087205821a4c34909ca039c2b583e10f521c021f0c56b165d0d2602680e705ae4a9445484e5035e00ec26c84e902b60bfc565890c82b70b8457792a90c92056c58e42d79c4a34ac0b58dd68513057c586815c830b207c4e94161850a05847aa81170222046c21682431dca02d2073c04d01ce00ec0c284e505ae02c4098830310ed089e5928b6e81cf138c0734185809a06bc01d8185092a45141398f8b1f5a032c00a418589ca15ea01bc0372585039e30b857a809b13ac11384e500760d24874804d05fe0c0c19381b102f6210c593404d86920a2401d8185009a024c0d888430f6605f43f880e6809b01342728227069206148b385410a8a1e9c5de845b00761efc7588b3b21d20a241598f5514d6256c08b83d31645061611390e9069201340ca803b22ce15042a28845030a2c1a1a4c227009a116c01d8bbd1d62459c59d85410a8a0d2417f8303079606c42fa83e1108602521f0d0e916420f821a4c04d1676459c2a282270a823ac45de845b0076195c1a480a7036217d404a8015108600b40734349a1d2065442289230be20d24159465791522bf22fac00d0d62064a2f8d0e9032a211449183f70faa02622f7c481254a0b4c45543e181ea0ad415987f51be1089e058804d08b6139401d82d7060615ac2d985b122ce151417f8b3b0cfe0f2c0d885ef0be2150426180f505b60f843d38a6b0566089c657813c8be3016c2b543e18a8200ec4598a3b050a0f845d245ef82a62b2c90087d689bf195c2f844d582d6348a1bdc75305060882026c4eb09ca0132100c2010f7d01362bd84df009a0c0c27484d9007643a426a82df10860254039837a89bf01340ca82d715e625c488488b4809b13942bd84eb00990f8625686c50fd20f846f844d581ea17ba026c04d007613540ca85bd05be09ac1cd8946809b06542ca803b060613642de887f0a62013426c85bd060200ec43f81b10e4e17d401d80ad05ba1004191802d00ae1ecc2e189f289ab137c26a84a11066228a4cdce911d0a35043d28cf686db3a44742836d19ed0f4e18083d307ed0dee3df805906f613d459548dd91ba28824adc0ad00dd210e098884290030b4c4ad47d187520e944cd422786f639f20fac1f513ea089c54a449b893620020cbc2870fa105e60cb8178818f0044063471b86aa1c6a54fc25d2145267e32e92d88fe7097c61e47cb8f961fca25cc4b9166d1a260a28688907f050c37642bb80760aea2c9c2850b251af60a086bc81471094051400b850a002a166c2a90599124600684909003) (ReplayFast.packedGroup 6 0xd441fd441f8ce216dc2c1858121da137441f41cf83ce011c098830d0156104420f80c3050a16ac2d886dd08a2090c3c18bcf039e451490a4451805a1f9a0e7c0c3008e090c32281e7050a04c418690bb0156104420f88610bba16ac875803b002a208c93f87bd10d2073c02b42c98fda0e8439041e7861a02ac2288410808f04c418690bb0156104420f803b008e10cc21281e70a8a1dfc3388f7d084a10b47af8545086600ec27689c3104e07a4481404782620c3485d8f3f03da011c032830d01a216547108e2519ca387c695801d06c2112404483a10d3a37f43a382db1f22382a023c549046208b4098830d217607b40068f3f043e2c7c055841102620a1418690bb0076011c2d887110592142c02b83210a8e206a285c50b100e151e22f82e0808f0984098830d217602ac20892310116011c0ae80551219011e0e780571652011c770854705fa20aa023c303008d1526098830d1fe5151e47e840b130a1d34959851502ce26f220fc0c304ca471a1a3c1311ef90c36058830c867b00a488f430d81260a1401d85470a9a1f5c2e3833d179a3ecc2c381e320c2191c2de845f08b60c3219ec28501860b2c2a380930a9a3b5c1308a9f0076270c2e387d7083e42dc2e582df068e17dc19e8650868f0a1401d88a523e210b421984250a8a152439383470d560c322e5c5bd1f1e3e2c452441f850a030c049854d0a8e00b420f454d807600522a3c093018600ec07585470b9608fc38e87270bae0bc42a645d781d6024c061828502621ecc494454d81d61534061828502621b4c49445cb850a19147c785f70bae19022a6c0c30a9a08ea2a3c093018604c401d8bcd0a8e1ecc4e186d320c23e3c57245558e3a15522afc32309720c92291caa90485114613090f486a30d4438d843324710ff6228855e807f00fc942427d8032059c1e1410789e61324083416184fa05821e2cd5906c2332a0ffc6430c760a3c0ff4341a11e1e9a14cc27d07be05862e583fd0789011679486c10d1a1ae43858019094e00a41759059008a0ed48da40b7816e0b7c02840b782c2125c25088670a46148416f82dd084e220405b834109ea34846e98dd11bb635bc6ec829922c90586290886702c200ec3ac8497009a148c22b903f04e2203c269875282c30b7c0b04871872a031a0b0c4970942148c2908457007601445a482dd09a622840b084f507fe376a433c4a1050f0a1c141822105060a1c27a8b9290c3116c95792450e22452242bc2232205133622684cc8ef3167c3bc48559e9e2f82425c63b0cea0742422c01f003631823e1d0b30ada1fec2a1889c80bb01743e147758c3e1dd2415c2db0645208e04991fc903f01340dc481d84da1b8a400c4eb23051f7e64087de8fdf00ec3f5c835242919562158423216619523d7c7af01dd02f6509890f147e29e453e80bd14a5173687f8faf0b9a18723f4c01922521cc23f3cf09097205223c2d11d0f0a458a29cc597056a257223fcd871a2611fa0b8c1710a711f5e053836884ef09dc09982708d3319b422c85fd09a2148434c88c88fab3cfc8738fa08c4b189478492c88f8b02e480d414182a62dbc0a089e6871f154c2de413985da0c1c5278573058604e20f4cee1151e0e3c0f4472583d207ac00687248f83281c43e89ae866b0cd444147a18e4e11c23c7cf27201a437a372c6e52046430a2d2c63d1095155e2ab85a5245d1e263428eff00f202d2398c01902991c060a187f10322063c3d984108dc70fd407a46ad8606238a351c11707f507fe0ff81628aa30fd431244d98c76154212cc4d9158e09644c142ad81d2101407482ac8d0321c4514467d88860caa32bc0df0fdd19467fc88870b5e28ea30fc63d0c8a187a324c44f24ea3ff2323cdc10b79190644385ff037918e63e686e30b2d18ae66b8d9706d636420b4c1690ecd17d630b91488be31e3c6a645ef828200522d4c24d142628644ae8fd7141d164e30e8ae30c49162e5348fb715210cb650c832d143508de11b80768af7191c526422f845e215a282d0dd1bc113a6228867c89c7190c31c8ab088ff11fc6c344d990c2095412989aa89571f1469a84431a6505e6254817887db03541f6415b8772056a1c8cb6f16a62e3c59a8391176d12463cc86a323bd11fe6b181651b3511ce7038439a0d634d21fdc11b0102270a1dec9cb2062274a1ddc82324290ebe3e5840486f721d44dd4349937226ec1ec89be81fb37f407e8e20863b0ef469284491c090b569568d3285a72ce42cb42bb9bfa41ac695422f93da20aa113c87704f108161688566832f1ab455a8333156501460238051094216cc24184c3041a087c10e80b124fa269c4d08680808f01442ca803b032e116c2d885ab040a17f43da80b105c208bc5b78b9916322edc59a8227002e011a117c41b1629081602881970b62116c02682e10ade3ac446c852d180e305a100c8e9139a0cbc4e9419780a208740588aef2462209c93e808b0735056e5078b431431031e5378ae1121d01460268197018e014430485fd04022a6c0ad82870441080606381970c1217f430b845b0076420c17084d704420a1c3a985c11352142c2a292a90f8d065e02880c7009a4522063c051009a031c0cb82dd0076115c53f8471200a11cc102848304010816308860506f61b82100c0b124fa420c1108287080e08148668200840b))) (q (q (ReplayFast.packedGroup 6 0x5ee12181170b62276410f80b3016205ec0e4833f0e2218042ef90a704e51a7620f869110061aac95280b100763dfc4b1813922191a46355902706e63dfc4b1441f94d64a9405580b301621a440bd822d038e0a5e14b852d083e212a348d2a514d602ac05980b10d3a071c60d86908d574a94058888b19d91a7602692a514d602c4348c8270a522432346c93b15fe0ccc57d43a181a20e821dec0d50779194e4c58b7a8abf4334439855e88a3090c22846518032113c3c244938c364bf21a0c817092508ee0bd823b022e0d02316ce2508ce382a315c44f0892390a2d6c81325490a1e1d2910e84872d4c3e5828716de090c5db8b190b2a09f2121c2df04862cd45cc8b530f9616b43db424384862bf22f8c4a90c9117b60338086899b12a426645db89c21dd22ebc9c30649125685987c68793420c24a437f86fe035c06a8ca486ff2c5c749436787921cfc1bf83671d8d172e469837906e63a5a2d6cb9906ee2eb22c0c0b7011513a627491ec855b43d4156456189e6070a2a4c43f0ff2106c3114179889e05e22a3c0670a6e468a051c433014514e605b86908a470f7c3e24521832a0932286c09b1045142e12f8b4689f304bc59642959e8a0a52142c2850b59028e21d80a289ab0514599449f828a2b6a218c4311619126e0cf8b0a89331dac4a543bf8b8a0f641df415982b2472a230c3f10e19114628d818e8557067c4214283855614a44408461092a0b7c24e82ab0cea18a45eb8881026a0a0c05880ab05ba2a4c2284461986e118447d82ab0cea40fc50c8f0b0a563cd450888950f822d52230c2ab217e30dc12f86750a563cd49288ee088a33c2c79a852b08a2146c0da8ee107e5114601d805710190aae1558675069302dc29642ab8a421394155903f112a13fc280864509c2220485f850f040235e47128d2b069204046fe434985fe0c0c9058e2306921dc42da42ab9102014444084e1207e225485f8db709ca04d481380b10c8a00ec28782ff0606482c4b1840910ee0aaa083c659020d102e257850c83b7262418441739b9e13546f94139826221da090c4ff0ce215dc02884dd09a60bfc18188330ae6048409c81db02e6253a1fdc1b9115a06d21cbc0c505da0e5c2ba43d188b6013427643c98e7e2b321dec017057a1c2435285ed001202221cec0f50a710e4608b811101dd0d8e877887686a3327406a8cf4868f03d44ae4345832e12b412a8902861b0c3455c8e00861b0d8c1b78e2a8593373c6f68def1bca35c46f9835d08d21de2127c39d163e18ec7f54247980e1f0a121c0b11151088e1e88fae83cf44dc0c941dd9a62324c0d38e3e823b00147f4910080bb01740ca811d0b2a07745b78b53163209f45db41dd807604c443b8189015601740cd826d009a011c07181dd0e22226c0e481b483bb15045de83f10bbd038e098803b0156038c43b41d783ae0df41bb8e3483af33a41b78cea833704c446640ed83ae066a02ec047026201740ee8a130c7203b20eec189043e047402381312176448c02e8391007609c44ff87b50aca1c44417881114c2273c5378a4914f629f47a38a3e80bb062410f804703ba017412286e3033729b450f824714b901760238189043e0774106811d026242ec01d859500ba1ed42b281e7228a27fc30c819b197234bc1b98d308337066c1118e3706e638f2111c5b10b2a07641218b6f044635f20cdc5b1166a33bc3888811109249446688cdb03361f02121c5b10b2a0dcc0ec8bb31afe088e38888111091079e0988df31a4633846f781d906c20dcc6b88ded1be23dec1e480ec80bb09c44e38a6d143e2a6448d8df51be6348c0d3851500b907762f0827103ae33846f7837706c2379433f8dec83af178488a824f04aa29420c4c189023a04c485d859505ae38946958ce5003a07648a18d7908c23d520c4c11d0b7a00ec09880b50136027c68590bb0312075c16d915308ee475c1818a21254a057440a8903081618840b591f883af2bbc952418980760bc409e411d8262011c01d818903ae16cc05a811d0fe22f5c0ee834523ae186413841dd85ba200402681b502fa00d4192865083af062409890bb084e0b7c16e81d70e4e0ca448687fe83af00ec41d81310156048c329832924fa28845d2418981a200ec3dc82df0b6601442f890eb002a019493e839b19ca0e846fe4047826200ec142830d2176011c0eb8189082202d416f84a1093e176c24c805103ba079c3d98015138601ac92688a483cf0344111927d03cd088e13086b083cf01942f8803b09723eb4164881b120628720c4c047061a027c08d81d7026242ec06180ab084e17dc393818904860b7416f88290652031c3ff4189861a075c05580e9045a0d1c1328727008e088c068803b0b2a1fc40c4849b05be220c7c1927d144a18b42b083151175075e023830d026216cc05a83472176109c08d845901860a1401d8aa921722ef459d888f0ade1c7c0eb82dd023600ec25087f10e2e00d43ed924c839f05940b5862a808f04c41868047016a42ec2de8f8f0236073c68581e70ce200ec3f881890d22149a0f3c131061a42ec02385bd1f1e02d408d81cf0136342c01d84f9068a475c122826507aa2cec38b8163254a0bc409e83bc839f030c291404782620c3485d80c3007602ac208804703ce073c4cb92310486277c20f8827121a040c02a82f120b6) (ReplayFast.packedGroup 6 0xd06121864080ef090c03b433f84862a6a196c2430f210c7e12183b6862f090c4a44315848621ba166c24309790b2e1218a3c858f090c27142b984861c62156c24315850a9e1218776853f090c370429784861632120c243112108ee1218710846f090c35e4235848611ea119c24308350866121840683f7090c20241e384861002037c24300dd078612182ca83a7090c16341bd84860a7a0cec243037905d612181748293090c0a441238486048a0a1c2430286156a0c9c7f521b60ae44708af6831b26c481789ba819730cc121866b02d200ec2b285631402083410f81930c8a20bc4088849006206740b789d9031a496c2e08047001a032c04a9261047e09143bb8619027a074c86a81dd11760dcc4e241d3936a426c4dd83a3136d072603d8fce833b05a433581930c8a15942b1803b10222124018882f0392185c09e8d79033a1f020e4cee1135d064e1218a010e2227ec4ff85fd016201aa0bdc24303d6174c0a488110d2505a601d80dd1f6607242a2888703923ecc0c9817b00b603b48de8ce1043a07c42ca8dcf1be6348c0b98168839308742de817b00b6064c0768fb31e9e16546f78df71a4637b4229835f0a6a15743cc870705be379401091ec832705ec02d8047045e064c0e481d105be37bc6fb8de506ea1f3444241d1843a16f20e4cfb303c615bc0bd805b008e08bc7d9821d08be11646f28d2302e637bc73a8b7b19c1064e7d981e3179a087401d819308f20d04257845b087d064e10e8fb303c6064c0e881c905d219c4276845b0b7907468b386b683933ecc0f1817b179a10ac21184b1096a090408b885d02bd064e7d981e302f62f3401d847508ae10fc41f8fbb022e2174830418f807603720bdcbd7007605ec02380dd04f105ee01d80dd04e105de023827082d3086400e8168823b1f8c4ae885b0d0103c612181310d15035e1628aae801f0274007406b8f9a0ad41a3404b942628641f283d712ba3bbc50b40318062009c0258d3324e21aac813806b12fe2352035c02705b63844018804b24e234cc6d48d810d5636dc0da85290c56390c035832d08de008c72184a90c5604ec8e582cd0e2a14c4361878d179e3912035c5e122c6240c3be831115d1012e01880271b5236040258e0505b638446db802b05fe386a025d2a5056e0142013c0f1254a409c35580311006035c46a831d00a2005c15f87030f021c143a487090d1e1bfc366806b004e3b844c883bd02ee457c020804b090e21941d940f181e2200c355811d12c6035416d803100d6009c00b8db705fe225c0cc8167223a35d48ab8d76823b0c0c078c031036a264477080d71b6e14a428a8a3481af1aac4018017006201ac813837706e623544b182db06060bf46db8ee1132214544a6889680d735ac0b38d148063090c40192a5002601ac01880d701e2107c61740f1a54a409c355801301e20de4255811d1a66390c6dd8dca823b005c1bc89910b32016410f817b1a3e151c08e8f650bc2215a0bdc167034e1f92078cd37142a391206bc24310064a9403586ab016602c465780d301ae06e43e6895d21ea3fcc8f540d7848603c416d803100264a9403580b3016200ec06b804d002a157c15384b9052d03c640186ab195e034c00992a50162235418b927d0629035e1218031254a01ac05580b102f600ec2b487288063200c00986ab254a409c0788caf031e035c018418f848601ac01d807f0029035e0698017016602c40c78ff3009a25740d189390b46111406b418f848601ac0bdc04d185103c612192a500d614f41168031035e30a2018c6ab1006005c00990270956035c0188e451c5e47e43d2403182ce36140188d7a81af34cc69b8d2d006316644534013848600c40098caf254a01ac35580b30162035c8628803055a034c3d5895c81af004c40f40318486004c65792a5016602c40188bcd043e276406b86450a0207242018697046e017407840d784864a9401885b114d6004c38881d3067e035a078c2b3047608ba06bc6ab204e035c4fd8bcf22d2235490a837702f5035e02492a5043e32bc355902701624a9c4b180f101ae0dcc4c9897d11be1024242417b944236da018c013195e1aac952902702f6235418e83770326116c0188059031e0744321864b21da074c08b8fbf062a08fc03380d1158a121c6e540318326109495290270d56004c018817b11aa0ddc18e8caf079202ac059822103f608cc0e982350c160c7c0f087b2863f46ec1598065074108d612181490bfe15aa119c243039225820c9c2430062004c952803b0326151478288112106182c2ff876d0441064e00992a5007612540c7c3c9254905ee01d845f216615ac84c90830f8d00c600990270d56258c1b98caf01ae200c01888d5063a47dc38486a5000900c695280b101ea409c355896306e632bc06b82db08be169c8b881128027004c34e80131efe090c0188803035e065495280130d2201ac355803b12c605ec8b086ef115e1f1c220845f077a23520bdc24300624a9403581af002642cc1fd40318486004c952806b006242cc0c740318d3a004e12192a500d602ac05985b10b5627640098451038e1f9c0e9401384864a944ec821f016206bc0bd8697046600c400981d30c8a100c02e827282f7090c0d792a500d6276401d817b07f6015c11a819324be1c44283831f06162914172867f0611)) (q (ReplayFast.packedGroup 6 0x183430082e9105e12ea02fc545028a0c3c8e4845f1035012e01d880a809306ec0318810804f20040618131004e0124072805f0246024405f86e301d2071c7708619018a359c0688a130096278416f80688123012437180270c960124072813100be048c06080bf0822030c40080911dc221040fd4091804e1864098804901ca017c400863b0186190c32580a5024602fc0628d6701a2012c034cceb1a6238b4315806880bf045c87a861901dd01261fa8801014e024c09880c3004e121485c804900be169476b80f3018a030487f8091219e47ac2158141216502463e6804b02f1017e0618801004e00ec7b782450c1a180407480df031613bc0e38123039a082c77089c309c626bc507805f12020dec7ae8a0880bf3d143798f5b11f6281c50892d51415012601384852172200405380930262030c01d8f6f0bc218ec321864b216a0294293824501be048c02487b313862afc0fd80311dc204f447389b5137626c44de89ad1366138c0c686e507ae13c402f8091210219f418c40c38262009c30b861510023dbc07a8ed901e63e7406280c1018646f461484e301c603ec50640e3a1fe185c30a824f01c60ee42d585b30956032a0e2c5fd0c120ecc19f406980d2113a0bccd311c5a38fc6d38df102f237220bac3b901c5009601286b2823300943b740f9804a18da074c60d0c020522072c0e90c32475a071c04b1c6902a609883bd0e0102960ce831481431a24050402d8b2e2a32013c0a9014a0fd476b86050c22099427384d709c22004013802d0126046c01d87b313860ab455f89031af21e543e040a588a2009a016c02701ca037c0f080e504ca009c05480a5100200b421a809301c500b60168c2881c7039413280e3004e02a4308831f053e1814052803b1ede1ecc55f8fc9012e13d2072c801004e030c072803b0b2e00b42e140c3818618e2072c1e1004d038e07c80a9014a20040138f6f04ca039406f80e30246027401d8119086a1f5c83d41198c7a192c2dd84f481c7009c06f80e50c8a18f432580a50152200401d8f6f023612e40c58435041213d404985b913860f4a052c0a91002009c01d8f6f01c6192c31e86450232099407280df02ea046c25c818b0126270c0e681f30d2a30cc0188221014a04fa0c5c1cb157d05d601380e50741046607180f987ea03e2071c0e307ea0aaa071c0a9053e00ec7b780e3012e0882071c29f007610da054c801004e038c2a8826501ca046477083a1012602a43d983ae8233009c2a880eb1f820914071820d100200ec7b78a0f11f626bc509812b051a1be43b2811900b21e4c61940e38aa220047b785e101a2099407181750cd625e46908de31bc2321c00c84530ca236747cd8dd5067a3c1a0bac0e3004e03ac7e0880100763dbc30e817512f220e42dc41759002009c07580e30c3a17442e6804b1bb9038e01380eb1f820994400803b1ede3b8431080e30cd616ea071c4f5013a0da40c54027900212c401380e302ea0fd40e2866d0cd629fc25e41c582ea0fd44008027096218748eb8ee1026210120bac0e302ea12c4308860508ae074c0e281890945071605b80e282eb0fd4098880101c6009c25880ef05be03040288ee11e1218943d78f3314fd05c60e2823681c712c40718611004e3dbc3358613007619348fc914b0c42088409880ef022e12ba071c0e302e212c413288010262027420283bd185205d2071c171004e12c4770880505aa186c0e88131229603bc21a811701c505c620d84b10c3605c43228225004e12c413288011ede00c409880ef018a481426d441b883605c601384b104ca2004296817108fa181c2e784d089b7272c4e989c913a240f44e044d1804e12c440084bd9dc204c43d7447d900212c413280270a5a05c40bac3f50c3905c6261829f02ea00c438789d311d227544e48171138105d623e8f54804f12c412288011ede283c47d89af1432430c37c8765004e01645098119943219a408c83a907ae493c50b906f1421009e40084b11ede283c47d8a19007605d40b4802682eb19ac40084b1048a3dbc50788fb07ea286486186f90eca04bc01d861d0ba21fac50b8a1b06664bdc1eb8a12804f19ac12290c30dee1e2c4d784c30c0a05d450d83330a32120c112802682eb19ac26884db0e5a20cc4248175006112c64008f6f096212f4271ca0f135e25e41078169141512f625888010aa23dbc50788fb143204bc7a286f90eca138450d833325ee0f5407a44b19002154409880e90b2e3fcc25a83bd032112be04e80f083cf045c0e2816303ce3d0459d44ab8ce216ac11985b308b600ec2b1880b048112a61ae8dec892b116c30484d7046a10fa242d1bd0a8a2dec3298265008e15aa23dc5af110e25dc0e98858888f111c15f4407880e15aa1b6cce114ca0db2237c5cb19c1113e00e8f0f02a105f601d87b302fa113a228c03b014e03c2227c7f10245111604f80f088830c0c028441f879221421a5c01506960f3a20dc3f5187d101e539866d06290f1654983b8829b113c82b814c86cf0f141ad8373198d090e85a848104850d961b283671a0a33c21b2c367159a33c41b28d02880b0ef47844403921e29f45308b6714dd10066278c4d02ce3172121c2430a910fee121869681c7090c07143c98486171a1dec2430a350ede1218860866b090c19a43b384861a621d0c2430cad) (ReplayFast.packedGroup 6 0xdbc7cb8e22812334ac0108e25089238840588dd705ae167c0488e1f029e388c1b88e2921fe05fc17f8a771c2a323480480d90fd105fe1da80751a5600847128c8d0c7e055c13e82f50bde35e20abce151c4e32347fe80290bcd053e05880911c3e008416b814e812300847128e210162375c2cf82d71a560d6c1af8e231c520c0c07d8e27191a18fc6e28019012248941e181f11c163dec6bc414f85fa38541818d2b004238942248ef7191a18fc06887e8804338840108e1f029e0d74146414f8042387c6958e2102ae375c0a78e290a6a114c2ce855d0f320b7c3838272829f34ac0108e1f1c42053c6e282df1bfa1e3c16e8e0a829f34ac0a78e2301f62d141478dfc82af008470f8e2102ae0b64705917108d5055e6958dfd04ca1eda0a7c0b105be37f40108e1f1a564be431f8157016e053c25981951106185c804414f82ae116416f8dfd0042387c6958e15029e41ac6e287fd00e6151423a8b3120c1055e69582df1bfa008470f8e211c5214d405888c31bad00866958e2102ae388c0bf8e270162375c0e88e2906e216742f584170f321c1c146802105810a3616f8dfc83a3150c03a8887004e02520bfc0b105be02dc22b81571c4638846fe836f051a11d45778fc320c2029c7d981d102d205fc26a428d9a561ff48354157851a0a5c2208e291a56375c01d83031bfa008460584571c4241ac0ab8a030ffa14c42da84750dd90a5e4c78e271a56323431f82fd008b011470a428f8c7e1eda146cb8b1c2a3e5c7138d2b191a18fc02242899716385471384a721fe0ed48b286ff0e160bac0148c8c84eb117c2d3402588c611940124273a1be37f2132c0510c7d098e16b8b4c84bf37f412f8fff17be371212fcdfd003e120c6bc803108d2147c2cc8e208423017c0274203a52e3ebc152417589ce00ec10181750422159a0bad0cd0406185c30a85630a86151410883ad05a605d2108c2ff00a1080e30b92fd0c2e135c10885630405084627380f789ae00ec40d843f01ee0782101c04d004e157c27385451f0e0844192811b0406189c1268846842301342af8f870a8a150c29f80270c2a0bfc434902d04220ee42d442118a422bc46f8862f0421096623c840a83c317f40f0424f813a47fa11ec8d7123624249758508845b02dc91885808433186c0cf8219086e3d4424984e709ae180c30d819f0c1e08643a9830109c213ac1168acb2402165c27142198c364bf41fa830306020fbc27084e709ae13ac116819f0c1e180c30a85e1049e086414b8097062e096412f83270ae60c8c0b182dd0f5200c411e425f9442082c56f4259991a38a459f8dfc849f0c0c1f786150bc2093c6468e291bfa006c3958e1f2442371429b8c0b09d1093e277861b25fa0c0427084e7045a18541ea84c3049e1e8412c859513b62774150808084b308540188ae7032d093e30d92fd0602138427384d7045a067c30a82590dae093c4988ae70061096627084e70c2a1e82127c6d7047b08f44ee42378cca103c80b8516845b186c18187d884171b144818253032d0826117887a83fb15ac9758cf080c700ec408806283df0bb42ec41eb8cc61974587406b837201aa08fc11f1ff905c65678e3c80fb01f491f415b84b222fa067c04d00a20c0c05b850f019e00c46498e3d1a6235fc224848d0ef61b0c39886b504f237c2079c6b512a1033e0188184810323ac48e81ea80171404079881501e60a0c0078bfb0076127424b800b2316056c1a6400b816e32040798501019e3cd400780b3092e00340f78283016207f45fd803b1096020403e800b04e605c40da4081810214342b4827283df03cc05b81b882b7079411040f385060b7c00780b1016e2fec0798f350cda07bc1f982090162083403583d502b508261418501016207f401d827506b2081c6c941ef816e43545fd83ff01e7003c28081fd016e18a487e400f83de003c31d8bfb05ba2a4c1ff400f9bb607bc33686750c7602dc01d8209084e03cc00782790fba138a104cbfb13dd03ce0f7863b0076109c816800f01e62dec3dc40f38a0200ec213800f03de18ec816819505be19b433a8f2f01e60acc7a7827319c23a146a08e7106d61eda0f7c0b71e6907b6269853883d723e4496820f12410786304814883a3490410141cb8b7a44420bbc17704f1071e1d48556837716ac07485630aca20420ccc4ff0d9506361aa921d1e7d062e6df8cb3033235920bcca9f086105061a58fe081f715145bd83f5179d03ce31e863b1ea240b41448073102903961cc85432459038e0eb8ce306e63802060c03b05e102fe17983ca81232c4427b407fa44221b2031c81b00ad017e30c8617061e185c30c8545028a117c02f81ef03d64484006856d00c60c2a034c2ef0acd017e02f854508be0514405860d0a55017e2a2861900be01cc131825f045a117c3008027028a01a4074856d0ff616ac26082ef1dc2257448184e306a23972034c5452412186402f807f0a5e003422f81451036472430c830a80bf18642a281ed061601a4131845f2412024402f852f02d2169a048c6190a8a07b422f860d0c02051417486550ea501a622f85450c321834300814501220a3c034409184c608b422f860d0c0215140a2809103a608d42c784811016206c0188ee10bc2240c6468e271a5617c46d140918a8a117c30c814500d310fc17b830a80c7)))) (q (q (ReplayFast.packedGroup 6 0x47c91888590cfd047e07d864b0ce2288c4a982df023e16dc22f85450095047e511895305b608740458f550a1e0b7c2ca811f003a0064627840118b2317462984690892122c3b98679055e316a08fca2312a60b6c04880dd1446254c16f80d9043a022c7aa850f0b2a119c08f8cbb196e23441a982af06ce19e4181877301fa110c244411f9446254c10e808b1eaa005c6338c63071a31d207ecc7b002e333a07dca2312a619c416f85810a4d0376663801718e50366666801718f1024663680171981022e16f84fd011500ce875803302450236005906080db19741d8842e80d7009c0688529081a0bfc82f822b1c7a324c6988ddd1c3205ac22487e8809f10b4212815f0f29011604183d501aa0d1a010ce951a86069c651401385be0b6c03580210026117418182ff008a0aac0368def009e3222036cef722e1013e027817300da00f447883a311e501b64aa83a312ad013e027803d02e62562027c17311e90116026804f1a160c8c36f82ab12ba01b40468045012205cc4dd4045936a233c022409187460f9447f832f1cf902365158a2f074628b2036cddb1d1a29c457a8d40809f01340cf8def07720f148b88fd50b121c4c7d740139912013c6f7806b05b60b7c046806d1a7e39cc0098045035200642338aac811b35147288e7702d60064046406d809e01ac16d82df1a46379c0b98efc809f0b7c6f94025954a0e8c551402185be008416f82db00d60094036845f0ad6067c027808f05fe16943dc8328811f159c19285430a8a1a8a027c2df00d601b4012808f05b63384048856b04ea009c02740919cf6004c06c408f90a615aa036cce100d60b6c16f819f0b2a342c03680d9011e0bfc19181ed0121023e16f82db00d601b42de845f011d036673f8d3f1ce6011400e9224811f342c3ad85bd0b2a067c185808f01220ca423b82ef022e046c41982070c8d024607a8ce10d8a2cf4589837f02d604f2047ce7f1a7e39cc0228a55244901b616f802080d70b7c0358caf0162036416f806b195e01b4670809105fe037411684e10cfe023a06ecdef002237c41b98a3080d701b410e82df033e02c47aa815d084210ac23c8bfb004201ac026824109d90086181802081b30c0c048ced50a52275203dc331160501b6036845f05b602ac1cf83ff1bdd01b605882db05be016439b807b00da14a416d82ff060644cc23780c680f7016439b85db121a0e6c23782fd0606187c415406d833e24341cd82c323ca0db423782fd002a066c1a78566809f1b147438a20808b39fc69f816b1c9100962cd884c80433b5429487cd0372286a009ce490b3e39fa008c0211c5201142a2814500223394695801d009e3894012845f05b618b40368091213215bc2ca85b10b56087403d914302f6004a048c02505b6382c0088ce51a5600740278e251c42375c16b808d8b3e4892022cd2b002233940128e21011a0dcc711830305fa3234713863f00890236695808d1af20084714802508be371416d8a971c1600446728067009e3894224801d1c42443c8ef82d70d361a8413f80b30e5e1afc79381511c3e06542a182b922a6003403180910116032c33f4091804238a413a8024811b37140088ce5009e38940ec801d02ce1d9c35c8679004a388416d8e0b050e3cda036c54500be15ba027c2df004b004467280fd1bfa007c0278025004238a422c8d2b00da1a8404680671b8a38845bb8e1f1e7e4a6c83581950ffa11d483081690016128a027cd2b004a00ec0108e29002203f46fe8ce50b66149494d8dc50422013c6f581c50f3901b638290de804b004407e8dfd19ca34ac01285251b89009600882631a5637f407e8ce5003e389422387090d8600940188766804b07e45774021804a00840088ce500da389412f82e080db00940108dfd1a56114c0088ce51c420de486f8bdf251a3efc37f8dc51c3e019433c918b0a9e35e416e8e0b154e3cda012c021002233947108379057600446728dd71a5638841bc859d004237f413187fd084e07c486f87090dd21b0c10b878d032a05a443540219a56114c0088ce5003a38841bc855300420b7c7128599114e298c70f85331b8a019c24887328043154c16f8aaa802338840108e2501b2053c008845d004a16542cc8e290ada169c3b4813e804b053c008806d1b8a03ec71483031c46130c01080d9012234ac71284491746037435f86bb0f0e19ec77c8415091e17a42f2802481f70c0c242406d829e00441818e23004203640488d2b1c4a11240368e2905fe323470a802901ba1ae435d870b0e5e19ec8b5848f1c3e10648b990fe81bb34ac6468019004203643b38e2480db1124880879b0d8601b489f40118042004405880cd9c4238940e58e28802334ac008806d80323232008c14f0aa6389c01080d91a56389422480830022388c07d82fd191a18fc6e28e1502ae00a425387e9076a047c324859121fe049432c8e1f0d5e09448bb4011829e117c0088dc5028a151438e909901ba15ba008c14f08be008406c80911c4203340138ef7012a387c0068011048e04fc710859500da0b6c70540cd87aa053c22f802101b23894695867f0ad615bc59d859508761504942914303ea35e431683cb019a0bb40a0414f812237f4695802120d6036605882d6812334ac71080911bfa302c1b7835d1c46387c1448091181638846fe835d1c3e) (q (ReplayFast.packedGroup 6 0xad430b8120826b17840fe41338a2240e207cc5110bc603e2092c9a102b9048602680b1076e0e52021c121043e010c33a84e1016e0484008852d09fe014418180b10ad621c2021c121024a19bc27580510606420c10d85f50c0a004419f80b1072a089402141258242014402682ff08ba0c0c8a480b1248a0e54008812390562882090c0e3009a04d41518675256a19cc8a490051555038e3379000810f205c685400983ae038c7014005803e1a9400285ed06ee371c091801f0d4a021c0328009000a0ddc09086c30d1e020c15b81250dd645b46568819034646047454125824a45b484b8c74824b1a9c2a2918122d2051a091c6a5000a020c15b927c82430df40024093824a0f347ac8092823b00840c440ed816e06e4022c0b70f9a03b4005848305be011418488730fbe0c3c00883f7078e2b648ca88cf018a0a0c08e40ed804e02dc3e690a9041a120c076821d141e016447d8a1f143204ac0e38a1281db1284854822081c300840cd4045808a07dc2d9866d062a3a8c0dc87cd09fe004447d9193142101160288303002201142d885ab046600ec07082df1c6e03b405883d119da04841b980c681db013416584e10c2e24e4481404581c20b7c0268c95223624e402280b119d9038616f8e3c80f724fc1d3807b15a9037e3e889a507462672062cdef0952379202ec02100b902f62a78a970d09028e0518e60815301cc010809481230094259804d00a60242012c04d00a60c8c28180250123220c17040258646140c048805300a2009c192861b022e40940124053809a00ec22e82ff064a0c8c2af856700a6140c922801521e22b2c16f88c1112600c409f4091809a024422e86ac8123141c026803b00a202a421f8817012102a621288d90432238a049c3e70afa00f45e04043806228c2017c0210262099c4664021805e008402681b4805f00840498131005e05f406f881e805f010c0548021035e00bc8a0830a815304c40108043037212d44fb4043804201345808020805f0084026802104c206cc010803b0302170a010c0930076029c01780b1004e008402384110f66270c05480430da63b82021c56b0086138c6f140a984ba43a2010c02f014e024c098802102461ecc0fd8ee10126029c05880a90262008409187b3004e09c40bc80c501d607ec01780d1017a03842b58043142636bc7368d891cd6327c69e837b07c61942070c0a9004e2f5c13840c596e63d4205ec0a90126029c098802102461ecc058802704e205e45eb9007116e2be2054c0a70262024c01081230f6607ec01380b1005e43a4076806b9b9e3b8427140218162037c87480c501be038401380b101da0084271822b1c99008606280df01c2009c01781f5004100be05880bd015206a404980a70262037c09187b3004e00ec4e1802f256a220c0af81b0805f02a40d48093014e04c406f81230f66009c01d80eb04ee011c2b5813302ba41843a285c3005e296c18381d100d620148a582d4826702a40d48093004e09dc0238133017a03ac01d81cb031a261c0e884f509ba2c220e8cddd086a08aa0e5c5dd1f9207d427a8ddc82f303ac0ae817902bd02f605481a90126029c09880df02461ecc01d89c30856057c26980bd05be06c60088031027902f626980a9035203ac04980a70262037c09187b30076009c21584b3084615d45de8433048a080c0d8825d017906c604980a7026202a40d480df02461ecc21980eb007610ac25984230aea009c5de8203147e134c4e18245098617ec53e8a7b1502243c27983d9054102a60538093096a02a20d4c0b102620a6c2cb84e3004e373c0768047124a010c6f1417f94d2092c52c417b921a0042084c425021105ae27f80c081471624051416780620b220abc19503d105461f88396829f06c41ce414b85160a520a2c34113ad050646c92b505f1042621985450f7d03f6138802704dd039627f83491e1503761868e2d1c6a0d7470140d98af629a204bc293208207aa048c2c305c1023e24b8888811709e410487cd09c501e601d85d6806f19ac04b8148804b0c1c184821907ed001e210842d0b06191a000c1410116288c4a982df0b7a0004181804d08be342c7c7808f05b6024452a803b05fe0c8c003802501ba0d9c1c5893515d60cbc56440258a861d8a003c7e111322b7401b40019446254c04582df0b7a117c04780d905b602442338a55007600042ca80fd028a110c28a80070a86122420987730cf23bec16783110712454c1aa80791172009417e8cc3002e31ba012ca21004a06243c486c5027a04d42b8820f032d023e045801d19be006451189530b2a0b6c16f8a5518a63174233816b0892123c3b9877b0cf21b0c77d831318aa0bfc45d814a8117288c4a980010b2a0b7c072808f05b629540a0808b028a006462c8c5d18a6317c333838b0211051600080d901ba03f4048838b0886042628a846702120b3a045c14101ca288c4a982db07322954047808b05be007406c80dd01fa02441c5836115d9050662d801d11a1023e511895314aa022c17f845d05be0b6c01d890d011e24aa08fc59304f10396511895305b6039207dc22f04f2004a072ca2312a603ec072808b14aa243419182fd1651039611d85ab0cfe0b6c2e880e50a9503ee0458a2312a60b7c918845f0a86295401d881b1219022e511895305be00ec04580fb09f6) (ReplayFast.packedGroup 6 0xbbc54340958b4a042201dc03b012903a601d80e880df00ec0374139807605e2089c03b0225021e01d808680d700ec035412380760502051c03b0145023e01d808e80d300ec03440bf807602fa090c03b08f5042601d8242820300ec24a40f1807603c207dc03b02a103e601d87c281eb00ec3e340f3807611da077c03b15a5039e01d864e81c300ec17d40df807615d2066c03b03bd032e01d88ec816f00ec42c40ad80760fe2054c03b1071029e01d8836814300ec41940998076206a04ac671109d007e00f80890d421c1420e82c11c85022e01d8013077501ee19c810e80e3145420a8443099500960098024805b00b403d882100e101ee0988021218100b601d802d1bb620841ff402d804200b203bc80901be084c10a8a9c80e30a0c27a4063802614a2030c59f00b1014e0098025002100de30b819f0bfa18240e98859038900b63dc8444802702dc01b8c210026139426984e109ba00ec02885390086008405680a7005a2bbc4d1803100c21b3c0798166805b008481680a104f23c141de822f02e600b201bc05109c2134c2728013006e014c01d853900862aac27a81092025014e512831d0076143c6908ddf1ba2321c08082bd1ade1c249548f7b0d864b9c8e88dcf0f7212bc13c403785c2004e269803b00a214e40288013169200dc0084013816e139427080110ad600dc02887a9002603840ad4037807602540288077004b00dc01282d900a62432012c037004a0b6c029c04d00a50096012863d0c9600dc02882db0b7e0144071807a804b00dc26b803b08ba03d401280a905fe25cc02887b8806f00dc026845d248a0bfc415830308ba013456e803b144212b448186c500c60fa404a8824806f1174026924506060bfc01d803700c6240c178836300e60092031c2ff08ba06541818063248a2434363839101520092031c2df032a0c0c22e92af248a0bfc0318193149e2372031c45d05fe065456e8303004a2dec922818b02460c0c22e82ff00a2018c24f836480c7039c2de8930804b0bfc0128063009a01442708021015a47d407d406385be01c417f805100c60334012c90d05b60092038c4e100a2018c0388077816e2aaa038c04d0606117446c92af08520bfc031817b015e1d8c045406380e2013403182ff064e00dc30a86171672053a038c17b00c7014405b8c21259e018c2d681e10ad5018e028801105b61ee47e98200806f01344e34015802a02c4006c01500a200dc0dc803b02d204e400a82df006e087c0068fb305860144185803b036a12fc419806302ba004453a8031030a0262031c05113f206ec6194037802205a45948015043e017402785ab019603ea00ac0150f720b6c16f8d0b02bd005608e800d1f6605a401d806305be16f47c782ff0792107c00a8007079e01c47aa80ef00ee00dc5eb81d481df16f401d84bf10b2064c008847f013305c44ea407780c60bfc0da406385be001c16d82df1a160c8c0068fb31eaa06c2006c0a9217601dc22f85450132014410f92611552448c006804700c608ec2e98231047206cc07d409980ee151412780b480ef048485d816900a2087c3ea8f3f06ca01dc08b82df132e4b240778a7d00a205a40c98171002101de0b48a7b14fa199479f8c070faa00ec3fb8077085a1094023865b09f2064c04c8011132a0ccc49b893d124e247c49a907700da422c13d857f0df603e20b4c17d030205a4338805105be149a0b4c01102d2060616f92310302191416f803b05fa01740c4867f15a20fda0c4c64b0c32207c065418185be05f4028852882fb0b7c0088d0b06061d6c0b4c2fd05b627920afc32902f5048616f85bc812b014430b804d022615aa03dc197144204f44988031042a2a5c03d8dda81171a8c56b406f802a0ef40e6406b8cd6048201bc02100b602c401d80370226022a01bc021012a0034056806f0076158c2b2806300d617f401b406b804202c405681690e3a01bc04a800d00e2057c02d8f41049a01aa0afcf410322079c61482cd006228ca089cbbd0a72271a06fcaa1041e2ada027c5b3009e116423885b30ad6037c2d9815e81bf0b7c028830e813b037c089404f809e0844076404f8b6615ac14185b30442027401d866d062a42cc4eb8501009d05e621982ef0409057e3058314828f00ec41a819c81d320bc074413f921e29ec53e83330021048639385bb0bee00dc7e04111813e040a07ac7fb03c101ee1d2807a80a705d402940cf80423bda057c2d1004901460088051009a02bc16c80b7066a0cb4029890c815f010c05780510606033c27080b10722013407a91d7082209c2067c0af02220134028845d00760bfc01392b5248a02c41818363027a057c01840af80a202c405783030222053c0268770815f014418182ff0222083412280af09c204840c28e19019e4aa44098e0f0b020c4c02c8acb13d227ac477863113e1033e2708283019d048605780311026013405784e120f209e2057c111009a02bc09e803103fe096414f92b502bd02be026805106060bfc565803114620484325863d054e014c1908395015e01ba090c05105fe20aa088c12100860134028803b17da02c4181813f029e40540888226827f014417f8327060602c409f82b501ea0f8209fc12117da014402683030162010c2ea8279026203ba090c05100760bfc1938303144202c409c83950d8a))) (q (q (ReplayFast.packedGroup 6 0x1e71c80131c0e0b7c721800705b6384c2338d35192e0064058800f1bc1004e003801306ba033c71840138016004c6f08d35003a10e40b282dd1b064184866817a803b004c69a8e430a0a41a2009c0b1000f38e467780071c0e0ddc23980071c0e33bc71c8377002602ac059801d006234d47038e3906ee14946e68fff05c10076703804f1a6a391c2928f6107023734032918b00de076a009ccef000e381c71c83771bc2141416e86fd1b9a34d422a816511624a346c18065017a38c2003c00b05be390c67782db1c72384c69a846700263784003801d2222391a00eccef1c8638e4709801104ea38c48b883610716007400580231286121c4a04023801629f419984871609007600589d511e60ccc4fe4013803a003e2cf913a8017018c00780ed0016023c04381bd050600b4009831b0121002e0078045002610cc16f80ab01660c2407080330016015a007c2df001d006e8cd92fb1f5d003e141801306121284016850f010e003c8308f5105ba01345498ddb1bc2321c6e98dd11ade24fc04e92ab003600e41548023027600f437f84cd0cee367403280350a9901362508011008a20c4040832f00ed00b6016804d00c5015e02b83fa81230a0c045c04d04f101c642a8f1080d700040128009259202a44ff406994ce0044485832f066629a40228a5e809713bc0e140439432010c47d404994f6292c544810b150500ee5138a47168617e2004c001004a1b240548996800300042b185650095001e05980148003009400085630aca19ac004800704760874300803b05b60254045812502f500ee0048007047602c4300802500020244053854b0db21dac3a689750932069447b912b1265002633580a90149001e00080910ac615943238899000e161c0508f55007600c402480dd1dfe0022024c2db00a204f400840018002186404885630aca063c0358071028a01a40a18049244e12dc16e884680e3000430c8ce10cd60244008818f02d217fc30a85950bc237cc17082351ef602dc252807106ee348c0ec8d8a80e337cc7478d8d00e101ae0b480cf018900062b285630002012e04c804b02f5000630c85ff04760004335829c800315942ff866b0292028425285850b06067411d82e90c2a186404885630bc201ac04d81c9097e061c19b927f02d225ec3a6816312ea00040e781a50299026e2ff866b02921614013896b033a0ba404d406b8bfe19ac0a48585004e0ba411d806b0c3202bc11f896b033a026e1ea8091113e0e8c04d83ef148d026e04880270022026c19989e324ad02be0868115022e078c05a4091812202bc2b18565004e19ac4b48a61017e091412982491426294c06180250c460f5406040c385d2052414281830141030653d890f01320124025890d147e29f47ba8878817f02bc530802712d2049c48780910ac6159433585e1004a29ec05f8a7d073640dc82283d507b61be437986f70c4629e43918f5b0f1603040a480e909de01245378403158205b451f86e7007a110c1958f70818316145b080a0817f158c2b2804b028e00ea048ca7b015e298401389690ba6294c12485d114f2243c1ed9037012229f2057c283027d026e46b8fd9121100ee009803a8127030c6014037806e1fca028c42300a1024600987ee810f004c314407d80260a02039c02515b101ae039855480d304844eb4051886601a2026c2df0042013c93e8011018e01141cd40438666286a01bc05104321472012c04d00260044012806b1442010c01b802711b20d1403e83f1010e49f47d780eb0189021e009804d004e23648b4407d8026009c46c92b501ba09ac004807d058e032c11140378022004c0358043009a240c5108051010e115c01b821915ba231a01bc011004a004c183826b096600dc5a040878022004c02186c505620134105819712060094170808701ba09ac16385430202048a043c01300a2130c1ea8219095a267c37a87970a7610f41c7893080d70044012804d002601440358087015e02fc135868d0f52115c04988d901222d0495782d10ec5024e028804d00d6021c05f801300220094057826b0d1a1ea40218a7d012623f4013809b132902fe009845b2292150c07b40af810e01ac0088025009a004c0288219060223648a48091015e02fc77f927c810f01ac026801300a2021c10c914901220b7455540bf809a004c8a480510d1a0b743d440878022009406e80868137120c0098a7d09860ac4129926709e628fc7e18a6a8127249c1998aba810f004c1cd406b80860044012804d0026130c04d808701ba29f453d88fd0666249c097806b0aa6116c04983d1256a24f405f82550be6171449b406b802601440354087809a004c028821906022364043832301820b742de40c180a2013410c81128137004c028809b04320c0446c8087019a1b1a04dc01300a2026c035c5bd00d60b74048409b8026116c163809307a2150c25981390ec5024e2b185fd020205d2046ca9910be218c4b7809314b101d65eb817680ab00b408e4045a06a004c2bb84ff0182026c03a8283008a03c402a8529246e0b7483080e52265011603a8283011a004c2948279008901d603a87b91fa60b74031408d8332004c03a857709fe018c24e808d05ba3f4c89980f30f720396177808f0442079407a4075802615dc072866d02d601d4039856b09b2018c24e808f00d2) (ReplayFast.packedGroup 6 0x1740988021002a49f2000c90f00060164012800512360004335806b00ae24540d083f50cca244c037801302222442009c91507463f143b087410216063c4834005800a244c001805900ae0bb400981030236412a009c0051226015c828890509e624541f182ed000624441d18013002e242417382e5066e01bc1aa824504b604a41e685dd00861d743af816f09923d6c36a81bf035a06ac01f8236802f0014489891500ae0bb482883e312220e8c00989050bc2000c02c8025020e23ec230807302d20c2a009c0691f6e09141258337121100160018059076a0f7402b8915022224441d1822900de0154023820d043e087401d40038026245432f8595121e0ea400b891307ae000c15b82c3000a246c2e292eb003224442bc833b01760e0c26f873b0a2a1e8c330401980ae0b4409c80e71525001616182b7121e24541eb83a900ae0094002806f026e1d843ae87390e96006c1718019032a007c5f982450bb220ac488861f0676154c1c1401f85c615cc09b87610e720f5c1d480290056034c00f83850c7a0cec19182d1122100ae09b875f0d521d743a5812901720f5c18880db010a176402089110d0e0cec38585c8803f04a412280d30936154c1c3400590020062001c013003e0234001801f0026243c2ca80210269000e01582e3003e034400980171226245448783a9004a1f4c3e7865f0b2a024c2b5891b0b8a4bac01b85150a22132426384c5000a2fdc653811911b6000a002c083108a3da40028708806f17141eb8eaf09be0dac3d886f1077d00ae0128308803f004c4878915002e244c1eb83a900ae01bc09b81290ec21d743a08f5b0e96006c1718327120a13cc2ec89110af20cec3418393058a0414191804b0056070200dc0b9122a0f5c02b87bb0782244419c8342802f004c48a890f0752015c012865f0b2a0bb400d830507e20fbc037891b047a04dc3b0875f0f3e1e5c2ec8911066e091400b401b80ae0bb42b989150752165415b82c3015a03ec06f80ef0f9201bc1ea8339123604dc97587610e720e0a009c5950666015c00982ed0ae629ec00d82b7058602b406f80ef0f920f5419c8a9525d617644158a8307fe02641c180c90e6a01e439e80d6803700941f5805680270ccc009859514f6015c9638a4105a24794028809f10d245c493d80a300a60574325801b14960b840aa840719a5004e00c83310666015c5448a83002604ac2ca83ff14f6007c0ca803700de0f7c3dd87ad05c61b441938a41210221ac4e9403794f60a2c5448131004220747be8a9503ea20f4975806c803f0cec2bc85950e9e1d443aa87410db61bec1c9810b155e019408282c510d643340ac8561148100660038042802701a41998a831512009432f859507fe29ec19d80190aa64bac54a866f004e1fcc037801307be05842778511062e3b1200cc33314f616541ff8069150615e4544865f0032009c54a80bb25b613240178a1880330ccc53d859507fe01a454185791512197c03783df00322a5400f80370f5a05843a78513243500de1998a83151229ec19d859507fe01a40128a570a1600dc03f8ec4803f0ccc5448a830b2a0ffc53d806f00322a542bc865f0a2a14442d082990f46295c3a180ff009100661ef85790cbe16542f080bb0ad60fdc96d8c470265005e2bc853b25d60e9428a85a0800f065400c801f004a01d402c8061009e017c45e892f002e193486a8375000e007c2ce90d7043601340ab91ed012a1c145ef878711760084487800f0992025c83f899880c3013c00b864d21aa001c00f8019032a01842ce808b21ad018602f88bd125e005c32690d506ea001c2258ee1003e00640ca82bf0e0a1e1c88091b30129017e16f804f802e193486a80072222436200fc195002e0064012801f117a013c32690d500b2166416f91f8809f00940138bd70cd605a408f401f8032009400380170c9a112c77090d5004e17840ca8375125e0afc3828787003e156429b8095235e038c00c80251dc2009c0ca8a8f235e086c392401f804a001c00b864d21aa167486b859506ea24bc22582bf0e0a1e1c77085e1032a0ff49408531012a2a3c5bf872500e20ffa00bc017003300943e6401780fa06540128061009e02c400b807500fa0094030804f016215ac00bc8bb000e1784000861900be077404a837300ce005c45e801f0a4a4a4200bc06706e609d400c801701aa022434f875707da102400840198032323a030c19500fa0184010806304f2000404d845f099e03e41ff409b832a0094030806300423a8c13c406381c64862030c07d004a1884003806321b2167c030819500b200040bb40639176001c0ca82df117a28942268377057e1c24352806301fa2a3c1ab809480c7038c5eb806280c32f5c003862100c2436203ec6a721aa01f40f94097834e06dc64240959a3e069c642408d804e246a005c00b0119010e0058042802b002c00a400d80160032048c00b02fd023e0058a1a810f002c04b40818016036202ec00b00b901de005858a80df002c41640658016052a031c00b1ff1015e005890c80a7002c51b404d801629fa022c00b12dd00f60058a4c8073002c52c40358016290a019c00b150900c60058a90805b002c54c402380162a2a00ec00b122d00660058053000e32441b08a7d191a145416f8c948027002c52c89090666295a007c00b14f9)) (q (ReplayFast.packedGroup 4 0x1c047800324f60034022802f004204c4034881d1efa00b41488038801b03440018009001e0ea4002801100ae00740128033001a008c17683372092002a006c0090af2003c00181370eba1d2c7ad87610e820f941d4801d00220cbc02b80070a461eb43dd833b0c660b8c3688393064e04140e080348013001402c800900b601a2004c059002a01640028009001a00b2002c01100ae000c1228005002e004c02c806b001e0f540888077074600ca009c003000a01a43348245003a004c37c92a08027001c047801704da01140098002802f00141228003003a04b4016801700b2006437c87650c6a003a00cc08700d1005e016800500d20914006c01100ae000c08890c300661be43b2800d008a0f341d1800e801b0084098805d001a49f40074005800e023c00e800304b609a4133800b000a005c00140138eca004a00bc3a9001d00561458245001200b412b8091008e0112009c137001d000e018800180220004001800597ae0162000c0150df200043788004800300543798f5b00020ccc02b800300b20c9c52084f308da054c5e68a4b02aa274a002c00500de00041998a7b00ae0b8c1768a8907be004c0874015800a01bc000833300d2000c02c908b208a2a541228008800b000c02c80010666001453d401386720cec1a18a82800b) (ReplayFast.packedGroup 2 0x2000c0088057000a0024006803d001e001c02283e5026e002c3ae81ef0bb20d0c3a5802305c601ea003c00f001a00f40048595000600740968007011e00bc0138081241a00b2005c033001e0ea400e80d1026e1d843a0810b2076008c16282ed066e0eac1f7800a801b003c004801100ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25897 : (runProg 6 (evenMask 217) (s25897,get4 s25897 0) p25897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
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
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h68 h70 h76 h82 h88 h90 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u100 (R u76 (R u68 Z176 68) 76) 100)
  have u66 := (R u100 (R u76 (R u68 Z182 68) 76) 100)
  have u72 := (R u100 (R u76 (R u68 Z185 68) 76) 100)
  have u84 := (R u100 (R u76 (R u68 Z187 68) 76) 100)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4158,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1382,(R (R Z5307 u84 84) u112 112),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6580,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z455,(R Z4486 u106 106),Z455,Z455⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R (R Z6941 u70 70) u108 108),Z2645,Z2645⟩,⟨Z3326,(R Z7716 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4795 u72 72) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1958 102),(R Z5853 u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2841 127),(R Z7147 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3633⟩,⟨⟨Z1057,Z5145,Z1057,Z1057⟩,⟨Z2156,Z6292,Z2156,Z2156⟩,⟨(R u127 Z3045 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4260 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5348 u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2525 113),Z6623,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3226,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z550 79),(R Z4636 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1656 u88 88),Z5630,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u100 Z2690 100),(R (R Z6985 u70 70) u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3417,Z7755,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),(R Z4836 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2022,(R Z6068 u70 70),Z2022,Z2022⟩,⟨Z2886,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2886,Z2886⟩,Z3680⟩,⟨⟨Z1086,Z5186,Z1086,Z1086⟩,⟨Z2241,(R (R Z6372 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3092,(R (R Z7401 u24 24) u88 88),Z3092,Z3092⟩,Z3861⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4372 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1497,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1497,Z1497⟩,⟨Z2541,(R Z6679 u108 108),Z2541,Z2541⟩,⟨(R u127 Z3252 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4694 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1737 u38 38),(R Z5748 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2750,(R Z7044 u82 82),Z2750,Z2750⟩,⟨Z3495,(R Z7831 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4891 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2095,Z6148,Z2095,Z2095⟩,⟨(R u113 Z2943 113),(R (R Z7243 u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3719⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z5208 u26 26) u84 84) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2317,(R (R Z6399 u24 24) u88 88),Z2317,Z2317⟩,⟨(R Z3123 u108 108),(R (R Z7489 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R (R Z3919 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u24 24),(R (R Z4410 u26 26) u90 90),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1534,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1534,Z1534⟩,⟨Z2594,(R Z6900 u70 70),Z2594,Z2594⟩,⟨(R u63 Z3270 63),(R Z7672 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z704,(R Z4763 u72 72),Z704,Z704⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5833 u112 112),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u102 Z2793 102),(R (R Z7084 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3557⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5086,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2140,(R (R Z6215 u82 82) u108 108),Z2140,Z2140⟩,⟨(R Z2991 u26 26),(R (R Z7286 u82 82) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3760⟩,⟨⟨Z1273,(R (R Z5261 u84 84) u106 106),Z1273,Z1273⟩,⟨Z2358,Z6535,Z2358,Z2358⟩,⟨Z3177,(R (R Z7510 u24 24) u88 88),Z3177,Z3177⟩,(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4174 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1392,(R Z5323 u112 112),Z1392,Z1392⟩,⟨Z2465,Z6588,Z2465,Z2465⟩,⟨Z3214,(R (R Z7530 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R Z481 u12 12),Z4504,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u36 36),(R (R (R Z6948 u24 24) u70 70) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3375,Z7722,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z5865 u112 112),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u127 Z2850 127),(R Z7163 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3641⟩,⟨⟨Z1069,Z5167,Z1069,Z1069⟩,⟨Z2189,Z6339,Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z7342,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4282,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1470,Z5372,Z1470,Z1470⟩,⟨(R u113 Z2529 113),(R Z6640 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3232 63),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4646,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5659 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z7020 u70 70) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3452,(R Z7761 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4855 u72 72) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2028 u104 104),(R (R Z6083 u70 70) u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7207 u24 24) u82 82) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3690⟩,⟨⟨Z1096,Z5191,Z1096,Z1096⟩,⟨Z2254,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2254,Z2254⟩,⟨Z3099,(R (R Z7408 u24 24) u88 88),Z3099,Z3099⟩,Z3873⟩⟩,⟨⟨⟨Z300,(R (R Z4380 u26 26) u90 90),Z300,Z300⟩,⟨Z1503,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2545 49),Z6700,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3256 127),(R Z7636 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4708,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R Z5817 u106 106),Z1783,Z1783⟩,⟨Z2768,(R (R Z7048 u82 82) u108 108),Z2768,Z2768⟩,⟨Z3508,Z7839,Z3508,Z3508⟩⟩,⟨⟨Z877,(R (R Z4899 u72 72) u112 112),Z877,Z877⟩,⟨Z2121,Z6163,Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R (R Z7252 u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3729⟩,⟨⟨Z1171,(R (R (R Z5223 u26 26) u84 84) u90 90),Z1171,Z1171⟩,⟨Z2328,(R Z6424 u104 104),Z2328,Z2328⟩,⟨(R u63 Z3138 63),(R (R Z7497 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z3984 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z4416 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1541,(R (R Z5539 u26 26) u90 90),Z1541,Z1541⟩,⟨(R u49 Z2598 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3274 63),Z7682,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z713,(R (R (R (R Z4770 u26 26) u72 72) u84 84) u90 90),Z713,Z713⟩,⟨(R Z1894 u38 38),(R Z5838 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2798 102),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3587⟩,⟨⟨Z979,(R (R (R Z5108 u26 26) u90 90) u106 106),Z979,Z979⟩,⟨Z2144,(R Z6227 u82 82),Z2144,Z2144⟩,⟨(R Z3013 u90 90),(R Z7292 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3764⟩,⟨⟨(R Z1282 u90 90),(R (R Z5285 u84 84) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2367,Z6547,Z2367,Z2367⟩,⟨Z3189,(R (R Z7514 u24 24) u88 88),Z3189,Z3189⟩,(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4196 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1401,(R (R Z5332 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2478,Z6600,Z2478,Z2478⟩,⟨Z3218,(R (R Z7536 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4534,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1629,(R (R (R Z5581 u26 26) u90 90) u112 112),Z1629,Z1629⟩,⟨(R Z2672 u36 36),(R (R (R (R Z6954 u24 24) u70 70) u88 88) u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3392,(R Z7726 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,Z5943,Z1977,Z1977⟩,⟨Z2862,(R (R Z7183 u82 82) u108 108),Z2862,Z2862⟩,Z3647⟩,⟨⟨Z1074,(R Z5173 u106 106),Z1074,Z1074⟩,⟨Z2210,(R (R Z6352 u24 24) u88 88),Z2210,Z2210⟩,⟨(R u127 Z3063 127),Z7359,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4310,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1480,Z5394,Z1480,Z1480⟩,⟨(R u113 Z2533 113),(R Z6656 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z4660 u106 106) u112 112),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5706,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),(R Z7031 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R Z7782 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4881 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2040,(R Z6100 u70 70),Z2040,Z2040⟩,⟨Z2912,(R (R (R Z7211 u24 24) u82 82) u88 88),Z2912,Z2912⟩,Z3699⟩,⟨⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5197 u84 84),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R (R Z6384 u24 24) u88 88) u108 108),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3110,(R Z7437 u104 104),Z3110,Z3110⟩,Z3878⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R (R Z4396 u26 26) u90 90) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1510,(R (R Z5521 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),Z7641,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z4718 u112 112),Z671,Z671⟩,⟨(R u100 Z1796 100),(R Z5821 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2781,(R (R Z7054 u24 24) u88 88),Z2781,Z2781⟩,Z3524⟩,⟨⟨(R Z889 u26 26),(R Z5057 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2130 u106 106),(R Z6176 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2961,(R (R Z7260 u82 82) u108 108),Z2961,Z2961⟩,Z3738⟩,⟨⟨(R Z1179 u88 88),(R (R (R Z5230 u26 26) u84 84) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2345,Z6448,Z2345,Z2345⟩,⟨(R u127 Z3153 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R (R Z3994 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z4442 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1548 u90 90),(R (R (R Z5562 u26 26) u90 90) u112 112),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2621 113),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3295 127),(R Z7692 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z720,(R (R (R Z4777 u72 72) u84 84) u106 106),Z720,Z720⟩,⟨(R u102 Z1901 102),(R (R Z5843 u106 106) u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),(R (R Z7094 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3613⟩,⟨⟨Z1025,(R (R Z5113 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2148,(R (R Z6240 u24 24) u88 88),Z2148,Z2148⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7309 u24 24) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3774⟩,⟨⟨Z1341,(R Z5291 u84 84),Z1341,Z1341⟩,⟨(R u102 Z2383 102),Z6555,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3198,(R (R Z7518 u24 24) u88 88),Z3198,Z3198⟩,(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4228 u84 84) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R (R Z5336 u26 26) u90 90) u112 112),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u49 Z2514 49),(R Z6612 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3222,(R (R Z7542 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z531 15),(R Z4624 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1645,(R (R Z5585 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u100 Z2681 100),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3399,Z7731,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2001,(R (R (R Z6046 u24 24) u70 70) u88 88),Z2001,Z2001⟩,⟨(R Z2882 u24 24),(R Z7196 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3663⟩,⟨⟨Z1082,(R Z5177 u106 106),Z1082,Z1082⟩,⟨(R Z2236 u108 108),(R (R Z6362 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3085,(R Z7391 u108 108),Z3085,Z3085⟩,Z3848⟩⟩,⟨⟨⟨Z249,(R Z4344 u106 106),Z249,Z249⟩,⟨Z1491,Z5409,Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z6668,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3248 127),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4678 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5733 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3488,(R Z7811 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2083,(R (R Z6116 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R (R Z7233 u82 82) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3710⟩,⟨⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z5203 u84 84),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2303,(R (R Z6392 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3119,(R Z7479 u108 108),Z3119,Z3119⟩,Z3882⟩⟩,⟨⟨⟨Z357,(R (R Z4404 u26 26) u90 90),Z357,Z357⟩,⟨Z1520,(R (R Z5529 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u113 Z2569 113),(R Z6895 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),(R Z7662 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,(R Z4756 u72 72),Z691,Z691⟩,⟨(R u100 Z1847 100),Z5826,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u102 Z2789 102),Z7067,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3538⟩,⟨⟨Z941,(R (R Z5069 u84 84) u112 112),Z941,Z941⟩,⟨Z2135,(R Z6196 u82 82),Z2135,Z2135⟩,⟨Z2986,(R Z7279 u82 82),Z2986,Z2986⟩,Z3746⟩,⟨⟨Z1248,(R Z5239 u84 84),Z1248,Z1248⟩,⟨Z2351,Z6512,Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4458,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1552 u90 90),(R (R (R Z5567 u26 26) u90 90) u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2633 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3318,(R Z7707 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4782 u72 72) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,(R (R Z5847 u106 106) u112 112),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z7131,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3618⟩,⟨⟨Z1048,Z5135,Z1048,Z1048⟩,⟨Z2152,Z6272,Z2152,Z2152⟩,⟨(R u63 Z3024 63),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3799⟩,⟨⟨Z1369,(R (R Z5296 u84 84) u106 106),Z1369,Z1369⟩,⟨Z2401,Z6568,Z2401,Z2401⟩,⟨Z3202,(R (R Z7522 u24 24) u88 88),Z3202,Z3202⟩,(R (R Z4136 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4164 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1388,(R (R Z5308 u84 84) u112 112),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6583 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3211,(R (R Z7527 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z459,(R Z4488 u106 106),Z459,Z459⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R Z6942 u70 70),Z2647,Z2647⟩,⟨Z3327,(R Z7717 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z734 15),(R Z4796 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1967 102),(R Z5857 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2846 127),(R Z7158 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3635⟩,⟨⟨Z1058,Z5146,Z1058,Z1058⟩,⟨Z2157,(R (R Z6294 u24 24) u88 88),Z2157,Z2157⟩,⟨(R u127 Z3049 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4264,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1447,Z5352,Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6628,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3227,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z551 79),Z4638,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1657 u88 88),Z5640,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2695 u84 84),(R Z6988 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3418,Z7757,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z757 79),(R Z4838 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2024 u104 104),(R Z6072 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2896,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2896,Z2896⟩,Z3686⟩,⟨⟨Z1093,(R Z5187 u112 112),Z1093,Z1093⟩,⟨Z2243,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2243,Z2243⟩,⟨Z3094,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3094,Z3094⟩,Z3863⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z4374 u26 26) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1499,(R (R Z5428 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R Z6684 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3253 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4696 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5749 u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2753,(R Z7045 u82 82),Z2753,Z2753⟩,⟨Z3496,(R Z7833 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4892 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2104,(R Z6152 u108 108),Z2104,Z2104⟩,⟨(R u113 Z2946 113),(R Z7244 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3722⟩,⟨⟨(R Z1154 u24 24),(R Z5214 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2318,(R (R Z6400 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3124,(R (R Z7491 u24 24) u88 88),Z3124,Z3124⟩,Z3950⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u24 24),(R (R Z4411 u26 26) u90 90),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1535,(R (R Z5536 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u49 Z2595 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3271 63),(R Z7673 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z707,(R (R Z4764 u72 72) u112 112),Z707,Z707⟩,⟨Z1871,(R Z5834 u112 112),Z1871,Z1871⟩,⟨Z2794,(R (R Z7085 u24 24) u88 88),Z2794,Z2794⟩,Z3560⟩,⟨⟨(R Z969 u67 67),(R (R Z5103 u26 26) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2141,(R (R Z6216 u82 82) u108 108),Z2141,Z2141⟩,⟨Z2992,(R Z7287 u82 82),Z2992,Z2992⟩,Z3761⟩,⟨⟨Z1274,(R (R Z5264 u84 84) u112 112),Z1274,Z1274⟩,⟨Z2360,Z6536,Z2360,Z2360⟩,⟨Z3182,(R (R Z7511 u24 24) u88 88),Z3182,Z3182⟩,(R (R Z4022 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4176 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1393,(R (R Z5327 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2475,Z6591,Z2475,Z2475⟩,⟨Z3215,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4512,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1606,(R (R Z5578 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2669,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2669,Z2669⟩,⟨Z3376,(R Z7723 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4815 u26 26) u72 72) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),(R Z5869 u112 112),(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u127 Z2852 127),(R Z7165 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3642⟩,⟨⟨Z1070,(R Z5168 u112 112),Z1070,Z1070⟩,⟨Z2191,Z6343,Z2191,Z2191⟩,⟨(R u127 Z3057 127),Z7343,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4294,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1471,(R Z5390 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z6648 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4652 u106 106),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5660,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2717 49),(R (R Z7022 u70 70) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3455,(R Z7762 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z766 15),(R Z4856 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2029,(R (R Z6084 u70 70) u108 108),Z2029,Z2029⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3691⟩,⟨⟨(R Z1098 u24 24),Z5192,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2263 u36 36),(R (R Z6380 u24 24) u88 88),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3101,(R (R Z7409 u24 24) u88 88),Z3101,Z3101⟩,Z3874⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z4390 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1504,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2546 49),Z6712,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),(R Z7638 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4710 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1786 u36 36),(R Z5818 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2774 u38 38),(R Z7049 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3510,Z7842,Z3510,Z3510⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z4900 u72 72) u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2122,Z6164,Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R Z7254 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3733⟩,⟨⟨Z1174,(R (R (R Z5224 u26 26) u84 84) u90 90),Z1174,Z1174⟩,⟨Z2342,Z6428,Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R (R Z4418 u26 26) u90 90),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1542,(R (R Z5540 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u49 Z2608 49),(R (R Z6906 u70 70) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3291 127),Z7684,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z716,(R (R Z4771 u72 72) u84 84),Z716,Z716⟩,⟨(R Z1896 u38 38),(R (R Z5839 u106 106) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2799 102),(R (R Z7091 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3589⟩,⟨⟨Z985,(R (R Z5109 u26 26) u90 90),Z985,Z985⟩,⟨Z2145,(R Z6228 u82 82),Z2145,Z2145⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7293 u24 24) u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3765⟩,⟨⟨(R Z1283 u90 90),(R (R Z5288 u84 84) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2369 u38 38),Z6548,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3194,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3194,Z3194⟩,(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4198 u26 26) u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1403,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1403,Z1403⟩,⟨Z2479,(R Z6604 u104 104),Z2479,Z2479⟩,⟨Z3219,(R (R Z7537 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u76 Z486 76),(R Z4538 u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1630 u24 24),(R (R (R Z5582 u26 26) u90 90) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2673 u36 36),(R (R (R Z6955 u24 24) u70 70) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3393,Z7727,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1978,Z5947,Z1978,Z1978⟩,⟨Z2865,(R Z7184 u82 82),Z2865,Z2865⟩,Z3649⟩,⟨⟨Z1075,(R (R Z5174 u106 106) u112 112),Z1075,Z1075⟩,⟨Z2212,(R (R Z6354 u24 24) u88 88),Z2212,Z2212⟩,⟨Z3068,Z7361,Z3068,Z3068⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4314 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1481,(R (R Z5399 u106 106) u112 112),Z1481,Z1481⟩,⟨(R u113 Z2534 113),Z6660,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4664 u106 106),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5728 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),(R Z7033 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3464,Z7786,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z787 79),(R Z4882 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2050,(R Z6104 u82 82),Z2050,Z2050⟩,⟨(R u49 Z2914 49),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3703⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z5200 u84 84),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z6386 u24 24) u88 88),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3112,Z7440,Z3112,Z3112⟩,Z3879⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z4398 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1514,(R (R (R Z5525 u26 26) u90 90) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2550 49),(R Z6892 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),Z7642,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z688,(R Z4720 u112 112),Z688,Z688⟩,⟨(R u100 Z1797 100),(R Z5822 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 Z2782 102),Z7058,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3525⟩,⟨⟨Z917,(R Z5062 u84 84),Z917,Z917⟩,⟨(R Z2131 u106 106),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,(R (R Z7267 u82 82) u108 108),Z2965,Z2965⟩,Z3739⟩,⟨⟨(R Z1180 u88 88),(R (R (R (R Z5231 u26 26) u84 84) u90 90) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2347,Z6456,Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R (R Z3995 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4444 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1549 u90 90),(R (R Z5563 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2622 113),(R (R Z6911 u70 70) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3297 127),(R Z7698 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4778 u72 72) u84 84),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u102 Z1905 102),(R Z5844 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),Z7107,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3614⟩,⟨⟨Z1027,(R (R Z5114 u26 26) u90 90),Z1027,Z1027⟩,⟨Z2149,Z6246,Z2149,Z2149⟩,⟨Z3018,(R (R Z7310 u24 24) u88 88),Z3018,Z3018⟩,Z3793⟩,⟨⟨Z1343,(R (R Z5292 u84 84) u106 106),Z1343,Z1343⟩,⟨Z2384,Z6556,Z2384,Z2384⟩,⟨Z3199,(R (R Z7519 u24 24) u88 88),Z3199,Z3199⟩,(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4240 u84 84) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z1426 76),(R (R Z5337 u26 26) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2515 49),Z6615,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3223,(R (R Z7543 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4628,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1653 u88 88),(R (R Z5586 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2684,(R Z6971 u70 70),Z2684,Z2684⟩,⟨Z3412,(R Z7736 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2002,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2002,Z2002⟩,⟨(R Z2883 u24 24),(R (R Z7197 u82 82) u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3665⟩,⟨⟨Z1083,(R Z5179 u112 112),Z1083,Z1083⟩,⟨(R Z2237 u108 108),(R (R Z6363 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,Z7392,Z3086,Z3086⟩,Z3849⟩⟩,⟨⟨⟨Z250,Z4348,Z250,Z250⟩,⟨Z1494,(R Z5412 u112 112),Z1494,Z1494⟩,⟨(R u113 Z2538 113),Z6672,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3249 127),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4680 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5734 u106 106) u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R Z7040 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3489,(R (R Z7818 u104 104) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4887 u72 72) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2084,Z6124,Z2084,Z2084⟩,⟨(R u49 Z2930 49),(R Z7234 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3713⟩,⟨⟨Z1129,(R (R Z5204 u84 84) u112 112),Z1129,Z1129⟩,⟨Z2304,(R (R Z6394 u24 24) u88 88),Z2304,Z2304⟩,⟨(R Z3120 u108 108),(R Z7481 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u24 24),(R (R (R Z4406 u26 26) u90 90) u112 112),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1528,(R (R Z5530 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u113 Z2572 113),(R (R Z6896 u70 70) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3267 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,(R Z4757 u72 72),Z694,Z694⟩,⟨(R u100 (R u68 Z1848 68) 100),(R Z5828 u112 112),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨Z2790,(R (R Z7068 u24 24) u88 88),Z2790,Z2790⟩,Z3540⟩,⟨⟨Z961,(R Z5072 u84 84),Z961,Z961⟩,⟨Z2137,(R Z6200 u82 82),Z2137,Z2137⟩,⟨(R Z2988 u26 26),(R (R Z7283 u82 82) u108 108),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3756⟩,⟨⟨(R Z1257 u26 26),(R (R Z5243 u84 84) u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2352,(R Z6516 u108 108),Z2352,Z2352⟩,⟨(R u127 Z3165 127),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4470,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R (R Z5568 u26 26) u90 90) u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6915 u70 70) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,(R (R Z7713 u104 104) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R (R Z5848 u106 106) u112 112),Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z7132 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3619⟩,⟨⟨Z1051,Z5137,Z1051,Z1051⟩,⟨Z2153,(R Z6276 u108 108),Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3800⟩,⟨⟨Z1371,(R (R Z5297 u84 84) u106 106),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6571,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3203,(R (R Z7523 u24 24) u88 88),Z3203,Z3203⟩,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4170,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1389,(R Z5310 u84 84),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6584 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3212,(R (R Z7528 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z477,(R Z4498 u112 112),Z477,Z477⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5574 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,(R (R (R Z6946 u24 24) u70 70) u88 88),Z2658,Z2658⟩,⟨Z3328,(R Z7718 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5858 u112 112),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2847 127),Z7159,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3637⟩,⟨⟨Z1063,Z5147,Z1063,Z1063⟩,⟨Z2158,(R (R Z6296 u24 24) u88 88),Z2158,Z2158⟩,⟨(R u127 Z3050 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3817⟩⟩,⟨⟨⟨Z194,Z4266,Z194,Z194⟩,⟨Z1452,Z5362,Z1452,Z1452⟩,⟨(R u113 Z2527 113),(R Z6632 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3228,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z557 79),Z4640,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,(R Z5647 u112 112),Z1659,Z1659⟩,⟨Z2700,(R Z6989 u70 70),Z2700,Z2700⟩,⟨Z3420,Z7758,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z760 15),(R Z4851 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2025 u104 104),(R (R Z6076 u70 70) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2906 u104 104),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3688⟩,⟨⟨Z1094,(R Z5188 u112 112),Z1094,Z1094⟩,⟨Z2245,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2245,Z2245⟩,⟨Z3095,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3095,Z3095⟩,Z3866⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4376 u26 26) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1500,(R (R Z5429 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R Z6688 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3254 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4700,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z5751,Z1765,Z1765⟩,⟨Z2755,(R (R Z7046 u82 82) u104 104),Z2755,Z2755⟩,⟨Z3505,(R Z7835 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4894 u72 72) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,Z6156,Z2107,Z2107⟩,⟨(R u113 Z2947 113),(R Z7246 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3725⟩,⟨⟨Z1167,(R (R Z5215 u84 84) u106 106),Z1167,Z1167⟩,⟨Z2319,Z6412,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨Z406,(R (R Z4412 u26 26) u90 90),Z406,Z406⟩,⟨Z1536,(R (R Z5537 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u49 Z2596 49),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3272 63),(R Z7678 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z709,(R Z4765 u72 72),Z709,Z709⟩,⟨(R Z1892 u38 38),Z5835,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2795 102),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3561⟩,⟨⟨Z972,(R (R Z5104 u26 26) u90 90),Z972,Z972⟩,⟨Z2142,(R Z6220 u82 82),Z2142,Z2142⟩,⟨Z3002,(R Z7289 u82 82),Z3002,Z3002⟩,Z3762⟩,⟨⟨Z1277,(R Z5265 u84 84),Z1277,Z1277⟩,⟨Z2361,Z6540,Z2361,Z2361⟩,⟨Z3183,(R (R Z7512 u24 24) u88 88),Z3183,Z3183⟩,(R (R Z4024 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4186,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1394,(R (R Z5328 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2476,Z6596,Z2476,Z2476⟩,⟨Z3216,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4522,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1627 u24 24),(R (R Z5579 u26 26) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2670 u36 36),(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3378,(R Z7724 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4818 u26 26) u72 72) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z5870 u112 112),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨Z2855,(R Z7166 u108 108),Z2855,Z2855⟩,Z3644⟩,⟨⟨Z1071,Z5169,Z1071,Z1071⟩,⟨Z2197,Z6344,Z2197,Z2197⟩,⟨(R u127 Z3061 127),(R Z7348 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4298 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1478,Z5391,Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R Z6652 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),(R (R Z7553 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4656 u106 106),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z7027 u70 70) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,Z7767,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z767 15),(R Z4857 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2038,(R Z6087 u70 70),Z2038,Z2038⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7209 u24 24) u82 82) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3692⟩,⟨⟨(R Z1100 u24 24),(R Z5193 u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R (R Z6382 u24 24) u88 88) u108 108),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3106,(R (R Z7410 u24 24) u88 88),Z3106,Z3106⟩,Z3875⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z4392 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1508,(R (R Z5518 u26 26) u90 90),Z1508,Z1508⟩,⟨(R u49 Z2547 49),(R (R Z6884 u70 70) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),Z7639,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4712 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),(R (R Z5819 u106 106) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2776 u38 38),(R Z7050 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3517,(R Z7845 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z887,(R Z4901 u72 72),Z887,Z887⟩,⟨Z2125,Z6168,Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R Z7255 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3735⟩,⟨⟨(R Z1176 u88 88),(R (R (R Z5227 u26 26) u84 84) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2343,Z6439,Z2343,Z2343⟩,⟨(R u127 Z3151 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z4420 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1546,(R (R Z5541 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u49 Z2609 49),(R (R Z6908 u70 70) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3292 127),Z7687,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4773 u72 72) u84 84),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u102 Z1899 102),(R Z5840 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2801,(R (R Z7092 u24 24) u88 88),Z2801,Z2801⟩,Z3591⟩,⟨⟨(R (R Z995 u4 4) u24 24),(R (R (R Z5111 u26 26) u90 90) u112 112),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2146,(R Z6232 u82 82),Z2146,Z2146⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7307 u24 24) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3771⟩,⟨⟨(R Z1285 u90 90),(R Z5289 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2374 u38 38),(R Z6551 u108 108),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3195,(R (R Z7516 u24 24) u88 88),Z3195,Z3195⟩,(R (R Z4034 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R Z4200 u26 26) u84 84) u90 90),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1412,(R (R Z5334 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u49 Z2509 49),Z6608,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3220,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),Z4542,(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R Z1631 u24 24),(R (R (R Z5583 u26 26) u90 90) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2678,(R (R (R Z6956 u24 24) u70 70) u88 88),Z2678,Z2678⟩,⟨Z3395,Z7728,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1980,(R (R Z6036 u70 70) u82 82),Z1980,Z1980⟩,⟨Z2871,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2871,Z2871⟩,Z3651⟩,⟨⟨Z1076,(R Z5175 u106 106),Z1076,Z1076⟩,⟨Z2214,(R (R Z6356 u24 24) u88 88),Z2214,Z2214⟩,⟨Z3071,(R Z7382 u104 104),Z3071,Z3071⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4320,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1482,(R Z5400 u106 106),Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6663,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3244 63),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4672 u106 106),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5729,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),(R Z7034 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3465,(R Z7790 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4883 u72 72) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6114 u24 24) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3707⟩,⟨⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5201 u84 84) u106 106),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2295,(R (R Z6388 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3115,(R Z7448 u108 108),Z3115,Z3115⟩,Z3880⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z4400 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1515,(R (R Z5526 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u49 Z2551 49),(R Z6893 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3263 127),Z7646,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z689,Z4724,Z689,Z689⟩,⟨(R u100 Z1799 100),(R Z5824 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2783,(R Z7063 u108 108),Z2783,Z2783⟩,Z3528⟩,⟨⟨Z922,(R (R Z5066 u84 84) u106 106),Z922,Z922⟩,⟨(R Z2133 u106 106),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2976,(R (R Z7276 u82 82) u104 104),Z2976,Z2976⟩,Z3741⟩,⟨⟨Z1181,(R (R (R Z5232 u26 26) u84 84) u90 90),Z1181,Z1181⟩,⟨Z2348,Z6472,Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R (R Z3996 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4446,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1550,(R (R Z5564 u26 26) u90 90),Z1550,Z1550⟩,⟨(R u113 Z2624 113),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3299 127),(R Z7700 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z722 u70 70),(R (R (R Z4780 u72 72) u84 84) u112 112),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u102 Z1906 102),(R Z5845 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2823 63),(R Z7111 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3615⟩,⟨⟨Z1038,Z5127,Z1038,Z1038⟩,⟨Z2150,Z6256,Z2150,Z2150⟩,⟨(R u63 Z3019 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3794⟩,⟨⟨Z1356,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1356,Z1356⟩,⟨(R u102 Z2394 102),Z6564,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3200,(R (R Z7520 u24 24) u88 88),Z3200,Z3200⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4244 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z1430 76),(R (R Z5338 u26 26) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2518 49),Z6616,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3224,(R (R Z7545 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4632,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1654 u88 88),Z5600,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2685 100),(R (R Z6975 u70 70) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3413,(R Z7743 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z752 79),(R Z4827 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2015,(R (R (R Z6048 u24 24) u70 70) u88 88),Z2015,Z2015⟩,⟨(R Z2884 u24 24),(R Z7198 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3668⟩,⟨⟨Z1084,Z5181,Z1084,Z1084⟩,⟨(R Z2238 u108 108),(R (R Z6364 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3087,(R (R Z7399 u24 24) u88 88),Z3087,Z3087⟩,Z3854⟩⟩,⟨⟨⟨Z261,(R Z4356 u112 112),Z261,Z261⟩,⟨Z1495,Z5417,Z1495,Z1495⟩,⟨(R u113 Z2539 113),(R Z6675 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3250 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4684,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5743 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),(R Z7041 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3491,(R (R Z7824 u104 104) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4888 u72 72) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2089,Z6132,Z2089,Z2089⟩,⟨(R u49 Z2932 49),(R Z7237 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3716⟩,⟨⟨Z1142,(R Z5205 u84 84),Z1142,Z1142⟩,⟨Z2312,(R (R Z6395 u24 24) u88 88),Z2312,Z2312⟩,⟨(R Z3121 u108 108),(R Z7482 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z376 u4 4) u24 24),(R (R (R Z4408 u26 26) u90 90) u112 112),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1529,(R (R Z5531 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2573 113),(R Z6898 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3268 63),(R Z7669 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z695,(R Z4760 u72 72),Z695,Z695⟩,⟨(R u100 (R u68 Z1854 68) 100),Z5829,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u102 Z2791 102),Z7072,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3542⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5074 u26 26) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2138,(R Z6204 u82 82),Z2138,Z2138⟩,⟨(R Z2989 u26 26),(R (R Z7284 u82 82) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3758⟩,⟨⟨(R Z1259 u26 26),(R Z5244 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2354,Z6523,Z2354,Z2354⟩,⟨(R u127 Z3166 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4482,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3324,(R Z7714 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4792 u72 72) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1955 102),(R (R Z5849 u106 106) u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2837 127),Z7133,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3620⟩,⟨⟨Z1052,(R Z5141 u106 106),Z1052,Z1052⟩,⟨Z2154,Z6283,Z2154,Z2154⟩,⟨(R u63 Z3036 63),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3810⟩,⟨⟨Z1375,(R (R Z5299 u84 84) u112 112),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6572,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3208,Z3208⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4172,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1390,(R (R Z5313 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6587,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3213,(R (R Z7529 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4500 u112 112),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5575 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,(R (R (R Z6947 u24 24) u70 70) u88 88),Z2665,Z2665⟩,⟨Z3372,Z7719,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R Z5863 u112 112),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u127 Z2849 127),Z7161,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3639⟩,⟨⟨Z1064,(R Z5165 u106 106),Z1064,Z1064⟩,⟨Z2162,Z6312,Z2162,Z2162⟩,⟨(R u127 Z3051 127),Z7339,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4270,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1464,Z5371,Z1464,Z1464⟩,⟨(R u113 Z2528 113),(R (R Z6636 u104 104) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3229,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4644,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5648 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R Z7000 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3451,(R Z7759 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4852 u72 72) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2027 u104 104),(R Z6080 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2907 u88 88),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3689⟩,⟨⟨Z1095,(R Z5189 u112 112),Z1095,Z1095⟩,⟨Z2248,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2248,Z2248⟩,⟨Z3097,(R (R Z7407 u24 24) u88 88),Z3097,Z3097⟩,Z3868⟩⟩,⟨⟨⟨(R Z273 u38 38),(R (R Z4378 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1502,(R (R Z5510 u26 26) u90 90),Z1502,Z1502⟩,⟨(R u49 Z2544 49),Z6697,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3255 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4706,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1782,Z5752,Z1782,Z1782⟩,⟨Z2764,(R Z7047 u82 82),Z2764,Z2764⟩,⟨Z3506,(R Z7836 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z876,(R Z4897 u72 72),Z876,Z876⟩,⟨Z2108,Z6159,Z2108,Z2108⟩,⟨(R u113 Z2952 113),(R Z7251 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3726⟩,⟨⟨Z1168,(R (R (R Z5222 u26 26) u84 84) u90 90),Z1168,Z1168⟩,⟨Z2326,Z6416,Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z4414 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1540,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1540,Z1540⟩,⟨(R u49 Z2597 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3273 63),(R Z7681 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z710,(R (R Z4768 u72 72) u84 84),Z710,Z710⟩,⟨(R Z1893 u38 38),Z5836,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2796 102),(R (R Z7089 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3582⟩,⟨⟨Z974,(R (R Z5107 u26 26) u90 90),Z974,Z974⟩,⟨Z2143,(R Z6223 u82 82),Z2143,Z2143⟩,⟨(R Z3012 u106 106),(R Z7291 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3763⟩,⟨⟨Z1280,(R Z5267 u84 84),Z1280,Z1280⟩,⟨Z2364,(R Z6544 u104 104),Z2364,Z2364⟩,⟨Z3185,(R (R Z7513 u24 24) u88 88),Z3185,Z3185⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4188,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1399,(R (R Z5329 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2477,Z6597,Z2477,Z2477⟩,⟨Z3217,(R (R Z7535 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R Z484 u26 26),Z4524,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1628 u24 24),(R (R Z5580 u26 26) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2671 u36 36),(R (R (R Z6953 u24 24) u70 70) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3380,(R Z7725 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),Z5872,(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨Z2859,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2859,Z2859⟩,Z3645⟩,⟨⟨Z1072,(R Z5172 u106 106),Z1072,Z1072⟩,⟨Z2198,(R (R Z6350 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u127 Z3062 127),(R Z7357 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4302,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1479,(R Z5393 u112 112),Z1479,Z1479⟩,⟨(R u113 Z2532 113),(R Z6655 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4658 u106 106) u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5704 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z7029 u70 70) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3458,Z7768,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z768 15),(R Z4877 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2039,(R Z6096 u70 70),Z2039,Z2039⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3697⟩,⟨⟨Z1111,(R (R (R Z5194 u26 26) u84 84) u90 90),Z1111,Z1111⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R (R Z6383 u24 24) u88 88) u108 108),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3108,Z7433,Z3108,Z3108⟩,Z3876⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z4394 u26 26) u90 90) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1509,(R (R Z5519 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u49 Z2548 49),(R Z6885 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3259 127),Z7640,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4716 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),(R Z5820 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2778 u38 38),(R Z7051 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3521,(R Z7848 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z888 u26 26),(R Z4902 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2128,(R Z6172 u82 82),Z2128,Z2128⟩,⟨(R u113 Z2958 113),(R Z7256 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3737⟩,⟨⟨(R Z1177 u88 88),(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2344,Z6443,Z2344,Z2344⟩,⟨(R u127 Z3152 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R Z3993 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4440,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1547 u90 90),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2610 49),(R (R Z6909 u70 70) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3294 127),Z7691,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4776 u72 72) u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u102 Z1900 102),(R Z5841 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2806,(R (R Z7093 u24 24) u88 88),Z2806,Z2806⟩,Z3595⟩,⟨⟨Z1023,(R (R Z5112 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2147,(R (R Z6238 u24 24) u88 88),Z2147,Z2147⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7308 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3773⟩,⟨⟨(R Z1286 u90 90),(R Z5290 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2382 102),(R Z6552 u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3196,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3196,Z3196⟩,(R (R Z4036 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4224 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1417 u12 12) u26 26),(R (R Z5335 u26 26) u90 90),(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨(R u49 Z2511 49),(R Z6611 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3221,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3221,Z3221⟩⟩,⟨⟨Z512,Z4550,Z512,Z512⟩,⟨Z1644,(R (R Z5584 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u100 Z2679 100),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3397,Z7729,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,(R Z6040 u70 70),Z1989,Z1989⟩,⟨(R Z2881 u24 24),(R (R Z7195 u82 82) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3661⟩,⟨⟨Z1081,(R Z5176 u106 106),Z1081,Z1081⟩,⟨Z2230,(R (R Z6360 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3080,Z7385,Z3080,Z3080⟩,Z3847⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4340,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1490,Z5405,Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6667,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3247 63),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4676,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,Z5730,Z1712,Z1712⟩,⟨(R u113 Z2738 113),(R Z7037 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3467,Z7807,Z3467,Z3467⟩⟩,⟨⟨Z811,(R (R Z4884 u72 72) u106 106),Z811,Z811⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6115 u24 24) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3708⟩,⟨⟨(R (R Z1126 u70 70) u88 88),(R Z5202 u84 84),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2300,(R (R Z6390 u24 24) u88 88),Z2300,Z2300⟩,⟨(R Z3118 u108 108),(R Z7472 u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),(R (R Z4402 u26 26) u90 90),(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨Z1516,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2568 113),(R (R Z6894 u70 70) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),(R Z7647 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R (R (R Z4754 u26 26) u72 72) u90 90),Z690,Z690⟩,⟨(R Z1817 u67 67),Z5825,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u102 Z2787 102),Z7065,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3536⟩,⟨⟨Z924,(R Z5067 u84 84),Z924,Z924⟩,⟨(R Z2134 u106 106),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2977,(R (R Z7278 u82 82) u108 108),Z2977,Z2977⟩,Z3745⟩,⟨⟨Z1235,(R (R (R Z5233 u26 26) u84 84) u90 90),Z1235,Z1235⟩,⟨Z2349,Z6488,Z2349,Z2349⟩,⟨(R u127 Z3163 127),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z4456 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1551 u90 90),(R (R (R Z5566 u26 26) u90 90) u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2632 113),(R (R Z6913 u70 70) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3317,Z7703,Z3317,Z3317⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4781 u72 72) u84 84),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u102 Z1907 102),(R Z5846 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2824 63),(R Z7123 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3617⟩,⟨⟨Z1046,(R Z5134 u112 112),Z1046,Z1046⟩,⟨Z2151,Z6260,Z2151,Z2151⟩,⟨(R u63 Z3023 63),(R (R Z7312 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3795⟩,⟨⟨Z1361,(R (R Z5295 u84 84) u106 106),Z1361,Z1361⟩,⟨(R (R Z2397 u106 106) u112 112),Z6565,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3201,(R (R Z7521 u24 24) u88 88),Z3201,Z3201⟩,(R (R Z4134 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4258 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u76 Z1439 76),(R (R Z5339 u26 26) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2524 49),Z6619,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3225,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4634 u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1655,(R Z5604 u112 112),Z1655,Z1655⟩,⟨(R u100 Z2687 100),(R Z6981 u70 70),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3415,(R Z7754 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4831 u72 72) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2019,(R Z6064 u70 70),Z2019,Z2019⟩,⟨(R Z2885 u24 24),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3670⟩,⟨⟨Z1085,(R Z5183 u112 112),Z1085,Z1085⟩,⟨(R Z2240 u108 108),(R (R Z6368 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3091,(R (R Z7400 u24 24) u88 88),Z3091,Z3091⟩,Z3860⟩⟩,⟨⟨⟨Z264,(R (R Z4370 u26 26) u90 90),Z264,Z264⟩,⟨Z1496,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R Z6676 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3251 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4692,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1736 u36 36),(R Z5747 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2745 113),(R Z7042 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3493,(R (R Z7826 u104 104) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4890 u72 72) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2093,(R Z6144 u104 104),Z2093,Z2093⟩,⟨(R u113 Z2940 113),(R (R Z7241 u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3718⟩,⟨⟨(R Z1151 u24 24),(R Z5207 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2316,(R (R Z6396 u24 24) u88 88),Z2316,Z2316⟩,⟨(R Z3122 u108 108),Z7485,(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z3886⟩⟩,⟨⟨⟨(R Z377 u24 24),(R (R Z4409 u26 26) u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1530,(R (R Z5534 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u113 Z2575 113),(R Z6899 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3269 63),(R Z7670 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z703,(R (R Z4761 u72 72) u106 106),Z703,Z703⟩,⟨(R u100 (R u68 Z1860 68) 100),Z5831,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨Z2792,(R (R Z7083 u24 24) u88 88),Z2792,Z2792⟩,Z3553⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5081 u106 106),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2139,(R Z6212 u82 82),Z2139,Z2139⟩,⟨(R Z2990 u26 26),(R (R Z7285 u82 82) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3759⟩,⟨⟨(R Z1260 u26 26),(R Z5260 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2355,Z6527,Z2355,Z2355⟩,⟨Z3175,(R (R Z7509 u24 24) u88 88),Z3175,Z3175⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u65 Z452 65),Z4484,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3325,(R Z7715 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R Z4793 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1956 102),(R Z5850 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2840 127),Z7135,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3632⟩,⟨⟨Z1053,(R Z5144 u112 112),Z1053,Z1053⟩,⟨Z2155,Z6288,Z2155,Z2155⟩,⟨(R u63 Z3037 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3811⟩,⟨⟨Z1376,(R Z5301 u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6576 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,(R (R Z7525 u24 24) u88 88),Z3209,Z3209⟩,Z4146⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25897 ok25897)
