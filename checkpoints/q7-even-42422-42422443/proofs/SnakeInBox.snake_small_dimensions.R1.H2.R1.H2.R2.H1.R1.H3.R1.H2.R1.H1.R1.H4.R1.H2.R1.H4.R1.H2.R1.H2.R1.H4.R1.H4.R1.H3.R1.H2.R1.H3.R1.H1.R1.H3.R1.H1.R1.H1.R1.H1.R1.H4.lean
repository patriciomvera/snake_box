import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620667662364) (lf 9002758786880050085908) (lf 57349)) (node (lf 100617059360903) (lf 119852807913496) (lf 990910671452045372) (lf 100617059360903)) (node (lf 981902380672499858) (lf 927847083871420480) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926889558077) (lf 1004421476105519154) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 109960827576454) (lf 963880277192015907) (lf 5369053220) (lf 109960827576454)) (node (lf 93091568025198314593337364) (lf 927827290783072284) (lf 9002984000946279481426) (lf 93091568025198314593337364)) (node (lf 15034163414) (lf 117655797940308) (lf 15034163414) (lf 15034163414)) (node (lf 3457297) (lf 134148203790399) (lf 3457297) (lf 3457297))) (node (node (lf 46732801187861) (lf 95667175669776) (lf 8560118003799113007142) (lf 46732801187861)) (node (lf 68723839311901) (lf 12885590080) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564909216) (lf 990866691188293640) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178821) (lf 9002677715489687502856) (lf 3178821) (lf 3178821))) (node (node (lf 121506572230805) (lf 810733698323546136) (lf 9002983983354093436978) (lf 121506572230805)) (node (lf 48933703852041) (lf 900818887158333492) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986896947) (lf 122606686879780) (lf 7986896947) (lf 7986896947)) (node (lf 3277173) (lf 2818867212) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1204363) (lf 15033720928) (lf 7748461254658811691028) (lf 1204363)) (node (lf 11142328850567594852366) (lf 8053981208) (lf 9002920942854914785348) (lf 11142328850567594852366)) (node (lf 51133264076821) (lf 927851480038883400) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105595) (lf 122608700391484) (lf 2105595) (lf 2105595))) (node (node (lf 1171471) (lf 13087244372) (lf 972878680487821348) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 981870488727535644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 1008923972329013334) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473695) (lf 115455096930384) (lf 3473695) (lf 3473695))) (node (node (lf 5838675991) (lf 7600869285471334072336) (lf 882806686598234154) (lf 5838675991)) (node (lf 70922862567481) (lf 117661569302606) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047258149) (lf 12818284556) (lf 7047258149) (lf 7047258149)) (node (lf 3342667) (lf 8117369107938839773192) (lf 3342667) (lf 3342667))) (node (node (lf 1319063) (lf 688152) (lf 8117450199120411656248) (lf 1319063)) (node (lf 12175328513094792527882) (lf 7379562420672666271798) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727597867061) (lf 6375997476) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539325) (lf 101159096745996) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000343173) (lf 864790095440904244) (lf 7748515297854340235284) (lf 10000343173)) (node (lf 100617462112403) (lf 783712102706954268) (lf 945866977925742662) (lf 100617462112403)) (node (lf 1108007568621101266) (lf 963880279473832008) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 8658067569) (lf 122608700407876) (lf 8658067569) (lf 8658067569))) (node (node (lf 1187857) (lf 123156242071648) (lf 972885277557686308) (lf 1187857)) (node (lf 35737953558553) (lf 100067638165556) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 105015306608690) (lf 68725987057693) (lf 68725987057693)) (node (lf 3309867) (lf 1098993765584617535) (lf 3309867) (lf 3309867))) (node (node (lf 84626873552489231146975240) (lf 864770301614358544) (lf 1044942872669356074) (lf 84626873552489231146975240)) (node (lf 1613893) (lf 123159932829786) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 118753631862796) (lf 1908841) (lf 1908841)) (node (lf 3539287) (lf 1098953083654209544) (lf 3539287) (lf 3539287))) (node (node (lf 2214830097) (lf 98964368424984) (lf 8117513249515194957880) (lf 2214830097)) (node (lf 44535523106831) (lf 963870383332311094) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147447) (lf 1004410480183771174) (lf 8121147447) (lf 8121147447)) (node (lf 107212048072720) (lf 107756837699596) (lf 107212048072720) (lf 107212048072720)))) (node (node (node (lf 747680011046158471) (lf 963877535123947578) (lf 1098959680724140052) (lf 747680011046158471)) (node (lf 33538661834789) (lf 837755300114546716) (lf 7969939306820854759498) (lf 33538661834789)) (node (lf 53332287332425) (lf 8265105228598277226574) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260675) (lf 1044957722250641476) (lf 3260675) (lf 3260675))) (node (node (lf 10134659219) (lf 1008885487810838544) (lf 127550328799268) (lf 10134659219)) (node (lf 33539064487979) (lf 119858981978166) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 122604673794056) (lf 1827023) (lf 1827023)) (node (lf 3277113) (lf 1099005867393450088) (lf 3277113) (lf 3277113))) (node (node (lf 14698127515) (lf 1008885487811330064) (lf 8560118010396182773810) (lf 14698127515)) (node (lf 48933166964805) (lf 7084369478396991160372) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211023) (lf 122605479100436) (lf 7584211023) (lf 7584211023)) (node (lf 3490145) (lf 1044909887320621064) (lf 3490145) (lf 3490145))) (node (node (lf 303139) (lf 105561438289944) (lf 118753161953340) (lf 303139)) (node (lf 62128917192777) (lf 8265105217603160948794) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926621024345) (lf 107764957872170) (lf 70926621024345) (lf 70926621024345)) (node (lf 13087146008) (lf 990910671452045324) (lf 13087146008) (lf 13087146008))))) (node (node (node (node (lf 155655) (lf 12483584058) (lf 909808493555695636) (lf 155655)) (node (lf 819750800901554310) (lf 8322187288) (lf 1098999263142838332) (lf 819750800901554310)) (node (lf 51133264076883) (lf 981890277923520576) (lf 51133264076883) (lf 51133264076883)) (node (lf 114852675792889672658288700) (lf 122607895019576) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2885787659) (lf 963883583041880142) (lf 828760191729549348) (lf 2885787659)) (node (lf 134702591025301) (lf 927827292662120476) (lf 8560280160873489334360) (lf 134702591025301)) (node (lf 1794139) (lf 119854821228628) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 122609103142986) (lf 3277077) (lf 3277077))) (node (node (lf 83418980840616371454885892) (lf 109960827043856) (lf 1098969576328626214) (lf 83418980840616371454885892)) (node (lf 11658900734477227950108) (lf 12885819456) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 876647) (lf 1099000913752653832) (lf 876647) (lf 876647)) (node (lf 3342661) (lf 882780298319003656) (lf 3342661) (lf 3342661))) (node (node (lf 990879889489084564) (lf 927827290380009496) (lf 909828284765143096) (lf 990879889489084564)) (node (lf 119310502109321) (lf 927840484922605620) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846332147) (lf 105015708942372) (lf 16846332147) (lf 16846332147)) (node (lf 3375481) (lf 111055640756236) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7158066364012550996100) (lf 1335416) (lf 9002839851673342902292) (lf 7158066364012550996100)) (node (lf 1071961176664227982) (lf 100066027552796) (lf 1044942872669454404) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 927851481917931592) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056439) (lf 6375997500) (lf 2056439) (lf 2056439))) (node (node (lf 5301723147) (lf 117660831318102) (lf 107756703416356) (lf 5301723147)) (node (lf 135802102669491) (lf 1008892086760243228) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 119854821408858) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195173) (lf 122610311200848) (lf 3195173) (lf 3195173))) (node (node (lf 12282159251) (lf 810727105280507920) (lf 972878680487821354) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 13825409102) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 122608700391436) (lf 1892455) (lf 1892455)) (node (lf 3293521) (lf 828737103596027912) (lf 3293521) (lf 3293521))) (node (node (lf 1269911) (lf 917528) (lf 972878680487936056) (lf 1269911)) (node (lf 13893197963) (lf 7600959378354602573878) (lf 13893197963) (lf 13893197963)) (node (lf 112434676557187077582389332) (lf 122610042732580) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3441023) (lf 101160438923276) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1105927) (lf 927848737836482614) (lf 9002893894868871446548) (lf 1105927)) (node (lf 102816619585683) (lf 7379508363183486566428) (lf 120952453726278) (lf 102816619585683)) (node (lf 1108007568553951382) (lf 1008916275210747976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034785) (lf 107758515519556) (lf 8658034785) (lf 8658034785))) (node (node (lf 10035389081661512712200) (lf 13087244400) (lf 5369282596) (lf 10035389081661512712200)) (node (lf 66524816023605) (lf 113261777895476) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890977949) (lf 115461539487826) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522863) (lf 990910671653404760) (lf 3522863) (lf 3522863))) (node (node (lf 84628054252200188107210760) (lf 900799097828081680) (lf 972888576092618794) (lf 84628054252200188107210760)) (node (lf 97926681115941660810297348) (lf 15033303136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960349040712) (lf 127556167467020) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359067) (lf 7969876220142187741192) (lf 3359067) (lf 3359067))) (node (node (lf 4362346521) (lf 981884780365135896) (lf 9002983986652628320312) (lf 4362346521)) (node (lf 100949364644899552838074382) (lf 7379562422871689527354) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781975) (lf 1004413778718703654) (lf 16577781975) (lf 16577781975)) (node (lf 107212852920344) (lf 990899676335603724) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 13745036271621) (lf 1008913531397734458) (lf 9002956945263654748180) (lf 13745036271621)) (node (lf 64324987412517) (lf 7600923335263932383260) (lf 9002983996548232970314) (lf 64324987412517)) (node (lf 48933972287513) (lf 8265123242996786741326) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326211) (lf 111057050353734) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 85771570872336) (lf 1098993765584617508) (lf 12013723795)) (node (lf 104466155454618) (lf 12214829110) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332555735073) (lf 105012487831560) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522875) (lf 882780298318807048) (lf 3522875) (lf 3522875))) (node (node (lf 14698111115) (lf 8265105194513416765456) (lf 972875381952970802) (lf 14698111115)) (node (lf 57729796874311) (lf 7379535397975390371892) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911023) (lf 1004413777510744084) (lf 16040911023) (lf 16040911023)) (node (lf 3260771) (lf 8117540244724680163336) (lf 3260771) (lf 3260771))) (node (node (lf 1368227) (lf 981894675969933336) (lf 972888576092618812) (lf 1368227)) (node (lf 12396644407632502259728) (lf 102262903865402) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 113643491687329514818043960) (lf 6375997482) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 13087506460) (lf 828743699055018004) (lf 13087506460) (lf 13087506460))))) (node (node (node (node (lf 1138821) (lf 13423108168) (lf 801722101559345172) (lf 1138821)) (node (lf 32438747488267) (lf 117655797940248) (lf 972885277557702724) (lf 32438747488267)) (node (lf 51132995625029) (lf 105561438453824) (lf 51132995625029) (lf 51132995625029)) (node (lf 1056891) (lf 105015709139000) (lf 1056891) (lf 1056891))) (node (node (lf 5033517067) (lf 113262784872526) (lf 990889780730806308) (lf 5033517067)) (node (lf 1098979476296319124) (lf 1008892084881096732) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626206978123) (lf 123153624596564) (lf 67626206978123) (lf 67626206978123)) (node (lf 3424537) (lf 972888576562495562) (lf 3424537) (lf 3424537))) (node (node (lf 810733704834072708) (lf 119856431841296) (lf 9002893904764476096550) (lf 810733704834072708)) (node (lf 516155) (lf 13422461000) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 14965571596) (lf 1990887) (lf 1990887)) (node (lf 3260743) (lf 972852292208590856) (lf 3260743) (lf 3260743))) (node (node (lf 270359) (lf 85770228695064) (lf 990893079265771576) (lf 270359)) (node (lf 118760746287240) (lf 1008905279020630068) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577880243) (lf 107758515421220) (lf 16577880243) (lf 16577880243)) (node (lf 3506553) (lf 828753594659684364) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483101701) (lf 878301994572759086) (lf 81369229656084) (lf 2483101701)) (node (lf 12886327440) (lf 113260167282716) (lf 8560235113882099269700) (lf 12886327440)) (node (lf 102762974726248130400518164) (lf 981894675970031688) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023663) (lf 122610042732604) (lf 2023663) (lf 2023663))) (node (node (lf 9731956871) (lf 119859854573658) (lf 118753161871396) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 102266258800686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817045) (lf 123153624793184) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326245) (lf 134148203995216) (lf 3326245) (lf 3326245))) (node (node (lf 14429905047) (lf 7084387473004291375120) (lf 111055640952874) (lf 14429905047)) (node (lf 1597507) (lf 15033172052) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 122609103093772) (lf 7986798631) (lf 7986798631)) (node (lf 3277139) (lf 9002839845076273135624) (lf 3277139) (lf 3277139))) (node (node (lf 1237135) (lf 837768490630152216) (lf 7969903268128231079992) (lf 1237135)) (node (lf 1663173) (lf 927841584434233398) (lf 1663173) (lf 1663173)) (node (lf 2007282) (lf 134148203995172) (lf 2007282) (lf 2007282)) (node (lf 1335363) (lf 4698112012) (lf 1335363) (lf 1335363)))) (node (node (node (lf 4764852231) (lf 1008913531129298998) (lf 909808493958610964) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 8264952078723155656732) (lf 990910671452045382) (lf 8929043885775664726162)) (node (lf 66526426882133) (lf 109959485194312) (lf 66526426882133) (lf 66526426882133)) (node (lf 8657838145) (lf 1004418178778546244) (lf 8657838145) (lf 8657838145))) (node (node (lf 1204243) (lf 810727101253746704) (lf 134148203790372) (lf 1204243)) (node (lf 11511308765289750364184) (lf 12080513076) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1826911) (lf 666607518017028104) (lf 1826911) (lf 1826911)) (node (lf 3309875) (lf 1098997069152944216) (lf 3309875) (lf 3309875))) (node (node (lf 3959660571) (lf 7896134284241535614992) (lf 120952453726250) (lf 3959660571)) (node (lf 47834058006599) (lf 1015920) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638249672) (lf 134155384815628) (lf 15638249672) (lf 15638249672)) (node (lf 3490139) (lf 972852292208869384) (lf 3490139) (lf 3490139))) (node (node (lf 6510092321) (lf 900825483422728216) (lf 909834881834975292) (lf 6510092321)) (node (lf 130856783569038) (lf 864793390553235514) (lf 130856783569038) (lf 130856783569038)) (node (lf 66528440393833) (lf 1004421475300212774) (lf 66528440393833) (lf 66528440393833)) (node (lf 109964249595928) (lf 111056043720716) (lf 109964249595928) (lf 109964249595928)))) (node (node (node (lf 9740205143286557491204) (lf 107214866972730) (lf 9003056024455457079316) (lf 9740205143286557491204)) (node (lf 64325524332597) (lf 864776898415689756) (lf 1098993765584617552) (lf 64325524332597)) (node (lf 66526963769369) (lf 1008919574282502222) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 14965932102) (lf 3293449) (lf 3293449))) (node (node (lf 14161436819) (lf 7379400270195359711248) (lf 1099005860212703268) (lf 14161436819)) (node (lf 35738222026805) (lf 117660227125306) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471084095471648) (lf 909801897895477256) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 6789068426640514777096) (lf 3350935) (lf 3350935))) (node (node (lf 33537051025421) (lf 981863891926204432) (lf 882803388868755506) (lf 33537051025421)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200723048) (lf 972882532805312532) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3309929) (lf 81366276538380) (lf 3309929) (lf 3309929))) (node (node (lf 1315106069256880132) (lf 113255335444504) (lf 118753162035260) (lf 1315106069256880132)) (node (lf 102157552558725185994768402) (lf 8265042170506912530496) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615707) (lf 122607492366386) (lf 8389615707) (lf 8389615707)) (node (lf 864780749122306076) (lf 945837291111481364) (lf 864780749122306076) (lf 864780749122306076))))) (node (node (node (node (lf 1138823) (lf 1335380) (lf 7231952420594004721684) (lf 1138823)) (node (lf 10994736881380117200906) (lf 119855089664024) (lf 909834882237677636) (lf 10994736881380117200906)) (node (lf 46734814781461) (lf 1008911877969543232) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007735) (lf 1004421476508172344) (lf 1007735) (lf 1007735))) (node (node (lf 1206973497100812292) (lf 123156241842260) (lf 101159767834660) (lf 1206973497100812292)) (node (lf 31339772796967) (lf 8043744272225569259548) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 8265123247394833252438) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490077) (lf 1044957722653294666) (lf 3490077) (lf 3490077))) (node (node (lf 810733704834072708) (lf 9664692240) (lf 8117540261217354580006) (lf 810733704834072708)) (node (lf 1564859) (lf 13422690376) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 6375686156) (lf 1990819) (lf 1990819)) (node (lf 3195211) (lf 909801896485928968) (lf 3195211) (lf 3195211))) (node (node (lf 188431) (lf 12482723864) (lf 7453367412465659838520) (lf 188431)) (node (lf 58829979639883) (lf 981883682330198068) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056519836713138) (lf 111063492804644) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375485) (lf 107756703268876) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630618117) (lf 107214061568046) (lf 1098959680723976212) (lf 4630618117)) (node (lf 92487031319406406334308386) (lf 123155772080156) (lf 9002983993249698086980) (lf 92487031319406406334308386)) (node (lf 47834326425623) (lf 109959484964936) (lf 47834326425623) (lf 47834326425623)) (node (lf 1958079) (lf 134148203995196) (lf 1958079) (lf 1958079))) (node (node (lf 13892706443) (lf 119859854671962) (lf 107756837699620) (lf 13892706443)) (node (lf 1515577) (lf 11677630510) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 105013293342740) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326247) (lf 1004421478253002834) (lf 3326247) (lf 3326247))) (node (node (lf 31337759285257) (lf 864770298930003984) (lf 127550328635434) (lf 31337759285257)) (node (lf 680003) (lf 119861129461846) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 115461539381260) (lf 15638257831) (lf 15638257831)) (node (lf 3359063) (lf 945830694041911304) (lf 3359063) (lf 3359063))) (node (node (lf 1826959) (lf 98961684070424) (lf 990893079265935416) (lf 1826959)) (node (lf 1695823) (lf 927841586850152502) (lf 1695823) (lf 1695823)) (node (lf 2007220) (lf 1004400584578973734) (lf 2007220) (lf 2007220)) (node (lf 878297594512916496) (lf 118753161871372) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 10134560903) (lf 864793393975787578) (lf 945837291111841812) (lf 10134560903)) (node (lf 33538930286643) (lf 7084387479601361141788) (lf 972888576092667978) (lf 33538930286643)) (node (lf 53332287348761) (lf 1008919572671791182) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 990899676537126980) (lf 3187075) (lf 3187075))) (node (node (lf 5570207763) (lf 927820693310210064) (lf 1098989367538040868) (lf 5570207763)) (node (lf 12416630964) (lf 105565330604086) (lf 12416630964) (lf 12416630964)) (node (lf 778319) (lf 105012487602184) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 1044957723861254236) (lf 3424567) (lf 3424567))) (node (node (lf 6107389979) (lf 927820696129224720) (lf 1098997064119549994) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 95665565368366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960491) (lf 122605478952980) (lf 7449960491) (lf 7449960491)) (node (lf 3375457) (lf 8117477194329896861704) (lf 3375457) (lf 3375457))) (node (node (lf 12953329809) (lf 981890277923356696) (lf 990899676335603772) (lf 12953329809)) (node (lf 44535523123217) (lf 927843786141843514) (lf 44535523123217) (lf 44535523123217)) (node (lf 70926621122617) (lf 1098983323579875366) (lf 70926621122617) (lf 70926621122617)) (node (lf 117660831105048) (lf 120952453726220) (lf 117660831105048) (lf 117660831105048)))) (node (node (node (lf 110510650499205) (lf 1008911880586788928) (lf 101158828195876) (lf 110510650499205)) (node (lf 33538661720085) (lf 8043681221830785957916) (lf 1044956066809086032) (lf 33538661720085)) (node (lf 103972048106303450790821912) (lf 113258020143182) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260685) (lf 120952655151174) (lf 3260685) (lf 3260685))) (node (node (lf 29139004497941) (lf 8264843985735028801552) (lf 828753594928267302) (lf 29139004497941)) (node (lf 68723570860085) (lf 12483231802) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564942040) (lf 945830694914506760) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473729) (lf 666607517010395144) (lf 3473729) (lf 3473729))) (node (node (lf 51131384569877) (lf 79172891181072) (lf 972875381953134642) (lf 51131384569877)) (node (lf 57730333745221) (lf 864790092018352180) (lf 57730333745221) (lf 57730333745221)) (node (lf 1657395039200673872) (lf 1044957719029415956) (lf 1657395039200673872) (lf 1657395039200673872)) (node (lf 3457393) (lf 81369229328396) (lf 3457393) (lf 3457393))) (node (node (lf 30239724199943) (lf 113257214492696) (lf 972892974139195452) (lf 30239724199943)) (node (lf 133605361377491) (lf 927847081992372288) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315739) (lf 97862910869554) (lf 16846315739) (lf 16846315739)) (node (lf 981891931620196380) (lf 1098959680723779604) (lf 981891931620196380) (lf 981891931620196380)))))) (node (node (node (node (node (lf 90117) (lf 107212853706780) (lf 828743699055067156) (lf 90117)) (node (lf 127005875364007) (lf 123151745450008) (lf 1044953867785797692) (lf 127005875364007)) (node (lf 1089988771729391762) (lf 927847084408291392) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329235005) (lf 1004423675128807474) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 109960827576452) (lf 981894683016511560) (lf 115454224187428) (lf 109960827576452)) (node (lf 101716973740181) (lf 7896134290838605381660) (lf 8560280157574954451026) (lf 101716973740181)) (node (lf 14564376776) (lf 117656066375764) (lf 14564376776) (lf 14564376776)) (node (lf 3490065) (lf 134148203995206) (lf 3490065) (lf 3490065))) (node (node (lf 83417800140907063963435012) (lf 98965710602256) (lf 882796790993616934) (lf 83417800140907063963435012)) (node (lf 68723570810909) (lf 117660629778496) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 1004423672310235144) (lf 843877) (lf 843877)) (node (lf 3195205) (lf 74769609555976) (lf 3195205) (lf 3195205))) (node (node (lf 121506840682645) (lf 837755296490422296) (lf 9003001997752602951730) (lf 121506840682645)) (node (lf 57729796874249) (lf 8265042163909842763828) (lf 57729796874249) (lf 57729796874249)) (node (lf 8255332403) (lf 12818137124) (lf 8255332403) (lf 8255332403)) (node (lf 3309941) (lf 97859890610188) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1335435) (lf 917539) (lf 7969822183543728963604) (lf 1335435)) (node (lf 11142328850567594819598) (lf 8322416664) (lf 945863679390908484) (lf 11142328850567594819598)) (node (lf 64327403610181) (lf 7896134315027861192776) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105591) (lf 6375915580) (lf 2105591) (lf 2105591))) (node (node (lf 1140973579) (lf 981902379597906006) (lf 990893079265738788) (lf 1140973579)) (node (lf 93696104730989123407757334) (lf 981870488995971100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 1008923972597448790) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490079) (lf 122609640030288) (lf 3490079) (lf 3490079))) (node (node (lf 3691175955) (lf 810727103401459728) (lf 101159767834666) (lf 3691175955)) (node (lf 11806492703664705601592) (lf 119860592590926) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 14965768204) (lf 7852564549) (lf 7852564549)) (node (lf 3490127) (lf 828737102253850632) (lf 3490127) (lf 3490127))) (node (node (lf 1319055) (lf 14362001432) (lf 8560172056890246201400) (lf 1319055)) (node (lf 12175328519691862294538) (lf 7600923349557583544374) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528306045013) (lf 14965932068) (lf 66528306045013) (lf 66528306045013)) (node (lf 3359103) (lf 882806686598234124) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221568645) (lf 107214463991860) (lf 7969876226739257507860) (lf 13221568645)) (node (lf 133602945179827) (lf 6715425576528734748700) (lf 1098989367538040902) (lf 133602945179827)) (node (lf 999917878962176150) (lf 8265123239698251857992) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8658067553) (lf 909834883244310596) (lf 8658067553) (lf 8658067553))) (node (node (lf 44531361882121) (lf 123158389555296) (lf 990899676335603748) (lf 44531361882121)) (node (lf 66524816023607) (lf 102266661453876) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 105015709261880) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326251) (lf 1098993770618060882) (lf 3326251) (lf 3326251))) (node (node (lf 84628054144109948558278664) (lf 7600959357463881646096) (lf 1098986069003108394) (lf 84628054144109948558278664)) (node (lf 11953940565910847266882) (lf 14630649946) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66528037642343) (lf 122610042732556) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178841) (lf 882780298453483528) (lf 3178841) (lf 3178841))) (node (node (lf 4362346525) (lf 837769590141796376) (lf 9002956965054864048184) (lf 4362346525)) (node (lf 61028197556295) (lf 981884782378696758) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986667575) (lf 105014501097510) (lf 7986667575) (lf 7986667575)) (node (lf 963877532305375248) (lf 909834881834975244) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 1122313) (lf 981886984287633466) (lf 7969939277134040809492) (lf 1122313)) (node (lf 33538661834773) (lf 837755300651417628) (lf 8117513259410799607882) (lf 33538661834773)) (node (lf 66526963769429) (lf 963883577471844430) (lf 66526963769429) (lf 66526963769429)) (node (lf 3285391) (lf 1098986074036666436) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 79172353589264) (lf 134148203872292) (lf 10403094675)) (node (lf 67624059232299) (lf 123157516910646) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 882810539452432392) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 666607512983797768) (lf 3359035) (lf 3359035))) (node (node (lf 12550627475) (lf 79172354080784) (lf 9002839868166017318962) (lf 12550627475)) (node (lf 57729259987013) (lf 819754093865517108) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 882810540257738772) (lf 7584210991) (lf 7584210991)) (node (lf 3514795) (lf 1098953083654373384) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 927851479636181016) (lf 120952453644348) (lf 319523)) (node (lf 53331750363153) (lf 981886981401952314) (lf 53331750363153) (lf 53331750363153)) (node (lf 66527500640313) (lf 122608700391466) (lf 66527500640313) (lf 66527500640313)) (node (lf 13087211544) (lf 1098997064119549964) (lf 13087211544) (lf 13087211544))))) (node (node (node (node (lf 155659) (lf 13087752250) (lf 81369229508628) (lf 155659)) (node (lf 1035927981531652258) (lf 981902372551442456) (lf 1099005860212703292) (lf 1035927981531652258)) (node (lf 48933972369477) (lf 1008911876090396736) (lf 48933972369477) (lf 48933972369477)) (node (lf 14020102025499227422780) (lf 882810542673657912) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5033271307) (lf 981897981551394894) (lf 97860561813540) (lf 5033271307)) (node (lf 101167217918100) (lf 927827293198991388) (lf 9003002018643323879512) (lf 101167217918100)) (node (lf 51133398278219) (lf 119855089664084) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293461) (lf 945866978798223434) (lf 3293461) (lf 3293461))) (node (node (lf 83418980840616371656237060) (lf 113259361976336) (lf 882796791798988838) (lf 83418980840616371656237060)) (node (lf 11658900736126696718364) (lf 12885884992) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 942183) (lf 105013292728332) (lf 942183) (lf 942183)) (node (lf 3162439) (lf 74771488604168) (lf 3162439) (lf 3162439))) (node (node (lf 120957017759898) (lf 981870486713761816) (lf 101160438956088) (lf 120957017759898)) (node (lf 128106595131529) (lf 8265069185507607035956) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662547) (lf 122607894986788) (lf 16443662547) (lf 16443662547)) (node (lf 3408249) (lf 5369004044) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1089541) (lf 1597560) (lf 882786895388966932) (lf 1089541)) (node (lf 1581231) (lf 102265050841116) (lf 1098986069003206724) (lf 1581231)) (node (lf 51132995510293) (lf 927851482454802504) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056431) (lf 14965932092) (lf 2056431) (lf 2056431))) (node (node (lf 5301723143) (lf 117660831383638) (lf 4698112036) (lf 5301723143)) (node (lf 101717107859607) (lf 85770229383196) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 119855089844314) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227941) (lf 127550328922192) (lf 3227941) (lf 3227941))) (node (node (lf 14429642899) (lf 810727106085814288) (lf 990893079265738794) (lf 14429642899)) (node (lf 12953526433) (lf 13825441870) (lf 12953526433) (lf 12953526433)) (node (lf 7986815079) (lf 6375915532) (lf 7986815079) (lf 7986815079)) (node (lf 3162451) (lf 7748461248061741924360) (lf 3162451) (lf 3162451))) (node (node (lf 1269903) (lf 983064) (lf 1044936275599605816) (lf 1269903)) (node (lf 14698504331) (lf 8043681236124437119030) (lf 14698504331) (lf 14698504331)) (node (lf 112434676557187077582389300) (lf 122610311200804) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3473791) (lf 972878680487821324) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2617319431) (lf 107214598209590) (lf 81369229738004) (lf 2617319431)) (node (lf 133603213631667) (lf 810733700471226396) (lf 127550328799302) (lf 133603213631667)) (node (lf 1777753) (lf 1008916275747618888) (lf 1777753) (lf 1777753)) (node (lf 8658034753) (lf 122608700489796) (lf 8658034753) (lf 8658034753))) (node (node (lf 9731956873) (lf 13087244408) (lf 115454224416804) (lf 9731956873)) (node (lf 66524279119897) (lf 12080283700) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853149) (lf 127558314950719) (lf 14832853149) (lf 14832853149)) (node (lf 3162419) (lf 1004423677678944344) (lf 3162419) (lf 3162419))) (node (node (lf 84628054252200188107194376) (lf 900799098364952592) (lf 1044946171204288554) (lf 84628054252200188107194376)) (node (lf 11953940565910645915652) (lf 15033368672) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004680) (lf 127558314950668) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391835) (lf 8560172030501967134728) (lf 3391835) (lf 3391835))) (node (node (lf 6509830169) (lf 100063611633688) (lf 9003002001051137835064) (lf 6509830169)) (node (lf 130856783569098) (lf 7600923351756606799930) (lf 130856783569098) (lf 130856783569098)) (node (lf 16577781943) (lf 105014501179430) (lf 16577781943) (lf 16577781943)) (node (lf 107214597963800) (lf 1044942872669356044) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 40133852274697) (lf 102265521045562) (lf 8117540251321749930004) (lf 40133852274697)) (node (lf 64324987412501) (lf 864776895999770652) (lf 9003002010946742485066) (lf 64324987412501)) (node (lf 66526426865689) (lf 981897976518230094) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 122609103093830) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 6641530507245635469328) (lf 990910671452045348) (lf 14161207443)) (node (lf 137451705688242) (lf 105565599039546) (lf 137451705688242) (lf 137451705688242)) (node (lf 106390194929471084095537232) (lf 74773166604296) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3244349) (lf 74772159496200) (lf 3244349) (lf 3244349))) (node (node (lf 14698373275) (lf 963849492611383312) (lf 990889780730888242) (lf 14698373275)) (node (lf 44535120453641) (lf 837768492375031860) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040714415) (lf 81370236452884) (lf 16040714415) (lf 16040714415)) (node (lf 3309923) (lf 8560262102494514708488) (lf 3309923) (lf 3309923))) (node (node (lf 1466531) (lf 1008916274136809496) (lf 990902974870536252) (lf 1466531)) (node (lf 1728595) (lf 7600959383852160712768) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 118760074313770) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 878301993364799516) (lf 81367887282196) (lf 878301993364799516) (lf 878301993364799516))))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 801722102901522452) (lf 1204357)) (node (lf 58827831894059) (lf 1008926169741606936) (lf 990899676335620164) (lf 58827831894059)) (node (lf 64327672045651) (lf 8043744292016778559552) (lf 64327672045651) (lf 64327672045651)) (node (lf 1056887) (lf 101161445752888) (lf 1056887) (lf 1056887))) (node (node (lf 13624369291) (lf 113262784905294) (lf 1098976173398310948) (lf 13624369291)) (node (lf 134152566751380) (lf 85769423847452) (lf 134152566751380) (lf 134152566751380)) (node (lf 67626072694859) (lf 8053981268) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473689) (lf 1004421477716131914) (lf 3473689) (lf 3473689))) (node (node (lf 85771907383428) (lf 123154966773776) (lf 1044926379995037734) (lf 85771907383428)) (node (lf 516151) (lf 117661166649416) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 105014500835340) (lf 1892547) (lf 1892547)) (node (lf 3293511) (lf 1044909887320260616) (lf 3293511) (lf 3293511))) (node (node (lf 778273) (lf 11677319192) (lf 1044936275599523896) (lf 778273)) (node (lf 127556839309448) (lf 98963563380788) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846315731) (lf 122608700391460) (lf 16846315731) (lf 16846315731)) (node (lf 3539321) (lf 882796790993436684) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630585349) (lf 927848737299611694) (lf 972858889278554132) (lf 4630585349)) (node (lf 1466419) (lf 10469670940) (lf 9002956971651933814852) (lf 1466419)) (node (lf 1761367) (lf 1008916274136907848) (lf 1761367) (lf 1761367)) (node (lf 2023647) (lf 120952655151164) (lf 2023647) (lf 2023647))) (node (node (lf 11745239183) (lf 119854821228579) (lf 120952453562404) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 105564793733166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 8322482288) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162407) (lf 134155384815696) (lf 3162407) (lf 3162407))) (node (node (lf 963870385950048390) (lf 8264979093723850162192) (lf 5369200682) (lf 963870385950048390)) (node (lf 565315) (lf 917588) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 5369225228) (lf 6912794663) (lf 6912794663)) (node (lf 3293523) (lf 882780298319200264) (lf 3293523) (lf 3293523))) (node (node (lf 1564823) (lf 864790088797028376) (lf 8117477220718175928376) (lf 1564823)) (node (lf 1810635) (lf 7896134305132256542774) (lf 1810635) (lf 1810635)) (node (lf 16443654324) (lf 134155384815652) (lf 16443654324) (lf 16443654324)) (node (lf 107212047581200) (lf 111055640952844) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 4764917767) (lf 107214598438966) (lf 7748542319452104507412) (lf 4764917767)) (node (lf 8929061900174174208146) (lf 810733702350274588) (lf 1044953867785797702) (lf 8929061900174174208146)) (node (lf 48934106603545) (lf 109959485259848) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248821441) (lf 972885284470063172) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675923) (lf 819734300642705424) (lf 111056043720740) (lf 1543675923)) (node (lf 106115288719541) (lf 12080578612) (lf 106115288719541) (lf 106115288719541)) (node (lf 794719) (lf 1004384089891045384) (lf 794719) (lf 794719)) (node (lf 3326259) (lf 1098997064119607384) (lf 3326259) (lf 3326259))) (node (node (lf 6107144219) (lf 8043708236831480463376) (lf 127550328799274) (lf 6107144219)) (node (lf 56630687948871) (lf 1015928) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638249672) (lf 122605478903828) (lf 15638249672) (lf 15638249672)) (node (lf 3539291) (lf 1044909887320539144) (lf 3539291) (lf 3539291))) (node (node (lf 10805813393) (lf 927847081589604376) (lf 107757508788284) (lf 10805813393)) (node (lf 1071978770998050958) (lf 864793391090106426) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528440393785) (lf 990896932522786854) (lf 66528440393785) (lf 66528440393785)) (node (lf 113262784528408) (lf 945866977925742604) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 9740205143287027277830) (lf 927847087293972544) (lf 828753594659684388) (lf 9740205143287027277830)) (node (lf 31339638464533) (lf 864776898684125212) (lf 990910671452045392) (lf 31339638464533)) (node (lf 66526426767385) (lf 1008919574550937678) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 122609640030278) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 7600761199080276983824) (lf 828753594659717158) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 119859250413626) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471083827036192) (lf 1004413776705437704) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3375425) (lf 666607515668217864) (lf 3375425) (lf 3375425))) (node (node (lf 33537319477261) (lf 1008885488885170192) (lf 7969876243231931924530) (lf 33537319477261)) (node (lf 48933703852101) (lf 7600923348458071916596) (lf 48933703852101) (lf 48933703852101)) (node (lf 1657386792662138960) (lf 1004421474092253204) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3342697) (lf 828743699054886924) (lf 3342697) (lf 3342697))) (node (node (lf 10773348927598900822020) (lf 963883575726948376) (lf 120952453726268) (lf 10773348927598900822020)) (node (lf 102158438002440724053245970) (lf 900825486107148352) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615675) (lf 882810542271004722) (lf 8389615675) (lf 8389615675)) (node (lf 927848736091652124) (lf 972858889278357524) (lf 927848736091652124) (lf 927848736091652124))))) (node (node (node (node (lf 1204359) (lf 1597524) (lf 828743699994705940) (lf 1204359)) (node (lf 1433647) (lf 123152819290136) (lf 7748542345840383574084) (lf 1433647)) (node (lf 64327135158293) (lf 105561170247744) (lf 64327135158293) (lf 64327135158293)) (node (lf 1007711) (lf 1044940129259290680) (lf 1007711) (lf 1007711))) (node (node (lf 1206980094371930122) (lf 123158389325908) (lf 909828284765110308) (lf 1206980094371930122)) (node (lf 31339772698647) (lf 8265105201110486532124) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139091) (lf 981902374564741206) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522845) (lf 1098989367538040895) (lf 3522845) (lf 3522845))) (node (node (lf 98966516703364) (lf 6641611572038928285712) (lf 828760191729549354) (lf 98966516703364)) (node (lf 1564855) (lf 13422755912) (lf 1564855) (lf 1564855)) (node (lf 133056343589026) (lf 105015306240012) (lf 133056343589026) (lf 133056343589026)) (node (lf 3244363) (lf 74772159741960) (lf 3244363) (lf 3244363))) (node (node (lf 778263) (lf 12885426200) (lf 882806687403638840) (lf 778263)) (node (lf 58829174300683) (lf 1008905280094470196) (lf 58829174300683) (lf 58829174300683)) (node (lf 2007157) (lf 111057050353700) (lf 2007157) (lf 2007157)) (node (lf 3391869) (lf 111055640805388) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483200005) (lf 107214061633582) (lf 882786895523250196) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 10469900316) (lf 8560280149878373056580) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151174) (lf 8043744296414825070664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445859000902036996286) (lf 134155384815676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 11745222791) (lf 123158389456992) (lf 909834881834975268) (lf 11745222791)) (node (lf 35737953558581) (lf 123156980039726) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 14965792804) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162411) (lf 1004423677276291154) (lf 3162411) (lf 3162411))) (node (node (lf 48929945329673) (lf 8265006115321614434320) (lf 909834881834975274) (lf 48929945329673)) (node (lf 1614019) (lf 14362214486) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 115455096930316) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 972852292208787464) (lf 3408215) (lf 3408215))) (node (node (lf 8191210140627507527822) (lf 1008905279020367896) (lf 1044936275599687736) (lf 8191210140627507527822)) (node (lf 44535523139655) (lf 1008906378532257846) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023543) (lf 860288695038050342) (lf 2023543) (lf 2023543)) (node (lf 878301992559493136) (lf 120952453562380) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 11208302727) (lf 900827140340645946) (lf 972858889278717972) (lf 11208302727)) (node (lf 31339638579237) (lf 7379535384781250838556) (lf 990902974870585418) (lf 31339638579237)) (node (lf 66526426882121) (lf 113257214541902) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195139) (lf 1004423676336767044) (lf 3195139) (lf 3195139))) (node (node (lf 3422773267) (lf 79170474541072) (lf 115454224498724) (lf 3422773267)) (node (lf 12886417590) (lf 109963377180726) (lf 12886417590) (lf 12886417590)) (node (lf 1843423) (lf 860288693024784392) (lf 1843423) (lf 1843423)) (node (lf 3473719) (lf 1098999263142862940) (lf 3473719) (lf 3473719))) (node (node (lf 10537361555) (lf 927820696397660176) (lf 828760191998033970) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 95665833803822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255266859) (lf 1004400583371014164) (lf 8255266859) (lf 8255266859)) (node (lf 3408225) (lf 8560199052099731406856) (lf 3408225) (lf 3408225))) (node (node (lf 15100813457) (lf 1008911876090232856) (lf 1044942872669356092) (lf 15100813457)) (node (lf 62128917192783) (lf 1008908577555513402) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306077785) (lf 1099000915765919782) (lf 66528306077785) (lf 66528306077785)) (node (lf 119859854393368) (lf 127550328799244) (lf 119859854393368) (lf 119859854393368)))) (node (node (node (lf 79174032212100) (lf 105564055928896) (lf 4026875940) (lf 79174032212100)) (node (lf 64325524299813) (lf 8265042150715703230492) (lf 1098999263142838352) (lf 64325524299813)) (node (lf 123709622509769) (lf 981902372551442516) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293453) (lf 122610311200838) (lf 3293453) (lf 3293453))) (node (node (lf 46731190542357) (lf 702640714223419408) (lf 7231952430489609371686) (lf 46731190542357)) (node (lf 68723570860061) (lf 12483264570) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714764448) (lf 1004418174752014344) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506497) (lf 7748299118475156291592) (lf 3506497) (lf 3506497))) (node (node (lf 51131384569869) (lf 79173159616528) (lf 990889780731052082) (lf 51131384569869)) (node (lf 48933166948361) (lf 864790092555223092) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990771) (lf 1098959680724262932) (lf 1990771) (lf 1990771)) (node (lf 3482023) (lf 945837291111350284) (lf 3482023) (lf 3482023))) (node (node (lf 56628540203047) (lf 113257751363608) (lf 990907372917112892) (lf 56628540203047)) (node (lf 133605092909203) (lf 7896134310629814681664) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315707) (lf 122607492530226) (lf 16846315707) (lf 16846315707)) (node (lf 1008913529384468508) (lf 7231871355800711905300) (lf 1008913529384468508) (lf 1008913529384468508)))))) (node (node (node (node (node (lf 155653) (lf 11678277678) (lf 81367887331348) (lf 155653)) (node (lf 127005338427527) (lf 7516880920) (lf 1098997064119550012) (lf 127005338427527)) (node (lf 1089990970752647314) (lf 927847084676726848) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025499227619420) (lf 1044957721042681906) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1138699) (lf 1008916278633300040) (lf 118753161723940) (lf 1138699)) (node (lf 134702591025331) (lf 8043708243428550230044) (lf 9003002015344788996178) (lf 134702591025331)) (node (lf 123159866687688) (lf 1008926169741606996) (lf 123159866687688) (lf 123159866687688)) (node (lf 3522833) (lf 134155384815686) (lf 3522833) (lf 3522833))) (node (node (lf 83418980732527781374738436) (lf 102264245534736) (lf 91264834306086) (lf 83418980732527781374738436)) (node (lf 11658630518499585720348) (lf 119859653066816) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 876645) (lf 1044957718224109576) (lf 876645) (lf 876645)) (node (lf 3260741) (lf 828737101985251336) (lf 3260741) (lf 3260741))) (node (node (lf 87971467575444) (lf 864776894657298456) (lf 882806686598266936) (lf 87971467575444)) (node (lf 57730333745161) (lf 900818889037381684) (lf 57730333745161) (lf 57730333745161)) (node (lf 7718199347) (lf 14965620772) (lf 7718199347) (lf 7718199347)) (node (lf 3342709) (lf 101158828146700) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1335443) (lf 1335408) (lf 8117396136133673811988) (lf 1335443)) (node (lf 11745419407) (lf 95667980976156) (lf 972885277557784644) (lf 11745419407)) (node (lf 48933972254741) (lf 8043708267617806041160) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105583) (lf 14965850172) (lf 2105583) (lf 2105583))) (node (node (lf 3154255887) (lf 1008923975214694486) (lf 1044936275599491108) (lf 3154255887)) (node (lf 101717107957927) (lf 1008892085954936860) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 1008926171352268890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522847) (lf 122610042732624) (lf 3522847) (lf 3522847))) (node (node (lf 5838659603) (lf 7896017190651223769104) (lf 909828284765110314) (lf 5838659603)) (node (lf 96718788228421268288241696) (lf 123159127523406) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 107764957872140) (lf 7852564517) (lf 7852564517)) (node (lf 3178833) (lf 7231952413996934955016) (lf 3178833) (lf 3178833))) (node (node (lf 1564833) (lf 14630469656) (lf 9002893914660080746552) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 8043645207327418089526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528305913909) (lf 122609640030244) (lf 66528305913909) (lf 66528305913909)) (node (lf 3383707) (lf 101159767834636) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 963877534721294388) (lf 8117450179329202356244) (lf 13221666949)) (node (lf 133603213615283) (lf 6862999529118679597084) (lf 115454224498758) (lf 133603213615283)) (node (lf 9076798002144061571222) (lf 981894677983346760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8658067521) (lf 1004413780731969604) (lf 8658067521) (lf 8658067521))) (node (node (lf 10035389081661512728588) (lf 13087211632) (lf 1044942872669356068) (lf 10035389081661512728588)) (node (lf 66524279136281) (lf 105565196386356) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839366271999406669852) (lf 107764958093380) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3359023) (lf 1099000918718709842) (lf 3359023) (lf 3359023))) (node (node (lf 84628054252200188107210772) (lf 7896107262643771342864) (lf 111055641034794) (lf 84628054252200188107210772)) (node (lf 11953868501719538221060) (lf 14630715482) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66528037642341) (lf 120952655151116) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211609) (lf 882780299124572168) (lf 3211609) (lf 3211609))) (node (node (lf 6509830173) (lf 864791188308672536) (lf 8117540271112959230008) (lf 6509830173)) (node (lf 100949364644900102929465358) (lf 1008906379606097974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880279) (lf 122606687141926) (lf 16577880279) (lf 16577880279)) (node (lf 981891930814890000) (lf 107757508788236) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 13745036271623) (lf 981891933633462330) (lf 8117513229723985657876) (lf 13745036271623)) (node (lf 64325524299827) (lf 837755300919853084) (lf 9002956974950468698186) (lf 64325524299827)) (node (lf 53332287332377) (lf 963883578008715342) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 1098986069003329604) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 79172890460176) (lf 972892974139195428) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 12214730806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800657) (lf 882780300131205128) (lf 53332555800657) (lf 53332555800657)) (node (lf 3391803) (lf 74769206706184) (lf 3391803) (lf 3391803))) (node (node (lf 14698111123) (lf 79172890951696) (lf 882803388063383602) (lf 14698111123)) (node (lf 40136939708425) (lf 819754096281436212) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 1004410478975811604) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 8117513223126915891208) (lf 3539297) (lf 3539297))) (node (node (lf 352291) (lf 109956800512024) (lf 127550328717372) (lf 352291)) (node (lf 62127843385361) (lf 1008908579434659898) (lf 62127843385361) (lf 62127843385361)) (node (lf 113643749955258445950943320) (lf 14965850154) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 13087244312) (lf 1044956066809085964) (lf 13087244312) (lf 13087244312))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12886237248) (lf 1044916484390076436) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1008923970718318616) (lf 107757508804676) (lf 1035923583015338118)) (node (lf 64327403610195) (lf 105560633147456) (lf 64327403610195) (lf 64327403610195)) (node (lf 14020088513050675216444) (lf 105015709057080) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2885804043) (lf 1008919579315667022) (lf 97861903990820) (lf 2885804043)) (node (lf 134152768102578) (lf 963856087936303132) (lf 9003056061838852423768) (lf 134152768102578)) (node (lf 67626206978131) (lf 123152819290196) (lf 67626206978131) (lf 67626206978131)) (node (lf 3326229) (lf 1004418179181199434) (lf 3326229) (lf 3326229))) (node (node (lf 99516339626131) (lf 9664364560) (lf 7748515307749944885286) (lf 99516339626131)) (node (lf 1564735) (lf 12885917760) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 122605478772748) (lf 942187) (lf 942187)) (node (lf 3211591) (lf 909801896485879816) (lf 3211591) (lf 3211591))) (node (node (lf 120956816408724) (lf 1008892084880637976) (lf 945857082320977976) (lf 120956816408724)) (node (lf 128107668906121) (lf 927840486801653812) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443662515) (lf 14965768228) (lf 16443662515) (lf 16443662515)) (node (lf 3424633) (lf 118753161674764) (lf 3424633) (lf 3424633)))) (node (node (node (lf 872488965) (lf 1335420) (lf 81368558567444) (lf 872488965)) (node (lf 1433745) (lf 105563585773596) (lf 7969939303522319876164) (lf 1433745)) (node (lf 64327672045589) (lf 927851482723237960) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056415) (lf 122609640030268) (lf 2056415) (lf 2056415))) (node (node (lf 5301985295) (lf 117660831416406) (lf 111055640952868) (lf 5301985295)) (node (lf 100617327796375) (lf 85770229448732) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 123153356292192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260709) (lf 127558314950736) (lf 3260709) (lf 3260709))) (node (node (lf 12282159239) (lf 7084369458605781860368) (lf 1044936275599491114) (lf 12282159239)) (node (lf 17248559289) (lf 14362001492) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 14965850124) (lf 7047274567) (lf 7047274567)) (node (lf 3195219) (lf 7969822176946659196936) (lf 3195219) (lf 3195219))) (node (node (lf 1564827) (lf 1015832) (lf 1098979471933358136) (lf 1564827)) (node (lf 981897982089117834) (lf 8265042165009354391606) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434528969722038816768052) (lf 127556167467044) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3506559) (lf 990893079265738764) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4764803079) (lf 963877534855512118) (lf 945837291111759892) (lf 4764803079)) (node (lf 6863008549520194945170) (lf 7896017197248293535772) (lf 134148203872326) (lf 6863008549520194945170)) (node (lf 53332287348821) (lf 1008916276016054344) (lf 53332287348821) (lf 53332287348821)) (node (lf 8657969249) (lf 945863686705791044) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805715081) (lf 702640708586242064) (lf 118753161953316) (lf 10805715081)) (node (lf 66524816023577) (lf 117659824472116) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 74773166129160) (lf 15101304989) (lf 15101304989)) (node (lf 3227955) (lf 1044953867785855064) (lf 3227955) (lf 3227955))) (node (node (lf 1269787) (lf 900799098633388048) (lf 115454224498730) (lf 1269787)) (node (lf 13490495621) (lf 15033401440) (lf 13490495621) (lf 13490495621)) (node (lf 15638249672) (lf 134153237331980) (lf 15638249672) (lf 15638249672)) (node (lf 3440987) (lf 9002893888271801679880) (lf 3440987) (lf 3440987))) (node (node (lf 4362346513) (lf 864793387331960856) (lf 9003056044246666379320) (lf 4362346513)) (node (lf 122059683872910) (lf 864793388674187322) (lf 122059683872910) (lf 122059683872910)) (node (lf 16577650871) (lf 122606687223846) (lf 16577650871) (lf 16577650871)) (node (lf 107214866432024) (lf 1098986069003108364) (lf 107214866432024) (lf 107214866432024)))) (node (node (node (lf 9739988966106397196292) (lf 107214866874426) (lf 9002983966861419020308) (lf 9739988966106397196292)) (node (lf 33538930286629) (lf 8265006121918684200988) (lf 972892974139195472) (lf 33538930286629)) (node (lf 66526963769417) (lf 981897976786665550) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 12818448454) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 6862891436130552741904) (lf 1098997064119549988) (lf 12013756563)) (node (lf 1126004372998078618) (lf 109963645616186) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106389051217826615441096736) (lf 122604673875976) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3277117) (lf 990866690986311688) (lf 3277117) (lf 3277117))) (node (node (lf 8043618171440365453450) (lf 8265123208911926280208) (lf 1098976173398392882) (lf 8043618171440365453450)) (node (lf 57730333745223) (lf 8264979113515059462196) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407076245678) (lf 122605479264276) (lf 131407076245678) (lf 131407076245678)) (node (lf 3342691) (lf 9002983960264349253640) (lf 3342691) (lf 3342691))) (node (node (lf 1315079680977813508) (lf 109958679560216) (lf 1044946171204288572) (lf 1315079680977813508)) (node (lf 50033618231379) (lf 900825484228100160) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955257345633878072) (lf 122610311200810) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 837759151358033948) (lf 882786895388770324) (lf 837759151358033948) (lf 837759151358033948))))) (node (node (node (node (lf 1335429) (lf 13825761358) (lf 9002812830075578630164) (lf 1335429)) (node (lf 10994520702000933650442) (lf 119854284357656) (lf 1044942872669372484) (lf 10994520702000933650442)) (node (lf 51132995624981) (lf 963875881427320896) (lf 51132995624981) (lf 51132995624981)) (node (lf 1056879) (lf 1004418177973239864) (lf 1056879) (lf 1056879))) (node (node (lf 111061010333835) (lf 117660831105108) (lf 101159096746020) (lf 111061010333835)) (node (lf 134152768102548) (lf 85769960718364) (lf 134152768102548) (lf 134152768102548)) (node (lf 104576584825608357357961242) (lf 8322416724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490073) (lf 990902975072010314) (lf 3490073) (lf 3490073))) (node (node (lf 98966516703378) (lf 9664593936) (lf 1098969576328790054) (lf 98966516703378)) (node (lf 516143) (lf 119860189937736) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 122606686879756) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 747672310303211528) (lf 3342663) (lf 3342663))) (node (node (lf 221207) (lf 12080021528) (lf 1098979471933276216) (lf 221207)) (node (lf 1044953874296242312) (lf 98964368687156) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16846315699) (lf 12818366500) (lf 16846315699) (lf 16846315699)) (node (lf 3187075) (lf 91264834125836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 107214061338670) (lf 990873288056471572) (lf 1409392645)) (node (lf 32439284441139) (lf 117658213859356) (lf 8117540277710028996676) (lf 32439284441139)) (node (lf 48934106587207) (lf 109958679658568) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023615) (lf 122610311200828) (lf 2023615) (lf 2023615))) (node (node (lf 13892722831) (lf 119854821228611) (lf 127550328635428) (lf 13892722831)) (node (lf 9076653869361651826838) (lf 109962840309806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 12818571276) (lf 53332555816989) (lf 53332555816989)) (node (lf 3211559) (lf 972892981051457618) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 837748703850086416) (lf 118753161871402) (lf 13745439023113)) (node (lf 581699) (lf 983124) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 6375997452) (lf 16040927463) (lf 16040927463)) (node (lf 3342675) (lf 74771488800776) (lf 3342675) (lf 3342675))) (node (node (lf 1826967) (lf 900818886352863256) (lf 945857082321141816) (lf 1826967)) (node (lf 1810629) (lf 8265069186607118663734) (lf 1810629) (lf 1810629)) (node (lf 16443654324) (lf 105014500868134) (lf 16443654324) (lf 16443654324)) (node (lf 878287698908119056) (lf 5369200652) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 4765048839) (lf 107214598504502) (lf 8560199058696801173524) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 810733703155580956) (lf 1099005860212703302) (lf 8929061901273685835922)) (node (lf 53332287348809) (lf 963883575726997582) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248813248) (lf 972885278027612228) (lf 17248813248) (lf 17248813248))) (node (node (lf 1812111379) (lf 864770297587499024) (lf 945866977925742628) (lf 1812111379)) (node (lf 105565532897460) (lf 12080611380) (lf 105565532897460) (lf 105565532897460)) (node (lf 778331) (lf 122604673597448) (lf 778331) (lf 778331)) (node (lf 3424565) (lf 1099000919121363032) (lf 3424565) (lf 3424565))) (node (node (lf 3959644171) (lf 8265069165716397735952) (lf 134148203872298) (lf 3959644171)) (node (lf 98531217821735768226848834) (lf 837765193840148526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908936) (lf 860278798225293332) (lf 1908936) (lf 1908936)) (node (lf 3277149) (lf 1098953083654291464) (lf 3277149) (lf 3277149))) (node (node (lf 12953329821) (lf 105558753935384) (lf 945863679390810172) (lf 12953329821)) (node (lf 53331750412361) (lf 900822188377571386) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528440295513) (lf 1004423674323501094) (lf 66528440295513) (lf 66528440295513)) (node (lf 13086916632) (lf 115454224498700) (lf 13086916632) (lf 13086916632)))) (node (node (node (lf 9740205143287027277828) (lf 105564055699520) (lf 91263491948580) (lf 9740205143287027277828)) (node (lf 64325255864357) (lf 7600959364060951412764) (lf 1044953867785797712) (lf 64325255864357)) (node (lf 103972048137830297584173128) (lf 113257751642190) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3178765) (lf 118753631862854) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 702640712344371216) (lf 909818389160345638) (lf 1220629)) (node (lf 68723839311931) (lf 123157785346106) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474265) (lf 105012487913480) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408193) (lf 7231790284410349322248) (lf 3408193) (lf 3408193))) (node (node (lf 33537050976269) (lf 1008885489422041104) (lf 8117450195821876772914) (lf 33537050976269)) (node (lf 57729796874309) (lf 864790090139303988) (lf 57729796874309) (lf 57729796874309)) (node (lf 1657395039200723024) (lf 1004423673115541524) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3285391) (lf 81367887151116) (lf 3285391) (lf 3285391))) (node (node (lf 10773348927598900822020) (lf 981897974504865816) (lf 127550328799292) (lf 10773348927598900822020)) (node (lf 102158438020455122562727954) (lf 900825486644019264) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332443) (lf 1004410480989077554) (lf 8255332443) (lf 8255332443)) (node (lf 107212853379100) (lf 990873288056274964) (lf 107212853379100) (lf 107212853379100))))) (node (node (node (node (lf 1335431) (lf 14631067738) (lf 7453313349478921994260) (lf 1335431)) (node (lf 25841409253391) (lf 123153356161048) (lf 7969903274725300846660) (lf 25841409253391)) (node (lf 51133264076869) (lf 105561438683200) (lf 51133264076869) (lf 51133264076869)) (node (lf 974943) (lf 107764957872188) (lf 974943) (lf 974943))) (node (node (lf 1206980094170578948) (lf 13087146068) (lf 101160438923300) (lf 1206980094170578948)) (node (lf 65424767508519) (lf 963856090486456348) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439131) (lf 981902374833176662) (lf 121510733439131) (lf 121510733439131)) (node (lf 3359007) (lf 1098989367538212938) (lf 3359007) (lf 3359007))) (node (node (lf 1237015) (lf 7084360451406527102992) (lf 97861903990826) (lf 1237015)) (node (lf 1564847) (lf 13422788680) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 105015708942348) (lf 7852597349) (lf 7852597349)) (node (lf 3260747) (lf 990866690986557448) (lf 3260747) (lf 3260747))) (node (node (lf 86441664369572614215221262) (lf 13422362648) (lf 7748515317645549535288) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 1008905280899776564) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528306159701) (lf 122609103093796) (lf 66528306159701) (lf 66528306159701)) (node (lf 3416479) (lf 828760191729549324) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 107214061666350) (lf 7453367392674450538516) (lf 4630683653)) (node (lf 92487031319405306755432466) (lf 10469965852) (lf 9003002007648207601732) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151126) (lf 8265105225299742343240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105473) (lf 107764957888580) (lf 2105473) (lf 2105473))) (node (node (lf 13892706439) (lf 123156242038880) (lf 107757508788260) (lf 13892706439)) (node (lf 31339772813337) (lf 11677859886) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057749) (lf 12818571306) (lf 68725987057749) (lf 68725987057749)) (node (lf 3195179) (lf 1044950569250971730) (lf 3195179) (lf 3195179))) (node (node (lf 48932092846101) (lf 864770300809052176) (lf 107757508788266) (lf 48932092846101)) (node (lf 1663171) (lf 14362280022) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 122609640030220) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 990866690986704904) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 98963563118616) (lf 1098979471933440056) (lf 1318945)) (node (lf 61028331806795) (lf 100063075008566) (lf 61028331806795) (lf 61028331806795)) (node (lf 8121147495) (lf 105014501015590) (lf 8121147495) (lf 8121147495)) (node (lf 878304191582781456) (lf 127550328635404) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 11208351879) (lf 927848738104918074) (lf 990873288056635412) (lf 11208351879)) (node (lf 31339638579221) (lf 837755298235498524) (lf 1044946171204337738) (lf 31339638579221)) (node (lf 48934106505241) (lf 113257751412814) (lf 48934106505241) (lf 48934106505241)) (node (lf 3219847) (lf 1044942878508122180) (lf 3219847) (lf 3219847))) (node (node (lf 5570256915) (lf 963849490866044944) (lf 118753162035236) (lf 5570256915)) (node (lf 12886417588) (lf 113261912113206) (lf 12886417588) (lf 12886417588)) (node (lf 1827035) (lf 1004403881100640264) (lf 1827035) (lf 1827035)) (node (lf 3506487) (lf 1099000919389798492) (lf 3506487) (lf 3506487))) (node (node (lf 10537361547) (lf 963849490866536464) (lf 7231952437086679138354) (lf 10537361547)) (node (lf 1646665) (lf 981880384332185646) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 1004403881905946644) (lf 7181262891) (lf 7181262891)) (node (lf 3440993) (lf 972852292208951304) (lf 3440993) (lf 3440993))) (node (node (lf 15101075617) (lf 105560632983576) (lf 1098986069003108412) (lf 15101075617)) (node (lf 53331750412305) (lf 102262635135034) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306077753) (lf 105015708942378) (lf 66528306077753) (lf 66528306077753)) (node (lf 123156241842200) (lf 134148203872268) (lf 123156241842200) (lf 123156241842200)))) (node (node (node (lf 900799099506311300) (lf 105564056027200) (lf 107756703268900) (lf 900799099506311300)) (node (lf 64325524299797) (lf 900805694897848348) (lf 1099005860212703312) (lf 64325524299797)) (node (lf 123159866687688) (lf 1008923970718318676) (lf 123159866687688) (lf 123159866687688)) (node (lf 3326221) (lf 127550328922182) (lf 3326221) (lf 3326221))) (node (node (lf 46730922074117) (lf 702640714760290320) (lf 828753596270444582) (lf 46730922074117)) (node (lf 35738221977629) (lf 109964048269376) (lf 35738221977629) (lf 35738221977629)) (node (lf 9445746397716005191840) (lf 972852292678778888) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522881) (lf 8117233999950018412552) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736280084) (lf 79173159682064) (lf 8117513246216660074546) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 864790092823658548) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679251) (lf 1099000914557960212) (lf 7852679251) (lf 7852679251)) (node (lf 3506545) (lf 1044916484389896204) (lf 3506545) (lf 3506545))) (node (node (lf 10847144907794593103878) (lf 113258019799064) (lf 1044950569250865212) (lf 10847144907794593103878)) (node (lf 133605361344659) (lf 8043708263219759530048) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846119099) (lf 1004418177570586674) (lf 16846119099) (lf 16846119099)) (node (lf 89620667564060) (lf 747678907372978196) (lf 89620667564060) (lf 89620667564060)))))) (node (node (node (node (node (lf 90119) (lf 12080930868) (lf 882786895388819476) (lf 90119)) (node (lf 127005875298439) (lf 8053751832) (lf 1044956066809086012) (lf 127005875298439)) (node (lf 8929206034056095482002) (lf 963875879145603136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025499227619388) (lf 1099000916571226162) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1812045835) (lf 113262784577614) (lf 134148203560996) (lf 1812045835)) (node (lf 134702322573461) (lf 8265069172313467502620) (lf 9003056058540317540434) (lf 134702322573461)) (node (lf 15034163400) (lf 119854284357716) (lf 15034163400) (lf 15034163400)) (node (lf 3178773) (lf 111057050402890) (lf 3178773) (lf 3178773))) (node (node (lf 83418980840614172431630340) (lf 105562780467216) (lf 990883183661121574) (lf 83418980840614172431630340)) (node (lf 11658900736126696767540) (lf 123158187999296) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 942181) (lf 1098953083654496264) (lf 942181) (lf 942181)) (node (lf 3293509) (lf 74770817515528) (lf 3293509) (lf 3293509))) (node (node (lf 990879889489084564) (lf 900805692213133336) (lf 101159767867448) (lf 990879889489084564)) (node (lf 128107668906181) (lf 900818889842688052) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577896691) (lf 122607492284452) (lf 16577896691) (lf 16577896691)) (node (lf 3252619) (lf 4026826764) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 917571) (lf 8560117993903508357140) (lf 1597587)) (node (lf 16040452263) (lf 98966515908636) (lf 990899676335702084) (lf 16040452263)) (node (lf 64327403610133) (lf 8265069196502723313736) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105535) (lf 111057050353724) (lf 2105535) (lf 2105535))) (node (node (lf 5301739535) (lf 1008923977362178134) (lf 1098979471933243428) (lf 5301739535)) (node (lf 101717107957911) (lf 1008892086491807772) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 1008926171620704346) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178789) (lf 120952655151184) (lf 3178789) (lf 3178789))) (node (node (lf 5838921751) (lf 8264952072126085890064) (lf 101160438923306) (lf 5838921751)) (node (lf 11806492703664705601568) (lf 13825343566) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 107758515421196) (lf 6778560549) (lf 6778560549)) (node (lf 3211601) (lf 828737102924939272) (lf 3211601) (lf 3211601))) (node (node (lf 1826977) (lf 15033171992) (lf 101160439038008) (lf 1826977)) (node (lf 14698537163) (lf 864791192066850870) (lf 14698537163) (lf 14698537163)) (node (lf 68727329169461) (lf 118760074313764) (lf 68727329169461) (lf 68727329169461)) (node (lf 3408255) (lf 909828284765110284) (lf 3408255) (lf 3408255)))) (node (node (node (lf 107762072748165) (lf 107214464319540) (lf 8560172037099036901396) (lf 107762072748165)) (node (lf 133602810945683) (lf 7084360458003596869660) (lf 118753162035270) (lf 133602810945683)) (node (lf 1108007568621101206) (lf 981894678251782216) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8658034801) (lf 107757508788287) (lf 8658034801) (lf 8658034801))) (node (node (lf 10035389081661512728584) (lf 10939760752) (lf 1098986069003108388) (lf 10035389081661512728584)) (node (lf 35737953542169) (lf 109963242962996) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305051) (lf 122609103093823) (lf 15101305051) (lf 15101305051)) (node (lf 3506479) (lf 990910678095855704) (lf 3506479) (lf 3506479))) (node (node (lf 84628054252196339615170568) (lf 8265042144118633463824) (lf 111056043720746) (lf 84628054252196339615170568)) (node (lf 11953940559313576148996) (lf 14630748250) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 122610311200780) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277145) (lf 7748515291257270468616) (lf 3277145) (lf 3277145))) (node (node (lf 2214797329) (lf 927841584031383576) (lf 8560262128882793775160) (lf 2214797329)) (node (lf 100949364644900102929432590) (lf 100063880544310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880247) (lf 909832139229970470) (lf 16577880247) (lf 16577880247)) (node (lf 107212048400400) (lf 945863679390810124) (lf 107212048400400) (lf 107212048400400)))) (node (node (node (lf 40133315338247) (lf 1008908582051905594) (lf 8560235087493820203028) (lf 40133315338247)) (node (lf 29140480991253) (lf 7379562406379015110684) (lf 8117540281008563880010) (lf 29140480991253)) (node (lf 66526426865737) (lf 963883578277150798) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 1099000917779185732) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 79173158895632) (lf 990907372917112868) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 12214796342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 70925010313297) (lf 1004410478170505224) (lf 70925010313297) (lf 70925010313297)) (node (lf 3440955) (lf 74770817318920) (lf 3440955) (lf 3440955))) (node (node (lf 12550627467) (lf 79173159387152) (lf 97861904072754) (lf 12550627467)) (node (lf 48933703852103) (lf 819754096549871668) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911055) (lf 122605479182356) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 9002956938666584981512) (lf 3162467) (lf 3162467))) (node (node (lf 417827) (lf 963880277192015896) (lf 111056043720764) (lf 417827)) (node (lf 62128917192721) (lf 102262903799866) (lf 62128917192721) (lf 62128917192721)) (node (lf 113643749955258445950812216) (lf 111063492804650) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 10940022812) (lf 801722100888141844) (lf 10940022812) (lf 10940022812))))) (node (node (node (node (lf 1106053) (lf 13087801408) (lf 6789203541226405904404) (lf 1106053)) (node (lf 1035927981061849222) (lf 117655261069336) (lf 945863679390826564) (lf 1035927981061849222)) (node (lf 48933972369429) (lf 105561170018368) (lf 48933972369429) (lf 48933972369429)) (node (lf 14020102025498824769596) (lf 122607895101496) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 5033287691) (lf 113262784806990) (lf 972875381952888868) (lf 5033287691)) (node (lf 1098979476296319124) (lf 981870486714220572) (lf 9003056064037875679324) (lf 1098979476296319124)) (node (lf 51133398278171) (lf 123153356161108) (lf 51133398278171) (lf 51133398278171)) (node (lf 3375385) (lf 972888583004946506) (lf 3375385) (lf 3375385))) (node (node (lf 99516339626117) (lf 117657408552976) (lf 7969876236634862157862) (lf 99516339626117)) (node (lf 532543) (lf 113263120072776) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 12818087948) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227975) (lf 74772159692808) (lf 3227975) (lf 3227975))) (node (node (lf 120957017759892) (lf 85769423388696) (lf 972878680487854136) (lf 120957017759892)) (node (lf 127557845983428) (lf 963869282075836468) (lf 127557845983428) (lf 127557845983428)) (node (lf 16577880275) (lf 107764957872164) (lf 16577880275) (lf 16577880275)) (node (lf 3449251) (lf 134148203511820) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 1597564) (lf 909808493555843092) (lf 1409359877)) (node (lf 1581201) (lf 109961632350236) (lf 8117513256112264724548) (lf 1581201)) (node (lf 64327135043605) (lf 963880277192114248) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056383) (lf 118760074313788) (lf 2056383) (lf 2056383))) (node (node (lf 9731956875) (lf 1008926176385433690) (lf 5369200676) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 98967723868206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 123153624727648) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 134153237332048) (lf 3309861) (lf 3309861))) (node (node (lf 14429642887) (lf 819734305072136208) (lf 107756703416362) (lf 14429642887)) (node (lf 1153027620231119008) (lf 14630469716) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 111057050353676) (lf 7047274535) (lf 7047274535)) (node (lf 3227987) (lf 8560117987306438590472) (lf 3227987) (lf 3227987))) (node (node (lf 1826971) (lf 819754091852234776) (lf 909828285167910968) (lf 1826971)) (node (lf 14832722117) (lf 900819988549009462) (lf 14832722117) (lf 14832722117)) (node (lf 112434676543674628493180980) (lf 127558314950692) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3539327) (lf 107756703416332) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2617368583) (lf 981891933365026870) (lf 1098959680724058132) (lf 2617368583)) (node (lf 8929061901273753084066) (lf 8043591149838238384156) (lf 1098993765584617542) (lf 8929061901273753084066)) (node (lf 48934106603593) (lf 109959216758856) (lf 48934106603593) (lf 48934106603593)) (node (lf 8657969217) (lf 945863680263340100) (lf 8657969217) (lf 8657969217))) (node (node (lf 87970662170760) (lf 9663873040) (lf 127550328717348) (lf 87970662170760)) (node (lf 11511308769138242404404) (lf 123157382692916) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 123160135155868) (lf 122604673400840) (lf 123160135155868) (lf 123160135155868)) (node (lf 3277107) (lf 1044957723592818776) (lf 3277107) (lf 3277107))) (node (node (lf 1946378251) (lf 927820693713305616) (lf 118753162035242) (lf 1946378251)) (node (lf 109964384813188) (lf 983152) (lf 109964384813188) (lf 109964384813188)) (node (lf 1908966) (lf 134148203995148) (lf 1908966) (lf 1908966)) (node (lf 3473755) (lf 74772159971336) (lf 3473755) (lf 3473755))) (node (node (lf 6509830161) (lf 102262903357464) (lf 107756837699644) (lf 6509830161)) (node (lf 1071978770998050958) (lf 8265006138411358617658) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1112522164304265398) (lf 1004418176765280294) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 105564055535640) (lf 5369282572) (lf 105564055535640) (lf 105564055535640)))) (node (node (node (lf 9740205138888510980100) (lf 102265521143866) (lf 9003001981259928535060) (lf 9740205138888510980100)) (node (lf 33538930286613) (lf 864776897878818844) (lf 990907372917112912) (lf 33538930286613)) (node (lf 53332287234073) (lf 1008919573745631310) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 6375997510) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 7084252365015470014480) (lf 1098999263142838308) (lf 14161240211)) (node (lf 137451705688218) (lf 12482936890) (lf 137451705688218) (lf 137451705688218)) (node (lf 106390194929471084095537184) (lf 909832137216704520) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3309885) (lf 666607514057605128) (lf 3309885) (lf 3309885))) (node (node (lf 1286173) (lf 981863891657768976) (lf 7453367409167124955186) (lf 1286173)) (node (lf 48933166964745) (lf 837768495059386420) (lf 48933166964745) (lf 48933166964745)) (node (lf 70926084153425) (lf 1004418175557320724) (lf 70926084153425) (lf 70926084153425)) (node (lf 3211625) (lf 9003056017858387312648) (lf 3211625) (lf 3211625))) (node (node (lf 1315106070263537698) (lf 109959216431128) (lf 115454224498748) (lf 1315106070263537698)) (node (lf 102158438020456222141603906) (lf 8043681241621995257920) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2056315) (lf 1004403883919212594) (lf 2056315) (lf 2056315)) (node (lf 878304192388087836) (lf 81369229459476) (lf 878304192388087836) (lf 878304192388087836))))) (node (node (node (node (lf 1597573) (lf 13826023502) (lf 828743699323617300) (lf 1597573)) (node (lf 10994736874783047434250) (lf 119854821228568) (lf 1098986069003124804) (lf 10994736874783047434250)) (node (lf 64327135158341) (lf 1008911877164236864) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056863) (lf 972882535221231672) (lf 1056863) (lf 1056863))) (node (node (lf 9887580933094851559428) (lf 119859854393428) (lf 882806686598234148) (lf 9887580933094851559428)) (node (lf 1499191) (lf 85770229153820) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 8322482260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391773) (lf 1004423676739420234) (lf 3391773) (lf 3391773))) (node (node (lf 98966046916740) (lf 9664659472) (lf 9002956955159259398182) (lf 98966046916740)) (node (lf 1581247) (lf 123158724870216) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 12818137100) (lf 1990851) (lf 1990851)) (node (lf 3162443) (lf 882780298319052808) (lf 3162443) (lf 3162443))) (node (node (lf 778267) (lf 12214255640) (lf 882806686732550200) (lf 778267)) (node (lf 127557845983368) (lf 963869284625989684) (lf 127557845983368) (lf 127557845983368)) (node (lf 16309182643) (lf 14965850148) (lf 16309182643) (lf 16309182643)) (node (lf 3219847) (lf 101158828195852) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 1008913530592428078) (lf 1044916484390223892) (lf 2483134469)) (node (lf 92484965266054652776169490) (lf 119857237147676) (lf 8560262135479863541828) (lf 92484965266054652776169490)) (node (lf 65426781003847) (lf 109959216529480) (lf 65426781003847) (lf 65426781003847)) (node (lf 1958111) (lf 127558314950716) (lf 1958111) (lf 1958111))) (node (node (lf 11745222795) (lf 119859854639194) (lf 134148203708452) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 113261375242286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 122605479125012) (lf 68725718605909) (lf 68725718605909)) (node (lf 3309863) (lf 972892974609006674) (lf 3309863) (lf 3309863))) (node (node (lf 18143619751945) (lf 7379562399781945344016) (lf 120952453562410) (lf 18143619751945)) (node (lf 614467) (lf 1015892) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 14965932044) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 74772159889416) (lf 3391829) (lf 3391829))) (node (node (lf 1564815) (lf 927840484519739416) (lf 972878680488017976) (lf 1564815)) (node (lf 14765605060) (lf 927841586313281590) (lf 14765605060) (lf 14765605060)) (node (lf 16443654324) (lf 860285396503117862) (lf 16443654324) (lf 16443654324)) (node (lf 10939924496) (lf 115454224334860) (lf 10939924496) (lf 10939924496)))) (node (node (node (lf 9597689991) (lf 107214598537270) (lf 9002920916466635718676) (lf 9597689991)) (node (lf 1482805) (lf 8043600157037493141532) (lf 945866977925791818) (lf 1482805)) (node (lf 66526963769431) (lf 981897974504915022) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 1004421477313478724) (lf 3162371) (lf 3162371))) (node (node (lf 3422724115) (lf 900799095143333904) (lf 972888576092618788) (lf 3422724115)) (node (lf 105565532897460) (lf 102266795671606) (lf 105565532897460) (lf 105565532897460)) (node (lf 778327) (lf 1004393985495842824) (lf 778327) (lf 778327)) (node (lf 3359031) (lf 1044956066809110620) (lf 3359031) (lf 3359031))) (node (node (lf 6107127819) (lf 927820695592353808) (lf 990910671452045354) (lf 6107127819)) (node (lf 98530627489893313900199942) (lf 864786791604420654) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960523) (lf 1004393986301149204) (lf 7449960523) (lf 7449960523)) (node (lf 3318163) (lf 909801896888844296) (lf 3318163) (lf 3318163))) (node (node (lf 15100813469) (lf 963875879145439256) (lf 972885277557686332) (lf 15100813469)) (node (lf 62127843434569) (lf 927843783457488954) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926621122665) (lf 1044940128051331110) (lf 70926621122665) (lf 70926621122665)) (node (lf 117658683621400) (lf 118753162035212) (lf 117658683621400) (lf 117658683621400)))) (node (node (node (lf 110510650499207) (lf 981890282822516800) (lf 972868784883023908) (lf 110510650499207)) (node (lf 64325255864341) (lf 900805693018800156) (lf 1098997064119550032) (lf 64325255864341)) (node (lf 103971162662587912732344344) (lf 113258020077646) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244301) (lf 122610042732614) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465171) (lf 8043483056850111528976) (lf 6789203551122010554406) (lf 29139004465171)) (node (lf 33539064504349) (lf 12483166266) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890961569) (lf 74773166686216) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440961) (lf 666607516339306504) (lf 3440961) (lf 3440961))) (node (node (lf 51129237020685) (lf 1008885489690476560) (lf 945853783786258482) (lf 51129237020685)) (node (lf 44535120437257) (lf 8265006135112823734324) (lf 44535120437257) (lf 44535120437257)) (node (lf 13577380161132323209296) (lf 1044916484390510612) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3375473) (lf 882786895388639244) (lf 3375473) (lf 3375473))) (node (node (lf 1368103) (lf 1008919572671741976) (lf 134148203872316) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 900825486912454720) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 122607492448306) (lf 8255135803) (lf 8255135803)) (node (lf 963877533110681628) (lf 1044916484390027284) (lf 963877533110681628) (lf 963877533110681628))))) (node (node (node (node (lf 1597575) (lf 14631329882) (lf 828743700665794580) (lf 1597575)) (node (lf 61026049810471) (lf 123153624596504) (lf 8117477227315245695044) (lf 61026049810471)) (node (lf 64327672078421) (lf 105561438748736) (lf 64327672078421) (lf 64327672078421)) (node (lf 115457138689183988937637950) (lf 107758515421244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1206980094371930116) (lf 13087211604) (lf 945857082320945188) (lf 1206980094371930116)) (node (lf 65424633258023) (lf 8265123215508996046876) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 1008923971792142422) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440927) (lf 115461539381328) (lf 3440927) (lf 3440927))) (node (node (lf 3691192343) (lf 7379508356586416799760) (lf 101159096746026) (lf 3691192343)) (node (lf 1581121) (lf 13825114190) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 122607894986764) (lf 7047258181) (lf 7047258181)) (node (lf 3293515) (lf 1044909887320309768) (lf 3293515) (lf 3293515))) (node (node (lf 1319067) (lf 13825064984) (lf 7969876246530466807864) (lf 1319067)) (node (lf 12175256455500754599946) (lf 98964368916532) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867093) (lf 12818448420) (lf 68727597867093) (lf 68727597867093)) (node (lf 3441021) (lf 97861903990796) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630814725) (lf 837768497676632116) (lf 882786896194338836) (lf 4630814725)) (node (lf 102816619602099) (lf 10469998620) (lf 9003056050843736145988) (lf 102816619602099)) (node (lf 103367511432038939215052822) (lf 963880278936961096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658067577) (lf 107758515437636) (lf 8658067577) (lf 8658067577))) (node (node (lf 13892968591) (lf 123158389522528) (lf 945863679390810148) (lf 13892968591)) (node (lf 66524279136309) (lf 11677925422) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767837) (lf 122607492390962) (lf 53332555767837) (lf 53332555767837)) (node (lf 3244331) (lf 1044957723190165586) (lf 3244331) (lf 3244331))) (node (node (lf 48932092846089) (lf 864770301345923088) (lf 972885277557686314) (lf 48932092846089)) (node (lf 1728707) (lf 14362312790) (lf 1728707) (lf 1728707)) (node (lf 1108016365787996326) (lf 118760074313740) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3490135) (lf 1044909887320457224) (lf 3490135) (lf 3490135))) (node (node (lf 2214830105) (lf 98964099989528) (lf 7969939296925250109496) (lf 2214830105)) (node (lf 61028331806791) (lf 8043744286519220420662) (lf 61028331806791) (lf 61028331806791)) (node (lf 8121147479) (lf 882810541465698342) (lf 8121147479) (lf 8121147479)) (node (lf 927848735286345744) (lf 134148203708428) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 11208417415) (lf 107214866645050) (lf 1044916484390387732) (lf 11208417415)) (node (lf 64325255864371) (lf 8264979100320919928860) (lf 1098989367538090058) (lf 64325255864371)) (node (lf 66526426882073) (lf 113258019848270) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227907) (lf 1044942872669577284) (lf 3227907) (lf 3227907))) (node (node (lf 5570453523) (lf 981863889643962384) (lf 120952453726244) (lf 5570453523)) (node (lf 1531963) (lf 12214501430) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 105012487749640) (lf 1827031) (lf 1827031)) (node (lf 3522871) (lf 1099005860212703327) (lf 3522871) (lf 3522871))) (node (node (lf 12550643867) (lf 981863889644453904) (lf 828760193340211250) (lf 12550643867)) (node (lf 44535120453701) (lf 6863008549512073887796) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 81370236289044) (lf 1957999) (lf 1957999)) (node (lf 3473761) (lf 990866690986868744) (lf 3473761) (lf 3473761))) (node (node (lf 1335331) (lf 105561169854488) (lf 5369282620) (lf 1335331)) (node (lf 62127843434513) (lf 102262903570490) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528305946681) (lf 14965768234) (lf 66528305946681) (lf 66528305946681)) (node (lf 123158389325848) (lf 1098993765584617484) (lf 123158389325848) (lf 123158389325848)))) (node (node (node (lf 109960357789828) (lf 109964249694280) (lf 111055640805412) (lf 109960357789828)) (node (lf 64324987297813) (lf 900805695703154716) (lf 8117540285406610391122) (lf 64324987297813)) (node (lf 123159866687688) (lf 117655261069396) (lf 123159866687688) (lf 123159866687688)) (node (lf 3440913) (lf 127558314950726) (lf 3440913) (lf 3440913))) (node (node (lf 46732801155093) (lf 702640715028725776) (lf 7969822193439333613606) (lf 46732801155093)) (node (lf 68723839311925) (lf 113262583201856) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564941984) (lf 1004421473286946824) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3547567) (lf 8559955857719852957704) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280076) (lf 10469212184) (lf 8117540267814424346674) (lf 85837127663781805736280076)) (node (lf 57730333810761) (lf 7600959377255090946100) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852679219) (lf 105014500835364) (lf 7852679219) (lf 7852679219)) (node (lf 3539313) (lf 1098959680723648524) (lf 3539313) (lf 3539313))) (node (node (lf 10847144912192639614982) (lf 117653516222488) (lf 1098993765584617532) (lf 10847144912192639614982)) (node (lf 1089990970954113218) (lf 8265069192104676802624) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138004951417018) (lf 972882534818578482) (lf 138004951417018) (lf 138004951417018)) (node (lf 107212853674012) (lf 7748380189865518874644) (lf 107212853674012) (lf 107212853674012)))))))
set_option maxRecDepth 524288 in
private def p27900 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ac126425183d60942203c33f080d100619f8400841307a4104444989be1122223c4df088d111626f8444855f0c6c15742b386360aca12ac1eb04a9093e0f5824e84a707ac1294405867e1012220c4df0881110e26f844289fb136c27e44ad89ba12b2254c4dd0951129e26e84a68957137425544fb89b613ea27cc4db09f113fe26d84fea66f0cfc99b52c989be4b220c7c1eb031d4b5e18d92d6a6eb010499e8110a6e705149b8c75d0d231e3c348536f8a9e4db628885b28e7f1d8c39f46d98f1e1b6288bc15f03091e0e2d683490e0e1e0a7ffcfff222d4dae05d80b700510d261998348a6d3134c32884eea6cf4d9c2068427084641029b3d3670836105c8215367a0c610bc916510d95fa26741608ada88070cfc2014fffa6ce3ffc217910ca6cf106c20b8ffaa6cb070c179936382a205f29b0c41b245d48c6217841b24614d7e0b480af03754d7632484d726b60fb43a4874b0f4a1e743ac873b2622064421e469b8dfe1a6a9a3c1d1268d4d6e0ac85f707da1252998d331217e3fb420a90c289e7134c279434f80860d3a23ec4df09b611f29acc5390aa53bf6235846308a22832776c75d0f1b1e3c3c64ee79dce266c16189969dcf0b341628ad89dc73b9c776817902f63b8a776cefd02ea3bb29abc5390a9d3b9e7798ee702ee3cf29aac05b26a7010403d5351a09248e42079232a69f41bc91e841925094d36199803d020e4c5c1a444038b2e100a9a2d34513554d2e26f85c9088d445e8009117083244429a4cd7d1d8a106473351ffa07247fc20c91dc880703c4201534789a6194427792ef064d0bb618c82ec8d871bc4361534596160b045734eefa54e3bbc1f68ca0a687039c2025341802e007c03d533f8082044c99ec01b00f54cee26f84db09014ce602d820ea66f137426f83fea66b14f429d863a8477079c11d4bdd952a2f741798c0ea6670cfc0738402a6634cc47f884111fe94cc6215841921cd4cbe19f84028ce31d5c338532d808201fa995d21724420eec915458183d214e410545318a62160414f850f03fe19ac3b642ef86320bba994c15f03152d965b29320a64f147c2a553258ad2146a991c43508f10d161998344a64307940448218a63f4c7c91b837124214c7e1be836524a54c762398c3c96f7117c22c845d18952d9635d8674935f27144d789bf16c20b345b249bf85820b145bd49af938a26fc4d782c313654ab619b855d255a4c6298dc3190b121634175531983ca024410c47078eae1c1a345c7570d154c5e384868d8de21a3298ac5110bfd4c4e317862b0c52080c15b81b104510816317862b040a08a2988c46309dd0cbe18b865303ba0cba987c65309fd4c3625989a4a6170f9c326856326131d7c3bd87790ae94c1e3228324a60b134c32683e709e14c0635d86a68a03194c280471f8aba024429280370e3e4b6c3ab86ae8e3f0cdc33d871f26014c0e0488216a6030e841ef80988d971e54365450189b6077428052ff816a033a97ec0f1080d0a8618982a08cdf19bc38152ed861e4bb297dc033068d44760f281e722394be6226845914114bde37986c58f4a1b1297ac1a5036e033a34bc79d0d2d08360f4820ca5e70c5c19743d389c202fc1e952f189a6074497684f125df1bec3b0c7630ec14bb60e88328a5d717dc0ac82e4a5d3137418c85fd0c75063e2cb80f104a106360c6819f031d4b9e135842f01ae04220f9c52103e54b96299805506b54b8e0f892e180de4b7e354866f8f2e19ba96cd0a125b2472296ec6590e0107be0f081ee83eb078401b81f4a5b7078413d81f48ccf1c1c33386af03e14b6613d918ea5af173409882b2a5ab0dd48e352d3a3520d7c8db52d183c207d238bc7170f2a1c02967c523007a10bc1a552cd8836036408452cb8a4a09fc0fa52c98b9a04c422252c7838a0674277869d0f4a1d62962c10925871ab4344c7750d114b0638b87950ce94afe09085bf257b052495dc5eb02371a543b18790822b0e3404040838236004c08a40818106003c04052b989b6140295bd2a302214ad619d8387069d4a8e07180e103750f4e2b583d28d7307ac14392a2879f13841e7466b8cd61ae2389c7570e254ace30f85770f461e943bb470b8f2a1c5a32cc6590e151dbe07281168d771e5435d47318e1a1c62331c6630e61197632e876e8d9f198c367470d8cba1c32958c71b0f0e1cba957c33b069d4ab61d086c18d7a1b02955c031005a3e2a954c0e502311af6333871e8d6b1ad43cb86bc8d9b191c2f346b38f2a1aca35fc6cd0f0e1afa5d3c75f0d031dec340412f825604bc01449cb825a04a40144327861e0c9a4e2c9cb174e0b2c15f89c4974f272c5d382bd13bd272e16482bb058e272a953c46508c6113450852a5a54a102420e919ca54b467c20891bea54703942c68250a54306840d4818aa53f068c0d5818aa53b472c13d90a2a53710a420891c2a5330d8c1be83791ea14a5e1bf91da83e307840f85293a52a4a5c9494f719ee24a6412c826d21194a668b3825b215d4a5e94b90b704b645b294ad29504e209641369092a52f097c13a908aa5274a4c94ad29504ca09ec8445295a14e09848b15293a12a456c13491949ee3457c84e826123153bbe777846308a23262777cca5089a326a772cee51dde00b40188f709ddf3b9477780371dc53b96017803500763b92948c1d10649) (q (ReplayFast.packedGroup 6 0x509e0988448a84b12cc4c85423a846310423889e6a847115c22c89ee88ab11b422a8a1081df16fc2f340eb81de03ac0dd53b188de119461b4c7588da118c4f24c4f8c92072c23893b092f3057c177495992b225e462783df185525e61ec83e518e925664bc895907ae252a9e7c06b279d508662783d518e925d64ba8cad12f20f7463a497592ea0f9c1ef8c7092eb25d41ed8958a83f15ac05f83d0a80b049ca02541d84ae5034949541b808a045a173c2e70dcb1b9437a53f1a7e20d1a9c0c1d127011a862c685b4818b1a8406254198d3a505e3488140a82b012c0ff541380d60522a08c5f10c15503e31485c70b9a4ccc254540d81ca0932a05c131088d502627792fb0c114b2e0e392caa80f0cfc19e84a6a80b170c1505401874e5002a01c5a7020241baa00c6210c4a12ac9ffc1ab079d05fe34d817e8f4305442f987a102fd4ff6348869ca7f71a6c30453f9835612aa9fbc039068e4fd604c93f38cfa1c229f8c54b27df197438153ed831a4a7c0c580cf008201dc9e853eb8082045a9f4c04125c600a29f3d205206610bc8eb53e580824f8e971807aa7c34bec27753df8d221bdc19453dd80824f6e9518116a7b30584264818aa7af1a6437d53d5974e0d22965c561014e4b2a9e9c54100c60e4a9ddc15127754f460ad815d00514eee17d93baa79f047c0a453cd82c2062a350c6810d414dc6279937102954f2e2e2863a878b15941e253c98b2218ea110c56504414f1e0ea9328a78b152c32e86a88d7b1bec3b084f28d471af4351539786024e5a9e1c201056a4f063188228a77f130432184f0a7570c049d553bd82a24eee2f982e6a77319149dbc3270c164ed63c086f4a76701ac063538f82c24e3a9bfc1d126fd4dde9bb8574a76313cc9b88148a60719349819304974f1ac438440c980d611bc0648ba709e54ebe192936902914eb64e582b4a757070c26093a4a75317f425653a781f605129d2c3e726fd0f1e05383c706e215da9d1c563270e4dec2ba47a18c161a6e34d87a0a743056424b539f8a724e7602d820ca73714e41065399824205229cbc645064d4e560b084aaa727106c91153918356033a9c7c3a709554e360eb84cd09fd4e2e0b585fd09554e2607d817c8c2b0f442bcc631088d15ce2bc86150ae54e1e0e193858c9e0c9a9c1c6830df54e063288326a6ff194419392ef09e14df63bc8576a6f71bf43bf537983b613fa9bbd35109e54da634a86faa6bf054c2f8935d87da12529adc4f126a31d843be46858d0a031a9a2c22f01014c462b28222a61f14e499c53078be212523d1c7810f454c0e30592fb8f021d6a978c1d725711b0e36186a4a5cf1da43ac52e380ae01640dd52db833a1db2965c0c50aea1a16342877ea58f148c3c1414f829e195a95fc0f10b2e094a956c4d3258d4a462df935c9ddf3bf4777453183c614c2773c03125c51ebe22f92be8f5b4d9c9a847ab8c924c423d4c30f25e11e9626e935e8f3b13549ad479b81224ab23cbcee726891e5626d930e8f1f0c3c983478786664bea3bdc55d26051d8e01d92ca8eaf149496d41f383c207ca3a8c03d25cd08de0f3823683db07840f64329861e0ca2110c315044108660f28218842f079410b43a5866e0e92278c4d309e10d5619a835486b70cd41ad42a386260a8a0ffc1e303fd07f60f181fc84470c5411143a1866e0e8210ac1e5042908f60f3823c8473079c11c46ff861e4a42192c30f06490c8e1878322868f0ccc1a3434386660d0a1a5c33306950fce19c83f286af0cd41ab4359866a0d621f7c33907dd0fde19c83f687e30ce41f8449789aa125a1e2c4d907891a7e37f869e8dfb1bfc37e46e98dfe1ba236fc6ff0dbd1b2637f86c88d0b1bfc342419d8ec6067234cc7630d311c8e3b187228de31d8c3a846838ec61a0a34ac7630d290036378800c8d631bc4358467d8de219f2339c6f10ce51b4e37886d28ccb1d5c33247298eae1ca233dc7570cf51cce3ab87328ef31dec3bc46d58f1e1b5239ec78f0e791e063ce879a8e971e743a547378f3a1cda372c79d0dc91da63d287688cd31e9433447498f4a1d2239cc7a50e711b8e3d286e28daf1e9436b47758eea1e023aac7750ea91d1e3ba87468ddb1dd437646e18eea1b8238dc7870e351bae3c386ea8cef1e1c33b47458f2e1d12393c7970e4d1d9e3ca87668caf1e5432b472b8f2a1caa30fc7ab0c3d1e9e3d7861e8f471e9c30f476d8f5a187a3b5c7a90c3d1da63d1861e8a1f1da428747678ece143a352c76d0a1d1a8e3b5850e833b1a8c0ce46a18d42067234fc6a503391a7634f819c8cd31a740ce400d8cd20032332c66500191986330800c8cbf197c006465b8cb6003232bc65700190b9618882e485cf0c44173449589aa125221dc4d7087510f626b843c887f135c21f43c989b20f221e3c4d9078d0e7e19b839e87470cdc1d1439d866e0e721fac33907e913be26984ee89d7134c27544ed89a613b29a1c1d126d10d3e19d834ea67307a499c5319867e4d0a982c1cf26094bb632892ec840b157498c40bb8176081297ec59725f94b3e19992cea5d70c4497552e5866a4b92114c31d0451129626e84a4875b0cf41d643cd89c20f321e5c4e107950f4627083d085630c6c15842b586360ad215bc31b056d0ffe19f83fe85d70c6417542e986320ba2107c1e9041d082e0f4820a849b) (ReplayFast.packedGroup 6 0x536e29c94d08747022c1d143f58a1a0fd233cc1090d1219e223ac5db08e94b3613e81752599536613c8175258b4b1496854d783c21d8a06ec08b0131021e19c80dd010e195aa6ac1610959534e2968371009a0d62a56c52d06e252b2a68c2a5041d533e2979414a99b1a3408354cb8afa03640f087630d4e1caca63c3f30866120aa13c5cd284d3ba601b80311dd152f60b382e8a8bb037c130823d297a4b42283d45d0a0e07bc35386bb0d96531aa2ec23928ba1b3c35681eca9770a1c3504d179a36345c12b825b2975345e690803f0a4e4b4435386bb0d96345c4df82e1298e0a6468e94c985125152a63c239046e14340058218a98b00fc293834aa987149ca60c03f25a152fe32583252972179aa5ec6cb0d4d290e5218d209a1736fc3b64a439a1e125c0d281ad1a4a346c6858185007e149c13080d725a21a9c3658a43052652f411e857b0b6152f61708d16948726fc52182992977515468e4dbb8a4e00fc6dd54b98dfa1e4a352c23d0da61a92a51c64b011b179c3c986fd0651013e3258328801b078c046804f0019290e18c831b062e2d7c5b082f3148519ae33587089d870bec5e64e9f8d6607f224bcd0f092e149c2928e631a9316342d84d3984fe00fc96886af0e0e4b3a24bd3c5092d32d606894a2892f349401f8d491d3e519465a8d391a16347424b8ec31a99125e13f84969d870c6418d858d050a093a24bd2d10afa106c06c8339137e078c18686a70d5e1ab4395868b0eea0fcc1fa92cd020e16b42d7845f0b7e04842f884bb02a606fc31f85eb0f5e1e4402586f1033a195c04784969a933a7c6a48d249d5f0bd42d54d49807e0c6c18c940d04ae525428886b928ca352469c8d4d082e4b44357870706920d742a94e9fa8ca0c6418d8d25007e3b0c35c9495281a15ec12b828303e61abc35687070eea0d1c1ba8e9f1d5e384420b85dd0b593b0e6858d251d8600fc0f9946529721abc383834706ea3a7aa5cc6af0e0e10641a54ec39a4a00fca3283190636095c13f824f0b1a3b0c20c946d83e251b435743a389160e8aa5bc3830a5a01342a4806f07be0d62a56c04d295926fe4df945125e952d618e831704611d0634f8741179152ce2f1854aa96302442ae83bb074152be1cb92aea95b0eec1ac54ab827a041aa54c52d0a91529e33a870b07411cc639883a0a5eb0c7418b92f5046152962c5932e9cdb0d941bb8e6ca947036418c831b28ca09542c68ec2a94302246f0549f80660d24337806ea93b10cc99746c38aba1b0c1024dad9b5a148428f8d8e9b5b39742938daca9370df43c35499852a5254146549781be195aa4ac3190636524e0728254a9230484077948f82360512a46c31b062e1e5c16d8d88a91701340385489807604e4a2142d786360c5c4d782d71c15521e3838346a90b022404c46678cce0d1aa41c6b103e1520639f876ca78b0c6c18b87969baf15741d04dd384ae0b526dec51d04d636f26e5c6630e21371e29093c503e5370e96f81f09b7f1364056819c91a7234c16188d49b7b15fca354d7f8e661aba689c31b063a16024dfcd7f137e00dc68949bf9b8636fc6e58dd30762344c6e3808b137e1abc33d809d02f636f24dfcdc31b7e35fc4df8257063a0c5c96885211bae08c4a2c92f49b770d2c6dd8708a8ff1ac40f74dcb9b860ed46df4dc39b9635fc4df82570a4e00fc96886af0e0e0d1c1af8dc2a8fb022ca3dc6af0cf60272a3cc37927aa4b42a3bc52d06a951d6048855d074551ce045809ca8e30bcc1808bdea8df0e1c2aa546d8e0e0d2aa35c5db084e16b236ec6dd0d2a0512a34c58b0b61519e18d831705b5519618c831b28c703c42cb8254a56b011495a546185c22baaa2fc7a703d95176001800504321afc11e47a78d5e19ec04c46c98d921e9a5b7c2f316dd516e044809c8d5719dc3554a45948e291417a8a54a64f0dc4296804d06b54b0e01d810725864b426ecc3630a5a4c9a6dbc58501be0fca6dac0e7022d35561c4834e937f0c6c4df8db51b6e35545604db59afe0c6c18b8dd9137e36f418d831916be0b846da545987160d3a4dfc31b062e0b544df54538b5a1e146ddc6b125a126fea298317137e36eaa2bc58b263126fe4df8994a8ab0c6c18b82d4a8a735546db831b062e35fc6ecc25b05aa36ea6aac3190636093ca06858d1aaa376413f8d7ea8a30c6c18e943580b60822614c5630ae92f2622f943496d30c442f98768929325245b882f516d1252617c82ff1791250e4a48943184e0f7c4a3494387ce0f6c4a14949929230a41ee8c48a89f00fc3338342a89b51341f183d512a151364b483d918c10fee1fd8448a79316549e4544b8be6182aa24d01f237a09fc84e5447807607b21e2c0ad078951160e9818aa88701c496f92d0a88305ac2fe84a8a813190ca045371839601ac1f19370a87f02bc0588028a7074e0c194543d82a217cc172479583ba1e52a1dc5cb056d50e60ed92b8a86f073c1f184f2a86b04842df843c8dcf1b64373543389822cdaa18c52706911e8617d87a0a85f272c0148241056550b625d84b919215086a1083e107b630aaa15c3e107aa2a22a11c3db14f94c76225846d08e2115c22089e685470b1408f85c1054531d622f846b18f92dee5bd8a1d13d6116c5064b7b96f64c74650446198ea281c23089ee88ab1154a1154298a8e2d4a22ac46f08a9))) (q (q (ReplayFast.packedGroup 6 0x137c26e8cf31daa3b142048a8e99e700342ed8eb9082610e221bc4db09be10dc2408e92886f53bc225843699974ff40a14cc78a5a3902645c4dd191131d60208c6980b601fa547c48b190a115c63d44e989163222273c0e504a512361e0848c891f136c26f835d0909123676e94ef1d763a5c0dc81a709c2123472d8ea9091e3b2c6aa80cf1995123e206848e891b0d041db43c1876e53b426d84df09c20f0421b848d1d963aec754848f09ce39ec21a83bb18c1139e7548ecb08ca113473d84df09c20eec4f9448f9d52137c2708c751cf51236a7684db09c2123475c8ea309ca123c2738c58891f3a8c24784e7877639ca247c4db034e06bc26e84e118d212e40c58a86891b136c26e84e1091610e42048ea51cee0eec63484bd18d910e624584dd165d10de26d84df1d1a3a4c74b8e890812139463e84351cd50f06a7681b909b6137c0d384d109c235540678c8b198e3a3474b8e8919e639ac54780c3091e12346828961129e257427384e9077e0f0421b843925b5341626d84df07da12c44b44c8b8372069c6aa80cf29da13846458ebb1d52332e6818ccb1cf5322e0dc81a71aaa033ca7684db09c22a3c2458ea319f639cc06183bb129e12c44aa4a8f834e06bc645818b151d322e26d84dd1a0a32142608c8a9a0b136c26e8c3f897e130c6534aa382f63582547c4db09ba2a3c509ca9f097a2a8a0fac52103e91d462c680e5050e094a081cc3d07b630fa006cead26763b3c00694ed1d7e040c3a88ed90812160a3a8c10326763b3c0068a131cc253b475f83af1d3239fc21a83bb0ea1160e68284db09be160c6404d0589b6137c34f475189b6137c270875118c1332e06183bb0156253a63ac43507763152509c00d29da3afc509840b2595284e26d84df0902284a50fc0550a660d62509ca1309b6137c0818ecf18ea323a509cecf0206137c22c847119011d4e2c283f28ea311c4632458388b2323a006c00d1cc2160c3a88a0f1d9e1d4c73f810309be138475683bb18ba117c62a4a0f89b6137c1c4847e8ea3003473087510ea70ec474c46618cc619823a8c751141e3ab23a8cd051a96003473085830372069c2708ead019e030c4a745839dc2160c6bc842d143e3b622c1cee10372136c26f81a729de3afc209840d1db23b3c23f83891a963ab40678e7f1a0a030c05583bb075e3a62055c4df09ba13844a883ed12a5003677080ab1b5e3b84291834b0e0a1dd4006857d0b061d442d6827d1c6d1d460818ee1001a15f4291834b0e021cac2c180d9299a0fca374c1cb0c9213bc77685ea8b07040c26d84df0b064cec767869f88e231d2028c0510cad160e770800d0afa347c291834b0e0a1dd4384867d0b5216b42c18d791db2095c34f816f01051a7e1d98d4b28e63a622c1c4dd09c2122c25d8e99075a352c042809c801b347c770852306961c143ba87010d961c240818ccb09be134426e8ebf067e4bf47028a130afe1a34291833304d61d4406b85af0b5a06fc0a98583047a08ec25d849505f6047c3a687530db21ba434f82a3001a4ef268fc4df09ba136c63d84811a3d533622f92caa8db04840e584590c864dcc27740ab885e105c0558d78a61b030c1dd89529ddf069c0d784dd01ea05dc0c3848b082a2a3a68fc4db09ba321476784571911287e21783b51cc1284ea778d78941b53343844a0989b6137454b8c8b096a3242081ca091d32040c73f4a0987662822081ca0d02063afc50983bb1d59284e26e84e113ea0fb44f841039a96137499b84e109be100401083ad1d320cdc73f94ef1af2162c77084031c0a09ac0f380d109b62824267816f14263b3c01a808b02061a1c34486570e0a01349678d051aaa3982509ca1f1426347a50fc44b143e3bbc6bc40aba9de3afa054c0a90156195a777d4ef1d7e284e50684db09be13742408ecf1dde284a50fcee1141a136c76784271427281c22b8a02941f0eec73f4a0994123b6426e930d1db2136c26e8a0f142528669da860694133b6426d84dd1432282450f544d89be1374a74537d807e51b2965d33b1d9d262e4c592cb1426130450c52cb896a12ec50f4a0f896e280a504c4b1141108860568220941b3ab426d84df09c227cc50683db141d376666784f09b5f00fc6d747458e8a1c0a4a2c4db09c2137ca268945187a0f746114d1fa9da3afa667d3510aed1e0e9be86f88ee30d046a5851f29ce4cec6a194f10f0653cc3b885e30bc2347ca7b83492596333c69687090ce63762965c289036a18cc02082d929760adc6a8c05b1aa13766965948a8ee34cec6a194f129e6352ca73851f1bb21dc438394f7069153ce20594ef1a7935461c7807e8f0753c499d8d431a96539c28f8d510846176ca79825729ea1e0ca7bc03f1a2153d626f84dd0af615f469e80e7080d53ce5698d2304f63442a78cd0d1a964cec6a18425007a539c28f83490e121ac46918d1104f25302a77c4df09ba53aaa76c58b266d53ae0738400a9d30cfc97e52cb8e06197438486730e02196429694b729a601342a492cb00dd539e1b18d2c9bb3376469654e58c86183aa71ca9729c312cc54754df8bfa05ac177542b86020bec4e653b78c8a17c49db45838b0617cc11e542589a612f42cf87ab1dda179aa11d42b284629d24c5c98b284a26329f7d3ef0a915376075932ea723067c9c847338d161ccc083845f07e5) (ReplayFast.packedGroup 6 0x120472b47718ee216b4a768e51084a4cec75c47718b5a10646c945ad876a4cec2d694ed0ee23b742138eca8ee310b42108ed48b5b16b421084151d7116b675d840f1d9513a62408ed4889b04ec4f241118a82347c0888582866700c42464111822233b409d84db09be269c4d1844d134104467128d2d1b2e13a419985110a82148408885ad00765364a768e730832103c3b88e408b5b137c26e80d101b2101c73944e98666144c74284e909be13742be857f1ce64bf46fb44e98a82347c6e28e851b2e09fc28e8d391c82331c73b946b0f0a1ac4274450b86ba4aba274c1e10ec6352a199cd9709d237dc2858e0f1a1a34b41998e4109d237dc2858e0f0a4251347398541022200dc2d643338a4200fc96886af0e0e0cca2d6d2d10d5e1a2c2d68771941e39da2d6c0d9081e52aa2abc41b0b5913a66e2805b036a18cc11984e90566083a274cdc526724e746cb8d4b0076099c290821b1b8a34b46f2808925a21a9c35d86cb042e14345c7447d8a5a13a423e85571bee098471245578a5214bc296877119da142c2ab47718a5a1dc46fb84e90a8211f41338d1e8ee334c43b8852d1ab2383c09f85e3140d3566698852d1ab204ec6b28e850bb626aa6b2c58d0a5e14b427482570a5237141528251003653426acc52d1a97150468f4d318a5a160a686c26d1c49331e1c4804318d12e3e14b82a51bee035c11d44e98a5a13a42c1d33b1ced13a62c1852d09d23a142ed8771140d160e3b885828a17371402d94d089d314b427494ed1ce513a63b884db09be13a42858b9108b22e3a285ccc70ee2142c23e852d19da0e143b8844b0a06150401892d10d5e1a2c33880710012041c6798045295d142e698852d0a5e142c29485411b8a4ce402d94d1052e37dc23e80df04761b443458d1f020f00ec08344e98ee234c42968503051211f427480d900763894a6c8d2c998f331c3b885031a1a11f23b8c52d0ee2352c74247718a5a150420684270ee239ca6a5c52d0a8253b4739840f1a3d34c629685578a82155c68fc0ab1a59343601f94788ee353bc6794557a67614b473b8e0f027a178c26d8a1d09be28442268a06887310e405585571a8d10e605584390ee1096e686825b04da37c2686ce0904c237ba21cccf329de02ac1d88d311a7a4cec6a1840908713416025944299f74cec72b47718ee234a2679c0ab1a19199e01f866699ab0db41b18e569917196497245578ee20ed469440ab801a137427080ab02220ecc1d883ad010a155c6458ded1bc60ccc6ef87090cfa3092645cc8b09ba13841d6801900220ec40068d9306661c2433e9485018201ec66a4c8b87620ecc00681b909b6069c0d784e100c6033c645867d0e120ccc72d8e4b018638840c5817b196f23e447983db11f5322e26e84e1075a02141d9948501863aa47158c2582f60272551c4bb09823212547c2ef0ea1254e0258ee689231c2433e9484822300dc006852102221c2424889528223137405584e1075a00840428011076600dc006867d0d6202740fa825702de04445518d7492a7137405584e1075a0084042801107620ecc0068d651cb6254c33d86af03ea287e12b811692a700dc04e817b1c41196e13d81f48baf0eec50f45d1a7e602722d4c6cb0471123e020933d022d0d662c2829904750cce28f8490815702ac1ac83b5001a0ccc2ab848f0a3e364a2abc0391b25123e05583590666123c384867d09b61374267816f013a022c6ce448f86660ed400684911b250cce19983b5001a136c26e8521006e133c0b7848f0e1212447228df51c42022c130809d0d5607d2248c34706c60dd4738448f806e1484a4144378aba378a199c3b5001a5134a5d833303c2148401b848f0d4e1abc38384371c8a399c7288cc71bc60cdc2be855d0ecd10de21b800c891f00dc246c52103e10cce6c98db31b4a36746c283330a3e00e42be8417069607942ae87010ece11f62968d96886f11f41a3848f086d11f61bc834688770744328832925de4d0a21bce571daa3ae420b834a87834fcc1a34359815600346b4808b1ace0ed46b2851f00720d8c1a387010e1635b41dd83a10aba3562055c00d034e06bc1e080ab1aea35a40c3843708fa359c6be8d751aca10a428e803906961c04385808b034e06bc0c3844b06b20e7c1dd8d6c86b313a4214851d00720d2c38287750e02196419b8cb709be134426e848b092235bc19f92fd1ab6079c2bf848d0ba2175c3b3855707321db439f85a9087610f41b1805306b116a626d84df09c2318425a8a8289d314b46b3448d8afe16a43018d6088fb35f46ba8d650852003426d84dd1ae6176c23e8c88886f35f400684db086e35cc2ed841f191611f664784b5152910de21b8d6f091635b423e8d6709ba13841b483bb184911f66b681b9034e137427083891ace334c067930c886f0cec045833709be137497e8d5b0802079c0688d5519a6359c6b6802d0776013432d870d29a502ae1e081b909b6069c26e84e1091a0edca778437151e13a423e8389019e02ac7518e7319f60eec061894f12aa12c44a940ab878212341db8437151e13a423e8cf308263acc0dc81a707123a140678d090776030c0554cf3891a10dc2458a8f191513a6a7784dd09d233cc2458409191133ce26d8ec5083e323c2728ea289d3137476a8eb9082613a2547c48d078210dca77933b09b6)) (q (ReplayFast.packedGroup 6 0x1b6018806c878f0f941e34d598b0a51726a8d4ed29b91b0e19b86c29a97117ca4840c9838e0322650c5c519411a3624b868c984b02246124d43806e53624aac63f12a934f623793709a7309cca444d37838e4f3a698c64f274534b626194029a53115c94847a98a6a146a3a3c7a90e8d113677e844c9a4b00dc0f8450f8076143a68fc0352599345e01c834a9a2b0c546df4d0d896a50b267fc471276133ee0e793a499e712e49af47ab89a61eaa400c527100133b601f8ee887f717141fd4ce785f650f266bc1c3272d33560eb93d8998f07149df486f89964e3a3bdc1e50ef51bfe32886fe900300fc1a347f18fe2331c43782f31001331e17a83010fd91fc642c887d05f61fc265fc36906ea42e265dc51f2935328628c851718b704bc2234c3b83a64fb21d4c3a901720f325c7c51f29812a362e6940a941f14d429b863a8b6b163414285b493ab1304981495588c65092150c5c10541250e4aa894292e70584254496b83ae13ea4abc5f912ad258e4b1837706d648424b1cf5106be3d224abc16107f2132c254495592ae25541ec83e518dd25564ab895507ae25ca4abc3e307c20f544ab495189961012440c1d3016206ea3a9c88112a21ea41b8875292a322043a38f4506d23d2a440c9510f5222043a949518e8e3d0a440c7a9070648323ecd0e106d6433a3a9c75324511ea61bb87a88faf0d8c1ba90c88f530df41b2924a8ea70e0c1b592148e8f1d1c7b083631e9d1d1e1ba835f1ea501b66e1806c8d1b345c6924683a792094a2fac4e1016a06ea2f0c1c9028917563eb87d90a3516b60e181cd03922332272c4d309ae328223ec465097e41aa23bc47708fa2dd407c89d488fb040407d89b288ef261452380ff14d511369538a1d254e114c65043c78ac2029c37d86f90d061c8c3bc83c7018d10e626383a7280213fc0cf81a3095618ac1e744378ca21ea2203c1dd0ca613f21cac1d325fd0d6e0ea92f2822325441ed896a821707140be41058eca1bf497640f784fe09ac6c340a9a67602a4a7680f71a863ae41da854101563b2c77783b11d2503de05494ed01ee04141da8eba820b150408280f5087104162a08111086a137c679839b165903de0888541020a102421a84af09b6137c0d381af01ee2a340c380f5015631f42728d3681ef102421a84db09be03dc25a8c7c820b12bca7684db034e06bc2a08d3d015605dc07a839b030e16b475140f789be137421a840918f502a62a0843912c6147c99d811119aa11342a0839b007a0d24384868d0d620e5421b838f0216513405480d9020a369407b81f2815351341cd851f007a0d2438287470e121a343808111269a02a413c835b264638b21add44d09b618cc50740a98e56196419a847d09be134426e8da31976369421a932306aa0d6c23b8c3b110202a2085c1110a824cec21b838f072a258c1cd8cd50a3e00f41a487050e8e1c24346870102164d343a9810b073604440f082670baa37ea085c0d1080e042a2eaccbf0e56196419a847d09be134426e94ed1bfa10d4991835506b611dc61d80a987e61754054805309ca17d42f0475382224cec21b89630736335428f803d06921c043958d8701ae53b43a94437872a0e6c4b1851f2676044466a84371c02035c9a682671b5110de1ca896307364cec0888cd50a3e513475c8da901b210dc9a64a0fa63a27aa3a9c2671b4a10d43a9410b81b2035c6fe41058216041412b80d101ae101c6fe8da50b1a094413982a51c29101e26f84dd0b16101a1cac44d072a4cec26f84dd0a82283c2c5840700263542507d33b141e3ae406c8963007a0e6c28f933b1a8636a4a6c8e30941f0e6c99d811119aa15041c784db09be316a1cac96307364cec0888cd50a3e00f41a487030cba1c24339870109b6137c2a08395141e2e3c62dcc2f08b230ca5c7c659007a147c99d811119fe52dc7524a0fa67604442a08395073633544f2496392c653b4728496392c6044499d8e57086a0e6c66a84df185e15041c749638a8202ac694477180764b123b1cb1f16620f6c59946d1a9c62a42367c7390f11143e13992d087eb316c64683dd12c50e8e24583f507451136226933b1ba11136088854106da143c3678dc10da20e6c1a7844d19ad1b3e2a086cf0da302ac68a46cf8da2147c287811106da137c1cd83490e0a1dd43678dcf086a30ba2f0c36d020a4c8c2f08153038a0674334876d0eb20efc27846cf89be137436746d1807e3602367c33f25fa53b46dc8dbd1bb5143e287854108960e3a287cd150d9e3724088854101560e6c1da850f1ba91b3e22585410d9e0ebc1c746cf8a823454055839b01ea375426d81a7035e34540c381771b9a16b62728a908a1f136c2708dcd0776139462c44e983c21d8c980877a886f09e4718439b873653b426d84df086e109420c84811d7110de1cd94ed0b5a39442078cfa873713a401d852103c216b4088833508fa137c26e84e10da23704733827f0836394419f92fd08024cdc6fa80d1004214442bd83ad1c8a0e6c6739339052e08ec36784370a1d1b46274803b0a4216b407a811109be137421783632692376c19f92fd08024cdc70380d1003614442bd82670da208ec14b820e873714840f08335009a4b4435386590cae1d9c1cd94d28da3521c36844e98b5a1dc426d84df141e10bc21284e8941f136c26f8e67084e) (ReplayFast.packedGroup 6 0x7243ee4a1da0ca105c8224a0394062fc4a438bf29407305c1f08bfe93d714846fd446188c233fc4f58a0308ce28729a8c64f0651199e2938666975f193c2ba4ba9975e0f6c5d44573a6a215ca0a1c1c902852f165e282c114351af635e92eca9130394089514186ee4502a43c3db17d54dde3269376a9074e44a22447d81f611f2977c1d10ca213cc9779380a8f3193c2b8546b874e0f32a10c64f0ae24dec9c2469f9eba166222bc69f1dfa115c5014cad834206c40674c4b86760e424c6cc2f0392070c4c64a5f98960bd41808a5e98972f941798aa88d3717cc0a8869b0c152fa6a108cad18e20f5c6254a6397d20bd41808a6297d32ab41798be8a8bb23b44a054438b3e118c25e9408a88352e42f4543d92820c0c48e5389a57e509a08dc05503fd03be090811b01dd24c6261938891db23b447782fb12611a5e16584710d2d50b69a5851aa84b0bdc17c8a7291db0bd418088eca8230dd428f8666a81752e4077540384f24182a00c1c9037e23ba9fed1bb0bb646f29f9d1b724ee177493a53efa02e456c1339094a7db074427953e18f021812078c0f108094ebe9d793e1127e0b2c46a53e1858e0b2447253af95a6247416688d0925f48ac92683651ec524b611f93e105d9234e49788d3059a0b14496492f927e2394160892e925724ac17f830111d524ae47f82fd12554a663258647127933fe2308cff08e611ac6195247821a06124e6c62b0c624a624e1c9cd0586270a4fbc9f7275e27aa4fbc3e107ae27da788c4c11e21458e11f94bc9ed7192c1924bcf94da2f3c17d8c1897b30bcc5ec4f5d81ce044a52dc2f514b53d4605a83cc9b8b192c6e24dc98c963722640c03125c207b262dcc5b19020e0c1b48f5099033dac1b5925298b73d74923837124e92f062df85c1178130be0e881c503962612508ca1106f20e147994a11a3b60dec79f49efa406475c1be8f3a93cf11ac22f8c2e88b727944f3845113dd113e227845d08e611a4640444f88b6281c2278a1092c7258c7ae922506ca491a60ec4b5097e30c260dcc1b16f12f46131916294df307453782fb17a12dee8ca901704d6456a22ac45516f5299697e8c5a93ff0bc417e82ff14c9276e4ed81bf14d9115e22b89fea7c306a41594cff99fe323c2348c4aa7b3008408953bd858a4ef29e7c2cd279d4e5e9cb868ea79f11ac9b853bf867e510445c5301824216fc23582cb260117aea4785eaa77b18fc0df846b01f6167c9af53b1944e03ec56547a38be21e8a9d7c3db13c515a62b48631067e4b3499281e9056d4e961fc8598a747070c180878f29724c329cbc1530cd14e3e288856c832b06fc0ca8324a6e303ec0e4830109861e3c0cac6f70df61a4434c8194a6bf047c2e08ee89bdf0b1c569412d85660ac4096820c8d2f190c07c84c10d2d1a766f7869ca29b130c8a64955839625529a6c23f05d94d260f481eb05611a5e0df84ef0eba1d6c3488697032b06540a2534396d217cc17d93398f32182299bc5350a9d4c8e29a854ca63f159c28d531d848a0bb2986c63f0b3e179a981c4cd26f118de31c86372546044a980c0ff0b4a3ba297ec33f08814b360f5833f0b2e146a862c27d21d917b68678365218917a62f686130bd14b2e17a85f30b3e1822962c5a50b422cda742c4471d0a1102629cc53187216945c352bba4ea48941b19246a53312b40d4844889db072c08f84eca52317c40a9914d8c121a6e34d817c9b9f04846e74f538b4e2b4a7a4c5a10b3e2b2a788d3e128953ace3c687810b423aca777c1310f493bb68dd91a706c6466a73fce7f0bcd3ba6a4785e689db4dcc2764ee1847e4b5a76cd15306fa44f2767c131056d049e093843c9d7f3b3c75f8a529d9f03e407d8b929d7f03fc5494eb98396071c4894eb38c0e18642f34ead86be4312751c643097a13ba74fc23f05253a661f6843c9d271f5c8704e8d89820c0404f4e6b87b6072c7354e8988f62a32742c12b08091f5e3eb90bc8543047c1504e7f8f021e2a73bc64d09d536e698f8db89ce70df41b890b89ce314b46e34bff87ae2ffa735c64d199e13ca08dc11b029139860b5816308093946018833306e201349704e4b8292046c2f34e4582620ad2720ce9f0d4d38de49483d91719388620b914c9c2b06842234e0f86de492a702c1c306021e3a6fec74b0de937ee01b8191290937de01b809b03231aac0f8417f82a605fca08414b807607c20a3c14b0322051a0cac19502f937d613f8de49bdf1b641504de5885e36ea6f1cb8d12520f745cd4ddf8c96373a6edc915121637561ed8912983727741658c1a9ba326a458482c115c9116e22d846713fd373e0e493ae9b7f36fc5108c9308ca32b260bcc0107aa305a337c66f00e937362e092bb1a6d37260e48dc5864a370ea5c85ea9b83048408f8bc09b7f36fc50d8463140936fe238846b191936f62e089549b733dac94c8f489b5f3d547b783631e99118667f84609b4718fc2d085e69b3b004400c807e9b0b170408f92da8e27016c02c82b68d6b19240e5847109e507f635a81fc8d6f1adc38992e49af30d84864443f887e35e478483611e1535e61b7837b217110fe78890c106ca43321a8c351087d1bfe0728250813f4d0c97786fe8137027c001809a8f1300cc037866f0f0d1b5e36b87889adb074c0c24d69a7de0d1a6b2c109001602723c4c7890bcd)))) (q (q (q (ReplayFast.packedGroup 6 0x13546a743ef8afe09a411c439d89aa135c2be83ee86ab0da471f414baa22044a017c703005e052c76f402f873a39942858d7b06aa341c01787031c721c543398555070e3b4c741813b291538e61aa8d070e06136426b954486ab0e74732835528b23b7a1aac70306aa1c9432c8e389b63136426b947686ab0e74732870309b2134c1f480c106aa3b7c1c5808086ab1c0c0a5c4d90a1635ec26b8db11d0614b41aa87150d6214840a54e3989b2135caa7439d8a1635ec381803d09aa134c1ce8edb08560d143828755098a05e471c439d873a1c0438584d909aa0eccaa58e9c9a9f022c1cf439d8a1635ec381803d09b2135426b83470a0a140c1d98e9d073a1c6438683551d051c0e38195431cc91c0e3818d0706d63a0a381d4591dbe0da474143f189aa135c06c83f08a171c0c73280450a163c2474e954d0e4a136426983e92a923b7c3818e6528b2341c0618d4eaa933c2474e84d909aa135caa48d4f01160e7c38c870d2a9f51dc741554d89b21354385954b873e022c6a755498e063994022850aaa8f0ceca1655459d060d5e02683569e131c0c1d88e648e0736c43818f091a0d1c0eaa180411b62136426988010e021c0c32c872707d2030403d84d909ae01241ab8e82aa870d7c7414f098cce0e0c1bb83811dbe399495a8ed280db00c40f886af0ce2012c03883e500d908ee2c2823a9ce700b4037469d875e3d422d4c29903da141c353850d0b5103561f383df1715034e06a80d301ae1a726e6c4731b99314e05a862507a117b66298e730bd9314e7898f0906c63c2a61bcc531ea62e042d08c36a8a71494a294847aa86228446585a5108d550e7a9889f0b42210a7a9c59f1ea555062c9858f0c7554fe2e2863b0b26112285fc413217d439e20b90e69feb10a42178ff4aa7b16242c3863aa8170734325940b065154ee2f884b70c094c46086810f26d5386605693109c2f386470b81ba8d7b193c0e883e10d7954e60e682c127be34daa9bc56107be15d29c1c1cd270554d60d883d0a7074e0c0635533824216fc32583290dee1a4439e878d0bc22f2420d85e6a827071ca094613a6d24d4203ac613065101ce32681cf07ce13ca000c075000201caa97c10f0319547ea8f8b10a58b4b14a9746c992921b22a98d2af076d54be5698b350b4e2d4aa96c54715a154ae0f48228aa53062c0ae83ac9c6f38dca94891f07ae2482a94c3e507be2dfa71bce3717094f069e082b6aa4f13344b55525885641b25e6c2f905fe2f32a91c1cd064d1b265fb82f117a90f1e0e6864f078e0c9a2bbc6470aed088e26c83150aca1b2411155218a221532943d287247d01f603e805707a1547e59a85471665370e2a38b448d8f370c19443c5834606ac6b69247021e50fa110c221078a1c8c36340a981520032a8ec2f51455546e5768a2f05e62bf25e5ca6917960bec6024bcf945a2c3417d8aea95570bd45554a5f94be2f3aa8ccb41169a12ec51c5517897e538a776c42f27a90de68cd837923752ffe7768bff23460d7c8d54d29896234a2a00c1c728010a8616282a0aa2b00c40f94e458b9a39121fdc12b07f5532e20d94ca8d4b079c352473381b21cca645c7012246322c87955138c9213ba248c491068d310601b8c40aa23004c00d807eaa1f22a445883ed1139543620c93d4a497492c906836d2451492e1bc83612495542e00a801d00fd5426901837523ad541e8eb8ba7216154161b0837906e6492aa81d0dd1fae453c4f592748a6b14d42b655018f5a4d9c212840b20d118de0208636a9ff0d7c1ba91e4a973016ca684fc78c5618c422481a909511286250816c96af322c3804b5588363f1a520cb5516ae0bcc5205287a50e10648384ff19fe252e47fc4ff1882e10bc7f854fd807a00fc7f754fb83b64bfa984c15302a22bca73bc64d261239daa7cc53b04154dee9bd9350a6b719349ad8574a9ef2bf458d82cd13392ebe5d79350889b11344d08b3508e22cc2a7ad427090151e62908371009a4b82508cb0f162e0f6c58c49ef942227ba9bdd37b28f153ce5d79384a9e32d3c58482cd135127b64fb89eca4ab0df41b29254975f4dec5d74dd78122375aa73c40f08424a12a55c427083e10348325087802a52aa841c2e11ab141f6843907d082e420a7b3c42908223d9aa71c4b1146d4f56a618527007e4f52a69d4d305b543c629190f0a0434064814841720412e9ea618ba71001537614a94890519536614a94d3854a0a4aa68c53b0419533629d8227041953062978dc6a38753042178419238553068d2841b23393beea608ef51df6105c78054c1a98210bc20c8f66a9833d3420d8f46a973106487454b78afa16ba7f6d0bf1fda106c86354af87da03ec82c54ab804a07ac08982929bb319346ec4efd96363bf4588549ba84e0b6aa48d19b1e520df48dd514188da11bc4d54f1fa08e0ddc77f4ed99db23c5c78f83751e353b6676c83832281523ea478f3f1e660dd479b548fa91e0e0c1be91d2a91f476c1bb91f4a90f012c970c03125c24b42337c787006619baa2fc03d085e4b1aa20c44901e3165c0784c418112517a617c5271bf5276e2908d3888b7105c6dd444f889e116a4c6c98d13b51e0e3278783270d305e1628ba297ff3bb41ba8369232d2fc6162935e93b730bc4ed49e78c96510419445778a8e15da22dc45b13ce30dc2298c408fbb) (ReplayFast.packedGroup 6 0xf441a1858b0e490d0e3188e84805f0cf495780150a35000e001834308ea00bc1fe800308ea188c2628343098e000a262ce1509f50ff60018637068500be26384f8800722f401784750686000c1fe888509ae134c1e583cd0c6206c422388c087fb131445e847509ae134c1fe44c5917a0d0c23a84d709a60cfc34e4003917a0d0c23a8003098a0cec26b84d30d3b31f41fc88991401131626b84d308ea22f400183fd8e4a31f2001c4c508ea000c01783fd0d3a0e2c4b743fd88ea0d0c45e83a707960f3431881b1017202f422388bd067613141a184d709a6229498f83fd069a00a234ec02f08ea0d0c45e83a709ae134c3a189cd12d2103434e8cf892d322f423a84d709a633f434ec69d01861c944b449cd9a7610346a0496f9d9a103475e416582ca00a245ec4d309b22c92442c8850846107c2068e590932393a442ce55082e10a475b84991d91131623a84d909a61314613896f069e22141b3838119d5221673a836b19f913161a1847509a6131419f88bd07f227344428a01a63e0f440d8942c939b13141a188bd07f20cfc23a896f255e0e9c00a931f079525be4b78e5506be39d24b7c36706e638fa45ec34309ae134c61e83a709ae134c4b744c586860e9c26b84d3117a0d0c001802f139a12b40d583cf18fa4c8c26249cd8c560f2a45ec4750e4b110c22081b10c620f4238ac2c51b9917ae95c81a108850c969eb83248687135426b871508ea1c44001802f0a02136426a83430342068c0eb84470c620f4462b8bfd18d627d454280fb08d617aa1a1d2b90c461894223953506851c362b383d08687136426a834318ad131675e841708361c9223ac4d3098a11d4386472787960f3431886c783621122262c4c50e4e1b1c1e583cd0c5606ac25646c78e4e13141e587270d8e11d401784d709a622f4460cca30b3e139245ec33f07f24c7c45e859f118125be7a8896907ca327a3aac3cb079a18ac9fc4743894a129c31593fe8e4f1b1c23a802f09b2134c639859f18e11c660b593a88d8f11d426a84d30d8e3212388c4d30e1b13545a046c788ea13642698c59098a0f2c26284750d8e134c44c889b139a0fe498f46c788ea135c2698c7c88eb11d401784d509ae1b1c38841dd83ba4bca363c4750c6f00bc21c84d909ae1c3223ac003005e11ec36384750aaa1c9a23ac475005e131436384c707960d0a23ac02f000611ec36384d50c4a4e34991872709ee131c23a83430e3232a450b8aa107ca03ec4b78d77016a18dc0674719805e13542cf8b468687136426a83428d8f1b1c26a84c7165d17e62fc851a8d8f000c26c87950d8e1c6421c8c5c8e33000c2258795098a1b1c9c5861d09b2064c21c8bf913e22f5c1668dc505ea317a381c5250826180c13d94b6898b136426b8703098a0e9c632802f18ce167c62a45eb859a17aa381c70308f6155438c47038e0613141d384d909a631c238cc703098a0e9c1d98003005e13642698c7109b211ec3938c5c8e0713141d384d909a62c9426283a70766112c26c847b163e1e54001802f09b2167c38c8c05185a0b3438185eb06d61d5238cc4d913f9131638c84c508f615543a145eb8c3a064c0cd86170bd51d562168e788d8f112c30e84d50326185c6448a0118120b34363474387661c64262879508f6112c001802f09aa1c9c6448a01186230241668e9d0e051cbe73e835f1cbd131626a84d3190a13542698ca5098a00ba396c0b507a11c9e76b8429085a1c9672f8d770e3b0114957471989ae135438ac02f0e23326c63d84d509ae167c64e470d98aa31942cf8c668e0718740c9819b0c2e4af232dc631089113162cf8ca688eb30c4623859f18890e9699183d0804b00540128112873f00449ec439d8a6e171428d434398d6167c6364003873a0d0c1cf802f06ea000c01783750cb50e7e6938e430a161c643868e3f06d236c21a1c39d005e147426a84d307660e941cf837506861c0438286590eaa36c473c8d2b098a05ec711439f805e0e741d283b31a4e396471f84d509a60da46d887110eaa0e7c26243a587660e941aa83b3074a1c5469343a58a3a0dd42148d4500720d1c6838700873f05ec70f439d88ea0ed41d8839d1a823a4428587190e1a1c9c1cf8cfd069e0d74741439d873a1c9432c870b074a142c39643a59aaa135c38e8cf0873b0e746aa802f0e0610b41d287190e1a1cb41cf8cd1008a4abc1ae8e648e5b355426b8ccd264e34aa1d2cd5507491c0e6a2839f1a010e760178d550e060e74396872f0e4e1c6c1d2c3a5073e142c67847039aaa1c0c66683831a5636c4387871b07491c0e6aa84d70e06142c678839f0e4a196438ed3271cd11c0e6aa871d0e321d54393839f19f234046aa84d509a613140b7817719a201147ae439f89b2134c1c1839e88eb0ed41d8837f005e11d420f8d451d2a142c38c870d0e0511d61bf802f08ea1d0c32c870b1b620e942858e68874b0e94697439f81860fa2001c51d0e2e136426a8d19068e000c1cf87191a561c346d84d198e021c2c1d2c3a51a311c5e01c850b0e2e0d1a32dcd2f0a3a00e41a387090d62366c32d8e268e2b38fc6d887150d62364470f8ed3806e1d5a1d2c4d909aa02442ae83a49d3b0dac73e4e839b6239d2732cdb119d538e600d811288eb135c26984749af7177ca294d4f802201ea683c6590e0736c473c450b89b2)) (q (ReplayFast.packedGroup 6 0xc6418683170a1a15642ad823d0472002c09180d701b60a7c10a821d15d601b44cc81c9283101b618b831915d6363c66289bf061a2bdc327861f0eda1de40ce8575039201b22d5c2f5058616aa2f2c3191455142601a81750139140e18c831b28c6093414394951c9a398c2bd840d1af513962bf8e62801b00346d544e183ca022432b434b8032353a006c34b1cb600341d88e9687370f9c592400d8a12340c1a58e5b1cf6137c270839b0a4a148476e800d29da35541c58ea91d763b2c1dd8367086a308a1cdcd4701161424681834b1cb639ec19a803703c207c4357867b0bca139433280550a060e6ca2c800c8bcb022c73d8d7501564ad4a77838b1d963aec21a809901822514754450389ca350c71a434b8a12340c6a380370a4e07c435787070696136c2818edd29da3aec20c840b01563b2c1c684868a0710bc20b85031ae914266a385e51dba14946f685091bf5185e9fa87868bcb17940268e7a8bcb351c31681af1bda0224a768ebb0672179427280df1aea2a3c70145e5806e078432f8677013214260618ea88a0753bc75d44e581b2035c701944d1d75134632282c90f1e1bdc75986f483fb02240eec1dd0a0a140c0fe821683bb07c40cd86a70a121aec10b419b9c8207c20cbc4c1038a50220c9c16103ae13240c44169896e1e720a4c74b0e7500be9cb814480071364001802f09aa2c8a001c1690896196c01780030b36187426c81930336185c26b84c70f2a052423d8c5517f631944f982cd0d2a3ba454180f503ae05840c441498cb6131c3ca802f0006166c30e84d90326066c30b869b0292274c6018bf9032e29a434a80fb05720b2c1628b7317464b5c77082871796357a0cbc65b098e134400141498cb6131c00184d10cb6131c3ca802f0006166c30e861b09b2065c0c9819b0c2e13940ee8c5d151605244fd41dd8cb605a4263844b005e000c2cd861d09b2064c0cd861703ba26241668e4b0706279a0eec65b02d21e54225802f0006166c30e84d90326066c30b85e513e2317c166830103b917962cd861d0c3613640cb81930336185c0a489fd0602130c719414982921792272cc21185a139453a46d387ca2a2234dc48302d1179662f8c79180a0b3434a41698cb6140401780030b36186c26c84d5032e064c30b816917fa17946368c57099a2a140a489f48bcb136401784d50cb614045fe80030b36186c0c9861712d627d45428c6b0bca31b2272cc2b279e278a0b4c65b0d3a140401780030c3613640cb81930c2e135c272869b17f605a4541469d899225aa0b4cc6718aa166c0b4469b8006161c2c585890cb611140d484c7095105a60a489f282cb05a40b2469581f611ac7744661a55e01140c6465b805e22f231bc47509011796166830114323daa017c02f09cb16c4001435583b613ea046c08d059a0b0c4e4408d93b20b145d2402f805e1794329835509ca02321fec609276a3daa046c4d709aa326c6098a0b07fa135c26a808d08d631ea046c0030b3618740c98617011917961aa80030b1600bc312862309aa135c269847519310d56017862506a9139601780030b16189431184758d8e0f42017c4d3005e2cc401784d508722cba1fec4d509ae304c1668a0a86b30b0c9d1402f87fa4e341fe802f08ea0ff421c800306b216e41fe802f09aa135c64e84e51826282c9de8bbf0a330b4c19744e5a79e282a23ac4d509ae10e454c43fd805e000c1fe847489a316c4262c5890b1625ca23ac4d709a6135464c83a728d21d0a1fec02f09ae134c65184d519320d64001859b0c3a186c0c98617095e16c4302857b0b161e7c3cc878d0dc611d454d83a7076a1c645f082fb0f421a6c6738c9f07fa109420c85e51d1615142a3871688eb162426a84d309ae21bc64c43af8bfa0bb21acc02f09ca00bc26a84d70872326a1a1c1a509fd05261808148805f0d0c388802f0346000c27f8359075e51a43934359805e068c95c847b068602d41ac8475098a0d7c0408cea898b0204672447586ee0dac71f435989aa2c521a1c34306ab0e9c1e543438c6200bc0d8844928d2000a017d46b005d084628c85b083bb392c1c18dc88293130c9fd8930805f0f341a184d509a618dc0a4870d005e0d0c22584d504220d5462289e906b20ae416681dd17dd0d6626a8c450006166c30e81930336185c262435587a24c8c397837506a90846243834282930d0c26a84d3079a18dc26986170336064c26a861d000611d42c5858d0af6134426b8149116622d450b865b2a7a0c7418d8319137e33246608cbd06b22d745e18be303f2037c1fb80fd0422198232dc4d509a63294001858b0cb64c8c65481a109fe0ebc6e1872e8293134c30b819b0326135430e800308ea162c225859b09a2052424383592a7a196c9919427034213fc34a8ee9142a151c1d7872e8d2b26941628ae086b3162c2c6857b09aa135c18b831b137e33246608cb901be0fdca64873519861b4c4e283588293134c30b819b0326135430e800308ea16342258487029213544d2414989aa03ec0a482b9059a0b1496b8ba506b6295a0a4c0030b36187426a81930336185c2f387910d2a0524a098063271a53ec47b463788f62d0223ac58d0896166c62189e9188a11d4262cee901f64e3453c447585720b1496b8baa87fb135426b8e431c9e349c06f83f72562142a1a1c00328d6) (ReplayFast.packedGroup 6 0x204a527c4b328d920ee2b185611122271441d453386760cf419f921d082e498208dc5330235291619d833f26ce48e450bd06d08324a02505c857284e22b2500c33d1ea127fe22595009107073c1f3935a8fb716a428647cd8fb61c643e6485b867a0cfc42d8719110527a64289427114d1eee3dd94270f851ece0cf92f28d6b1ad43d946d98db20a8a4f3c9e7117e193446249e78c8e192445d49e3839e4dda4ecc22b101d1fae3f594270fed274e2b093768ff71fec26184c111351fee3fa84bd0ff5273608085a72299263e8fe92070822476a264c4c9131d2726265898e938b15ac19e80bf079d26ee93f9235082e4a2a4c7c161280d2626238889e92e70cfc08f8121128925be19d833d076d25a68c6848b2311251642594271129230613d908e917b17c4679863f0b3e1d2499c418982b604340c448b58b3e11ac9af46cf8b7e0b345e486cf0bcd0a1e180828691670a1c4ff8b6e914b0bd4a214885a37a438c13691f690df21bc13d850c90df21bc7fc82651fcd21be131827d21251e86a8b95188f3f18ec24f85ae8f0f1e1c239846d13751e1e5c1847113691e160b380948eff0f6c5874767a44a49dc217905a8eaf0bd4a25474b87aa2e6a3a1c2cb15891a5e18186968e77149ca27473784ea09b4902473396161cbe57c872585ea2d4a38bcacf08c62b2a37cc4630df11c4675f898f020226f2386c28905b91c0e93b905b24b24374274914e8c0318047f946f9934211c459a46df94de1b7c530830117cd1b7e1798aaa8d372c9c1ee8b488d2b162c202468d969e0b2c5684689a7ce1a24815842320711a26212842723b902de18e80b7012606ea33bd049083e4112332c039068d196e6a4828a881f103c39946578a0a0d1a278c1c5096a13c22f2c5cd1d9d16beaa084048933162c24c84048b5309a413d827f20211436286826704f245b2286d03904c2405222dc25725890c26179938682ff12ec0bf41b7a7124b5a08cce2f034a06b408c8d71030a06dc0ba8d3e836f06dc51381191ae209e46d34287948a27fca128a588233369c22d8005050e116c0028119063206dc18d940d1bfe098431781a5035a12bc2db858b1d6a12a41d88d3f03163a3c0bd848b149d04660db845b000a01140d281ad0a1a3ad407381190612062a286ced1063206dc18d940d1bfe098422d80050b520a1e1da8ec6836f095c0db8dff28ca3ad41848ec71c5e14346b882871b4e3b442d4c7030a4a51fc3c2450d9b4e06dc6ff94651d6a0c2476384151c5e05e406c82570076042434486ad288d06de6d381b70613116c1da8004836f0c240db80371a7d0c2676381a51c5e37ac17081ad1ae206240bc85e4836f3b1c0d2862709fa38bc6f582e104ae26fc0d98319036e06b42d48e1705123b442bf87570a4a180c3568be50eea1bb42d784bf0611116e32b8da708b637fc01f85271c5e34fc32d8deb04c24b4435386cb0d76022417082191ab208142868eb51d1e08f42c5849901a2101232dcec71b4e116c6ff8261007e149c96886af0cf630946f546579b4e3b4469f8e2f1bd6149c01f87570d5e1c1c32b8ec70d4e1aec22d8dff05c208141d98e8e8caf10a468b445b86320c6c32b8ed108b6095c13f940d1ae1116ea328eb50cae116c7684657a8ca3ad41a084970a4e0c642cd87511ae232d420c8d431c5d18b637c87792a6d08d611a915a8c3f137c9e5461d87be53ca30dc2250419185605a8cad0c291806300842d084243b2300d0ef084e43aa2d5c1a905d910c627784310e6e1d6a2b9c5c7056a0adc12182dc85cf0bcc9c3815105cd156e2fd931c8ab3012c28f837d293d141e36f877e8a070f9c2b9930489e70b4c72242398afe0b8411c44e588de13ca1ffc5630c9a01cc1f38cce8783126c1ff4321a3864082186cf4915a90b5e0789426859f0a0c16e429f828e07249ef423b81be08ea0f7c52103dd0a760e495328537476c8e98369239d08de3468d0e842f0eb41db421581e2515c14640db86ea036a0fdc5270a42468a0fcc5b103c714442a741738a3e43c2091c35f2199025e01c83c1012d036e1e0809a810f14542a7406d84820aba005d3d10309001670e8de105ae095c6c789bf03c60c6418d800505c237cca3184971c9a528401b83390016398c3a88d6301b207b4353865700aa38f2005c00505c237cc24b8d8f006e0c6c18c94631c9a0b5c12b89bf0a4a1d5c2be86a70d5e1ab4359868b0eea1b8468f8d63050652540728e0b0a22140c729800b00da177472e8551071a338c71e8533282901b675782ce8017363c00282e11be6125c18d831928c6393401b87570d5e1a2c68f8d6305ae095c1418e0b137e1ab43ba86a70d7615f429283392942078c2d5800b0ece07ec10b400b863a0c5c1098ab2800b519c18d8319000a37cca318e4d0672363c24b803729420b5c12b89bf03c633141868e0b03da1a9c35786ad0d7619ec37682150432087c10e855b001607e414e829b0cca021c06882550b1a398c0368173033a1db41908601060d01b61848097060a18040e692da80170c6418d8ad6800b0b5c12b8d8f137e0014a338e0b053207bc2828506800b0b5c12b8d8f137e1a9c36580050016382a002c2990b52001411b400b8d4e002c282806c80171b2c35d82d704ae4c8410c8a4300160a24272823c80db0ae435386cb0d760b5c12b8cc5137e))) (q (q (ReplayFast.packedGroup 6 0x7c41580270676005c19e833f077e486c910859f0826106c43886b5207a1c6445c83ed115a044c299c33f284e215c02784cd11861f944f481cb106e0b149b943bf8a2e16c419e833f0ed614cc93284110d6a132c28b85b1067e0cf4299926508221ad43b584cd0a2e16c419e8533067e4994208841924863a6c0279269000620ac19e833f0902509c39386d90c7e1d6444a88af077e22323acc82b0c7e1d643e5884f039654ec97d87aa8eb320ac31f8003003e170423687d30f9a0efe1df87a32a7511b62e0846c8db3013c46187e510ae19240e58bf08a671dac28b85b11056013c19e833f0b3e168c2148533082e1ad492084cd0eb20d7c46186650fca12043808433284e27a432c88570eba4b9436c476b804e005c19e833f0ed6105c217811320a51dae28b85b1004e005c19e833f24ca106408990568eb30cf419f84171fa51ad619d833d067e487c931841724d513ae32484ea8cd30cec19e833f2432105c92b45eba45649c420c88b68bcf170416185e68acb476420b91fa89a7044c9a7401f803e2724269401f803e134e3fd87e8803f007c4b7446d858a255200fc4af1056215431f85f30622013c52b801f0f72226c42584d30ed601cc4ec8887106a15943b6876109de072c4d0401f895e132c00f8a571056215431f8311009e0cfc2f584d30fbe276440788330b76170423684491062056408e889f039613bc3ac866910a6029411786b4906712bc41984d30b3e18fc2f983110ed21e6430248338fbe276419e833f0e4e20e444788328fbf17cc0e888a48ed70bd4161809e8bd721544158a570be60c44457885109aa22ec44a863f009e17ac3b5878d261a0b143ef4169824e05240b44073809e271450088350f822274039856325cd295e19f9427003f013c240801e90ab1fec4018855148b230c4e4c4cd12dd21563fd880310aa20ac3ff88a106220cf42698649139222e425889e90eb21da42af8a450796224a522c561119127263fd89c9100527a63d581cb0fc9215619e833f0bde17dca6a88b88ff720bc0b7833d067e215425787fb0976130c44b9407094a25160cf862109fd21564a287d5128a1ee4415863f0be6054418881bf12e6215441a88ab110e224450080a50f812246027833d067e4ab444d84390e4e0f2c448855f25b522ae26c84ac90ab25cc0df882b138a2764443885509b21bec0ce822d1155251617d882b02de145c2d880270676005c19f859f022647fa3dfc72711251c5632385470e291eee0e493508f7320ac19f87b8824f0fb409347b98b7e17044a246b58bee1354188882b067a0cfc3e08d290f861eec2e087b90ed21d6435a83db0e4e1efa3dcc5610ac61efc4e287b8907315842b2883888db0cfc2df85c108d923161dd88c493cf0cec19f9223085e49c24c4d061082e40fa465c41706be4182462c33b209e105c81d48bf867a0cfc82990590776413245bc11320c1041608293ec91470f6c4e947b5837e071c3da47ff867e16fc3ff47d1867a0cfc3b48b690be21f422f0c1210bc1227e28b8513067e16fc2e085d5284e1f2a44ac33f0b7e17044f4489189ae13544514855859a38123e6c33d067e1f32147c2d3047e0a3a424c2fb26c520ee19f8849284e22223ddc33f0f7520de19f8121023e282a3ffc5c114151fae0cf82ee89fb0cfc2df85c10fd512b62b28d0a88db228ca13884e88c74f843ad404f809e2984231804f88960cfc23684430342013c97e862309fa1f7c25688be8c3b158430e446d88da225235fc5850d7d118e2328462816b02d41e747458e8a0d123f1c64527051f861bf9214861f0c3c18a89d9106d1f46457871910d117ae2b08563111a271441b44f1838a29a2027c04f08db29bc44f404f912a013c2368a450ffd11b623684ad14ae1f7a256c46b131111b645f8a590fc5013e22592fd0c620cf419f844303620f3c0d48629095a215418985bb095e17ac23687d113ce013c45f88b71122232c462883b09a617c41ed876d0ec213c2027c1bf067a0f3c1898471058a22bc44688bb118613540a985610be236143b480ad0de6013c41b47d186761f7c3e987d1038a0e3c2a087e114d30f6c2b08dd89313262444d48ab814e1f02231c4630fc511b6236846f08e622fa236c7df08da1f8a44ac8950a2e144c53488aa8fff13343ff4a6f88be11443ea4a6988d6175244fc89f08a61f8a530c9890fa92966232898894af118c3ea4a4588964bf43118a45099a1f22522c46b271a1fd22f5c44b25fa188c19f85ea911f158c447404f809e276242ac33f284e1f2c42a846b109505f60e1815302f90866045855d043122ce3728ce6908706bc31d48178512045a409c6b302351afe06f82e1047a1afc102467582be0ba232bd2bb06be0dd4929408f84da530a028c08f00a10e86293937c803f0e841ae8813003e005c03f45b784f609e48364287850e22ca1d0c3a10cae0cec33a91d710021c2435888170a2e16da40bc027002e4814a6b8117206519d61d086570a2e009c00b8675108616dc08b8a448ceb09ec13c8517004e005c2db811720d9195e40b8257174e0e86866833d21ae43741dd881714ae03047c680390116026433a867d0e161c2432b83a094af4d04409481790264d0419d833d243a48445008817077648920fec03703f9204e19d8963102516ae11f82b1055e18a42d548139896) (ReplayFast.packedGroup 6 0x28cc5808e8d166d05169c88184824f01ac9c141258c9e54e2082c651020901ce2e18126809f0684979402f8e16375a013c64309dd007e26a80fb005d005e00f804f10060a3c40d80730a2e16c4013833b002e1f9408980fb131222fa027c125148a007e40d801f061e013c26182c306620c3c027881b098627243fc404f86620c3c40d882b0b3e01cc28b85b1009e0512198c82b0a2e16c4039881b0b3e12dc93d882b0a2e16c4039881b0b3e0c3c013833b002e0cfc26685ea861f206c415859f0c7e049414784d900e6145c2d8801f067a0cfc434830f112a1c64457953b249a1e643e883c324bd0b0e19e833f0e3213243f74145828a0b0c23d92768587206c03985170b62007c42d924d004e0cec00b833f24f648ac93884cd0832044c4654125824a138c52b4125803e202c027882b00e6206c41784bd09d61d743c687610c920a3c26c833d067e1c6409283130b824c3416189d910721db42f8881e824b0cfc19e8719009e20ac039881b105e12f4275875b0f020494324953b109d0496415864909c60a3c26c881b00e6007c027833b067a0cfc2cf85a50b46167442388710ffe1c6445c84b109d61d743b0873d0cd20e6409288570626049c4568331082e124c90683c30ed90cc619f833d003e21c438c881b00e6145c2d8882b24de279c29984ce824b0cfc19e88710e3222e40278331284e08fc45683ed248a10f48bb8353024a1a92147c28f103601cc28b85b1003e20ac027833b067a0cfc1de922b24e249dc20883bf0c7e125442e888d0e3213ac445875b0f0254ea24ac33d067e1c9c24043bf867a0cfc43888930e321c9c45c83ed11590ef6147881b00e6007c415833d067e167c438889311861c6450083cb11721f1c464855f0962073c9ad428f903620ac19e833f028a1c9c36c81d7099a0ef20a2c81b00e6007c4158027002e0cf419f81450b3e21c445687e50e32272445c8113295e200a0a2c81b00e6145c2d880270676005c19f922b24e21064208898924f613340894073803e20ac19e833f000605143dc885f11421c6431f88970be20a3c44d8073077e221a039c9c500e60c5441a43bf87b62272147c1451142000c19e89c90fea0a3c43f83bf110e3d4444e83e50f810efe001828f10fe0f5c44e428f867e0cf400f885f0e32225c0a984bb0be220ac31f87b9009e0cec3ea8973037e0a3c44383bf106a276418082cd1b8a4f4c6ef43bf862a12b2147c1bf12e60cf44e283cd106a028418a8890828b145c2d8882b077e1ad40a284d3095e1d5424a84190e82131c27e83bb0db20a3c323863f11910a3e40f8027002e044c28b85b1003e20ac289833d07da22b443088890fee17547a893cf277a1ed4407884d25220a3c181884489fb1064013801709f91d0635a849508321d542698145077e145c2d8801f004e005c19e833f099e1c64434876b10ba0eec27ec113209d12563aa84d3028a0efc28b85b1003e0cf419f924f07761e8c41587410eaa145c2d8833f249e0efc1dd814509a61b6419f8027002e044c834882b0c7e493c1dd8ec1095e007c26387590be213f424a87490f3254ea3acc7f901f61f3227ec63f00060cf40a985f10fe61f2427e87f707962f242af94808e831d5428b85b1067e493c1df83bb028a007c415833d10e2200c38c88b902a61d023aac1451056167c401833f067a007c43887191172054c35a842f082e009c00b8741022622fa3a0c80300060cf436c8893115a27147a883cd107a1f1c050831503821f9441b874089a7051435a85170b62009c19d8017067e1d543ac841109a51d660138017067e4a14215811320d11d560138017067e10a420b842f022641921dec01f265221720a2c96f0d6a20ac25784cd077a167c20b842f11861f943ff804f067e072c41b87ab0eba1a4439e8145087a0b1450543bd899a0efc28b85b11056013c19e833f077a4a0492783bb090210cc39387bc877b132c26683bf0a2e16c441583bd0eb20fb43aa43bd899a12bc1dd8e81077a22bc1ed88b0877b0ef4001849307da1da43ff88c30c924b9c4f4476980060cfc31f953b0f321da42e0889507b622a4a1388528d6b1ad44b784cb12de1ad41df882b06760cfc3df859f1172133446187c3241e0eec4498a010f8e0f9c46447c38b3e12bc20d83ed0a6622b23dfc5170b620cec19f92330d6a25bc19e932b0eb20fb4266875590561d543dec8931076223423687d28eab0cf419f8a010e4e1f0c3aa88a68eb30cf419f888b099a280439388af0f8a1d561f3950e8d6b0efc28b85b110560cec19e833f0d6a1d543ac87bd0b3e200c9df84b9245e484c1f683bb0f7e22b23dec33b067e48f4919848b0ff2130c9df47598a2e16c400f882b067621c4432859f096e48f23aac5170b62007c415833b067a0cfc38c875510e221742cf932a8d6b145c2d8882b004e0cec00b833f0d6a48cc2cf880302261f9407d90408d6b145c2d8801f06760cf419f86b526561d643d1c4cf0e322174434876b94021ef41f3886c8eb30cec28b85b10d6a0cf4995801f1056009c00b84c70db21dac1f687f902261d643e6476b8676145c0138513002e1fdc08985d50eb303ec82446d9867a0cfc21987271076224c3f993bd0fa51ad61df85170b62007c4158027002e0cf419f859f083621c438c88b907da22b43938893022623121dfc5170b62)) (q (ReplayFast.packedGroup 6 0x1ede967803d14191ed626d84df08991ece09d813d19b91be637c8c588f631ec43da87b314111ed626d84dd06761ed425884b715511ed626e84db0676284a3d9c7b109b613743d994e115211ece26d84dd15451ec625781a7035e062a3d6c95f097a25c23d4cec504fe369207bc0f71afa354c1348d5a81ef03dc70382671b651e8e52d8a66881350ac4c182f51309013e1698409125a0acc310804e8df30f741ef8c8c8d0b1a1437c8b3508ca26aa342c9a7169611ac59843f381b210641f94443a9be0952095c6850256110a3cec45f1b9d1dae25d876a8bf3047c09085f88ef3194c9c645fd899605840c3416b82d617f49a6418783a6061a135d0b704d6422a3b6c0bd00511dae0a993071bfa3812367c3df1ba91a162208a8d0b8a094228ac5150a7201840144577838e01ac34285768d6f01146da45f98d6e046a0a4c46b07da1b3a039c14900e5005e00b85f8873b005c1ce4165802e0592005c01700151da600b93d0878b005c1e2475b802e4c423acc01727591d5e00b931e8eab005c61d474f802e1ea23a6c017287d1d2600b942e8e83005c992473d802e4fa2391c017139504be00b812e8053005c014451b802e146a21ec3011c0a4ed421e47198d565212373c7d91e251b661ba86648d87179416d46b58952085a352c039068919a60d688428a2712041cb41c5838a144a275c64509d50cfe20f833e8c3b010440b4287863e0a1a272c1cb09c908e613282388783164c1e041738a4e05ca308c5210a1d01b6094806c8c1f000c6b5460d80063922305c00319ed17ae0018eaa8bc3000c75345d58006384a2e1c0031b4116a60018d348b4b000c74345a380063a822cec0031d6114ae0018e6e804b005c10d802526d5144e3218f10892706fc49843c98ac239aa187c64525950b9e65f87d68577162c6a841e583ca1b0a064c3e3019108d621394e682b7056c9234211800637a20efc0031bf107463bc8c2880a70bc415d8234803b000c7144015803a0c3c108802503be0b9c406882d1012167432285f3104a158c00a8cd7038634c424986f30dea508400186e316d21e0429586070a3a014a00ac82d0422203400a8821079207449dc44938976144a109c71b1bad014e19b85f319ce4eec303857f0aba1a8ca3a401d80a6084c173801583b6007401180150fce335498184cd09fa18944b580cf00fe0e24396821685cf08441734213861e084c249859d905a0bd4404453188ca10ea249c2110fe200940f5887d10b221e42f982f90c86124c42082e710f6158c43a851710ee4e843a6874f0e921a443bc87990aea18141ed859b10e60a4c146839501ea0ae403187cf08ca051a28bc16109965112173c025043608c2109c21305cd124e012821b095e12cc43b816102150b9e108880c842720b410880530c8a0b9c37a878104260f26012821b0fce208428b81d304610b9e19393810fb9084e3228053061e182c1088025043617c42f988630fda0584265810ba88a08c2029c30f00a605444044053842220b402986fb19ae2032029c211061e05bc3f8882d00a6203434c81eb19ae1bd43c0821310ce130408580f529ca166c149883f0b52124c84542138a261304261889880a720b4108830f02de1fc401287b1101a202441286450386335c2f981510ac60b9c28986fb0de61bd410984bb0e461b143718781103a339c21c881509b202b468a83c91c3250843038b6900a61474298451399ae1bd43c086450ead0c3e41681eb05d2057c1088513061d14ce06782308a27203418087e6861f08440f582e902be0bac2f7830f101a20743f381c309764ee2108c22f0421134e0ea93cc8423084441080250f6e209441681cf0ac60f9c26988090a261f9c0ea935b0a2f12bc25993cd1039144e2f982fb13a9134e1f3802503d619d49858cc70fcd084641688250c821edc2698653271a1f9c0e08795098e206440e85f102a62734108880689a7194c2698807271a0842269c1eb05f20c0c40486750fcd08461089086810f17942404025900a009411687b6804b0094402822b10190096012880509a619444128087270218b440a4087810e0bd44164087900a021c404402590422014116802489931794241402583d6009431081e9100a189411481ab05da194c27e87f1099113f6266929e899307ac012862103d22014312822903560bb4329863d0fce206441684c30992203426193870dea1e0441492cb1011021e0f582e905d606ac315952a804b20149c6802503d607a410880870f2a13fc0d081a327820b6c14887e7103220b46968806810f021c28984fd076a0e4a264c7f110f61ff446384c910d5144e28a8551002a4abc27e8753102114360d8822889fb007400a807a89df073430e44eb85ea548a269c0bf0ad654aa0a4c1490f3905a62e18168899317cc0e193b8895b4824859826922d5124e07a826b0925125615086e719cd124e0f5850d216d0c3e0b5830e88b3192c9c1443d8c1e184430644098c52188c3d982ec878711642f043bf989a29ec25d8c42877b14bc290854a875f2e441f3892287334d9c3d689ff142d0d4e4b1839906a60dcc1b08f4e87330d4c7a183671e890d4e1b7838106f6483219fc423081a48ba19ec41f083a1024919433b897230fa198cfb523e605dc818430f83d60eba161c2c305fe0bf454b42c3972a0c04525428f9662) (ReplayFast.packedGroup 6 0x219612b8ba68e6341dc86685d721ad1ba623886e88baf157404883bb0e62175a431c06102c9048e091836706e642e2430cd792179217e546844c90bb2bf40828b1690b726544cd82c91355173e29b85ce90b310244c844db8b1e136c14948578b2a0a3240ac387076d1fc640a87f104ea418236ec5cb05650a8e08f86dd0545215627f848490a748ac9c9903e8d2f1a5c4a348518b960ada3dbc42f0f6d213e57a85f316991926324863f195d111e31a81b3088d048e09190c085cf0b9c7498ead219d1c4675f87111409213602f820886b317041ac484b8b96096a095c18f025510ae215842f21dd211e21587b4908b1ed4217934e908717ec28d461f8c3e21062e4851a8d2f247c478894d11ae1a5c4a5483f8bfe096a3d6c7ad096212cc4b3483d929e0f6c4b04017802e4e9241dc419085e3f7a41ccf771efe105c7bd4837906e10ac21691a4906f468421791ca906b10a48124833991e325c2608a9490632ab425e8aa6905f10942138421247920b679491bb06e2469a2e5c5cb0b8e146a415c01702ca12aa412c46b01fe051a406c80d104a3cd41af8f32904b0dac1bb91ce9037206c412920b0bbe480a412c5dd0bc64812410c37523090d8e4128fb485370a6ca7f91f506c6477a40ec81d1e7e208479b481d903a47941b591f4903b208440e4825a3e6479c81883a323dd20861b483831e69207e8c98f230706462a40ec37123bd206e8ca91930bb6463a40cc4292415205e0fb89bf09b6146a1d7c3af172520563f88fee9023534c16e4133826606ea407d19504fe405a3f3c7e723ed20368ef8f3706ca474a405d0ad077642aa404c51f1ad1201e9c7874e900b3ecc7d883bb1f69200e13b90b68fff015c1e647fd8ffa1ffc468810111991ffe07d80ff11d51ff646d892301f223d23fdcb6529091fe600b83ac8f0f1e1c56947f7812606ea3fac095005118be1f0862e894b005c25247f3806a1a2c33d8d648fe309cc13b90e28fdf51ec0f647ed98060b045dc454d8a6e1532317c3d5176d064631784aa81bb00dc0c8803701b91fa65f583df17e519e606c8175006a19e404d47e784fe40c23f2c27f24091f7e1eb83d5195d1f661eb8a868e971f643ef83d70e951f7e3ec8b8d07c22e2a0f2c5250afa0792251c4a30cd11f769369179229e47c435f92588d0f005c25543a381b205dc01a83a30d0e04223edc165075602523eccb8516fe0f6c5c147d7898212cc53c416782ce058e0b180288fab12a41d647d3a4964aea237c46f07c604123e8c74d019d1f3ea6f80f08f9b3d0406191f684d71f6c1358fea80fb1cb403e477f8f9a1f3c4848b170e5a1dfa3e7c3e107ae244c3968b248f9b2c645a4891507aa1cb459347cb873a29923e4c313023e332a027c23f009d1f1e012822880bf017c02e81ba8f8b0f6c47043f38afa0fca26ec03309b91f0e01081168f7b01042c147b58f6a1ef4834842920811ef6208841320911ed650e906e8f6711ac9d341978be60bec0cb47b184fe3bb23d3c1bb0ed2160a3cfd5210b61003600693e2816f003405b473d801a1e7a2d7c00d0b5d1cee00693da8d7300349ee4683801a54fa31dc00d0d0518ce00695408b1f0034a9e4583801a4ada291c00d1101137e0068a0e89b700349e440eb801a03aa21fc00d0e7910d600693e4881b00349714349801a4cd2192c00d2545096e006863a837700340dd41b583860bcc1929364815314442c7939d056d003600687b504b500360da800d01520d7c1b98582815302a45d3800c836b1ed499d8ea4801b1ec400683b5036908f664f83d718c106e63d381f4805f00bc35341b5a6761ed472b41af8b0a08f20d3c0311b8d04fe0188d0481ef05d4513403d81ae00f2055c3910aa902a63da80ab015204fc2da933b1c0102ae09f82570f62003407b80ab1b66381c71d82791afa039499d8ed527d634240d383b51ccd069e205837b0e7502ae26d84df0156069c2408e30834f02ac09f8df11b1a09fc6b080e504ae4fac07b840d015606e426f81a719c238946918e2b019e10d4061895c815709ec13e80ab01ee09ec0d78d93082e04fc6c380a904b60d243808659087e3604a6d800f03690d262918d9706c2344401c8348887f09ec13e825b01ee06bc6a981b5089601046cb843f0f79096e26d84df090236a20dac27b04fa354c09f8d8701ca287a0d7c27b04fa354c09f8d8701ca095ca0d40f781ee3694762827b1c5903de1f594ed29de03da054c0a9037206d426d84df034e06bc99d844d1c2d04fe0548257027e098c1308d8b015608cc0da863305b24d5c15b40ab8156344209fd33b0f6a38c2054c0a90d721f1c054d33b0f8602a415c8633036a04fc15a853926920acc2c6851a827f1f0c05494ed09be096c3e2930f0f6635cc6b78d6719a610d409f89a28f671f0c054825b0f8a4c3c15c94ed09be09cc6d48da51b2e1ecc21a89a28f8b355c1398d808f870ae43e182b90c6606d40fb82b504b61f143e3c27504da38ea3e2c25b0d7336cc1388d8c84b70ae435c825b1b0e09646c643a38e161cac1d147c38f861f146ae826d1ac11f1613982791c111f0e6c58d5304de36323e0c4350f7a372c6db47bf933a0b1c57e4345896628da01ec03d02124c5c1a247bd886a4b923d4c43516ad1376061861681ef137426f80f729d21ea46b747b98a8e28f23d1c7a314fd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x320a11dd16504764752591d12f18823eba570cae11f9205e47bb4a7194c629c2570c17b02ea411201ecf8721163fac854803d21652b760f4865509b6146a560d22b243244f4274903e9557437c82e925b22a213a493d4aa7990612cc63d4aa58aaa1e5c5ff485d962e2c6458783db10b92a8ea1c844c918b10346e883db14b9211e58089f7020a2cc2422cad315820b144ca43dd85ae12021b3c97b195e0f7463b425ba62a096a074c0e906cd1f56a3187d489d7255427547b5908a1ed421688468faf2b1c165899c807b05dc01e44a389462312076c0ed01d21f5c1274aa195a654b45634a9b857a2b9a4f2c9e5170203e453b4a97a71e163a548ca9311ea0f9c5484a9592062b441f38ace94372c7c48683df166527de5988b3307ce24324f6c9ed13ee27e41ea8a1a951f284c9ce4921a456199c87140d59bc6035449083db124d2a2e4918b8907be2e4a544d09d0fe2466c8de8de5203d238e0e9911690b72e245c883db17251d0e42d874311b30b346f747438e862c2a278ca2715922b442788ace8f8b238c3e288d8929f3fbc871945f2179221e1f3894e8af315e44434a69807e29a21f9d037216a482c8fe91db29ae35fc1f94a17942e2c22425c31b10951fd63b487f4950b47cc7ec817520b92a0e742844c94f73f2c0ba904694f33d74a134a6fa446104c9154197963a2bb458b8197145d29b66ce8c690eb129a601b803b1eed1fce0ba87f294c310449404a5d933e2b741608afe94b7266417a89ac94b3074c334c6690309295e5778b0105ea2cda527cb01166e0c045194a458a4237da3ecd42314f61f64552442b8cee2e9c7fa842b1ff1290e52e8a9705ea29aa50fd235174e43aa3dcc7b9147522066508880943b2a2447d83dd1549125656f8b371466125457746cf94762d445a481c515ed1a6e9128ba721b90e6e6ed839b0d3503be0df80ee8737376c367839a94331d5c1e8449f8c5218ac29f44918072124224dc49f09360eda50bc5471615284e26384f5140b4c541a4479d974e3fc2275c4eb0ade324c31f8c9489d71e7414e890d163e2c04577862d09d51e765028c93181a1e7463f4a0f80264cf2506d205206610b49004a0b90be0b6a300c601174e19da389d3550e251b063bd86c128e91c4e1a5804100f61d64167871289bb0ddc26e479d859a1e720a4c64b0291014619a8050916b18fc45a400b802a002a45ec1c9117920961af85d68bcf0b2c41240cf8c96179a057c0af019d09162fd82448c93191c3244617807e50c21a4c1f70691007e0df801e806700cc30b48ab862a22aa45ac2c5116922f6228953281a70c4c06947f9897222f206dc51f01b51d5600a87548e934d243a446b587661fe435a4a09a2164454a2f8ffc940f455c928911924e6175c9334a0184860a2a4ffd2d704064b32417c27904f640a233bc9ff105e19da4ffd235247210b482149e9a27e487488792110bae4892398d0850e6243723f8c7f12891279e8cd901f085e46f2430c86121b927163898222931326244e282ff060229424ecc27b04ca4242163cb07159e0b1c4d349d585664d2439146dd8dba07a41574847882a211c91949cd859a28b24e5cb3516020b344d049c9960e2d2c16689a68f7f1efc56349c596ee0c0c53649899552306417e8b9c930730441818a6a87fb18fc1fe4759a6921d624b9c2cb181d25be16482c7140d2086410919286cf03b40dd4245848a0baa1b0c36723360d848d34963802a1d324aeca2f163a0c0457e495592ba25524a5c40d129525765e7830105e62bea4aaca3f2a3a28b2125c24b05d5252e5a689a716622c1c9b88a38928f32445ed82f5181524c63228a190f1d18ce31984a4925b04bc22248e185e62f5246dc61d1ad921169a7884526c21ed2465ca4916e20c045c34287850e2f3a464cf69246a0df494448c7825e0182462c0eb0b5d06ce0d984489187121c08c461f8c3e096a0e2c2fb038922fe0e484d185fe134245dd08d21b6434c84086bf215d19e67c590db0cf23fba45cc58b052522de8588dbb23ad19a60b086688f6706fc3d940a981e202a420248b1821a043c01446698cd2057c2ff48af83a6033a456cf3b24060e0c8f848679e0e2e9c79940db8072036a191c64b06450dbe1b7886707020dac8f0436f9e6e47c41b791de837300dc0dc414b8082052a1b3c37306ce465a1a4c9bf069122a602295308497091412582d4914f0dc478748a5963a2c5c2608a2e9143076c067489f802a062c0c680410ed122760b284a6832306b40c843a3a06648048b491f91f7247a48588267082a0e8a44dd433146522660d480950e45225e40e910c912b0a4c449c403073122468c38f23212a51e48c94237846e290a447c1b70901088e18d8723005206ec07682b6815b02b4111488d8526445c12a488b987230cc2608a769113301c60589a11822293c6044187a722061a206c9a7160e0b045714133881a04ca3f0c4bf097a28fa14ecb53135a2c3459b8b3f059a0a723e9c58f0b61195e3e987e10cae48441b492368fc354141b387e0910f1a0c440d34b0a3521fe1b992d490fb146c43dc5c90a7d21e626782168faf0c640dd43bf877e1f5c60e8a7e90ef524443ac87507060ddc8d148759e4a0dd479748738e460b6a438c99f16520b3457f486d8a2216c2435c3831e1521a61b4836b1e25219e79a83671e75) (ReplayFast.packedGroup 6 0x2b7a53ccb11133a11ac58d4a7194e211a423389aa94e329c44d04a77a77a2c6a538c47316691cde39b92d894b342845d3919e87932eec5de83c91761290e656879713d3172c15a49d7827225fa4e2c915119e244c4858eb913a502fe2b580bf0451260e4678917059a241a40bc203102d05b600c816d00bd003e0078e388e8b172c15844798e8a11e24a8c27b231525264a489ab057e265a4a4c2cb15351c5e38b8ad292631d5c05a48db80be4e6a15ec2bd158d222e2b193768faf1f5c58d42bd933a0af456d47378e6e42c413890ec901f203c84a485d81d2094a3a7c75707951c3651f8a3912fe11b451446ef8fe61bbc18246c996960f9c48b46b58676538a300cb6d05ea2e7224eca7117a60bec60f43f3a2c6058c17440a9826202a4a1342c38586260c5ba43bf8e1a2fdc1818a668753022c8a3403d807a0c6c16d42bb937e2e9c6cf8d831b2a175c6cc407da83e085a01ec03d069e0b7403e828505b600f415d8257010208b404085550b6214449ce85e50906113c1aa865707661cc215dc07d007a02042aa82db05ba095c2438461057608b406595110b62195454b857328d63d440d486570766236c1d442bb845a1ad203ec2dd05b600f404080cd01963674a8582b9057601041418c75138a1794311863100fa15540a58483089e4bc442e834f0cad0aee16e829305ba0b6c01e82b905520a9c1a78081019603340dd82431d3e1554a888d9d07e60aec1aa952702da12741cc865716210aee23080810aaa032ca888d9d2a16195412b80c12a061b240b68601076e0efc1d382bb06e51806257849d28d61802364c51b14b206344a88567095e0e6432b86c887e7120c2198081019603340dd8257018254446ce888b031a0fca250c74f14863b0c60843f38aaa0edc25087b512aa0fcc58887b906620dd459190a89117121c27a84c7090e020406580cd037654446ce938d02d921ce58e8afd05ea2bb2386c2ff05fa29fa35ecb1d060228ba300c3990d921af430083728d9330cc61a8bed14f2308235ec399051d187626d888c86e754241b992968c030dcc1bf8a7b0fb10aeea8182bb14050efe300888b143d0ea61df8a1e85ab25243648b8685771f6418087df18ee1af4639422387da1daa08acbed18720c0453b403d85aa0ea400a82dd050a0b6c08a8079019608b401e943906aa1ad431183b311320ada01ec115045a032c066807700f20b6c16e82d5002a088c1d48e890c3a0a1438680c106ba0e2415d82570b622a5c12284f512aa24cc437803c8753045406580cd00ee01e416d82d5002a088c1168655152e16c2111c72d0c6253341d482228d6b21b49ce411585aa045400a834b141e08c416e828505b613ac1c7804300f621cc012805b278113ae2a79357266e1434a1d411587120b5411882dd050a1c3416d835d126211ec50794a504ae08c4a0f834b002a04542d885110ae609140d481a10d6a06144aa87af11762e9c8e94115941e529408a844b04ae08c403182270b621f4c12284f5031a2554499803d1b76474c27591da92674cc45d391d9205610548ea493185ba0a1438682db09021794113820315b90b5616a82dc8fcf09eca0147138fce42ba1c5c59f12610b5616d82d507162a3408a87128e9f51c4521467992ee0bd449944599fe23fb21c5cb8d03c60e341c582d504620b6c00a835d0a9e1d3c29c8b6f045202840d581a3030a0b6c1188b6f0526100c11f8893283e086c12b82b900c62eac27d83b30e6227a44eb8b5d158242bc22c867897570ae4505828e974b100c1494b8d85aa1c4c16d4b8b8e8208a25b7ca0f06960054020935505061c8c01293c08e2708c400a85cb0e260a4ca6c82430e8214fc28d4b41a286488488885d7242d27a63d78a430dbe27a41ef8b41179527a647689668e6327a45d3873096cb1e747f64b5d9582436c871857d129d2b065d38ac096af489c5d390de86cf0d9c5ab897707be31ca5abc3db07ce256a443c947110e0fd259fd33f001b01040c18181001929e61ed843693bf108420f90608f0b1e1401449d793ae277c228845f1341277e4ef8453181d275e60a89d708d6301a520c46b1345209683e8ff1217a42e42eb90ba85ab01e403b8015019a032c16a800b064a00a43aa87690766025211cc6a70d9608e23b1cba721b6105c87142d5802a01e403b80cd01960b6c16e8b3f00520b54098942714f21e94078829285ab01e403b80150196033416e8b3f00520b6c0898293054e06ec049823f29b2095c060835d05aa0e244aa87af10de42ba16ac07900ee005406580cd05ba2cfc01482db02260a4c15381bb0126536412b835d0ec60b541aa83b50f5e40c48fb91d30f6242ba3d7c825174e473c8e891030bae44ba3b1c2dd05b601e406580cd167e044c149823f29b20ae403186df05aa4ae41aa863d0c4a0ed41148895071e29045ee8a43134215042b181bf26f61ebc60342d5819601e403b8015019a0b7459f802905b6044c14982a70376024c1e6823f05aa1d8a412d0ab20f642a483a882521592d061808bd88e3f3fdc838900d1efa1c7c82a4a0da4de454492d86bf22f51d8e4aa844d23e228343b142d5802a0ecc2678165012a06ec0148723167e0b5230ec07900160c9430e488787b6221a59fc32501d20a4a437cba7164509ae437826a964f45cc916921d0d7e44fa592cc9125f2)) (q (ReplayFast.packedGroup 6 0x95c169939d08724e34280844b08f60f3405088c1000628cc5148a35146e01cc51540038f5e000c984830b176e06fc07d87c915d20bec56b430b966e0bec57741f5a1ca421486b86bf211d03be01e80a90a0202a401e86930f2a11ec1c6844b045e125428c848f052e283c1ae822b065a0c7c03182b9271a131c1d9840101de2a3c15282df04d62b4c5658b550f3a2d9441c81f50d4e1ab436586ed04760c1418381750b3e4122077c31f01de0c2c5b28aca81df1c4c0778fff104a116c3338b4081df268459a845b14662cb459b863f01dd125601e80a90a0200f4196822f062e1a4c054844b071a11ec3ca82d9167e0a4c21a82570f2a08aca1a822f141e0d7418f8317271a131c1d984950ffe095416f830b16ca225450d8fef0dde3e2a185ca69174e1fcc449888d03da214c5aa8fff0d5a1ebc5a094c10dda05d42cf830a8fff4e3c26d4495852610d41198257286a00543ff874f00f6091401588f916ca268424a8b3491f32e9c3f9889310a62d547ff8bb71682530407d859f147d230645d8ba723a622e689e917124321afc91146ef82ea1bba44ac7af215d1fce5348ba703da1abc44688930fe61ebc8e94893a07e3fec803903d0bae40ea446cfc31f263f047cc85d71f890276a2d809d011644c2425cfeb0cce40aa3f3c0391f151f3e8768ba724711eae4ec90ef04c2460a132c7ab0f9e099446047cfa302098487647aba40a45a413490b08c6b287447c83df150d02a6054803c81db18a431886350c3d031e0768250815302a41ae93448153031c054873185a600f2054c03d045e031c2478a0f04560cb405485b9151a11343988a950d351cc6389811d13ed02a600a84810152509ca6f83f909364afc28d884b0a761792349d3450079031e01e80c726891726209922c886b1f3ca31411d912609aa063c03d062e0cac11780c7023a172421a82d9267e095c0b0838f0a9e078c29b8a830d35172608e80c7065a08bc18b86930a9e14dc26f82d904ae283c2e48441089a4374912905b2a1a49b2349c0c7071d0476063832d045e0cac18b811d086a4cfc0af8161071e153c98a84de8c3b42cc7f581771f0d0476063822b286a0cb4117832b062e0b64507838f0a9e078c99b853709be172408e85b111190476115822f062e04722e4c49b0fcd0476220844d04ae1cc408e85b11129047622695070a822a441d98ae10fa62c9450f8ba70c0643b2063c22b045e0cac18b8063002a0ae4225838d05b2283c1a582570f56047407a843f267e0a24141815f030205845ab80c70b9244f491591d322e20b843018afa8b932e9c21490e2818f26845b68147038e1a4c34080c7014a2ae22e2c5c90b8a146a08ec22f141e0b64240832d06560c5c08e818502c206a43f384490c6217142d8861c823b0b641178a0f090204743f394df28c651a414947e781e222e4202411d8572018c11582d904ae1f9c1968317023a0a4c5f084cf0f422d5a3f3c9a10fce047c56f47e79342253c59a411d85b20a14117834b141e08aca1a832d062e018c15c811d0886144426d8bdd0ad904765ad82570a2215ec2c884db0fce11242b6811d0e4e0ecc5ab87b51316253e6278b308f570b64240838d089608ac196832b062e1eac5049469129e06340c285b1076606ac1e68a96929f0c5c1158be1045e2f5c4a74be18b622a5c2c78bdd8e4e0ecc7e34bd784ae16c4267931b12664cc43678ba70d922b8438647ab845e0d2c507844b06560c5c00a82b9087e4cfc0b080f5045e018c4fb8bdb0f5626a41f388ce8f573ae40a38bd70d221b241f3875d0f5a1eaa5edcb4b1226269c5718b4d17b3071c45a4bd7828e072c348875d1d4632cc65584b12a25282616c8293045e0d2c507822b286a0cb41958a09111a110c5adc0150a3621e42b3887a94130a4c11583170a22136c2cb856d0e4e253c1d987b4929f08bc4fb47e7929e28245348ba7298248a2389c7e70e252c965ad8b2512ce32441ff8c948fcf1f9c871827d1fdd2dce5d38f4a936f2b4c4db82cd16e52d56943923120ce105c823483b9b5e495490b8371247d0c3622d830d15a520e641c883b16aa3f325eac4c31471243e48b891911d2243c48687f91221255e4ab851a84bf2f5413b825f20212f5681c825d22d92f3e57e8b1b15b62c74517835916212f2e89e8e2122a92f267cc80c31e2d26264c483e3119518ee072863a978723d44af84bb12cd2efe7c78ba71f992eee59a890d1602502c5964bb986be3bda5dbc9ad132e26644d281691345296e997832088c7190c23180269277246448382f5120924ae1af8f5490af215c4a4447f9c8a11fa33cc679127523be48988e912320714482427b84f64692465c92b287a23ba1dfc3bf1195218e0d481ab10c520de48388e90602246241ac837203220d4814472fa5de296c166872e971b06c444c4b6f947a0b145144b6d8f5a25825aece4509012c8e132827d201d2b768cd8ba721392b0684c9079213a41cc2eb909a953746845d390a2868b13041a24a7fa12a2e9c8c24a63835206ac03049cf94b6266a22fcb2d1342117c59a4949851a524c14a48459292211235ad2730d6a12821f6c3ed23dd21668cf8667214111c68c286672129102652f840908e21272204c40910b2278417989ce893b298c24e416d803605b253dc90915fa2c3c2778b188e2b243459a8b330e2a) (ReplayFast.packedGroup 6 0x5c0eb818b253e000c00a81d705ba0b6c08787690726120c2f282010a65042e16e82db021e042c15b437ba62608c2015c017000600541bd802b26ae4cdc3ca82dd05b60a0c12080470f8e08c40ed87d087f353ec05f823087e7523c58843ef84660ae416d823f16022cdc5278a33166a2bbc4598322805700ac00183930ea62c421bdc0170f2a000c00a837b07de0b6a1bdc01705f600ac250802b00060dea1e1cf87018642ba1bdd48f07262c4219fcf651e423cf478e86bf1eb100ae00b879500550cf6a148b5080fb2b6c58e8a2f14ee2672015c017000600ac19e807d0822047608e833e80fb1f2411f807c867b0cf420886ee867b0a0c3e48241047e090c3da932f08f615544aa948f145e267407d884a805700ac16e4307970e130c524407d80fa2554183407d92aa1012015c02b067a047403e8306867b0cfc202807d851e2552015c017000600ac1bd807c847742fc863407d8526003c1cf8257002a0b6c23a829700fa08ec17dc2eb128a0ba211dc33d12aa263c17d83330d4e1abc3658707197608ea1bdc2db29be00ac12b80170006005414b837b284e120c1e183efa6ae4cdc2e582b7036232b405543c386ba0cf44aa898f05f633b419986a70d5e1b2c3838521068e08ea1bdc29300060f0ca6f82570006005423d85e507f2155428d8203046203043a9837b07de0fcc85b8ba723b90fce214851d1f5e42a46fd912e87df20648ed437b8f46130c4708bf680570b6c1bd8293001e0e7c12b8015052e01f420e84750aca255416f83f30056172429092d10b261a9c36583ef22ea105c8be45c9a1de439c8614593a3063564942447583c64d5c2e582b7042e06c450c407d81ce4c6420085110bca01f4106437b86f611d420e4565a51e48ec20b928288eb537c4aa441d8aca48221bdc29304ae005c001837b0787120c99981e307250deea6f800308f615543a9895521662e9c8ec433d9ece3d1c2098f4c86170f4c1184281979a30441788bde84732e4452584c11729047619e811d0852172208ec33d14c248e200bc017023902ae1148230802f005c055828104720a0c0c6830a8677226c598430b84ae0b6c11f84a110be22da11cc2810472005c055829317560434087929f254203d400a82b905b62a3459889a106160584a22940f04620adc10084748617222455392ed26d20f0a140c239002e0a04141867708521074a924281852602ac00b823905b62a342268281097a0a72140c0ab002e08e414083070fc20cea183c307083a107c8ee4307a40a10a48eb410b802a081c1018769021508e605582dd060e005c05580030572095c1858239031a0a0c33a894714161b5211cc003002e0c1c12b830b015608e4250823f05b50c2e9008f3d216647641bd93d4860f005c19f828f080a02ac15c830708220c2c2c986d508ca26c44e082f51365164e3008b76860f164c0c68017067e0a3c20280ab04ae0a0c18386ec8dab455c21d946122fd0c1e15c82db0daa455c945843b22fe0c1c170859f17a51bb62c980ab0502063236aca8d254d0c1e7f0915721d64a2c21d917f1da60b8435686ed060d164e00b833f051e1014055895484730b6c14b8a8d089a3f848ab90eb251645fc11c8ed2851f537c078828e867f26ec19f923d08164a12202d2012412108c8ec438b871612fc25e8a54871729442618b9c851f0bac17485931cc1005e147844b0156000c15c8017031a0a041c5843b020a12c425e8b47076e520c1d3839a87170634140844b13362c340e584bd071619d457585f308c6167c585438b859e0632140c2b9134e2d345a48b0703921eec37b86d5050219d457a884f05ea0e2c5a5428181ea0ae41198283159e169c17f8280810f05842534017851e02ac0018017010e12b4243408785ba101404382da8677297ca6f833b155212dc54f4405802a0a0c3e482430482011c3da82a7080a1d3403084758fb600a200bc0ab0006005411882dd08ea1f3c2e582a529b2080c240839f0a36507c00b88788f9f02ac16d4475802a0b6c24081310bca15cc14182410e82011c3e343dd81863eba147c44b0156000c15c828f2906211a08ec2dd0157000c08e82d308ea0f743e4829301ea0f7412b822f01561a145ed870d1192287a386c4b1097a12fc5a38b5309a61c323d5c44d164a22dc3e78603143d11d608e82d304ae0cb400182b907ba1f24149848706ba1204225822f062e005430f87f30a82078c2a7933709be17bc3d5847508924a843c58b570ec629ba3c5c97506ce19242cf8bbf0bd21e2c3c086070c0a05ec25e86348fe70e4c243461f8c5218c430f47c9850610d43da44a384162134a7c853d035206ac25184488f57126c98c479d96b2259464983ff191d1bbe04187b4892b1794a138411892a03c21eec22b045e104208ec22b045e000c1ee811d0b171a14077411d85b20cb419583170822162c99b8a8d089a04741328083265218ea2c5c68508b63db48769239251a0df4333441193421a1420843dd8006120416c848707ba1794256d35707250f76240942707ba1256a6f92be882327dc5988ab916663ae4445430b8f5612b217dc0a9215103be54a8ad1159e240c557856313c502a6214841121d10286a8d8a7a80e7246417d8904800703bc0548063007a1a4c18b832b065a08ac1ae85b509fe12bc2d883b30b72144498d858b152e))) (q (q (ReplayFast.packedGroup 6 0x28e451f938b0689163e22c800e8ab3038c17445158c9e06d2281c3cd079602f4a6844c9a66653ac2888686892b0b0c143828f0f69119e4fe88e713c213bc51143f398ae257c60484ef190d0fa616d8015048a08fc17580170a350f767a68383247d0dee6288c4d07b630b2153c90916320f9c58b41a187c60f8448a41978dbe297c1f3843b28b903ce32486430c9a32ca05cc0b90ed901ce3ab887a805f073c4e9401786f60b6a001c0170b36000c2da802f072216e4a34886d0b62095c144854f263601cc28084611b7203cc1d9818d032d01ce2d8931b10da153c2dc828904ae51a42da807306a60e4400a83f3076603cc23092b9089e06840b940f3aa0e07d45d38b2680e71954a93807313de36e403ec4a108ce1272039c25707220b6c964844f12aa541a023ca711b7100be00b85b5000616e4a34886d0b62095c144854f2636140c023822f065a08ac16984df0416121c1dc84e30f2a4e341d9807d291e17b476c802f117201cc1f28b4f16662d444d48ae5277a28ea017c2a7005e530a03ec0f300fa0f72079c3e9099222ea023c503002e000c2da85b928d221b4144854f0b624c6c28a825725ea163c243938d0ea6011c00a83f309ee03cc11882272a36125228ac65509ea063412b83f312aa523a1f9c18d12aa24cc1f940f3995a4e4407987d08a07000c00b886d0a9e0e4a264c073099217940488dd70f361c84170867d1fce14247c1407380e623a21f4cba71dca07b435386af0e161ca445c83e90a06148428a45038ab2030c7e544ed8b82528a275c22f05b9137e18b822b152d0f262b18561156d05ce076844481cf247c1f38b8281b70f0c7834017802e039c16c4017802e05cc0018a8d0aaa113c6dc8017079214040738017151a05cc22785550006137c0b78c3701b5137e0b983c9045e039c00b8a8d089e000c61b86971eda3f8c061927681b7036c93b4495817e29ea22cc183030206ea00bc17301ce005c0018459099a125224dd319089112562aa8753186e2c745638a2f06060b3a22cc173090d0f2607382dc82e705cc37643c196fa2e5c45e89c08557234448e88bd124908ee00887c282e705cc1ae831b01ce005c00182dd045e0cb434e854f266e137c1d983cb03ca11ec9c683c1010608ec5658a1b0e2508ee41c8efb08b2199c429889301861ff20f2c495090105ce00184ac81cf005c00180e7045e0b4c0f2817304760b4c2aa84af05720aac07a850108c236e458b890916322b6c4ce83e709d908ee4d08715162105ce0f2855500061d4c58881e501ce000c2aa875304560cac169832d062e120c251822f02e603d411d41e580060e4407382d304560cb4117832b062e005c25780150572112c34e85410b02078c2a793370a6e137c2f783b30e9e13ac0f289a10792131c5998ab9121a2b7c59a8b2f14662c7c0e085c1023e191c0a988aa87931e741e485c10dd22cc20f2c52908960d7412b82b9093611ec26383c1262a0b7c0f28503168219a42cf891916560f7c5a84669922e2ca41ef8b4e83cb2f2c3b190bd245648640f292228a072e9c36a907d0f360eec86884172195126e2f784af099e1e2ca6f849b0ec62714367922b2446140c20d8bda89d7132c33484eb26291a7600183928ab32dcc78944eb850619d2154c181021e04bc0dd40e789d6039c154800306a62c4223aca9314d607345d743dd88ea219c1ee83c320ea42d42ac90a88bcb3e040618f0289933c340618f88880b24e44b3830111e904be04a812e83fb012c0fe40dba51a3db491c8fe30186036a154c4eb0aaa0aa4073801700060b6c20286c305261a241cc8e9f01e21a742308db910e5101616d855504ae132422784610bca101496444c99b721322361c2b90d86113c6dc8b13133a2c6c45e8afc85570a4c21a83988553005c27581f7137e4d5c07382570006005416d94d905560aa45468753089e13264ae95068553060c0c081d103750a9e153837506ee3d6a153d25d06fa3d5a073c4eb002e000c07384c905261b6c16d848709060a9c1548cd528811b6e26482930aaa112c3a98bcf054e0aa424384830892101626380f081cf13ac00b800301ce1b6ca6940e78aaa112c07394d90ea62f3a073c2db090e120c00784f5284e07dc4df828f01ce131c2d782270809132614184c905b51b0e14186c28ddb000c1c846db802a060c0c0810f05b60c6c0e881bb076622620e8c3c50eb608c20b9c2571dca0a4c11984351df620e422c8fff16aa012c0f68173298214bc773819b0d4e1aa409f80c30d661974a0a85490542191c0e886da8dab435420b90d88a2b2f246eb91d122de420c90d44eb802e000c00a82db09d6011c14994d904820a9c1c983b30a9e4cdc3e3823127221d3404a85148cef14bc0cd44eb85b6000c1418677046213ac1c9467780060e4c2a79357195a50ea300c4df0a9d16562ca89788b932a4c53588f509de2a022c9c1751fc905ce0b985250a4248fa2b2c94d18a20f7c616453393a2299c5fa93bd17410f769ea83dd10dd14766088c9518be13bc4b34475a15e4f548e9441d94e62ab44c888bd15390b3e85b866723b900ae0618c40802f005c015896b0056005c0eb818b02ba4a7c66a82cf266e0f4410b42cf802e1e541674405940a0832054c0a90b9108ee58e8adb133a2c6c5ec8908815302a411d42cf80560634167802b031a) (ReplayFast.packedGroup 6 0x93204ec7cf0b6e43147f94025804a2cf422989aa804b11445204017802a000c00b802519aa075c1d883b52a4e4e340c692a10316188c310804501c60b74a98828308f610042cc810b0a3501ce8ac928124d21afc8c0402585ba0094001801707620ed40da80ab09061a4c2aa829329a6027403982db1d3e0fe405083ef12b206cc2cf891907ca2d4208ac54512a501ce00a8331048a146c0398e9f022a0ccc7718383078207d420243c187ca0f6403589f883eb07d43ce80fb0e3d0cce36988f307ae1e7208ac76b0aca045418085328663546c36f83e528ba23b449a82f311fd02760da80250d263b942aa8003076a0ec415b8fb51e6e42bc8fa8331013a1aac19942b787d22552055c4fb09f2068c31282dd29a602aa0dac003076a0ec401288a882230444456419195a6020c16186ed07821eb4261830108ee41ba012c2dd002e005400183b10322112c1c4838708f60ed41a6836308ae0b6c18d85cb171a08c41f48955081206d415b8573048200945c541b584620ae411294d301ea3d740898325037a122c2448bc308ce1e6c94c81b50b3e12dc2618d4b1531119e46f846711ba23943fc88cc89170d2428a440989160adc20184088917534c7ae867889131f3423a8413097511d679c80c31f6d115e00b800307620ed41b1823107d2086c22b848912aa47dc89991e7215e107c2748f5d2061115e4aa91330d82479a20fd1f323ee479c8f7841309160fca204c4a9093e12921b1c3cb079a189436d41918006064400b43499f76030c79e433f8826107c8fc41b591fe259c4a0893512e212e40da4191876a13ec27c81a30c4a0644118822926ae0e5a132cf5d086a0a4a0fac8e711aa0c0446641b3a4160e0c7a0419786e24922088c37f07023cfa00bc003002e4abc1d883b5008a063415c85550462086c1e98943090e065c1478110834b40d4859827f2411065e3818aab0f6a277c1b1840515262a042b0847481773f84061833e810f478c8f591370bae441a015c18d04d608e4390802b1fc241ac0ba869c802f0b7400b80030caa021c1c38293002a1204a6980bb032e1d0411840bb81da21f426d85970365021e32a80870175065e12182da8177005c05d800282231c0c20487c481770a4c1a68191072e4d5c11882db04821f1a00bc01705b900ae13282392401005e001834d0f9219541d88015050600ac1c492b50902005c31586390692127495093952632187a00bc015002d00ae32a802b010f18ac31c860103220e5a015c0bb050603d4001834d0f920ec400a82b900564a8494f8675079e18cc4ba888108ae1324043819102223cec9008fb901861a1a0c8c73105b5044622b8367110e04442cf8f6d01863f8a015c0bb0506000c1a687c90caa00ac0898559002a0ec400781131eba4d4c07080e302e6129c22685ff023218041cb402b8506095c32a80030762005412281910caa005415c800f02263d749a980e102e611340fa81971e763ee40159134832f065c36f8a5f07ce1a1a05dc28300060d343e486550762005405d86310c5618e41758601034a0e242898349093a4a849ca849a893b3d7408980e10c3d0d2628883fb0d3e4a7c31983cd005215b411388c6834b0ec435a87c5093a102436f8a5f094249cc93a854309621a8a05dc28300060d343e48655002a02ec1c492b50a26005e07681a50a3614fc00b8348834b0fec08992a10d0606b40d2818a81770a0c001834d0f920ec400a86b50afe091417582e9297a146c0718029017608c235ac257069a4a8494f86331102113426487dc8c67057404a457f8d6a146c294857f09124c64319840923e647dc20f8d0d0da115fe88e86a30812459c85791f7226615fc8f346a3a23a49648a790dd24ee45e42bfc3370aba51d4292857f0d451ad632a85110a9e06443e284090d6a297a3e2d1f30f8a12fa319d2731fae47c43c5817b0da1064628881910c651f363e68fbe8f9f40cc3f290b08f930ed400143e3807a0e5a073c3e301ce2e121b1c71306c51f168f891f50bb647da28ec989077d12ee2e483f309761472281c3d30a051b4e1ec86d28ed723c453e83df14e90fae1f5876a8f8700d401d8f8a8f6b1b5419847ad949a260445e8a468f4741ac945841b24fd19e625284a7040e0592088c1110f891326a758161099104461b38687022219e23d0c44d12aa48023cec8fb127a0c044bd4111a8da0442218c4bd08611a1e3d6868680fb01f4a8d479b927e23f49b8897c8f1749cc93b841324d91db607684488c3f1954240861f08911d8e05c83d0853f191c14f475b9fb2437c62091508eaf170408f8e4a87c71d5c49483e317351d5e1f283e1124d1a7e315863105061a7a394d1d3074242ba390d2730e2608e20c2c6b903091c563d0833a82db05b4106470d800a1c341af837719d11c360028e6d19e90f761ee837506ee3dba377d03f20be0df477c46ed95a63d4c1e042ab8556248a374c0c31bf512a62638863095114564748915120a145448346db834613fa0f2c1e505b10e9e31b83a726311b560bc817b1ef11b0e38b80ee8d3b294447583e714a503be11580ee87171f8419d4239871608e234bd0312016404c82886bf20b11a1e4b08977096e25b2324c649166e2cbc2598b308c931c345ed44bf906620c425f84c3196117b632385748bcb075c266932883eb07d4858434592aa)) (q (ReplayFast.packedGroup 6 0x2ac06a93c701da25240f1839b005d03b612182a50151035600a823108a21e5a055d1b7237e47148e48413075102760158295051a039412b80f700920d7400a838f0a82153c9ab93370a6e0e441a5933f00821d643e595270f8e10d408e87aa805703dc0248201069a02ac16e832b05b20c5c2808a8d01da1134041802b0e42027420883af04721e8a055c20107620d3407b804901561adc2478083022e4bd4a9380e501da0b3c94987dd03aa0c2c06a40ab80920a3c05585010d8502ae14780f7031a08041d8834d00920054118874304360f4c0fa80ab03220a1c27d812f2696210c3f5420181ee01241ae80030402123c1c84201851e10ac56540f7809203dc2808317076a08ac0018201052a2cfc1c8420184020d6c31089790b160a3ca0e885f0e6d08061e0828f0d8503de1da83b3009208c4001821b01ee549c1f980830e86097c0fa40f7876608c41e983b50006012410080f707e7537414a8041072108061d9823107a60ed4024835d09961a1410040f786ba1d0c1e0828f01aa03da100c655000608c400a87370d36296406a879704020a32017c3e90f1600ba1d3d25921ba0e9c7eb4173aa8e165c0b943a987ea0ea441e433fa4020cfc90240eda53e1cec0c640ab81da0b3c4c680d5015646da1e5c56b0ec50e9e04582a8859f1c5c114c28f0ede4a4a076c28f25524a4a054cb8d13d10126076847b0152095c225835d002a01240f28231002e0a541468255267e12b405f82290486172c15a87410a1908a63cb8add14fe0a7433484010b3e293a100c31d04860b3c2e585ab0e8220fa0f2c32f02b71f243ca404981da11ec054825708960d7400a816f03ae13349c6815b26520634a9784fd0316079466a87950c7a189407a94eb02ba01243b18231002e08a41d6935504021e5c1d383f30122110c20f909507963202221cf3108263caa20fc9cf053a19a449d8603096e071c6a58b38812346cc851912b1f5a024415443f3883e295c4b483f2883f295c8c843a7883e46f48dc91b50826295a046c08d074d0a8e0e382a317662e8c45e8bb082d3071c6e082a31dd22f1c2cf8bbc811b234c6e8808d07be110c4e189c713e627c40b489fc88870b3460b43a791a637441ef87ed13f50a96103851a84ab0d34a6e40ed81da0a94054801504aa0d341d8848129ba04bc169832d04ca1db212ac0ed054a02a4001829504aa4cfc1ae825715ba0a5414680e5072612b42a781e3266e14dc22183a71029095614a933f052a0a340728393095a153c0f193370a6e110c40a8255074f0e9c1cd425581ca0e4c0f1844304ae0d745ab849b08ae119c12a84c1096a537c5a3449b89e61202221c481099e13cc221446796de25fa097c1a9036204ba076c2a50152005400b8655052a0a34072848102260e7c99f80ed069a119c1c981e3266e52644a492e90b5e18dc43c44679c8a509c4ff82308893287431a83e7196d0fee070817b02f23dca1e5c47508261f32017cc8f12ca324c0178c5c87530f9c37c4363a24e46bc8c591b50d7e457a198c08907510b1e97292dd0cc90aa601b87ee854b12040548015054a0754154800305a60ed41c4834d253e4a840f28061062e0cb411584a285530a9424080a906b6188c14a82a92542134c10a8448855302a4152829506b6188c0ea8317090200541d984cb0552085436342a581521204152818d25424a7ca978017051a043400a84810caa03b411882c708a210d422442c7890208c418e80150caa03b422484350b2e15a439e42ab8f2e0e6c56e42a58766005c14a8183002a08c40e8831d055109ae8e98ba7215d07963b4818a82171ed454240ef879a068c1e5862525e5038680b919102ee3e82055cad3058e042c4e989b6815302a41da83b101c211ec3ca8363002e0aac3a1818d051e02ac0c88a8b0dda4652070c3b5002a1204070818d08960cc411583fb05b20794152826b01dd0fee147858a8663005c3a18231051e119c05542aba836020c07181d703150386a0d86b701c20fec42084488153126c001844b06ba0cc423d832f0106123c3a181d7099a335499494eb01522b4c1558ad5159a2b147a4940a86630cc4115858b0936020c00192930662126c1ad827b0c4225e444743318936000c00a8231066208c43a1835d08ce2b72198c65500064a4c041827b16ba0b3e113881684f7039424e40dba5364692054c0db066211c414080a9253609ea06dd3af09520b3c13a80da895309b40548280893b1bfc2ca824c8937000c1ae828f09360cbc3a1848b04be29fa24dc003051e1b0c001835d0e8608c423380f6891713340c6448985fe4652233d41f01a90ace5c682b288af2d2c57182c5134d11465c68633278600a2204cba721f644848cc85d7232d101628885c70259042645d86970076511c357868b0212036406b91768803429c33391a4851f1004147840510063faa202c27104de3fe2200c80f04fb20bc853827d1fd100e601c85d087df0fbc442827104ea42ba1f4d3f307d24ff21fcc993157e0b3455943ef910a254484e43e98bbe178c93e43c1a6ea0e42199d09527aa4612198d29d23210c8642182ee851f09cc13682752071097e14382c3051e0c820fad095202e447c8ca84e9231106d612f8b7a8367206c569410b96f20b344de40f7a03e46f484e87b1233502ae80f918b0fe203dc7d440a181d2) (ReplayFast.packedGroup 6 0x1c04b816f01f2020c804426b84d6451c7cd85270542199438486b10032452c06580cd1bce143c5c7900904ae1ae2150c37706ea3c6400c914a84ef4d5c8a540018c2204e400040a9815207fe00c914b04ee44eca08914681533c648a382a122960a8c054803100960304037866d0d66153c29481ff052e0b6412b8c80815300c402580c1228e0a848a582a300de19b435991250a9e14a40ff829701510a8e1b59144854300c402580c10a5e14841c1948700de095c33686730d661dcca67854b052e0afc16c912484ef03346aa83b5229213ec342426b84aa4492132c2770f6d000696f8000834f0e0c8a3413f8706012c2908d390a5e545409f81a70d4e1aa409d86b30cba50542a482a10b8215bc36b425f805602020c2c7a70b0606a40c240338f12001c019425b8d260954015423b84760c0c1808ac48477289c17f8a2c84532c8c5e89028842b268410a896f12e5085656982cd16e9002e0e9807900ee002a006d4b50019083e015855483c700dca3e8d248233054c9ae40d58fd224da063c0d51692191c5a540a9845e1e5a00cc1650032516406680cb041e046400a855503c64d5c1ae807900ee000c11780a90f2e07e414a828f018e2b743d78061050d04661d9820f0232006412f945906aa08bc01e8215045216242d842298caa180210ac295051e125411c868910b647ca107c22f2a4e0064a2c803d042a4dbc14787430e2e083a10ac03d0032023208cc6270231006600c862702ca046608c84471545027610a8dbb013a428484c8f8520e6427c3d486a4842b467c8ae90fb232e46741b087c0803308bc00c8165871a155200cc03d0452097ca2c816500320d745524165802a0334116939f007a032c19280410b56155403b823b005202a41d588070a9e172c32a825a8033006406680cb064a04cc00c8015007a08a412b804128b215540f187970b9e01dc11d8a5902ca2a0a00cc015007a08a402080cb0f960e7400c87db042a110211dd527022508a69b7804104be516406680cb002a08ec13283170636515400289af045236247088e0d06be2e9a132c3250f7a10fc0b08181042d097e065933707a10956117803c849722cc66b4247800a34746c48c2f1bb908a612b8228824727b450182c1024618bc5d4412393da0b045e281231759083e8e4919f214237d48114207a54a46848e0840b238902de05b833a81d703ac24c420194fa23c453a84ef14cd043e9bc85128207040c611410d83a6062c086810f03a905160e9814483fb0f5463141f586e23f3a0eac96308b107463dc8a2e83230b5c96b4173a4f23d7c924947921bd058e00a832082570d94825412387ae2ed2084d4bd050d03ce546812a81df3e2c7ee827f1ef102f62d689848177009422f40b787162f545a64091810e47ca03dc63f0c0901ce103874880c30ba4a5e816280930fa41f78ad2805700540308003076a0ec41a6802b0b6a51a42dc886d0b62095c144854f094a161c0c6807307c60cb43ca84df017a110403d844d0fba012438a80ba80e70184015800310da153c2d8946907620ed41c48073065a1e5426f87270a2501ce03080030712112c1da802b0b720a240c69469002a0ec443684a50a9e16d42cd809108f601cc00183b104620f4c1da818d05720adc14e81691776243c1a484c302e501ce00183b104ae1a5c1da80730216063415b8109082a47ba048c23107a651a400a886d094a16e412b80f2807300e4332408d8cb60a52030c06103f200aa030c19104ae005401580b7076a0ec41a6886d0b6251a46a484a50b0e0a2c15980f500c20cbc324807301de0e6a030cd49069a00542d8858705664c6ca34886d094a166c12b879706160d8c1cd823104361e5c1458061267e003c4aa820f1e46447c7d0909503fa43e2030c30b04ae1e5c1b18669051603d41a6801502de0744a93938d2542048c225847b071218f4030829d011a2eec0fb84b701222442079c39b0e2a01ca05bc02b032221b42d894691a924c6c05b832f05160e3c24080f3267e0e4a079c32f0516095c1ae8015021a0d6c0ea810f12ae18943b1839b11820ecca9440b79a920a2c2d8825706ba005411881f5016e4cfc4aa8a7f10ce09ac0798982816f1334086810f2542075c26283b7079602dc1d641f584620c746a4835d002a19543e982270ad61d1415541918b7200aa0b4c169206d05ce2e4841d082a12dc23a88f682d33fac8028ef31eea1484374412f8ce20024038409181220f7c5e081691429024615189f4811b01cc04680908247063494f810d0fe903de14784e7252503ce1e180c3174e3eba076d41d051d038e16688bc817b02f41e640d589c603ca05cc5fb049502ae1f28576813b048c4304073941a47ca024c90d11d2244c23e88ce805f0ed41c8402b809200540178003002e0d341d883170a020cb4015844d025e15e2015c02f0056012407b8003002e0b4c1d88501065a027414180f5069a095c0398f5d02261f7407182e913ee1b3c47783e717b501ce1d8834d04ae005494f92a10d6a18cc1e68881075225d41b384c9067e167c039409d869a00540c6829304ca0274226812f02e5027612b809d0156042c1d340ab875211241b384c30f45027614980150e9e0f3412380b8805f00ac07b8049002a0a5414680e5013a0d341d882552a4e4a7c9508633110200a422684c9079a)))) (q (q (q (ReplayFast.packedGroup 6 0x8b4a5c877e80eb01d4005822f13da280c1668be880eb002c08189ed00c608bc50181c9023611749cc86910dee4bb4031800b13da040c1178a030236072422e93990d221bdc3dd8063001627b4081822f1406046c0e4845d27321a4437b868f0e720484637807506a1046e005822f1406018c4f681c9020604a49cc86910dee1eec9768c488207046c081412993da3bf422e811b847a0f840fe41178fbe31dc1f08c7282133bfc1ba8ef481d3268c4d089a5135a25fc111899a81b70e041bf8f2e815b02b4870851f217902b62908527245102a60d082a6814308d43d1403386fa147c019409da0c23fe4050809d2091028605480a11e0202b41ae9061209e013406d935720023fe47bf80c31ce619b4359811b00560a5c640822f1ba5036e7bf80a9015a413c0508f011ff20134830835d01860a3c64040299bae4b0401440ad8aaa02a67bf83b520de0ec482b90711ff2148481c817b03c502867fc94592092418404ed04f01270d7c33340859dd607d47ed407b83ce525a03cc07901b6472a03cc0792382105c8d04079a536104c8ce4077939a28f2006c25f001a4a84020800b18d2074c9948751055e062c0d68079045e1e5c03b400d80f200540b780410302060c00680c10032002ca888d9d022e10fc12b8237000a36b41d982bb1bee0b9a03cc06d0e3901de950929f002a010403b81d719aa13fc19281bb0c4a05743b1821680ef01dc03692a10082544403f808118d2148c0af81610ea2515c08b820704ae027203bc48700db002c01540458152266a005c25500da0064060800b23563e9484c89eb224500a601b9484801701ec022806d003203040058f91220241cc87b90f921e6098404481b8801701ec036807700f2018c1ae800b1f0a3e7411780151f423e5c03082e104c22bdc4cc8aeb158617e40e487bb05161bdc07a9416801701ec03680190182002c8b0908913d6446a005c06d019a032c03b80790032030400a800b20f23774896911f04c206e4522808502ea00a41929002801701b400c80c10016464c4f5909480170b8400a807b00da175403b8079045a08bc0308ab1062a01b4031835d15ee2ac44cc8aeb043a17e40e487bb0dee1bec348819d028205c407a800b145501ee1ae807900ee01b4022809307120064119807b019a0ed41d884fb0d0a46a489490ff0bae46c2049c019046601ec0f580cd0196030412380e9005202b40f580e900520064060812902120a5c0a684330266059c04980a110ca2b020a6c129029a429484c90730a3e0b1a0a6c1fb100237ec6454129a346425c4f5912082130424852909920e6147c08d866b0cc904260fd88011bf61c048798813224502b67c28fa51f2e3e447d185d710023e9c38080930cb21acc972811b08660a5c099407ba13a43f48d38fa92376449c290803700aa02240f881dd0d4e1aa410f86590d661974972811b077a52a4a0285070bd9011603b80cd019608b49ce853d0a2250d4117945103d201b403c835d008a01ec03092d70dba275409480ad030a002c084936d14b60532084c10927dd05361438332815b01e403b80cb019a51441169435273a1444022807b0a7a02b203dc1e901d201ec3c2885c815b07a41d882b2808b01e4066822d273a14f403b94350e920084a28804480f707a407482ad0fee00a2036c22f00d90116436804480db01e403b80cb019a01ec00a874329e21e5c9e282b9015a266c03689a30b9a4b5c0988749046606ec3d2814d0ed226944bf85f705e60c2437282e480db08b405689ab0b7e135ca788647133601e403b806d0e861e5c15c939d0a7a069c3a440ad80f201dc06580cd00da01ec0fb80150e8653c43cb93c5057207545858647045a025c1fc939d0a7a28643a48aff03fe2c0c2df80ad0be62c320ffceef032107560e482cd29e2193c03c807701960334036807b03ee00543a18797057208b404b83f914322ca470c86c50de61c94193407b80f62be457582cd133101ee00a87430f2e4f140b381bb22c61c8a036c7970e8601e415c806d00ee0054014916300f62d4c57c822d161653c432089ab03920bd419386f30dc60ae43cb8e45167a135c1fc856316d216ec158823304964bac51e8517168901ee03c82b90f2e1d0c0368077002a00a472294f1019a191c0ea8b03161a135c2df822d22c60fe457585630be62da43bb879903fe15c44aa85dd113e12bc03d41ff8be6191c5b487770f3215c42ee860683ab53c4323807905721e5c3a1806d00ee00540148e45059a268c26b85bf034f26b43a194f10f2e0334116916307f2273c4cc856316d21bcc184938112fe2724266889e81532c245838aff0396228a04bc24308090116146829529ba0ab40ea889e800f15f42ab4001a0fe07fc78c9145000e095c2758000800f02a487a80c128f209da000c0c1224a011480482730002452c00c8f19000e0d748a2804d1901001e000914b01524d6487a4001a24a01148048007227602a487a80c10a421844354865d012e3c640d38000812f016c021807f228a0d741c4852d29664522022d125012e452c003913b008a02a487a913104da09ac78c805b1f3601fc01b914506ba0e2429691490bc6371a135d125226209b404b914b018251e48a2409781524d5c87a4007815243d413b826b1e32451c7cd85270542199438486b1018254543c4866f04ae) (ReplayFast.packedGroup 6 0x14b40f3428188aa121401c427f903e09a44104277890e00e2137c63f1cfe182212ecfb5215e47d44f5913283d729b43cb41c1851e0a5407341b9811a16e2043c09327de09cc12e908a80a72b1c57e8adb00a62bb2030c2750bba39c2000c02b0006005400583b1069a4e441ae800128de51141aa822d001e0e7c7ae889d27361f2c38a8059889a281a000c00b07620d349c8822f045a5114041800f073e52247ae825700c2021c1aa847b29f603044aa8059100a00040b9880b215d05ce0dc8c412271021e44e8257001603041ae8715038253d40b9820912aa021a0e0c1c10f41038e197848680ff020c01480e313c901be24384610071016e01c837910fe0dfc8d1404384e209bc04e40399f5644a404490a1006e01bc79691b704ee471c290827f231e00e403f805b235243fc1b485d7091a46c435783b10e0e07ac8cf403980de3cb40218041233e00a49698175007109de03782771e5901be14091c700c601ba140cfab236e030c85089eb225109fe140802a80df083c8db8f2d00de467c1bb885880df3cb406090a100de155413f91c680df42847d5802d01820d748d48335009a01bc6409129231e19b412b827909c200a4068941a8503471c850800b1e5a030413fce512351091e09d82468497092c49740c98ca203220cbcf5f032e49e208bc117012504fe8848f41216e04fc905402f8056002c017835482ef05dc4eb426b9eba2e920a5c14b094e227429c8a62829720ac252800f174904be2ed812e8053407c7b9802902963bc2014d00304d640647f480c3203600a41d8901c84d7052c77890031ee63fa4044852709b9052e0a582692031052e7b9900301123fa401b8277204e148480b826b0072052c5d380e10e020bdc1d986bb040a4072135c27704d6409a13bc01904bd09ae1ba901e84d301b41a74213a95a0eec109870e8203095c2dc845b01060272071c0e30202261a125c24b06ee24aa090c1211d31055e0ab819c84c328ec51888e9147208f60e788a2820303ec08089b481c703ec07f8a4880b32c7c57f8b29133e038c590405780ae016411e40998182000404c425988fe09ea125d22b242e0dac7a641e38116078ca398505294d007600e92b281a700740694211803a4d0a062c01d0189067600e819c83bf0b5433a83be824f0b04093401d84c2168c12c801d0422183ca5d81df0496135426b80df0b0a0fdc39a86b10b720a242ea808f0b85096612c85a304c351a41084259849610641f8866304b1092e125835d0c1a09842f5834f0c160dc4295426184960d743cf8210849716a4295860d04c217ac1258db084c35164305826104971c3c38d824a84c3136426b835684b31c14a6285c284970ec428585a4842308442ce40078a4a001a108c5a90422170c00e80371da61a9c357870b0cf6142c61285a507661782124d39101290006044808b0001091e79286671e09090e1408b7516d60bd45ca410d81c2289c5158a2d05e24fba050c10d014252ac04e412596ea248c5c989b9024a2d8a086c0a10f4602742099062820b2c2c0828b4a800b001408640eb800a03aa0b6c00502d908f6002858e8477001454b4237800a213202fc00500bd08d600285f484470014291421f800a1e920ddc005037508761c28e0e825304a441641d983b6076432a4217838e4eca054c2a70152244c1f28b4880e714f403942078a4219da0ffc013049227520f8c423084a02720b4c0050c4618a431882ef0c75024e04981f102d240c20f8c093206e3fac2908f75006e401481881ff205640b40f886a70e160ec4a58902e83ff40c404990371fd614847ba900501120dd49fb80c104bd024e81881ff20563fac049902c83ff3dd481894591de6030c8168feb200a0ec48178029877600a20fec26d04b209bc7f341fb8afa106c06c94c683eb002c656414d838e184ca094005800a0ed40a681f508c2230a0fac627068505360a6806325e905360a681f519e905360a681f519d105360a681f519b105361ae89bf0bae05341d8800483eb002ca5a414d80da33ba05ec14d280202f20f3c51f27e100160f38005278a000c6c48e1b1a3a00fc24686af0e0e38440f5c51f0db1079ea4689bf06320c6c18b81e7046e353469084971a3609a4a338d1d051a0a645b08b5f05ea2d9a0f3c31b062e0b6c0f580050a4e079c66f8cdb011e1abc38380050e1a19920f5c063000a1c3433341e7863a0c5c00c823083ab344c46d414b90020d1c28f90a4801b00340a541cb80b631d400593528383171449641ad867a2c720bcc1ad02f205dc7de41ad8b26481a050c0a1046a10b420a928082131bbc78f86ef07060422095c1ad06ee04aa0d6cbb91df1069e9cd839283430e0ca10412f8a5a0db42a5403b8076535c961812f0d5d001e35687750d5e00ec13f857d081e001a03dc33900f5046625c81188317002c30a4027897a009a0c2c05d0c35060e00588ae815f002c05741818e5e04120b8c4af0689059e05d829c82bb132c269402783961194013414d837e07040e188d482671b9c099886910d504ce45390c8825304a48d5836b1e5d04a61b483831e4d046e11d8b0d15aa0bf451f40e187f603847d681752049045e9d889948207045c1bd407580161a4c11780751422040c091800b2a16367400c80c10efe2ffc3188043090e2992081c00b0d2601d4722800b0182)) (q (ReplayFast.packedGroup 6 0x4436e801b008a255440e94f6808b08fc3a1401b82520324a8d823f077d00467a8823703b61f640918a0302060c04064400f995a4e4400a800100f20ed41d889e92906255444b80c88003006c02280110002002c007801503ea27a49c88d4900b2144403c8949049d016600588a109fa08bc000801503ea003c4f48797008a00446a493910182058c0768955112101160088001001608bc007801503ea27a49c882e900362284057879709fa0ec44aa80c880370044117800f01220ed41d8875500bd003e0059391045a08bc000801100b20e5c1c9844b076a0ec43aa80730416082411b85110036003c0ed804505d20a2c07b4045a722030421a8251094e095c38a875b008a252c462843a80e7002c0088393076a1d541a683b1272207d400a80010dba52240598a010482146c3a6809500e502ce059801100160e4c1da875500020ec411782870e86032207bc5b3050e03dc08b40b38022002c1c983b500024e44a6f82ef0322188408740af80220246005839280b30044005850307620e4a000c00b00060ec40008059045e05141da80911022017e005939100220d7403c805e8123000c1a6800b045e000400a805903b60b7416d87d104820a4a02fc95500bd01e6177849f02c5017e05b809080b3000c1da94690b720a240058145076200542d8886d048a3d441178cad045a129411d82db0ae607640b6401180be002c0fc8079002a0d7400183b507620d3440a80110eaa00bc3e5826b02961c549ab805880f313ac02fc05f001608bc03c85410abe18ac11693910a6a0bbc97f8395050e06f404180930e22508423b405f80f216e40578079045e00541da811301660a3c02f411380160e42057c07926de002ca4180790106002ca41822f00f20d7414780af005e1d0c1c38835092a0cca057c28f0016520c03c854104721cb4278407983f2002c05780790eaa0a5414680e502260d341c840af876a0054117825700bf0ecc005835d26ae290c02f407983f2002c9c88cad000a0054116822f052a02bc3cb8078815f003c9cd89e880f30d7412b83871536002c9c88cad000a08b4117858100be02bc0ed807929be1c5203cc28d04ae0e1c1ae946300f2128419940af851a08d405783ad29be215c3ea40b38106002c9c88cad03a606ec059838706ba08bca22936f03aa0ecc3a1805f252605a415a827a82430394a0d4119858a1d5a036c06d0369031e580899b160a2c0c08c8619018d04763cb82db007104164d48b0914764f3c5a840fb844622c2064d18b1e46462488f91930426461a050c11d0e3a0282063c453024101b6021822880d7010c13e4021804207fa002c0051ad9017e560840915b9015e3a18797047e0aba020cd5500da0204066822f0d26059402f8063089601ac07a804100ae007c06381eb0f2e188c2e68854818f2ffc4ce8b19053e2bf2035c28f052a2a843a191cd214a468c6fa802880af015c996405f84b601b400681b8803f017c5a5806b0ca626ac0638ad3065e0b4c117822b05722b9c48b8abf0626047c0528b35271a140451e844b0f2a007c2638b44818f26ac59a80ff0202017c5a5877900d7017c5a5806b0192031ca9384cd0bca2cd423d8733031a335459e94eb07da2d12035c05f1696031c03585e50e6501ae02f8b4b018e13345a78555163603248fa806b122e520c134829a81932d3c02f8b4b01922c6c1f283d7122e2ca40638c532605032658580c915a61d0c16e8b530b72116c24440c9818e2d3c02f8b4b1052075c9c684cd0c4a54bc0c4876316520f7c3aa891680bf017c06380c9157e017c27184bf045e245c1528b4e8193017c11580c680bf2d4c5a7805f045e08ac48b8abf0ac605745a284b31105017e07d8b531616017c56982ff26fe12f459a405f80be245c5858b4f01f62d4c59a84bd19f6050c21b405f961603ec271882903a626ac06482b90e861e5c1e2818319fe0604471815f0b56458c02f88b081f7138c07d86c9169d03ee5a783e107b62c6c594800b072903263428104818f031c5a98a3d029a031c5a98b0b147a335c37d869913562d4c5858a3d0602070c32280c9166a0d5407d84c308960404424819502fa051c569414d93562d3c5858645122e335c0b5814d168905ae21c862d165105360a982491669051e3cb8af902d62d12064c4c7166a2d140a98492818f2d3c5a98b0b147a0c045a584bf2756245c9a3937f0896118422683db03162ca2035c547018e051c50b82ab035a01ac234951e80d7193c060808107ca01aca9c8ae70192236401187331e6d03261f2806b0fc606640a640c787ca151c0648461018e2d2ca1b875f0d020ab415540c9819211840638547169650dc3b286fd0556071c50b846f270a23640a1c79700461cca064c461018e151c5a594370eca1bf43af86810eba1a441f282ab038e01ac0e882b3142e4e14064821702ea06640a142b38556151c0638b4b08c250dc3af868107ca0ab20a3c3e50556151c19782ad0cfe1a4415c82ab00d6547c5388d37028e2b9c07f82d315410ab610b80a504562afa155c9a91356151c4ce42a7935224540358b188493335c18093d70925008e0af823f05d10046011802100221d34005824880030ed400042a5a6164c12151cc1b11b226f41648a20854307340e389dc853b070c0e688ea85330a6401f80371f890a663f390bc83cf) (ReplayFast.packedGroup 6 0xd040008693001a0a641a0802b1242199c870909d219217740f3400d807e0004349800d06820a6400c80ad019a032c06080df011e3e2c7f78175013619f4384802b068d023e00c80270cce023c03c905e811f0e84212808e81bf0d040608fb5215e1ca40498df701ba106408591e701d647ba047c01901820104a81403f9dd63c3c01f80c100063ca478d8f370e32023a069c243222e0b0a067c281090a011c3df40c980060a5205cc44f007102de00d80b08167037c0d740b18e3a0072057c30d2379027e19186f70f1a033a00ed13d23a63f1485e809f24563b4c35386bb003a081490c86af0cf600dc057401d804e42f404f922b1da61abc33d8037015e000c17190bd013e48ac76986a70d76466c72392190ef6158c00e801e813f42f47e2809f0006466c13681f9245207bc35386bb0432486414c86af0cf602be1d98c25244d027e7e28089217a000c8cd826d03f248a40f786af0cf60b7c17091710ea2027a00ec5d30bb2177400e409f8a1240fa04ed4f1013327241f094f68123006c38e407d804e2abc48183ff159d01ce34a844080d307340e188fa80bf1d0c1404059885e04aa025c0830e2200a2022c3b50cc100c68578f37220a47d4018804b040d005e0f887668007006c022801728d2000c241815b2935000e00b800328d20ec400d83b50e3a155401e8081008a101c16e818d050a13e427d86210c4a067c0d182ed079e01641b7807d18b50166040899d2a36080404983a302763b8a00bc045007a056c00b404584b61f2400d804500b2063438e800280b3016401e80030896009c1d8871d021609844748a3907a6073c4458a24808b0164013803d0572006c022805f162e24240348b0f039e15841158baf15f9017e02f80590036000c1da81970cc202da022c01b00060ec41da803d07720f4c034805900be009c022807300f3151c00f40739fb6438493c8f6124ba4aac0bd81e280d3009c58b8909156a158c58e8883096608c4452815d1629017e01e820e80b3006c054803d857203040008059045e00f400183b1076a4e44a22805f0b361554034807312aa01e4243811080f32bf458e8a2f114a10f2039c22f00be02e42d840698aaa01a202fc22f007a000c1da9391288a0ec402c805f00ca08bc01e80c1272201a612e811b12aa095c174875b05061b540b840658002155202fc001045e016401e8003076a4e44a2283b10aaa08bc4c6803d27221c7403284ab0bde18ac05a805f14061f64081809302f23b8c9dc83831149019600a93910182009c03280690236017c4aa855b126101a60d29137216631047dd4065914a0f84a8c405f94061f64180810280b31f24000822f007a08b400180c111424de41d8855505ba0b6c0d581b101620d543108257288a0bbc255801500b22554428825d04660a1414180f11dca024c09f805f03da1a9c357872b0cf607ec04c8fb680bf155430e81d121690166000822f00060834436871d1021013e587890907be2c62022cf3723ea0e14456402780be01144d48b3315a203fc5a885a70b7202742478915038e007c31f9301167611ac0278027240a02447a0404f804e2d440228ad106060be451d85e515ed009e5a88b33008a2b442d389a901fe017c48a81c7169236fc01386430eba10c4348878d003e1a346d185e70bd234f42de8069101101165a889a91666016451d8045009e2b9400f859f08d617042368073058a2d245a180790be209ba027c04516a22ccc0328b491b7e12f40278b0929e2027a027c04f01662bda032c04500b228ec28c806515ee01e4a788b510a322c2402f89151352071c599878f0dea1e04187801e80f32d4459984b719aa2d0a032c059004628ea022c05914762d440228b0905ea2bdc01180591476011400f8dd115ca2d44584864500be24544d481c71666167c2358dbd00e6047408c8b4916860a9c0a48078808b2d4402f89151352071c599801f08d6019457b8311015e02cc572811f058a17049868791045601140ce40b396a217cc4d48b33003e11ac2cf805f122a071c28c8b49097a118a057c059147605640ae8b4280e72d4402f89151352071c59988b5058a36f407a8193169101964d48b3300b228ec00f846b16a2167c31f831f04ae017c48a81c7104e208c16f822b009e0c1455e8ae50dd60c5405288b5023e0b142e08dbd01a6046407a80fd261a2d2403281930f22197c0ab8b4280b32d4459989a900b201cc5a48dbf038a2bdc0278ae5277a007a02cc9a916662d44584805915ee09240a994df168501665a889a916660164584409188f60a9a03cc47b167501ce00f807315a2146457289a916664ef45a8407384ae26a456880f902de040202fc05f045e2c2202fcb331352072418f805f1692007c325807300f22b940488ad105ba4c0459d80958bca06da048c07915ca01cc048802315ed024603c8ae500be2d2400f807316a2167c4d4846b063e53c40ed81c9002a17cc17a94bf07fa16fc25b8b3b168604c42fe8161043e03ea03cc01f16a2167c4d4846b063e53c40e484ec80e7007c18f810480bf017c18f94f080bf017c25e8b5080bf14c44d4405982a20922022c0a5157900ae3a980410cad006e000802a801f003c00883b52906000438e810b011a16e41478a26802300041a7400f80020d3c0008555045e003c6569391000208b41da83b12906))) (q (q (ReplayFast.packedGroup 6 0x242402788730d7a07342b08023221a2eba003c02b0e8e04cc01d83b1076a001c0cb817b06620aa2004c0050006006c0078027002208c4197802d001224042b180188013000c016832f0012005455d89a7014a009c2b180ab003d005601381cf0062158c00a4031804e45049bb402d80060cbc00d8027156a242458b8563039e11849bb4019804e244c32685750efa1d8427288ce8023001400d800f0456004200ac079006e43848a98f612226022403381dc802302fc00d802700222bf45878909039a1584a7b8bae8023086c018801b002200ac05f801b004e000c1a080b1076a06340858955145a28c42d5864f014e25fc0938a28802300ac0228836801f009c00180a9065e08c405f8086800b000c0328011001632b49c88005002a07dc29d800f0e5a00ac000822d045e009c57e8a2f156a2c3c35e81c30c9e01a200ac001045e002c6569391000a003400a89e9005a006438e808c805b009c006800b221a0f5c1f08a5d29f6103200cc87512ba11c2008c011002a146a008c00b045a08bc6569391000a14442ad8003012e082c3cb854f003e009c4aa800b018200b4791909521f2207c08a400b80320044015801100164d1412a803f00c653dc013899d15fa193c0e483290dee1a4402c8adb023e050407a805480b300440058255007e01540e58e450906016202dc09d001900fe020801104aa0034005803f00ea0d54a1c86232a220164263807280b3016401c800b089d0166117800b003200aca7b403f80164d140088255007e2a3400580190f2e047402d8a78807f004412a800b268a033400c802b0e5a53dc31292b9050100b60168269007d00b601691f50076476ca478058805b3ef401691f523b601c479f8fbd018244e485a8527092201041b94071a3b647d41bb80598cce42d2016c00304d242d479f802d23260ec48f691f50116030c89c81730aba1fec139827500b20b7c04987512415018614681b2807f42d401f91da80ab15540288055004e0204117804100c20d5426380f10732272c02d8b1080c3118404c803880ab00ac02a4037806e00b47874053811e316a026c07712fd002600485551fb60134155400986ba0022028c00d0101013600f800706823e2c14c852700063ea416592d10d5e1c1c4008007009a3bac1b28fce809b001c00f8f8b0a4e0d0414c80031f520b2c96886af0e0e01347eb816500550136239846b0c2d00267c58667000f3f140268fd7016e3de40048fdd1f161494a6b86a90cba001c09d8eeb28b23f6c0978fce800f02dc7bc804d1fae00247ee8f8b29ae001c7ea86af0d1603bc213810701ae3e7c2cb80d10d5a1b840018fa90bbe0b4414b829504a100267c580b71ef201347eb8fc500060ed47d48fd904e610840048050809b02dc7e28f7900a607e46aa8fdb1dd63e2c2908fcf010a013469c8fa90b6a3e7c133807080a73e2c7ee8fc500a63f5403092b5070e532c7bc405380a601867ed807b00c202dc7bc40539f8a3f7495a83871ef2535c3538fcf0cb2014c201843326b23e5404892e480a74ad4029409186ba02c47bc8fdd1f8a4abc00994d70d4e1cac0fd8fd50006014c1da83b101e2165c9c5829504a501ee7e285411aaa0212030c7c30a82000c03040718f8607cc35786710d4e148403180911f5216d47cf809b00e24b8409b8135015a1b2c69980b300f6055405180c48137150404240918a42150403180851a7100263e1800901ae02447cf809b1dd607e42da8fdb010a276c7d4409b9f8a35541a794591fae03cc7e7835d1fb60a1473885e31f5101467e280b500a23bac6aa8fd7027a026a05ad2c30a4207e47ed40ada8d23f52028c1f91fb61f0c0f986a70a424b0c09a8771037e02b47e8833703f23f6c0f08d331f9e0134a3c8051029e0312056c3b11f89026e0018fa88123034406c94a51fa901867d48fcf1fb63e2c0308fdc811f08747a7836d1ec1021e02783d707ca242a01dc01b07620054001871d00a600ec4a181c10b1a1d3a01dc01b0e3a014c6a4801b0e3a032400d871d00a61a8400d834f0e3a0ed4001828f007501b638e805280d3386497b832680a70ed4029801b000601b41488059031a01a4073808680d309a400d818d00a6000c036829100b2021c01dc795031a0ec40018e3707a600ec0348929123a23ac465891b053a3b8c2b181a080d306341f28b9f16f2294c03484390c8a0c047718b99018605fa01dc18d1492247c1df80e10c3a3b8c3e683490126149418381390075014e00d83b1000601b41488059001a023c3a583d3016a159c11783b50c5618c4006818d05d60a1c2a88743025a014a047c3b5000608bc0368291031a0bec3a1810c810f042c513406d80060a2c2dc405384fe014a02cc0030122021c0fe802904f2098c8444055852201b4563403580b2092a019c83b085e0422006c0010aaa00d400e800d018201541be8667003a00cc7c54055806a438400e803f8056199a01ac3b5000600041a080b1001a018c0c380351fb646ec82f817724f100d6006806300020d04058818702160742006c00d000202c4060803f1df23bac01a8f0f148a05d479b4035801a00fc0138eeb000202c477c822d045e03047b0935903f215449918f151ec63d3c294872d00aa0f2478780350a4a066c06e8dfb1bee08840ba878315fd00fe0068001069e0072006c03f0032) (ReplayFast.packedGroup 5 0xc7b8401380063dc4008844b0025007e008844b004e00645c1823d16fd004e0138ac9002a08f456740118036155400d80110026007c28087871542015a00fc0130049004600185b900224a4a009c01b001e006c2dc801300060044115929300c2011c0ef40138b720122008c0130022000c00d8461108a00e2009c011002609442c88511049a063c001802f0a02058c0d48445003d004e00d8013255e006c007835301ca000c00d800f00220af44ce8039048e00a2008c01b0021007e3a180b88023004435095270a02000c0288501151a000c20180a1003d014626383b5010603c41cc92c9003f085405c40118aaa1a840078003003e004402892cd2592033c024c00300760122008c00f0456004200fc0031c8a11541408027003e017c39b87d70a8e08ac02b40518406009201ac0350039005e0fc800302ca516400e87f1002e36eca2c801d002e016ca7e87f121c63fbc86e813d04ca01442ef80d101b24b1c23c90db0af6527202dd459151101461ae80508003000406a40118002004201dc001007501660008e3680af000403e405580020492029c0010179013e00080e6809b000428e40458002159201fc001119500f600087fc806f00049d740318002250a016c00112b1009600082308047000449140218002247200cc001123d00560008902801b00044ad400b8002235a002c97b000300f4002800d001608bc000835d002a155406d8276802b08bc000835d000a016a000c00129ee01bc002c22d045e00540ed800b29f64e4411b81d5003213ec000802102520014241809500fd008600694f729e20f5c4384019802a002c450818503b608b49c8823700ba075400c81a7072e14f40f481db00160d3450980210fa1006600a800b045a076c9c881d5045e00143a18129099a01fa00ac019002a009c117800b003e1e5c656802308960094016803115b22c349de8a2c80631eec37b86910f1a00c408f85c10f664c3451f403195d24f3c514402d801613f44504025933626b44cb859f06b2027c4bf85e5139d008e00f803906aa50e4a9380bb08d6131c311899b135a26944bf83eb088900560138015003e191c3119379095e391401285bb045e002c1169303098e53ec65681670792167c01180e90d9a1e443c9873f0de21bf43dd80c71459008e00f859f009a015c1088af315e226640a48aea8033009c006801907ae00045884019801653ec58f4015801632b415a400f80160202003c0050036001c0408231001e004600d8003065e02a4029802c801f006c00180e2800f089c112822b000a001c002825e800f0f4400d8007103a29ea003c0270036095c0038afd161e)) (q (ReplayFast.packedGroup 4 0x4d6403582592529004e43b827107b900360058005001e013c01d801100064a4c147948f04f64d6423f400b800a002c026800f00762032005c0050016020c00683e5007e00f4049400d8106000c02587110086024a005c00500160004029800d002a0f945cf8a530872130c18093b71731003601383e50045002e01083e516f1001661b803b000653dc20040018026006c0188003065e16e4009801b005a016401d80110896000c000800b006e005c2d0800d0009005e8d2835f2359002e1f283d9054231dc2688c008003011400088bf09a20734005400d87ca0f5c006401380220104012801b0026005c01386a10e2600645bf801f03ca2dc4277848b077d005e0098003002e1a841f74017804a005c085818d144d005e01280130d421c4c1da801d004a00a400b8032805300940138b890ac212bc00d8011089639dc5c881e509ee034c01440258026000c00d94bb07de04842aa802b158d004e00d806d002600d401284cd010500960098011003601b401a84f509ee000c979801b00da16e4012802e806b004c3ca80250b72006c001801d006a46f484e91b908524f542aa802a806b000c4d787bf0056154c2a68539056100be008844b0006120c96b802f13ce01545c04017802e00d2017d2d7135d00a65c0802700462e241e38b74804b) (ReplayFast.packedGroup 2 0x400d800326b2001a001c00f0aaa0022000c01b000a000400187430b7202ba000c001000b07942438010800316e400080050016003400980150076000c0078874802b0a8c1f28036802713f41d2400d8016001401d80110006013c007800d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27900 : (runProg 6 (evenMask 217) (s27900,get4 s27900 0) p27900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h38 h76 h82 h84 h86 h88 h94 h99 h102 h104 h106 h118 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4186 u126 126),Z7067,(R u1 Z3 1)⟩,⟨Z960,(R (R Z5037 u76 76) u106 106),(R Z7723 u94 94),Z960⟩,⟨(R Z2131 u106 106),(R Z5729 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3190,Z6432,Z3190,Z3190⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4565,(R (R (R Z7195 u82 82) u85 85) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1311,(R Z5165 u106 106),Z7836,Z1311⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z5841 u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3395,(R Z6597 u99 99),Z3395,Z3395⟩⟩,⟨⟨Z478,(R (R Z4769 u20 20) u84 84),Z7340,Z478⟩,⟨Z1516,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1516,Z1516⟩,⟨(R Z2505 u104 104),Z6015,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3632,Z6747,Z3632,Z3632⟩⟩,⟨⟨Z704,(R Z4907 u76 76),Z7626,Z704⟩,⟨Z1836,(R Z5544 u106 106),Z1836,Z1836⟩,⟨(R u49 Z2927 49),(R Z6172 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3847,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4238 u20 20) u84 84),Z7112,(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5054 u76 76) u120 120) u124 124),Z7747,(R Z1153 u24 24)⟩,⟨Z2149,(R Z5761 u106 106),Z2149,Z2149⟩,⟨(R u127 Z3248 127),(R Z6496 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z300,(R (R Z4672 u106 106) u126 126),(R Z7233 u82 82),Z300⟩,⟨Z1364,(R Z5185 u124 124),Z1364,Z1364⟩,⟨Z2339,(R Z5858 u124 124),Z2339,Z2339⟩,⟨Z3464,(R Z6631 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z519 15),Z4818,(R Z7424 u85 85),(R u15 Z519 15)⟩,⟨Z1619,(R (R Z5286 u20 20) u84 84),Z1619,Z1619⟩,⟨(R u49 Z2545 49),(R (R Z6058 u70 70) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3670,Z6814,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z7648,(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),Z5598,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2978,(R (R Z6207 u82 82) u104 104),Z2978,Z2978⟩,⟨Z3879,(R (R Z6971 u70 70) u94 94),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4378,Z7131,(R u65 Z63 65)⟩,⟨Z1264,(R Z5095 u106 106),(R Z7770 u99 99),Z1264⟩,⟨(R Z2236 u99 99),(R Z5777 u124 124),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u63 Z3266 63),(R Z6536 u99 99),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z353,(R Z4718 u126 126),(R Z7252 u82 82),Z353⟩,⟨Z1400,(R (R Z5222 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2364,Z5903,Z2364,Z2364⟩,⟨Z3524,Z6669,Z3524,Z3524⟩⟩,⟨⟨Z586,(R Z4858 u126 126),(R Z7450 u85 85),Z586⟩,⟨Z1712,(R (R Z5303 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2647,(R Z6083 u70 70),Z2647,Z2647⟩,⟨Z3724,(R Z6838 u94 94),Z3724,Z3724⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4978 u76 76) u126 126),Z7674,(R u15 Z760 15)⟩,⟨Z1984,(R Z5640 u120 120),Z1984,Z1984⟩,⟨(R u63 Z3025 63),Z6256,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4024 u106 106),(R (R Z6992 u70 70) u99 99),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4492,(R Z7157 u104 104),(R Z139 u99 99)⟩,⟨Z1293,(R Z5135 u120 120),Z7803,Z1293⟩,⟨Z2253,Z5824,Z2253,Z2253⟩,⟨Z3323,Z6560,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z434 65),(R Z4747 u76 76),(R (R Z7275 u82 82) u104 104),(R u65 Z434 65)⟩,⟨Z1452,(R (R Z5242 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5988 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3585,Z6708,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z648 79),(R Z4885 u106 106),Z7575,(R u79 Z648 79)⟩,⟨Z1820,Z5510,Z1820,Z1820⟩,⟨(R u63 Z2814 63),(R Z6128 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3762,(R Z6866 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5011 u76 76) u126 126),(R (R Z7700 u94 94) u99 99),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2047,Z5694,Z2047,Z2047⟩,⟨Z3088,(R Z6310 u85 85),Z3088,Z3088⟩,⟨(R (R Z4112 u76 76) u120 120),(R Z7027 u70 70),(R (R Z4112 u76 76) u120 120),(R (R Z4112 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4206 u20 20) u84 84),(R Z7074 u85 85),(R u1 Z9 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5041 u76 76) u106 106) u126 126),(R Z7729 u94 94),(R Z964 u84 84)⟩,⟨Z2137,(R Z5733 u106 106),Z2137,Z2137⟩,⟨Z3200,(R Z6452 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z200 1),Z4628,(R Z7215 u82 82),(R u1 Z200 1)⟩,⟨Z1330,(R Z5169 u120 120),Z7843,Z1330⟩,⟨Z2295,(R (R Z5845 u106 106) u124 124),Z2295,Z2295⟩,⟨Z3417,(R Z6604 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z484,(R (R Z4774 u20 20) u84 84),(R Z7352 u94 94),Z484⟩,⟨(R Z1525 u22 22),(R (R (R Z5265 u20 20) u84 84) u120 120),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2514 49),Z6028,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3641,(R Z6754 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R Z720 u94 94),(R Z4913 u76 76),(R Z7635 u94 94),(R Z720 u94 94)⟩,⟨Z1859,(R Z5559 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2943 113),(R Z6186 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3858,(R (R Z6909 u70 70) u82 82),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4246 u20 20) u84 84) u124 124),Z7117,(R u65 Z34 65)⟩,⟨(R Z1181 u85 85),(R (R Z5060 u20 20) u84 84),(R Z7751 u104 104),(R Z1181 u85 85)⟩,⟨Z2153,(R Z5765 u120 120),Z2153,Z2153⟩,⟨(R u127 Z3253 127),(R (R Z6507 u94 94) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4684 u120 120),(R (R Z7238 u82 82) u94 94),(R u15 Z315 15)⟩,⟨Z1371,(R Z5189 u126 126),Z1371,Z1371⟩,⟨Z2344,(R (R Z5866 u120 120) u124 124),Z2344,Z2344⟩,⟨Z3489,(R Z6640 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z550 79),(R Z4823 u120 120),(R Z7429 u85 85),(R u79 Z550 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5290 u20 20) u84 84) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,(R Z6064 u70 70),Z2594,Z2594⟩,⟨Z3694,(R Z6822 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z4934 u20 20) u76 76) u84 84) u120 120),(R Z7655 u99 99),(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),Z5609,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2986,(R Z6216 u82 82),Z2986,Z2986⟩,⟨Z3883,(R (R Z6975 u70 70) u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z88,Z4440,Z7136,Z88⟩,⟨Z1273,Z5105,(R (R Z7778 u99 99) u104 104),Z1273⟩,⟨(R Z2241 u99 99),(R Z5783 u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3270 63),(R Z6543 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4728 u120 120) u126 126),(R (R (R Z7258 u82 82) u99 99) u104 104),(R Z379 u24 24)⟩,⟨Z1407,(R (R Z5227 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2378,Z5931,Z2378,Z2378⟩,⟨Z3543,Z6675,Z3543,Z3543⟩⟩,⟨⟨Z590,(R Z4865 u120 120),(R Z7463 u85 85),Z590⟩,⟨Z1736,(R (R (R Z5307 u20 20) u84 84) u120 120),Z1736,Z1736⟩,⟨(R Z2670 u20 20),(R Z6090 u70 70),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3733,Z6843,Z3733,Z3733⟩⟩,⟨⟨(R u15 Z764 15),(R Z4986 u76 76),Z7681,(R u15 Z764 15)⟩,⟨Z2003,Z5653,Z2003,Z2003⟩,⟨(R u127 Z3061 127),Z6264,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4052 u76 76),(R Z6997 u70 70),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨Z152,Z4500,Z7162,Z152⟩,⟨Z1297,Z5140,Z7811,Z1297⟩,⟨Z2257,Z5828,Z2257,Z2257⟩,⟨Z3327,(R Z6571 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4751 u20 20) u84 84),(R Z7282 u82 82),(R u65 Z446 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R (R Z5246 u20 20) u84 84) u126 126),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2469,(R Z5994 u99 99),Z2469,Z2469⟩,⟨Z3596,(R Z6721 u70 70),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z659 79),Z4890,(R Z7583 u94 94),(R u79 Z659 79)⟩,⟨Z1824,Z5522,Z1824,Z1824⟩,⟨(R u127 Z2850 127),Z6140,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3771,Z6874,Z3771,Z3771⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5016 u76 76),(R Z7707 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2052 u38 38),(R (R Z5707 u124 124) u126 126),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3095,(R (R Z6323 u85 85) u104 104),Z3095,Z3095⟩,⟨(R (R Z4124 u20 20) u84 84),(R Z7041 u82 82),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4214 u20 20) u84 84),(R Z7096 u94 94),(R u65 Z20 65)⟩,⟨Z1037,(R (R Z5045 u76 76) u124 124),(R Z7736 u99 99),Z1037⟩,⟨Z2141,(R (R Z5737 u106 106) u126 126),Z2141,Z2141⟩,⟨(R u63 Z3232 63),(R Z6466 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4644 u124 124),(R Z7223 u82 82),(R u1 Z213 1)⟩,⟨(R Z1338 u82 82),(R Z5174 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2303,(R (R Z5849 u106 106) u126 126),Z2303,Z2303⟩,⟨Z3434,Z6611,Z3434,Z3434⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4779 u20 20) u84 84),Z7361,(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z6036 u70 70) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3647,(R Z6759 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4920 u76 76) u126 126),(R Z7639 u94 94),(R u15 Z727 15)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5568 u106 106),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u113 Z2953 113),(R Z6195 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3863,(R Z6920 u70 70),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4320,(R (R Z7121 u94 94) u104 104),(R u1 Z38 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R Z5065 u20 20) u84 84),Z7756,(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2162,(R Z5769 u106 106),Z2162,Z2162⟩,⟨(R u127 Z3257 127),(R Z6516 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4700 u120 120),(R (R Z7243 u82 82) u94 94),(R u79 Z331 79)⟩,⟨Z1389,(R (R Z5210 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2349,(R (R Z5871 u124 124) u126 126),Z2349,Z2349⟩,⟨Z3496,(R Z6651 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z557 79),Z4838,(R (R Z7436 u85 85) u94 94),(R u79 Z557 79)⟩,⟨Z1659,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2609 49),(R Z6072 u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3703,Z6828,Z3703,Z3703⟩⟩,⟨⟨(R u79 Z751 79),(R Z4967 u76 76),Z7662,(R u79 Z751 79)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z5625 u106 106),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R (R (R (R Z3012 u106 106) u114 114) u124 124) u126 126),(R Z6231 u82 82),(R (R (R (R Z3012 u106 106) u114 114) u124 124) u126 126),(R (R (R (R Z3012 u106 106) u114 114) u124 124) u126 126)⟩,⟨(R (R Z3907 u20 20) u84 84),(R (R (R Z6983 u70 70) u94 94) u99 99),(R (R Z3907 u20 20) u84 84),(R (R Z3907 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4456,(R Z7145 u104 104),(R u1 Z101 1)⟩,⟨Z1285,Z5111,(R Z7787 u99 99),Z1285⟩,⟨Z2245,(R (R Z5787 u120 120) u126 126),Z2245,Z2245⟩,⟨(R u63 Z3274 63),Z6548,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z406,(R Z4737 u76 76),(R (R Z7264 u82 82) u99 99),Z406⟩,⟨(R Z1418 u20 20),(R (R (R Z5232 u20 20) u84 84) u120 120),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2401,Z5959,Z2401,Z2401⟩,⟨Z3560,Z6686,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z621 15),Z4877,(R (R Z7470 u85 85) u104 104),(R u15 Z621 15)⟩,⟨Z1770,(R (R (R (R Z5311 u20 20) u84 84) u120 120) u126 126),Z1770,Z1770⟩,⟨(R (R (R Z2696 u84 84) u114 114) u120 120),(R Z6100 u70 70),(R (R (R Z2696 u84 84) u114 114) u120 120),(R (R (R Z2696 u84 84) u114 114) u120 120)⟩,⟨Z3739,(R Z6851 u99 99),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z768 15),(R Z5002 u76 76),(R Z7689 u94 94),(R u15 Z768 15)⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z5660 u120 120),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨Z3073,Z6276,Z3073,Z3073⟩,⟨(R Z4084 u76 76),(R (R Z7009 u70 70) u104 104),(R Z4084 u76 76),(R Z4084 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4512 u126 126),Z7171,(R Z165 u20 20)⟩,⟨Z1301,(R Z5146 u124 124),(R Z7822 u104 104),Z1301⟩,⟨Z2261,(R Z5833 u124 124),Z2261,Z2261⟩,⟨Z3357,(R (R Z6576 u99 99) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z452 65),Z4758,(R Z7291 u82 82),(R u65 Z452 65)⟩,⟨Z1501,(R (R Z5252 u20 20) u84 84),Z1501,Z1501⟩,⟨Z2478,Z5999,Z2478,Z2478⟩,⟨Z3613,Z6736,Z3613,Z3613⟩⟩,⟨⟨Z679,(R Z4897 u126 126),(R Z7590 u104 104),Z679⟩,⟨Z1828,Z5532,Z1828,Z1828⟩,⟨(R (R Z2881 u24 24) u54 54),Z6150,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3799,(R (R Z6884 u70 70) u82 82),Z3799,Z3799⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5029 u76 76) u106 106),(R (R Z7713 u94 94) u104 104),(R (R Z887 u20 20) u22 22)⟩,⟨Z2105,Z5713,Z2105,Z2105⟩,⟨(R u63 Z3127 63),(R Z6408 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4146,(R Z7047 u82 82),Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4226 u20 20) u84 84) u106 106),Z7108,(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),(R (R Z5050 u76 76) u126 126),(R Z7741 u104 104),(R Z1048 u22 22)⟩,⟨Z2145,(R Z5749 u126 126),Z2145,Z2145⟩,⟨(R u63 Z3237 63),Z6476,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4658 u106 106),(R (R Z7229 u82 82) u99 99),(R (R Z270 u22 22) u38 38)⟩,⟨Z1343,Z5178,Z1343,Z1343⟩,⟨Z2326,Z5853,Z2326,Z2326⟩,⟨Z3456,Z6620,Z3456,Z3456⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4783 u20 20) u84 84) u126 126),Z7388,(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5274 u20 20) u84 84) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),(R (R Z6043 u70 70) u85 85),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3663,(R Z6785 u85 85),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4925 u20 20) u76 76) u84 84),Z7644,(R u15 Z735 15)⟩,⟨Z1885,(R Z5578 u120 120),Z1885,Z1885⟩,⟨Z2961,(R Z6202 u82 82),Z2961,Z2961⟩,⟨Z3873,(R (R Z6936 u70 70) u85 85),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4360 u120 120),(R Z7127 u94 94),(R u1 Z42 1)⟩,⟨Z1257,(R (R Z5069 u20 20) u84 84),Z7762,Z1257⟩,⟨Z2204,(R (R Z5773 u106 106) u126 126),Z2204,Z2204⟩,⟨(R u127 Z3261 127),(R Z6531 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4708 u126 126),(R (R Z7248 u82 82) u99 99),(R u79 Z341 79)⟩,⟨Z1394,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1394,Z1394⟩,⟨Z2355,Z5883,Z2355,Z2355⟩,⟨Z3506,Z6656,Z3506,Z3506⟩⟩,⟨⟨Z579,(R Z4852 u106 106),(R (R Z7441 u85 85) u94 94),Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5298 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6078 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3716,(R Z6833 u94 94),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4972 u76 76) u106 106),(R Z7669 u104 104),(R u79 Z755 79)⟩,⟨Z1977,(R Z5630 u124 124),Z1977,Z1977⟩,⟨(R (R (R (R Z3017 u106 106) u114 114) u124 124) u126 126),Z6244,(R (R (R (R Z3017 u106 106) u114 114) u124 124) u126 126),(R (R (R (R Z3017 u106 106) u114 114) u124 124) u126 126)⟩,⟨Z3992,(R (R Z6987 u70 70) u94 94),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4470,(R Z7152 u104 104),(R u65 Z116 65)⟩,⟨Z1289,Z5127,(R Z7798 u104 104),Z1289⟩,⟨Z2249,(R Z5819 u106 106),Z2249,Z2249⟩,⟨Z3318,Z6555,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z415 1),(R Z4743 u76 76),(R Z7271 u82 82),(R u1 Z415 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5236 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5970 u85 85),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3575,Z6692,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z634 15),(R Z4881 u124 124),(R Z7482 u85 85),(R u15 Z634 15)⟩,⟨Z1788,(R (R Z5492 u106 106) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2713 49),(R Z6112 u85 85),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3758,Z6859,Z3758,Z3758⟩⟩,⟨⟨(R u79 Z792 79),(R Z5007 u76 76),(R Z7693 u94 94),(R u79 Z792 79)⟩,⟨Z2037,(R Z5686 u126 126),Z2037,Z2037⟩,⟨Z3084,Z6290,Z3084,Z3084⟩,⟨(R Z4100 u76 76),(R (R Z7018 u70 70) u104 104),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨Z180,Z4538,(R (R Z7190 u82 82) u85 85),Z180⟩,⟨Z1305,Z5152,(R Z7827 u104 104),Z1305⟩,⟨Z2266,(R (R Z5837 u124 124) u126 126),Z2266,Z2266⟩,⟨Z3376,(R Z6587 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z471,Z4764,(R Z7332 u94 94),Z471⟩,⟨Z1507,(R (R (R Z5256 u20 20) u84 84) u124 124),Z1507,Z1507⟩,⟨(R Z2501 u104 104),Z6007,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3617,(R Z6741 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z690,(R (R Z4901 u120 120) u124 124),(R Z7613 u104 104),Z690⟩,⟨Z1832,(R Z5539 u120 120),Z1832,Z1832⟩,⟨(R (R Z2885 u24 24) u54 54),Z6160,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,⟨Z3829,(R (R Z6894 u70 70) u104 104),Z3829,Z3829⟩⟩,⟨⟨Z934,(R (R Z5033 u76 76) u120 120),(R Z7718 u94 94),Z934⟩,⟨Z2121,(R Z5725 u106 106),Z2121,Z2121⟩,⟨(R u127 Z3162 127),(R Z6423 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4172,(R Z7052 u82 82),Z4172,Z4172⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4188 u126 126),(R Z7070 u85 85),(R u1 Z4 1)⟩,⟨Z961,(R (R Z5038 u76 76) u106 106),(R Z7724 u94 94),Z961⟩,⟨(R Z2133 u106 106),(R Z5730 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3196,Z6436,Z3196,Z3196⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4572,(R (R Z7196 u82 82) u85 85),(R (R Z193 u76 76) u84 84)⟩,⟨Z1317,Z5166,Z7837,Z1317⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z5842 u106 106) u126 126),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3397,(R Z6599 u99 99),Z3397,Z3397⟩⟩,⟨⟨Z480,(R (R Z4770 u20 20) u84 84),(R Z7343 u94 94),Z480⟩,⟨Z1519,(R (R Z5262 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u49 Z2509 49),Z6016,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3633,(R (R Z6749 u82 82) u85 85),Z3633,Z3633⟩⟩,⟨⟨Z710,(R Z4909 u76 76),Z7629,Z710⟩,⟨Z1837,Z5547,Z1837,Z1837⟩,⟨(R u49 Z2930 49),(R (R Z6174 u82 82) u85 85),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3848,(R (R Z6904 u70 70) u82 82),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4241 u20 20) u84 84) u120 120),Z7113,(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5055 u76 76) u120 120) u126 126),(R Z7748 u104 104),(R Z1154 u24 24)⟩,⟨Z2150,Z5762,Z2150,Z2150⟩,⟨(R u127 Z3249 127),(R (R Z6499 u94 94) u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4676,(R Z7234 u82 82),(R u15 Z302 15)⟩,⟨Z1366,(R Z5186 u126 126),Z1366,Z1366⟩,⟨Z2340,(R Z5859 u126 126),Z2340,Z2340⟩,⟨Z3465,(R Z6632 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z524 15),(R Z4819 u106 106),(R (R Z7425 u85 85) u99 99),(R u15 Z524 15)⟩,⟨(R Z1628 u24 24),(R (R Z5287 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z6060 u70 70) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3686,(R Z6818 u94 94),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4931 u20 20) u76 76) u84 84),Z7649,(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),Z5600,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2979,(R (R Z6208 u82 82) u104 104),Z2979,Z2979⟩,⟨Z3880,(R Z6972 u70 70),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4396 u106 106),Z7132,(R u65 Z65 65)⟩,⟨Z1265,Z5102,(R Z7775 u99 99),Z1265⟩,⟨(R Z2237 u99 99),Z5779,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u63 Z3267 63),Z6539,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z366,(R Z4720 u126 126),(R Z7253 u82 82),Z366⟩,⟨Z1401,(R (R Z5223 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2367,Z5907,Z2367,Z2367⟩,⟨Z3525,Z6670,Z3525,Z3525⟩⟩,⟨⟨Z587,Z4860,(R Z7452 u85 85),Z587⟩,⟨(R Z1733 u38 38),(R (R (R Z5304 u20 20) u84 84) u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2652,(R Z6084 u70 70),Z2652,Z2652⟩,⟨Z3725,(R Z6839 u99 99),Z3725,Z3725⟩⟩,⟨⟨(R u15 Z761 15),(R Z4979 u76 76),Z7677,(R u15 Z761 15)⟩,⟨Z1989,(R Z5645 u124 124),Z1989,Z1989⟩,⟨(R u63 Z3037 63),(R Z6258 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4028,(R Z6993 u70 70),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z141,Z4494,Z7158,Z141⟩,⟨Z1294,(R Z5136 u124 124),Z7804,Z1294⟩,⟨Z2254,(R Z5825 u120 120),Z2254,Z2254⟩,⟨Z3324,Z6566,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4748 u76 76) u120 120),(R (R Z7277 u82 82) u104 104),(R u65 Z437 65)⟩,⟨Z1456,(R (R Z5243 u20 20) u84 84),Z1456,Z1456⟩,⟨Z2454,Z5990,Z2454,Z2454⟩,⟨Z3589,(R Z6713 u70 70),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4886 u106 106) u120 120),Z7577,(R u79 Z656 79)⟩,⟨Z1821,(R Z5514 u106 106),Z1821,Z1821⟩,⟨(R u63 Z2815 63),Z6130,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3763,(R Z6868 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5013 u76 76),(R (R Z7701 u94 94) u99 99),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2048,(R Z5700 u124 124),Z2048,Z2048⟩,⟨Z3091,(R Z6312 u85 85),Z3091,Z3091⟩,⟨(R (R Z4116 u76 76) u124 124),(R Z7030 u70 70),(R (R Z4116 u76 76) u124 124),(R (R Z4116 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4208 u20 20) u84 84),(R (R Z7075 u85 85) u104 104),(R u1 Z12 1)⟩,⟨(R Z965 u84 84),(R Z5042 u76 76),(R Z7731 u94 94),(R Z965 u84 84)⟩,⟨Z2138,(R Z5734 u106 106),Z2138,Z2138⟩,⟨(R Z3201 u54 54),Z6454,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z201 1),Z4632,(R (R Z7216 u82 82) u94 94),(R u1 Z201 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5170 u124 124),Z7845,(R (R Z1335 u82 82) u94 94)⟩,⟨Z2300,(R (R Z5846 u106 106) u126 126),Z2300,Z2300⟩,⟨Z3418,Z6607,Z3418,Z3418⟩⟩,⟨⟨Z485,(R (R Z4776 u20 20) u84 84),(R Z7355 u104 104),Z485⟩,⟨(R Z1526 u22 22),(R (R (R Z5266 u20 20) u84 84) u124 124),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2515 49),(R Z6030 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3642,(R (R Z6755 u82 82) u99 99),Z3642,Z3642⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4916 u76 76),(R (R Z7636 u94 94) u104 104),(R (R Z721 u70 70) u94 94)⟩,⟨Z1860,Z5562,Z1860,Z1860⟩,⟨(R u113 Z2946 113),(R Z6188 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3859,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4248 u20 20) u84 84) u124 124),(R Z7118 u94 94),Z35⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5061 u20 20) u84 84),(R Z7753 u104 104),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2154,(R Z5766 u124 124),Z2154,Z2154⟩,⟨(R u127 Z3254 127),(R (R Z6508 u94 94) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4688 u124 124),(R (R (R Z7239 u82 82) u94 94) u99 99),(R u15 Z318 15)⟩,⟨Z1375,(R (R Z5191 u120 120) u126 126),Z1375,Z1375⟩,⟨Z2345,(R (R Z5867 u120 120) u126 126),Z2345,Z2345⟩,⟨Z3491,(R Z6643 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z551 79),(R Z4825 u126 126),(R Z7430 u85 85),(R u79 Z551 79)⟩,⟨(R u88 Z1649 88),(R (R (R Z5291 u20 20) u84 84) u126 126),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2596 49),(R (R Z6067 u70 70) u99 99),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3697,Z6823,Z3697,Z3697⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),(R Z7657 u99 99),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),Z5612,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2987,(R Z6220 u82 82),Z2987,Z2987⟩,⟨Z3884,(R Z6977 u70 70),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4444 u106 106),(R (R Z7138 u99 99) u104 104),(R u1 Z91 1)⟩,⟨Z1274,(R Z5108 u106 106),(R (R Z7779 u99 99) u104 104),Z1274⟩,⟨Z2242,(R Z5784 u124 124),Z2242,Z2242⟩,⟨(R u63 Z3271 63),(R Z6544 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4732 u124 124) u126 126),(R (R Z7259 u82 82) u99 99),(R u88 Z385 88)⟩,⟨Z1410,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1410,Z1410⟩,⟨(R u102 Z2383 102),Z5942,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3553,Z6676,Z3553,Z3553⟩⟩,⟨⟨Z591,(R Z4866 u124 124),(R Z7465 u85 85),Z591⟩,⟨(R Z1737 u38 38),(R (R (R Z5308 u20 20) u84 84) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2671 u20 20),(R Z6092 u70 70),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3735,Z6845,Z3735,Z3735⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4989 u76 76) u124 124),Z7684,(R u15 Z765 15)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5655,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u127 Z3062 127),(R Z6266 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4072 u76 76),(R Z6998 u70 70),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R Z4502 u120 120),Z7163,Z159⟩,⟨Z1298,(R Z5141 u106 106),Z7814,Z1298⟩,⟨Z2258,(R Z5830 u124 124),Z2258,Z2258⟩,⟨Z3328,(R Z6572 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z447 65),Z4754,(R Z7283 u82 82),(R u65 Z447 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5247 u20 20) u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2475,(R Z5995 u99 99),Z2475,Z2475⟩,⟨Z3601,(R (R Z6724 u70 70) u104 104),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z660 79),(R Z4891 u120 120),(R Z7584 u94 94),(R u79 Z660 79)⟩,⟨Z1825,(R Z5525 u106 106),Z1825,Z1825⟩,⟨(R u127 Z2852 127),(R Z6143 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3773,Z6875,Z3773,Z3773⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5017 u76 76),(R Z7708 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,Z5709,Z2083,Z2083⟩,⟨Z3096,(R Z6330 u85 85),Z3096,Z3096⟩,⟨Z4140,(R (R Z7042 u82 82) u94 94),Z4140,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4216 u20 20) u84 84),(R Z7100 u104 104),(R u65 Z21 65)⟩,⟨Z1038,(R Z5047 u76 76),(R Z7737 u99 99),Z1038⟩,⟨Z2142,Z5738,Z2142,Z2142⟩,⟨(R u63 Z3233 63),(R Z6467 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4648 u126 126),(R Z7226 u82 82),(R u65 Z238 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5175 u106 106) u120 120),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2312,(R (R (R Z5850 u106 106) u120 120) u124 124),Z2312,Z2312⟩,⟨Z3436,Z6612,Z3436,Z3436⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4780 u20 20) u84 84),(R Z7380 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5271 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6038 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3649,(R Z6761 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4922 u20 20) u76 76) u84 84),(R Z7640 u94 94),(R u15 Z730 15)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5569 u106 106) u120 120),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u113 Z2955 113),(R Z6196 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3864,(R Z6922 u70 70),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4340,(R Z7123 u94 94),(R u1 Z39 1)⟩,⟨Z1235,(R (R (R Z5066 u20 20) u84 84) u106 106),Z7758,Z1235⟩,⟨Z2189,(R Z5770 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3258 127),(R Z6519 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4701 u124 124),(R (R Z7244 u82 82) u94 94),(R u79 Z334 79)⟩,⟨Z1390,(R (R Z5211 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2351,(R (R (R Z5872 u120 120) u124 124) u126 126),Z2351,Z2351⟩,⟨Z3498,(R Z6652 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z562 u76 76),Z4845,(R (R (R Z7437 u85 85) u94 94) u104 104),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5295 u20 20) u84 84) u106 106) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6073 u70 70) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3704,(R Z6829 u94 94),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z752 79),(R Z4968 u76 76),Z7663,(R u79 Z752 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5626,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R (R (R Z3013 u114 114) u124 124) u126 126),(R Z6232 u82 82),(R (R (R Z3013 u114 114) u124 124) u126 126),(R (R (R Z3013 u114 114) u124 124) u126 126)⟩,⟨(R Z3976 u76 76),(R (R Z6984 u70 70) u94 94),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4460 u120 120),Z7146,(R u1 Z103 1)⟩,⟨Z1286,(R Z5112 u120 120),(R Z7788 u99 99),Z1286⟩,⟨Z2246,(R (R Z5788 u124 124) u126 126),Z2246,Z2246⟩,⟨(R u127 Z3300 127),Z6550,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4738 u76 76),(R (R Z7265 u82 82) u104 104),(R u1 Z408 1)⟩,⟨Z1421,(R (R (R Z5233 u20 20) u84 84) u124 124),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5960,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3561,Z6687,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z622 15),Z4878,(R (R Z7471 u85 85) u104 104),(R u15 Z622 15)⟩,⟨Z1782,(R (R (R (R Z5312 u20 20) u84 84) u124 124) u126 126),Z1782,Z1782⟩,⟨(R (R (R Z2697 u84 84) u114 114) u124 124),(R Z6104 u82 82),(R (R (R Z2697 u84 84) u114 114) u124 124),(R (R (R Z2697 u84 84) u114 114) u124 124)⟩,⟨Z3741,(R Z6853 u99 99),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z786 79),(R Z5004 u76 76),(R (R Z7690 u94 94) u104 104),(R u79 Z786 79)⟩,⟨(R Z2029 u99 99),(R Z5661 u124 124),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z3075,Z6278,Z3075,Z3075⟩,⟨(R Z4092 u76 76),(R Z7010 u70 70),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4522,(R Z7176 u82 82),(R Z166 u20 20)⟩,⟨Z1302,(R Z5147 u126 126),(R Z7823 u104 104),Z1302⟩,⟨Z2262,(R Z5834 u126 126),Z2262,Z2262⟩,⟨Z3359,(R Z6580 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z455,Z4760,(R Z7295 u85 85),Z455⟩,⟨Z1503,(R (R Z5253 u20 20) u84 84),Z1503,Z1503⟩,⟨Z2479,Z6000,Z2479,Z2479⟩,⟨Z3614,(R Z6737 u94 94),Z3614,Z3614⟩⟩,⟨⟨Z685,(R Z4898 u120 120),Z7592,Z685⟩,⟨Z1829,Z5534,Z1829,Z1829⟩,⟨(R (R Z2882 u24 24) u54 54),Z6152,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,⟨Z3800,(R Z6889 u70 70),Z3800,Z3800⟩⟩,⟨⟨(R Z888 u20 20),(R Z5030 u76 76),(R (R Z7714 u94 94) u104 104),(R Z888 u20 20)⟩,⟨Z2107,(R Z5714 u120 120),Z2107,Z2107⟩,⟨(R u63 Z3128 63),Z6410,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4160,(R Z7048 u82 82),Z4160,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z7109 u99 99),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z5051 u76 76) u120 120),Z7742,Z1129⟩,⟨Z2146,(R (R Z5750 u120 120) u124 124),Z2146,Z2146⟩,⟨(R u63 Z3239 63),Z6482,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4660 u106 106),(R Z7230 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨Z1349,Z5179,Z1349,Z1349⟩,⟨Z2327,(R Z5855 u124 124),Z2327,Z2327⟩,⟨Z3458,Z6625,Z3458,Z3458⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4799,(R Z7411 u85 85),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5275 u20 20) u84 84) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),(R Z6050 u70 70),(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3665,(R (R Z6786 u85 85) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4926 u20 20) u76 76) u84 84),(R Z7645 u104 104),(R u15 Z737 15)⟩,⟨Z1887,(R Z5581 u120 120),Z1887,Z1887⟩,⟨Z2965,(R Z6203 u82 82),Z2965,Z2965⟩,⟨Z3874,(R (R Z6938 u70 70) u85 85),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4364 u124 124),(R Z7128 u99 99),(R u1 Z43 1)⟩,⟨Z1259,(R (R (R Z5070 u20 20) u84 84) u120 120),Z7763,Z1259⟩,⟨Z2210,Z5774,Z2210,Z2210⟩,⟨(R u127 Z3263 127),(R Z6532 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4712 u120 120),(R Z7249 u82 82),(R u79 Z343 79)⟩,⟨Z1395,(R (R Z5218 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2358,(R Z5886 u82 82),Z2358,Z2358⟩,⟨Z3517,Z6660,Z3517,Z3517⟩⟩,⟨⟨Z580,Z4855,(R Z7445 u85 85),Z580⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5300 u20 20) u84 84) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6079 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3718,(R Z6834 u94 94),Z3718,Z3718⟩⟩,⟨⟨(R u79 Z757 79),(R Z4975 u76 76),(R Z7670 u104 104),(R u79 Z757 79)⟩,⟨Z1978,(R Z5634 u106 106),Z1978,Z1978⟩,⟨Z3018,Z6246,Z3018,Z3018⟩,⟨Z4000,(R (R Z6988 u70 70) u94 94),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4476,(R Z7153 u104 104),(R u65 Z117 65)⟩,⟨Z1290,Z5128,(R Z7799 u104 104),Z1290⟩,⟨Z2250,(R (R Z5820 u106 106) u120 120),Z2250,Z2250⟩,⟨Z3319,Z6556,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4744 u76 76) u106 106),(R (R Z7272 u82 82) u104 104),(R u1 Z423 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5237 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5982,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3577,Z6699,Z3577,Z3577⟩⟩,⟨⟨(R u79 Z645 79),(R Z4882 u126 126),(R Z7567 u94 94),(R u79 Z645 79)⟩,⟨Z1789,(R (R Z5493 u106 106) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2718 49),Z6120,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3759,Z6860,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z793 79),(R Z5008 u76 76),(R Z7694 u94 94),(R u79 Z793 79)⟩,⟨Z2038,(R Z5689 u106 106),Z2038,Z2038⟩,⟨Z3085,Z6292,Z3085,Z3085⟩,⟨(R Z4104 u76 76),(R (R Z7019 u70 70) u104 104),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4542 u120 120),(R (R (R Z7191 u82 82) u85 85) u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1306,Z5153,(R Z7829 u104 104),Z1306⟩,⟨Z2273,(R Z5838 u106 106),Z2273,Z2273⟩,⟨Z3378,(R Z6588 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z472,(R Z4765 u120 120),Z7333,Z472⟩,⟨Z1510,(R (R (R Z5257 u20 20) u84 84) u126 126),Z1510,Z1510⟩,⟨(R Z2502 u104 104),Z6008,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3618,Z6742,Z3618,Z3618⟩⟩,⟨⟨Z691,(R (R Z4902 u120 120) u126 126),(R Z7614 u104 104),Z691⟩,⟨Z1833,(R Z5540 u124 124),Z1833,Z1833⟩,⟨Z2912,Z6167,Z2912,Z2912⟩,⟨Z3830,(R Z6895 u70 70),Z3830,Z3830⟩⟩,⟨⟨Z935,(R (R Z5034 u76 76) u124 124),(R Z7719 u94 94),Z935⟩,⟨Z2125,Z5726,Z2125,Z2125⟩,⟨(R u127 Z3163 127),(R Z6424 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4176,Z7058,Z4176,Z4176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4194 u20 20) u84 84),(R (R Z7071 u85 85) u94 94),(R u1 Z5 1)⟩,⟨Z962,(R (R (R Z5039 u76 76) u106 106) u120 120),(R Z7726 u94 94),Z962⟩,⟨(R Z2134 u106 106),(R Z5731 u126 126),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3198 u54 54),Z6440,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z194,Z4574,(R (R Z7197 u82 82) u85 85),Z194⟩,⟨Z1318,Z5167,Z7839,Z1318⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5843 u106 106),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3399,(R Z6600 u99 99),Z3399,Z3399⟩⟩,⟨⟨Z481,(R (R Z4772 u20 20) u84 84),(R (R Z7346 u94 94) u104 104),Z481⟩,⟨(R Z1521 u22 22),(R (R Z5263 u20 20) u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2510 49),Z6020,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3637,(R Z6752 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4910 u76 76),(R Z7633 u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1838,(R Z5548 u120 120),Z1838,Z1838⟩,⟨(R u49 Z2932 49),(R (R Z6176 u82 82) u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3849,(R (R Z6905 u70 70) u82 82),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4242 u20 20) u84 84) u120 120),Z7114,(R u65 Z31 65)⟩,⟨(R u88 Z1161 88),(R (R Z5058 u20 20) u84 84),(R Z7749 u104 104),(R u88 Z1161 88)⟩,⟨Z2151,Z5763,Z2151,Z2151⟩,⟨(R u127 Z3250 127),(R (R Z6500 u94 94) u99 99),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4678,(R Z7235 u82 82),(R u15 Z308 15)⟩,⟨Z1369,(R Z5187 u120 120),Z1369,Z1369⟩,⟨Z2342,(R Z5864 u124 124),Z2342,Z2342⟩,⟨Z3467,(R Z6636 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z525 15),Z4820,(R Z7426 u85 85),(R u15 Z525 15)⟩,⟨Z1629,(R (R Z5288 u20 20) u84 84),Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R Z6062 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3689,Z6819,Z3689,Z3689⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4932 u20 20) u76 76) u84 84),Z7651,(R u79 Z745 79)⟩,⟨Z1897,Z5603,Z1897,Z1897⟩,⟨Z2981,(R Z6212 u82 82),Z2981,Z2981⟩,⟨Z3881,(R (R Z6973 u70 70) u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4400,Z7133,(R u65 Z70 65)⟩,⟨Z1268,Z5103,(R (R Z7776 u99 99) u104 104),Z1268⟩,⟨Z2238,(R Z5781 u124 124),Z2238,Z2238⟩,⟨(R u63 Z3268 63),Z6540,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4724 u120 120) u124 124),(R Z7254 u82 82),(R Z377 u24 24)⟩,⟨Z1404,(R (R Z5224 u20 20) u84 84),Z1404,Z1404⟩,⟨(R Z2370 u38 38),Z5915,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3536,Z6672,Z3536,Z3536⟩⟩,⟨⟨Z588,Z4862,(R (R Z7453 u85 85) u99 99),Z588⟩,⟨(R Z1734 u38 38),(R (R (R Z5305 u20 20) u84 84) u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2658,(R Z6087 u70 70),Z2658,Z2658⟩,⟨Z3726,(R Z6841 u104 104),Z3726,Z3726⟩⟩,⟨⟨(R u15 Z762 15),(R Z4980 u76 76),Z7678,(R u15 Z762 15)⟩,⟨Z2001,(R Z5647 u120 120),Z2001,Z2001⟩,⟨(R u127 Z3056 127),(R Z6260 u99 99),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4032,(R (R Z6994 u70 70) u104 104),Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z146,Z4496,Z7159,Z146⟩,⟨Z1295,(R Z5137 u126 126),Z7807,Z1295⟩,⟨Z2255,(R Z5826 u124 124),Z2255,Z2255⟩,⟨Z3325,Z6567,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4749 u76 76) u124 124),(R Z7278 u82 82),(R u65 Z440 65)⟩,⟨Z1470,(R (R (R Z5244 u20 20) u84 84) u120 120),Z1470,Z1470⟩,⟨Z2465,Z5991,Z2465,Z2465⟩,⟨Z3591,(R (R Z6714 u70 70) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4887 u106 106) u124 124),(R Z7578 u94 94),(R u79 Z657 79)⟩,⟨Z1822,(R Z5519 u124 124),Z1822,Z1822⟩,⟨(R u63 Z2826 63),Z6132,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3764,Z6870,Z3764,Z3764⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5014 u76 76) u106 106),(R (R Z7702 u94 94) u99 99),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2049,(R Z5704 u126 126),Z2049,Z2049⟩,⟨Z3092,(R (R Z6316 u85 85) u99 99),Z3092,Z3092⟩,⟨(R (R Z4120 u76 76) u126 126),(R Z7031 u70 70),(R (R Z4120 u76 76) u126 126),(R (R Z4120 u76 76) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4210 u20 20) u84 84),(R Z7079 u85 85),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z5043 u76 76),(R (R Z7734 u99 99) u104 104),(R Z966 u84 84)⟩,⟨Z2139,(R (R Z5735 u106 106) u120 120),Z2139,Z2139⟩,⟨(R Z3202 u54 54),(R Z6458 u99 99),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u1 Z206 1),Z4636,(R (R Z7220 u82 82) u104 104),(R u1 Z206 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5172 u106 106),Z7847,(R (R Z1336 u82 82) u94 94)⟩,⟨Z2301,(R (R Z5847 u106 106) u120 120),Z2301,Z2301⟩,⟨Z3420,Z6608,Z3420,Z3420⟩⟩,⟨⟨Z491,(R (R (R Z4777 u20 20) u84 84) u106 106),Z7356,Z491⟩,⟨Z1553,(R (R (R Z5267 u20 20) u84 84) u126 126),Z1553,Z1553⟩,⟨(R u49 Z2518 49),(R Z6032 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3644,(R Z6756 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4917 u76 76),(R Z7637 u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1864,(R Z5563 u120 120),Z1864,Z1864⟩,⟨(R u113 Z2947 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3860,(R (R Z6912 u70 70) u82 82),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4250 u20 20) u84 84) u126 126),(R (R Z7119 u94 94) u99 99),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5062 u20 20) u84 84),Z7754,(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2155,(R Z5767 u126 126),Z2155,Z2155⟩,⟨(R u127 Z3255 127),(R Z6512 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4692 u126 126),(R (R Z7240 u82 82) u94 94),(R u15 Z320 15)⟩,⟨Z1381,(R (R Z5192 u124 124) u126 126),Z1381,Z1381⟩,⟨Z2347,(R (R Z5869 u120 120) u124 124),Z2347,Z2347⟩,⟨Z3493,(R Z6644 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z555 79),Z4827,(R Z7431 u85 85),(R u79 Z555 79)⟩,⟨(R u88 Z1650 88),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2597 49),(R (R Z6068 u70 70) u99 99),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3699,Z6824,Z3699,Z3699⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z4936 u20 20) u76 76) u84 84) u126 126),(R Z7659 u99 99),(R u79 Z749 79)⟩,⟨(R Z1923 u117 117),Z5613,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2989,(R Z6222 u82 82),Z2989,Z2989⟩,⟨Z3885,(R Z6978 u70 70),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4448,(R Z7139 u99 99),(R u1 Z92 1)⟩,⟨Z1282,Z5109,(R (R Z7781 u99 99) u104 104),Z1282⟩,⟨Z2243,(R Z5785 u126 126),Z2243,Z2243⟩,⟨(R u63 Z3272 63),Z6546,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4733 u76 76),(R (R Z7260 u82 82) u99 99),(R u88 Z396 88)⟩,⟨Z1413,(R (R Z5229 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u102 Z2389 102),(R Z5955 u70 70),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3557,Z6679,Z3557,Z3557⟩⟩,⟨⟨Z618,(R Z4867 u126 126),(R (R Z7468 u85 85) u104 104),Z618⟩,⟨(R u102 Z1751 102),(R (R (R Z5309 u20 20) u84 84) u126 126),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R Z2694 u114 114) u120 120) u124 124),(R Z6098 u70 70),(R (R (R Z2694 u114 114) u120 120) u124 124),(R (R (R Z2694 u114 114) u120 120) u124 124)⟩,⟨Z3737,Z6847,Z3737,Z3737⟩⟩,⟨⟨(R u15 Z766 15),(R Z4991 u76 76),Z7686,(R u15 Z766 15)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z5656 u106 106),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u127 Z3063 127),(R Z6268 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4076 u76 76),(R Z7000 u70 70),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4504 u120 120),Z7166,(R Z162 u20 20)⟩,⟨Z1299,Z5144,(R Z7818 u104 104),Z1299⟩,⟨Z2259,(R Z5831 u126 126),Z2259,Z2259⟩,⟨Z3351,(R (R Z6574 u99 99) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z449 65),Z4756,(R Z7286 u82 82),(R u65 Z449 65)⟩,⟨(R Z1496 u94 94),(R (R Z5248 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2476,(R Z5996 u99 99),Z2476,Z2476⟩,⟨Z3602,(R Z6727 u70 70),Z3602,Z3602⟩⟩,⟨⟨Z669,Z4894,(R Z7587 u94 94),Z669⟩,⟨Z1826,Z5528,Z1826,Z1826⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z6144 u104 104),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,⟨Z3774,Z6877,Z3774,Z3774⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z5018 u76 76) u120 120),(R Z7709 u94 94),(R (R Z885 u20 20) u22 22)⟩,⟨Z2084,(R Z5710 u106 106),Z2084,Z2084⟩,⟨Z3097,(R Z6336 u85 85),Z3097,Z3097⟩,⟨Z4142,(R Z7043 u82 82),Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4222 u20 20) u84 84),Z7106,(R u65 Z22 65)⟩,⟨(R Z1044 u22 22),(R (R Z5048 u76 76) u120 120),(R Z7738 u99 99),(R Z1044 u22 22)⟩,⟨Z2143,(R Z5741 u124 124),Z2143,Z2143⟩,⟨(R u63 Z3234 63),Z6472,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4652 u106 106),(R (R Z7227 u82 82) u94 94),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5176 u106 106) u124 124),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2318,(R (R (R Z5851 u106 106) u120 120) u126 126),Z2318,Z2318⟩,⟨Z3437,Z6615,Z3437,Z3437⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4781 u20 20) u84 84) u120 120),(R Z7382 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5272 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6040 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3651,(R Z6772 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z7642 u94 94),(R u15 Z731 15)⟩,⟨(R Z1868 u99 99),(R (R Z5571 u106 106) u126 126),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2956 113),(R (R Z6198 u82 82) u99 99),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3866,(R (R Z6925 u70 70) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4344 u106 106),(R Z7124 u94 94),(R u1 Z40 1)⟩,⟨Z1236,(R (R Z5067 u20 20) u84 84),Z7759,Z1236⟩,⟨Z2191,(R (R Z5771 u106 106) u120 120),Z2191,Z2191⟩,⟨(R u127 Z3259 127),(R Z6520 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4703 u124 124),(R (R Z7245 u82 82) u94 94),(R u79 Z335 79)⟩,⟨Z1392,(R (R Z5212 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2352,(R Z5879 u70 70),Z2352,Z2352⟩,⟨Z3500,Z6654,Z3500,Z3500⟩⟩,⟨⟨Z567,(R Z4848 u126 126),(R (R Z7439 u85 85) u94 94),Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5296 u20 20) u84 84) u106 106) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6075 u70 70) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3706,(R (R Z6830 u94 94) u99 99),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z753 79),(R Z4969 u76 76),(R Z7667 u104 104),(R u79 Z753 79)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5628,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R (R (R Z3015 u106 106) u114 114) u124 124),(R Z6234 u85 85),(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R (R Z3015 u106 106) u114 114) u124 124)⟩,⟨Z3980,(R (R (R Z6985 u70 70) u94 94) u104 104),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4464 u124 124),Z7149,(R u1 Z104 1)⟩,⟨Z1287,(R Z5114 u126 126),(R Z7795 u99 99),Z1287⟩,⟨Z2247,(R Z5817 u106 106),Z2247,Z2247⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z6551,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4740 u76 76),(R Z7266 u82 82),(R u1 Z411 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5234 u20 20) u84 84) u126 126),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3566,Z6688,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z632 15),Z4879,(R (R Z7473 u85 85) u104 104),(R u15 Z632 15)⟩,⟨Z1786,(R Z5447 u106 106),Z1786,Z1786⟩,⟨(R (R (R (R Z2699 u84 84) u114 114) u120 120) u124 124),Z6106,(R (R (R (R Z2699 u84 84) u114 114) u120 120) u124 124),(R (R (R (R Z2699 u84 84) u114 114) u120 120) u124 124)⟩,⟨Z3746,(R Z6855 u99 99),Z3746,Z3746⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5005 u76 76) u106 106),(R Z7691 u94 94),(R u79 Z787 79)⟩,⟨Z2035,(R Z5671 u126 126),Z2035,Z2035⟩,⟨Z3079,Z6280,Z3079,Z3079⟩,⟨(R (R Z4096 u76 76) u106 106),(R (R Z7016 u70 70) u104 104),(R (R Z4096 u76 76) u106 106),(R (R Z4096 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4526 u106 106),(R (R Z7177 u82 82) u94 94),(R Z167 u20 20)⟩,⟨Z1303,Z5149,(R Z7824 u104 104),Z1303⟩,⟨Z2263,(R (R Z5835 u120 120) u124 124),Z2263,Z2263⟩,⟨Z3372,(R Z6583 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z459,(R Z4761 u106 106),(R Z7299 u85 85),Z459⟩,⟨Z1504,(R (R Z5254 u20 20) u84 84),Z1504,Z1504⟩,⟨Z2492,(R Z6002 u104 104),Z2492,Z2492⟩,⟨Z3615,Z6738,Z3615,Z3615⟩⟩,⟨⟨Z688,(R Z4899 u124 124),Z7593,Z688⟩,⟨Z1830,(R Z5535 u106 106),Z1830,Z1830⟩,⟨(R (R Z2883 u24 24) u54 54),Z6156,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,⟨Z3823,(R (R Z6890 u70 70) u94 94),Z3823,Z3823⟩⟩,⟨⟨(R Z889 u22 22),(R Z5031 u76 76),(R (R Z7715 u94 94) u104 104),(R Z889 u22 22)⟩,⟨Z2108,(R Z5715 u124 124),Z2108,Z2108⟩,⟨(R u63 Z3136 63),Z6412,(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨(R Z4164 u106 106),(R Z7049 u82 82),(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4234 u20 20) u84 84),Z7110,(R u65 Z26 65)⟩,⟨Z1141,(R (R Z5052 u76 76) u124 124),Z7743,Z1141⟩,⟨Z2147,(R (R Z5751 u120 120) u126 126),Z2147,Z2147⟩,⟨(R u63 Z3242 63),(R Z6494 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4664 u106 106) u120 120),(R (R Z7231 u82 82) u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1350,(R Z5182 u126 126),Z1350,Z1350⟩,⟨Z2328,(R Z5856 u126 126),Z2328,Z2328⟩,⟨Z3460,Z6627,Z3460,Z3460⟩⟩,⟨⟨Z512,Z4815,(R (R Z7416 u85 85) u104 104),Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5276 u20 20) u84 84) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6054 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3666,(R Z6789 u85 85),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4927 u20 20) u76 76) u84 84),Z7646,(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R Z5583 u126 126),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2968,(R Z6204 u82 82),Z2968,Z2968⟩,⟨Z3875,(R Z6959 u70 70),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4368 u126 126),Z7129,(R u1 Z44 1)⟩,⟨Z1260,(R (R (R Z5071 u20 20) u84 84) u124 124),Z7765,Z1260⟩,⟨Z2212,Z5775,Z2212,Z2212⟩,⟨Z3264,(R Z6534 u99 99),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z344 79),(R Z4714 u124 124),(R (R Z7250 u82 82) u104 104),(R u79 Z344 79)⟩,⟨Z1397,(R (R (R Z5219 u20 20) u84 84) u120 120),Z1397,Z1397⟩,⟨Z2360,(R Z5895 u85 85),Z2360,Z2360⟩,⟨Z3519,Z6663,Z3519,Z3519⟩⟩,⟨⟨Z581,(R Z4856 u120 120),(R (R Z7446 u85 85) u104 104),Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5301 u20 20) u84 84) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6080 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3719,(R Z6835 u94 94),Z3719,Z3719⟩⟩,⟨⟨Z758,(R (R Z4976 u76 76) u120 120),(R Z7672 u104 104),Z758⟩,⟨Z1980,(R (R Z5635 u106 106) u120 120),Z1980,Z1980⟩,⟨(R u63 Z3023 63),(R Z6250 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z4004,(R (R Z6989 u70 70) u94 94),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4484,(R Z7154 u104 104),(R u65 Z126 65)⟩,⟨Z1291,(R Z5131 u106 106),(R Z7800 u104 104),Z1291⟩,⟨Z2251,(R (R Z5821 u106 106) u124 124),Z2251,Z2251⟩,⟨Z3320,Z6558,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z424 1),(R Z4745 u76 76),(R (R Z7273 u82 82) u104 104),(R u1 Z424 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5239 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5984,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3578,Z6700,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z646 79),(R Z4883 u106 106),Z7568,(R u79 Z646 79)⟩,⟨Z1818,(R Z5501 u124 124),Z1818,Z1818⟩,⟨(R u49 Z2719 49),Z6124,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3760,(R Z6864 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5009 u76 76) u120 120),(R Z7696 u94 94),(R u79 Z794 79)⟩,⟨Z2039,(R (R Z5691 u106 106) u124 124),Z2039,Z2039⟩,⟨Z3086,(R Z6302 u85 85),Z3086,Z3086⟩,⟨(R Z4106 u76 76),(R (R Z7021 u70 70) u104 104),(R Z4106 u76 76),(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4550 u126 126),(R (R Z7192 u82 82) u85 85),(R Z190 u84 84)⟩,⟨Z1307,(R Z5154 u120 120),(R Z7831 u104 104),Z1307⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5839 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3380,(R Z6591 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z474,(R Z4766 u124 124),(R Z7336 u104 104),Z474⟩,⟨Z1512,(R (R Z5258 u20 20) u84 84),Z1512,Z1512⟩,⟨Z2503,Z6011,Z2503,Z2503⟩,⟨Z3619,Z6744,Z3619,Z3619⟩⟩,⟨⟨Z694,(R (R Z4903 u124 124) u126 126),Z7619,Z694⟩,⟨Z1834,(R Z5541 u126 126),Z1834,Z1834⟩,⟨(R u49 Z2920 49),Z6168,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3831,(R Z6898 u70 70),Z3831,Z3831⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5035 u76 76) u126 126),(R Z7720 u94 94),(R Z940 u20 20)⟩,⟨Z2128,Z5727,Z2128,Z2128⟩,⟨(R u127 Z3166 127),Z6428,(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4178 u120 120),(R Z7061 u104 104),(R Z4178 u120 120),(R Z4178 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4198 u20 20) u84 84),(R Z7072 u85 85),(R u1 Z8 1)⟩,⟨Z963,(R (R (R Z5040 u76 76) u106 106) u124 124),(R Z7727 u94 94),Z963⟩,⟨Z2135,(R Z5732 u106 106),Z2135,Z2135⟩,⟨(R Z3199 u54 54),Z6448,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4624 u106 106),(R (R Z7201 u82 82) u85 85),(R u1 Z199 1)⟩,⟨Z1324,Z5168,Z7841,Z1324⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z5844 u106 106) u120 120),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3412,(R Z6603 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z483,(R (R Z4773 u20 20) u84 84),(R Z7349 u94 94),Z483⟩,⟨(R Z1522 u22 22),(R (R Z5264 u20 20) u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2511 49),Z6027,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3639,(R (R Z6753 u82 82) u94 94),Z3639,Z3639⟩⟩,⟨⟨(R Z719 u70 70),(R Z4911 u76 76),(R (R Z7634 u94 94) u99 99),(R Z719 u70 70)⟩,⟨Z1858,(R Z5550 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2940 113),(R Z6184 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3854,(R (R (R Z6906 u70 70) u82 82) u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4243 u20 20) u84 84) u120 120),Z7115,(R u65 Z32 65)⟩,⟨(R u88 Z1162 88),(R (R Z5059 u20 20) u84 84),(R Z7750 u104 104),(R u88 Z1162 88)⟩,⟨Z2152,Z5764,Z2152,Z2152⟩,⟨(R u127 Z3252 127),(R Z6503 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4680,(R Z7237 u82 82),(R u15 Z309 15)⟩,⟨Z1370,(R Z5188 u124 124),Z1370,Z1370⟩,⟨Z2343,(R Z5865 u126 126),Z2343,Z2343⟩,⟨Z3488,(R Z6639 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z531 15),Z4822,(R (R Z7427 u85 85) u104 104),(R u15 Z531 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5289 u20 20) u84 84) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),(R Z6063 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3690,(R Z6820 u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4933 u20 20) u76 76) u84 84),(R (R Z7653 u99 99) u104 104),(R u79 Z746 79)⟩,⟨(R u102 Z1899 102),(R Z5606 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2984,(R Z6214 u82 82),Z2984,Z2984⟩,⟨Z3882,(R Z6974 u70 70),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4420 u126 126),Z7134,(R (R Z87 u70 70) u82 82)⟩,⟨Z1271,Z5104,(R (R Z7777 u99 99) u104 104),Z1271⟩,⟨(R Z2240 u99 99),(R Z5782 u126 126),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u63 Z3269 63),(R Z6541 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4726 u120 120) u126 126),(R Z7256 u82 82),(R Z378 u24 24)⟩,⟨Z1406,(R (R Z5225 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u102 Z2376 102),Z5922,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3542,Z6674,Z3542,Z3542⟩⟩,⟨⟨Z589,Z4864,(R (R Z7461 u85 85) u104 104),Z589⟩,⟨(R Z1735 u38 38),(R (R (R Z5306 u20 20) u84 84) u126 126),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,(R Z6088 u70 70),Z2664,Z2664⟩,⟨Z3729,Z6842,Z3729,Z3729⟩⟩,⟨⟨(R u15 Z763 15),(R Z4983 u76 76),Z7679,(R u15 Z763 15)⟩,⟨Z2002,(R (R Z5651 u120 120) u126 126),Z2002,Z2002⟩,⟨(R u127 Z3057 127),Z6262,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4048 u126 126),(R Z6995 u70 70),(R Z4048 u126 126),(R Z4048 u126 126)⟩⟩⟩,⟨⟨⟨Z148,Z4498,Z7160,Z148⟩,⟨Z1296,Z5138,Z7808,Z1296⟩,⟨Z2256,(R Z5827 u126 126),Z2256,Z2256⟩,⟨Z3326,Z6568,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4750 u76 76) u126 126),(R Z7279 u82 82),(R u65 Z441 65)⟩,⟨Z1471,(R (R (R Z5245 u20 20) u84 84) u124 124),Z1471,Z1471⟩,⟨Z2468,Z5992,Z2468,Z2468⟩,⟨Z3593,(R (R Z6720 u70 70) u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4888 u106 106) u126 126),(R (R Z7581 u94 94) u104 104),(R u79 Z658 79)⟩,⟨Z1823,(R Z5520 u126 126),Z1823,Z1823⟩,⟨(R u127 Z2849 127),(R Z6136 u99 99),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,Z6873,Z3765,Z3765⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5015 u76 76),(R (R Z7705 u94 94) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,(R (R Z5706 u120 120) u126 126),Z2050,Z2050⟩,⟨Z3094,(R Z6318 u85 85),Z3094,Z3094⟩,⟨(R (R Z4122 u20 20) u84 84),(R Z7040 u82 82),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4212 u20 20) u84 84),Z7095,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R Z5044 u76 76) u120 120),(R Z7735 u99 99),(R Z967 u84 84)⟩,⟨Z2140,(R (R Z5736 u106 106) u124 124),Z2140,Z2140⟩,⟨(R Z3203 u54 54),(R Z6460 u99 99),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4640 u120 120),(R Z7222 u82 82),(R u1 Z207 1)⟩,⟨(R Z1337 u94 94),(R Z5173 u106 106),Z7850,(R Z1337 u94 94)⟩,⟨Z2302,(R (R Z5848 u106 106) u124 124),Z2302,Z2302⟩,⟨Z3432,Z6610,Z3432,Z3432⟩⟩,⟨⟨Z502,(R (R Z4778 u20 20) u84 84),Z7357,Z502⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5269 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6034 u70 70) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3645,(R (R Z6757 u82 82) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z4918 u76 76) u120 120),(R Z7638 u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5566 u106 106),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u113 Z2952 113),(R Z6194 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3861,(R (R Z6916 u70 70) u82 82),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4252 u20 20) u84 84) u126 126),(R Z7120 u94 94),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5063 u20 20) u84 84),Z7755,(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2156,(R Z5768 u106 106),Z2156,Z2156⟩,⟨(R u127 Z3256 127),(R Z6514 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4696,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u79 Z328 79)⟩,⟨Z1388,(R (R Z5208 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2348,(R (R Z5870 u120 120) u126 126),Z2348,Z2348⟩,⟨Z3495,(R Z6650 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z556 79),(R Z4836 u124 124),(R (R Z7434 u85 85) u94 94),(R u79 Z556 79)⟩,⟨(R Z1655 u94 94),(R (R (R Z5293 u20 20) u84 84) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2598 49),(R Z6071 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3701,Z6826,Z3701,Z3701⟩⟩,⟨⟨(R u79 Z750 79),(R Z4966 u76 76),(R Z7660 u104 104),(R u79 Z750 79)⟩,⟨(R u102 Z1955 102),(R Z5614 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2990,(R Z6224 u82 82),Z2990,Z2990⟩,⟨Z3886,(R (R Z6982 u70 70) u94 94),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4452,(R Z7144 u99 99),(R u1 Z100 1)⟩,⟨Z1283,Z5110,(R Z7786 u99 99),Z1283⟩,⟨Z2244,(R (R Z5786 u120 120) u124 124),Z2244,Z2244⟩,⟨(R u63 Z3273 63),Z6547,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R (R Z4734 u20 20) u76 76) u84 84),(R (R Z7262 u82 82) u99 99),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1416 u20 20),(R (R Z5231 u20 20) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z5956 u70 70),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3559,Z6680,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z620 15),(R Z4876 u106 106),(R (R Z7469 u85 85) u104 104),(R u15 Z620 15)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R (R (R Z5310 u20 20) u84 84) u120 120) u124 124),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R (R (R Z2695 u84 84) u114 114) u120 120) u124 124),(R Z6099 u70 70),(R (R (R (R Z2695 u84 84) u114 114) u120 120) u124 124),(R (R (R (R Z2695 u84 84) u114 114) u120 120) u124 124)⟩,⟨Z3738,(R (R Z6849 u99 99) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5001 u76 76) u126 126),(R (R Z7688 u94 94) u99 99),(R u15 Z767 15)⟩,⟨(R Z2027 u104 104),Z5659,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3068 u124 124),Z6272,(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨(R Z4078 u76 76),(R (R (R Z7002 u70 70) u99 99) u104 104),(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4510 u126 126),Z7169,(R Z164 u20 20)⟩,⟨Z1300,(R Z5145 u120 120),(R Z7819 u104 104),Z1300⟩,⟨Z2260,(R Z5832 u120 120),Z2260,Z2260⟩,⟨Z3352,(R (R Z6575 u99 99) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z450 65),Z4757,(R Z7289 u82 82),(R u65 Z450 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R (R Z5251 u20 20) u84 84) u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2477,Z5998,Z2477,Z2477⟩,⟨Z3603,(R Z6731 u82 82),Z3603,Z3603⟩⟩,⟨⟨Z671,(R Z4896 u124 124),Z7589,Z671⟩,⟨Z1827,(R Z5531 u126 126),Z1827,Z1827⟩,⟨Z2876,Z6148,Z2876,Z2876⟩,⟨Z3794,Z6882,Z3794,Z3794⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R Z5019 u76 76) u124 124),(R (R Z7712 u94 94) u104 104),(R (R Z886 u20 20) u22 22)⟩,⟨Z2104,Z5712,Z2104,Z2104⟩,⟨Z3124,Z6404,Z3124,Z3124⟩,⟨Z4144,(R (R Z7046 u82 82) u104 104),Z4144,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4224 u20 20) u84 84),(R Z7107 u94 94),(R u65 Z23 65)⟩,⟨(R Z1046 u22 22),(R (R Z5049 u76 76) u124 124),(R Z7740 u99 99),(R Z1046 u22 22)⟩,⟨Z2144,(R Z5747 u120 120),Z2144,Z2144⟩,⟨(R u63 Z3235 63),Z6474,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4656 u106 106),(R Z7228 u82 82),(R Z268 u22 22)⟩,⟨Z1341,(R (R Z5177 u106 106) u126 126),Z1341,Z1341⟩,⟨Z2319,(R (R (R Z5852 u106 106) u124 124) u126 126),Z2319,Z2319⟩,⟨Z3452,Z6616,Z3452,Z3452⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4782 u20 20) u84 84) u124 124),Z7387,(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5273 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6042 u70 70) u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3661,(R Z6783 u85 85),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z7643 u99 99),(R u15 Z734 15)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5576 u126 126),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z6200 u82 82) u99 99),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3868,(R (R Z6934 u70 70) u85 85),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4356,(R Z7125 u94 94),(R u1 Z41 1)⟩,⟨Z1256,(R (R Z5068 u20 20) u84 84),Z7760,Z1256⟩,⟨Z2203,(R (R Z5772 u106 106) u124 124),Z2203,Z2203⟩,⟨(R u127 Z3260 127),(R Z6524 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4704 u124 124),(R (R Z7247 u82 82) u94 94),(R u79 Z340 79)⟩,⟨Z1393,(R (R Z5214 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2354,Z5882,Z2354,Z2354⟩,⟨Z3505,Z6655,Z3505,Z3505⟩⟩,⟨⟨Z576,Z4849,(R (R Z7440 u85 85) u94 94),Z576⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5297 u20 20) u84 84) u106 106) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6076 u70 70) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3708,(R (R Z6832 u94 94) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z754 79),(R Z4971 u76 76),(R Z7668 u104 104),(R u79 Z754 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R Z5629 u120 120),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R (R (R Z3016 u106 106) u114 114) u126 126),Z6242,(R (R (R Z3016 u106 106) u114 114) u126 126),(R (R (R Z3016 u106 106) u114 114) u126 126)⟩,⟨(R (R Z3982 u20 20) u84 84),(R (R Z6986 u70 70) u94 94),(R (R Z3982 u20 20) u84 84),(R (R Z3982 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4468 u126 126),Z7151,(R u65 Z115 65)⟩,⟨Z1288,Z5122,(R Z7797 u104 104),Z1288⟩,⟨Z2248,(R Z5818 u106 106),Z2248,Z2248⟩,⟨Z3317,Z6552,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z414 1),(R Z4741 u76 76),(R Z7267 u82 82),(R u1 Z414 1)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5235 u20 20) u84 84),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5968,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3572,Z6691,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z633 15),(R Z4880 u120 120),(R Z7479 u85 85),(R u15 Z633 15)⟩,⟨Z1787,(R Z5457 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2712 49),Z6108,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3756,(R Z6856 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z788 79),(R Z5006 u76 76),(R Z7692 u94 94),(R u79 Z788 79)⟩,⟨Z2036,(R Z5680 u106 106),Z2036,Z2036⟩,⟨Z3082,Z6282,Z3082,Z3082⟩,⟨(R Z4098 u76 76),(R (R Z7017 u70 70) u104 104),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨Z174,Z4534,(R Z7183 u82 82),Z174⟩,⟨Z1304,(R Z5150 u106 106),(R Z7826 u104 104),Z1304⟩,⟨Z2264,(R (R Z5836 u120 120) u126 126),Z2264,Z2264⟩,⟨Z3375,(R Z6584 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z465,Z4763,Z7320,Z465⟩,⟨Z1506,(R (R (R Z5255 u20 20) u84 84) u120 120),Z1506,Z1506⟩,⟨Z2493,(R Z6003 u104 104),Z2493,Z2493⟩,⟨Z3616,(R Z6739 u99 99),Z3616,Z3616⟩⟩,⟨⟨Z689,(R Z4900 u126 126),(R Z7612 u104 104),Z689⟩,⟨Z1831,Z5538,Z1831,Z1831⟩,⟨(R Z2884 u24 24),Z6159,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3826,(R Z6891 u70 70),Z3826,Z3826⟩⟩,⟨⟨Z917,(R Z5032 u76 76),(R (R Z7717 u94 94) u104 104),Z917⟩,⟨Z2109,(R Z5716 u126 126),Z2109,Z2109⟩,⟨(R u63 Z3140 63),(R Z6416 u99 99),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4168,(R Z7050 u82 82),Z4168,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4236 u20 20) u84 84),(R Z7111 u104 104),(R u65 Z27 65)⟩,⟨Z1142,(R (R Z5053 u76 76) u126 126),Z7744,Z1142⟩,⟨Z2148,(R (R Z5752 u124 124) u126 126),Z2148,Z2148⟩,⟨(R u63 Z3247 63),(R Z6495 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4668 u106 106) u124 124),(R Z7232 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1356,Z5183,Z1356,Z1356⟩,⟨Z2338,(R Z5857 u120 120),Z2338,Z2338⟩,⟨Z3463,(R Z6630 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z518 15),Z4816,(R (R Z7423 u85 85) u94 94),(R u15 Z518 15)⟩,⟨Z1606,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2544 49),(R Z6056 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3668,(R Z6790 u85 85),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4929 u20 20) u76 76) u84 84),Z7647,(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),(R (R Z5585 u120 120) u126 126),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2977,(R (R Z6206 u82 82) u104 104),Z2977,Z2977⟩,⟨Z3876,(R (R Z6964 u70 70) u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4374,(R Z7130 u104 104),(R u1 Z45 1)⟩,⟨Z1262,(R (R (R Z5072 u20 20) u84 84) u126 126),Z7767,Z1262⟩,⟨Z2214,(R Z5776 u120 120),Z2214,Z2214⟩,⟨(R u63 Z3265 63),(R Z6535 u99 99),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4716 u124 124),(R Z7251 u82 82),(R u79 Z346 79)⟩,⟨Z1398,(R (R (R Z5220 u20 20) u84 84) u124 124),Z1398,Z1398⟩,⟨Z2361,Z5902,Z2361,Z2361⟩,⟨Z3521,Z6664,Z3521,Z3521⟩⟩,⟨⟨Z585,(R Z4857 u124 124),(R Z7448 u85 85),Z585⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5302 u20 20) u84 84) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u99 99),(R Z6082 u70 70),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3722,(R Z6836 u94 94),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4977 u76 76) u124 124),Z7673,(R u15 Z759 15)⟩,⟨Z1983,Z5638,Z1983,Z1983⟩,⟨(R u63 Z3024 63),Z6254,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4020,(R (R Z6991 u70 70) u94 94),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4488 u106 106),(R Z7155 u104 104),(R u65 Z128 65)⟩,⟨Z1292,Z5134,(R Z7802 u104 104),Z1292⟩,⟨Z2252,(R (R Z5822 u106 106) u126 126),Z2252,Z2252⟩,⟨Z3321,Z6559,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z426 1),(R Z4746 u76 76),(R (R Z7274 u82 82) u104 104),(R u1 Z426 1)⟩,⟨Z1447,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3579,Z6707,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z647 79),(R Z4884 u106 106),(R Z7571 u104 104),(R u79 Z647 79)⟩,⟨Z1819,Z5509,Z1819,Z1819⟩,⟨Z2806,(R Z6127 u94 94),Z2806,Z2806⟩,⟨Z3761,(R Z6865 u104 104),Z3761,Z3761⟩⟩,⟨⟨Z811,(R (R Z5010 u76 76) u124 124),(R (R (R Z7698 u94 94) u99 99) u104 104),Z811⟩,⟨Z2040,(R (R Z5692 u106 106) u126 126),Z2040,Z2040⟩,⟨Z3087,(R (R Z6308 u85 85) u94 94),Z3087,Z3087⟩,⟨(R Z4108 u76 76),(R Z7026 u70 70),(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4564 u106 106),(R (R Z7194 u82 82) u85 85),(R (R Z191 u76 76) u84 84)⟩,⟨Z1308,(R Z5156 u126 126),Z7833,Z1308⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5840 u106 106) u120 120),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3394,(R Z6592 u99 99),Z3394,Z3394⟩⟩,⟨⟨Z475,(R Z4767 u126 126),Z7338,Z475⟩,⟨Z1513,(R (R Z5260 u20 20) u84 84),Z1513,Z1513⟩,⟨(R Z2504 u104 104),Z6012,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3620,Z6745,Z3620,Z3620⟩⟩,⟨⟨Z695,(R (R (R Z4904 u20 20) u76 76) u84 84),Z7623,Z695⟩,⟨Z1835,Z5543,Z1835,Z1835⟩,⟨(R u49 Z2921 49),(R Z6170 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3832,(R Z6900 u70 70),Z3832,Z3832⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5036 u76 76) u106 106),(R Z7722 u94 94),(R Z941 u20 20)⟩,⟨(R Z2130 u106 106),Z5728,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3175 u117 117) u126 126),Z6430,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩,⟨(R Z4184 u124 124),Z7062,(R Z4184 u124 124),(R Z4184 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27900 ok27900)
