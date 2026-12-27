import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s34650 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326235) (lf 972854492306014220) (lf 90117)) (node (lf 10551816850932691550222) (lf 1135002774548742190) (lf 118754235842616) (lf 10551816850932691550222)) (node (lf 50033081294923) (lf 8855247889082935050268) (lf 50033081294923) (lf 50033081294923)) (node (lf 6912794663) (lf 1004423673115541524) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499205) (lf 3162439) (lf 115458653700116) (lf 110510650499205)) (node (lf 90068884532266470469812234) (lf 1080983770423492698) (lf 129756465823826) (lf 90068884532266470469812234)) (node (lf 47834460741651) (lf 1080973869248479276) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584211047) (lf 1004421477447696454) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 3252619) (lf 111061680865316) (lf 13892706443)) (node (lf 16443154611) (lf 9150503874056812068880) (lf 16443154611) (lf 16443154611)) (node (lf 48934106603545) (lf 9150485879449511854132) (lf 48934106603545) (lf 48934106603545)) (node (lf 1117027414004498612) (lf 747672308692598792) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429642899) (lf 138551552344088) (lf 891806191687614506) (lf 14429642899)) (node (lf 680003) (lf 1135007169977434136) (lf 680003) (lf 680003)) (node (lf 68725718556701) (lf 927853679062138956) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227553884) (lf 666609717644263436) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 1597579) (lf 3260709) (lf 7969732111551181389844) (lf 1597579)) (node (lf 352291) (lf 918841538581725238) (lf 8707773037675025088580) (lf 352291)) (node (lf 8634058123378647646346) (lf 7600977378459460927516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121032777) (lf 1099000915631702052) (lf 8121032777) (lf 8121032777))) (node (node (lf 11476787339) (lf 3277139) (lf 8707854076080038838292) (lf 11476787339)) (node (lf 1433647) (lf 981863889643962384) (lf 8707854110164899299410) (lf 1433647)) (node (lf 1089990970752647314) (lf 136347495596076) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 62129856946281) (lf 1004421478253002834) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 3359103) (lf 990882084955062308) (lf 79724123619464)) (node (lf 135801968418983) (lf 85767544340504) (lf 135801968418983) (lf 135801968418983)) (node (lf 103972048106303450790821912) (lf 9298122882434240004148) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16577781943) (lf 97865662087176) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054252200188107210760) (lf 85767544659996) (lf 882803388063350834) (lf 84628054252200188107210760)) (node (lf 125907840311429) (lf 963882476215304216) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585337443753328672) (lf 1117005965339295822) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1007727) (lf 747674507715854348) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 7969759133148945661972) (lf 11074084997)) (node (lf 3154436103) (lf 927851487487967304) (lf 990899677141106756) (lf 3154436103)) (node (lf 121509793849541) (lf 9298140883638609985564) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 1004418177033715754) (lf 16846250187) (lf 16846250187))) (node (node (lf 42334217805837) (lf 3539291) (lf 7748398213060121411620) (lf 42334217805837)) (node (lf 1433745) (lf 900799095143497744) (lf 1433745) (lf 1433745)) (node (lf 48933972254741) (lf 900815588623450158) (lf 48933972254741) (lf 48933972254741)) (node (lf 7718199347) (lf 7305541231908302716936) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 878301992559493136) (lf 7748515307749944885286) (lf 14161436819)) (node (lf 66524279119897) (lf 131948911886360) (lf 66524279119897) (lf 66524279119897)) (node (lf 12765696388745191309338) (lf 1135007169977679926) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 113643749955258445145505848) (lf 882780300735184904) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111115) (lf 5637693484) (lf 134152364916786) (lf 14698111115)) (node (lf 113812943986823) (lf 1135024762163740696) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990887) (lf 9298276025712291807322) (lf 1990887) (lf 1990887)) (node (lf 1056881) (lf 9002812825677532119052) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 972858889278521364) (lf 13355786375)) (node (lf 7046750217) (lf 113262784577614) (lf 1098987168515031110) (lf 7046750217)) (node (lf 1695823) (lf 981883680853491756) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 122609640030264) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918820095555379338) (lf 3178857) (lf 990882084149461028) (lf 918820095555379338)) (node (lf 8929061901273685835922) (lf 8043591143241168617488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 7527091336166825705524) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306045013) (lf 666607518621007880) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 99516339626131) (lf 95668450738200) (lf 9003074048749571244070) (lf 99516339626131)) (node (lf 2072763) (lf 918833285130780696) (lf 2072763) (lf 2072763)) (node (lf 6241869909) (lf 7896125307828606435400) (lf 6241869909) (lf 6241869909)) (node (lf 16980599027) (lf 8117540244724680163336) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361549) (lf 900827139535339566) (lf 1098986069003108408) (lf 10537361549)) (node (lf 48933166948361) (lf 1080949679992438812) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 1004421473286946824) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 108861046964236) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 286739) (lf 3473693) (lf 8707854071681992327180) (lf 286739)) (node (lf 1237135) (lf 927848737702264884) (lf 1098999263142838328) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 819740899725983772) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 1004396186398179364) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960357789828) (lf 3342663) (lf 129752305074196) (lf 109960357789828)) (node (lf 1053937981793255562) (lf 1135039060579942512) (lf 129756868477016) (lf 1053937981793255562)) (node (lf 63228026216531) (lf 112155823800364) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449731119) (lf 1004418179181199434) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 120957285662756) (lf 7600842263877932630150)) (node (lf 12148056213) (lf 1116971880478834704) (lf 12148056213) (lf 12148056213)) (node (lf 48934106505241) (lf 8855355988668131672116) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121147495) (lf 7969741112153366380552) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870385950048390) (lf 783715955829489692) (lf 11409358890) (lf 963870385950048390)) (node (lf 1728707) (lf 1080966172666970136) (lf 1728707) (lf 1728707)) (node (lf 139103053766813) (lf 1080976068271833164) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599029) (lf 6567779557548658819084) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1089541) (lf 3424553) (lf 9002749779680795328532) (lf 1089541)) (node (lf 1400995) (lf 981891933365026870) (lf 13154189380) (lf 1400995)) (node (lf 59928551710789) (lf 8855355975473992138780) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255283307) (lf 1004411579695415334) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624500363) (lf 3359063) (lf 6272640672762163413028) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 702640709660016656) (lf 9003074072938827055186) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 1135026961187029036) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657386792662171752) (lf 1004423677678944344) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3422740499) (lf 3506559) (lf 1098968476817358884) (lf 3422740499)) (node (lf 135252212596902) (lf 1116978477548142616) (lf 135252212596902) (lf 135252212596902)) (node (lf 136354006221000) (lf 9150666023434607001652) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440393833) (lf 9002812823478508863496) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 97863514652722) (lf 6107144219)) (node (lf 1026930679425286276) (lf 1135019264605519896) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942181) (lf 981902372551442516) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 765688906225369100) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 801722101290909716) (lf 13221601413)) (node (lf 100617059360903) (lf 1117002671837872200) (lf 1098986069003403332) (lf 100617059360903)) (node (lf 121509793849485) (lf 810743593928343596) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 122607492333618) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136196747268) (lf 3408225) (lf 9002776810074652622884) (lf 81000834017453136196747268)) (node (lf 16107552912) (lf 963849490866208784) (lf 16107552912) (lf 16107552912)) (node (lf 64327672045589) (lf 9298077843139431333934) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 8117197971152999383048) (lf 16443662515) (lf 16443662515))) (node (node (lf 29138736029715) (lf 927848735286345744) (lf 891803992664358950) (lf 29138736029715)) (node (lf 11585104751532957909034) (lf 819750793317302296) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 138003542139083) (lf 900822185693216826) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712122612) (lf 7969885227341442498568) (lf 16712122612) (lf 16712122612))) (node (node (lf 15944730714125) (lf 131954482479148) (lf 9003001997752602951730) (lf 15944730714125)) (node (lf 7896134315035445444742) (lf 1117024657037197336) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925283) (lf 129757338239039) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 972854491232010252) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3440955) (lf 1098959680723943444) (lf 13355901063)) (node (lf 7046897673) (lf 1117005970372755534) (lf 13556842570) (lf 7046897673)) (node (lf 1504262753983447054) (lf 918834384642424876) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 139104396091621) (lf 134155384815672) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973579) (lf 3260781) (lf 7305793448880598712356) (lf 1140973579)) (node (lf 64325255864371) (lf 819734302656217104) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441649815) (lf 8855256909476329340980) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187077582258228) (lf 6567779555349635563528) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 98966516703378) (lf 107214866432024) (lf 9002812842170206535722) (lf 98966516703378)) (node (lf 1482909) (lf 981883680853491736) (lf 1482909) (lf 1482909)) (node (lf 68725718605909) (lf 9298077857433082495048) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 1062924286098735112) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572181645) (lf 95663149137955) (lf 111057654333496) (lf 121506572181645)) (node (lf 12101532535098123517960) (lf 7527055294175667142684) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443613413) (lf 1004392886252634124) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 111060070252556) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 9003074034455920082956) (lf 1204357)) (node (lf 2214830105) (lf 1080971125033140276) (lf 7453376426261984362564) (lf 2214830105)) (node (lf 113813212455051) (lf 837755298235498524) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584161895) (lf 1004411579561197604) (lf 7584161895) (lf 7584161895))) (node (node (lf 1006739467) (lf 3342667) (lf 945837292588253204) (lf 1006739467)) (node (lf 59926403964965) (lf 810727101253746704) (lf 134155183489116) (lf 59926403964965)) (node (lf 102158438002440724053245970) (lf 1117004865827602476) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 1099000918181838922) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035172900632860393480) (lf 3187075) (lf 8117513238520078680100) (lf 10035172900632860393480)) (node (lf 1098977826827436180) (lf 85764859985944) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385241) (lf 8043708256622689763380) (lf 5973385241) (lf 5973385241)) (node (lf 113038991888536552793096246) (lf 7231889363602151653384) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 31338296188949) (lf 878304192388087836) (lf 972870984980430890) (lf 31338296188949)) (node (lf 97926681115943860034904130) (lf 927851479636181016) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 138553297944732) (lf 8855419052257054507084) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980549869) (lf 90169349013516) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 7748380189865518874644) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 918841538850160698) (lf 8117513256112264724548) (lf 88255274414894044026257412)) (node (lf 59928551710733) (lf 8855364982673246896156) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266891) (lf 1004421475300212774) (lf 8255266891) (lf 8255266891))) (node (node (lf 24740152582155) (lf 3490135) (lf 7969741127546529169444) (lf 24740152582155)) (node (lf 16040452267) (lf 7600761199080276983824) (lf 1098997064119681112) (lf 16040452267)) (node (lf 51132995624981) (lf 6715425586424339398702) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194349) (lf 1099008066416705644) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 119859854393379) (lf 9002812839971183280166) (lf 10134659219)) (node (lf 3825655861) (lf 100059182366744) (lf 3825655861) (lf 3825655861)) (node (lf 51133398278219) (lf 837769591886659638) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 990866690986672136) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85232590957988797898440714) (lf 95668450738220) (lf 9002893911361545863218) (lf 85232590957988797898440714)) (node (lf 56630687948871) (lf 1135020364117164056) (lf 56630687948871) (lf 56630687948871)) (node (lf 942187) (lf 1080983764853276756) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 7969759128750899150860) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7231862348606289805445) (lf 3309875) (lf 7748434233061047418900) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 963882483530252364) (lf 120959567364166) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 1116988373152940076) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930661) (lf 1004418177570586674) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112710479093899) (lf 3514795) (lf 7969795170742057713700) (lf 112710479093899)) (node (lf 92487031319405306755432466) (lf 6641611572038928285712) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587207) (lf 981880382318870574) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315699) (lf 6051198663690790535176) (lf 16846315699) (lf 16846315699))) (node (node (lf 29138736029701) (lf 1080971122617221136) (lf 134151559610406) (lf 29138736029701)) (node (lf 12550824091) (lf 95663149137944) (lf 12550824091) (lf 12550824091)) (node (lf 138003407855771) (lf 981886979388637242) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 909801898499457032) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 136352529055788) (lf 891820483057057848) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 810733698323677212) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1004396184519131144) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 7305793435686459179020) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1140924423) (lf 3350935) (lf 8117450179329202356244) (lf 1140924423)) (node (lf 1333122668064718856) (lf 119859854393428) (lf 9002983996548232970314) (lf 1333122668064718856)) (node (lf 131405532684431) (lf 1135007169977434156) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167116) (lf 1004418178778546244) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301723147) (lf 3408241) (lf 8117450188125295378468) (lf 5301723147)) (node (lf 31339638464533) (lf 837748701165731856) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 837768492375031860) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028083) (lf 7453223270889304653832) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 113262784528408) (lf 93465468141610) (lf 1237015)) (node (lf 138550948823196) (lf 900819985864507416) (lf 138550948823196) (lf 138550948823196)) (node (lf 6241820749) (lf 1080973869248577608) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 6272559594774731063308) (lf 2072701) (lf 2072701))) (node (node (lf 270363) (lf 963865988708352046) (lf 14764703800) (lf 270363)) (node (lf 119310502109321) (lf 6715425576528734748700) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 14966423564) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 118756651761676) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 738671706507608084) (lf 1204359)) (node (lf 270361) (lf 1135006070465912884) (lf 8707755023276515573828) (lf 270361)) (node (lf 129207314800843) (lf 900805693018800156) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121032805) (lf 1004418176631062564) (lf 8121032805) (lf 8121032805))) (node (node (lf 9597722763) (lf 3457359) (lf 972858890352525332) (lf 9597722763)) (node (lf 1351139264859291684) (lf 918813493921251344) (lf 8117540285406610391122) (lf 1351139264859291684)) (node (lf 133605092909203) (lf 1135020364117164076) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911023) (lf 1826920) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971768328) (lf 3441021) (lf 8117540260117842952228) (lf 1224996691971768328)) (node (lf 93696104730989123407855654) (lf 837755296490422296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901705) (lf 981883680853753908) (lf 8120901705) (lf 8120901705)) (node (lf 16712130743) (lf 765686710423339016) (lf 16712130743) (lf 16712130743))) (node (node (lf 48932092846089) (lf 918841536836894748) (lf 9003001993354556440618) (lf 48932092846089)) (node (lf 97926681115943859833552900) (lf 1117002666804314136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827031) (lf 9298276018015710412876) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 738667311682322444) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 9002758786880050085908) (lf 4630683653)) (node (lf 1026919682161262724) (lf 981891933633462330) (lf 8117540277710028996676) (lf 1026919682161262724)) (node (lf 59929625468941) (lf 981870486714220572) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726091) (lf 122606955462698) (lf 15906726091) (lf 15906726091))) (node (node (lf 42332338626565) (lf 3359067) (lf 765702100364902436) (lf 42332338626565)) (node (lf 131403384971431) (lf 9297861653864642740240) (lf 9003074078436385194076) (lf 131403384971431)) (node (lf 51133264076869) (lf 819750795330633774) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679251) (lf 6272523563778688778248) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 107212047745040) (lf 990883183661088806) (lf 12013723795)) (node (lf 8120639543) (lf 113254932512792) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694859) (lf 963870381587464246) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950943320) (lf 7305793433487435923464) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698127515) (lf 109964249595948) (lf 115460666966066) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 136347495596056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 1135039055815114836) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 801717703244398604) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 9002812830075578630164) (lf 4765048839)) (node (lf 2617548809) (lf 1080976073842098252) (lf 8117540278809540624454) (lf 2617548809)) (node (lf 1062962225558880396) (lf 918833285130780716) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722466349) (lf 122608700391480) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479093893) (lf 3228003) (lf 9002812838871671652388) (lf 112710479093893)) (node (lf 6863008549520194945170) (lf 7379508356586416799760) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12617969311018801217558) (lf 9298122879135705120814) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 66528306159701) (lf 7231790284410349322248) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 83418980840616371656237074) (lf 2953076760) (lf 990883184466690086) (lf 83418980840616371656237074)) (node (lf 138001260109979) (lf 1135002771930857496) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 9150666026733141884986) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332443) (lf 129751499767816) (lf 8255332443) (lf 8255332443))) (node (node (lf 10478164982626875768844) (lf 819750800632234030) (lf 972885277557686328) (lf 10478164982626875768844)) (node (lf 57730333745223) (lf 927827290380140572) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 1004411577682149384) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 7969876222341210996748) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 108861583835156) (lf 40133852274697)) (node (lf 32438613270539) (lf 981902379597906006) (lf 1098989367538286666) (lf 32438613270539)) (node (lf 1071978770998018190) (lf 918844280247222316) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135037413930598604) (lf 1099000917779185732) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731956871) (lf 3539313) (lf 108862657576996) (lf 9731956871)) (node (lf 11363716797751741530148) (lf 900799095949033488) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798002144061472918) (lf 7527172400960118521908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641205941) (lf 738665112659066888) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838675991) (lf 117660831105048) (lf 107763548586026) (lf 5838675991)) (node (lf 1597507) (lf 963870381587218456) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 9150566955237920948296) (lf 6241755165) (lf 6241755165)) (node (lf 68727329366109) (lf 81373255860236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 1080959579020197934) (lf 972892974139195448) (lf 221199)) (node (lf 972888033719779464) (lf 7600869292068403839004) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986815079) (lf 122605479067668) (lf 7986815079) (lf 7986815079)) (node (lf 3408153) (lf 134149814779916) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 8707836057283482812428) (lf 155653)) (node (lf 1269911) (lf 1135014320159031342) (lf 1062968266563715128) (lf 1269911)) (node (lf 58829979639883) (lf 9150395794262824747036) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 1062972117538930708) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174032212100) (lf 3211591) (lf 118757188632596) (lf 79174032212100)) (node (lf 129204361715851) (lf 1117012567442522202) (lf 134154512400466) (lf 129204361715851)) (node (lf 63228026200147) (lf 1117002666804314156) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211023) (lf 1004423676470984774) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3277175) (lf 909817291662245924) (lf 11745222791)) (node (lf 99517816152213) (lf 9298077826646756917264) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401673) (lf 9298059832039456702516) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513980596) (lf 7231871349203642138632) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159239) (lf 89620667007004) (lf 8707755008982864412714) (lf 12282159239)) (node (lf 1614019) (lf 900822184887795736) (lf 1614019) (lf 1614019)) (node (lf 105181121517887267174711324) (lf 9298086866831360507980) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 14020088513050675347548) (lf 8707529812508821061644) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335443) (lf 3309861) (lf 8117306064141126238228) (lf 1335443)) (node (lf 417827) (lf 927848737836482614) (lf 115461874925636) (lf 417827)) (node (lf 8634058124478159274122) (lf 918820091528314908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487820872) (lf 1004400584578973734) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624270987) (lf 3293523) (lf 9003001981259928535060) (lf 13624270987)) (node (lf 25841409253391) (lf 1080943082922508304) (lf 9003002015344788996178) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 138546787287084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084186217) (lf 1004423677276291154) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 3383707) (lf 8707854084876131860516) (lf 1204243)) (node (lf 135801968418967) (lf 963856087935844376) (lf 135801968418967) (lf 135801968418967)) (node (lf 136903762043081) (lf 8855419039062914973748) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577650871) (lf 7748434226463977652232) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054252200188107194376) (lf 107212853379100) (lf 11945836594) (lf 84628054252200188107194376)) (node (lf 1026932878649893058) (lf 981896874993221656) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 193522637176864) (lf 1135020364117213262) (lf 193522637176864) (lf 193522637176864)) (node (lf 974959) (lf 91268860657676) (lf 974959) (lf 974959)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 765693307493105684) (lf 13221568645)) (node (lf 3691307015) (lf 109956800512035) (lf 8707854102468317904964) (lf 3691307015)) (node (lf 130305886871749) (lf 9150666010240467468316) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 1004421475568648234) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000833945388945089052676) (lf 3277149) (lf 7969759141945038684196) (lf 81000833945388945089052676)) (node (lf 1974447) (lf 918813493921415184) (lf 1974447) (lf 1974447)) (node (lf 64327403610133) (lf 8855337970971087274030) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 7453115184498247565320) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 878304191582781456) (lf 7969876236634862157862) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 136347495268376) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439179) (lf 9150666024534118629430) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955257345633878072) (lf 8707745983091911983112) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698373275) (lf 13086916652) (lf 9002956961756329164850) (lf 14698373275)) (node (lf 127008023060679) (lf 1080983764853276696) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 9298276037806919712880) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 882782497342423052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 990873288056438804) (lf 11208351879)) (node (lf 3825508361) (lf 963883583041880142) (lf 115462277578826) (lf 3825508361)) (node (lf 61028197556295) (lf 1080962874132037676) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 122610042732600) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918820095354028164) (lf 3211625) (lf 90166933258276) (lf 918820095354028164)) (node (lf 1482805) (lf 8855247882485865283600) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 7600878312461798129716) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305913909) (lf 8707529810309797806088) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99516339626117) (lf 107214061027352) (lf 801734195918815274) (lf 99516339626117)) (node (lf 12550840477) (lf 927840484519739416) (lf 12550840477) (lf 12550840477)) (node (lf 6241869901) (lf 8043699260418551283784) (lf 6241869901) (lf 6241869901)) (node (lf 16980599019) (lf 972852293282758664) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 918841538044854318) (lf 13288128568) (lf 121506572230797)) (node (lf 57729259970569) (lf 1116978477548273692) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1062972116733624328) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 7969885229540465754124) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 9003001976861882023948) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 107214463991860) (lf 129749620686904) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 9150404801462079504412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 1004400584444756004) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960827576454) (lf 3424585) (lf 134150351650836) (lf 109960827576454)) (node (lf 1053944578863022218) (lf 1135043458626453624) (lf 134154915053656) (lf 1053944578863022218)) (node (lf 50033618214931) (lf 963882476215304236) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194347) (lf 1004421477716131914) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 3449251) (lf 11006705700) (lf 1187857)) (node (lf 16443154597) (lf 1134986279256752144) (lf 16443154597) (lf 16443154597)) (node (lf 66526426882073) (lf 9150503893848021368884) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 747672311913824264) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759301653) (lf 878297595318222876) (lf 129753781469226) (lf 31337759301653)) (node (lf 1613893) (lf 1116994970222805016) (lf 1613893) (lf 1613893)) (node (lf 139103053652125) (lf 1117004865827668044) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980599021) (lf 738667308461096972) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 872488965) (lf 3457321) (lf 747678905762365460) (lf 872488965)) (node (lf 1466531) (lf 1080971125167358006) (lf 129755526299716) (lf 1466531)) (node (lf 42336231399437) (lf 9150503880653881835548) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 1004413778718703654) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 7231871364596804927524) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 6641530507245635469328) (lf 990910672257384536) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 1117024657037197356) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200723052) (lf 1099000919121363032) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3422773267) (lf 3539327) (lf 9003074047650059616292) (lf 3422773267)) (node (lf 135252212596886) (lf 1134992876326060056) (lf 135252212596886) (lf 135252212596886)) (node (lf 136354006221000) (lf 9298239976024551850036) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440295513) (lf 882780298319167496) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959644179) (lf 1080971123422527516) (lf 1062947375842525234) (lf 3959644179)) (node (lf 1026932878448541828) (lf 113255335444504) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942183) (lf 1080981565829988436) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 7231889365801174908940) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11074183301) (lf 3522863) (lf 7231925398996240449556) (lf 11074183301)) (node (lf 127005875364007) (lf 927853686511222860) (lf 9003074065242245660740) (lf 127005875364007)) (node (lf 130305886871693) (lf 819750793317302316) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930667) (lf 1004410480989077554) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 81000834017453136398098436) (lf 3440993) (lf 801730897383931940) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 1080943082922672144) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 927837186387722286) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 630578721601978376) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496389) (lf 107212048072720) (lf 118758396592166) (lf 15944596496389)) (node (lf 11585104751532957909018) (lf 837765192095219736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510733373595) (lf 8855337977568157040698) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905708437720) (lf 891787499989942280) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 18143888187405) (lf 136347495268387) (lf 1062947375842918450) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 1135039055815114776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 1004384089891045384) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 76972793724940) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 107762072190996) (lf 13356032135)) (node (lf 1333096278577676296) (lf 1135020368882270286) (lf 129755928952906) (lf 1333096278577676296)) (node (lf 131405532717255) (lf 100061195714604) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823949) (lf 1004411581708681284) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140973575) (lf 3309933) (lf 107763145932836) (lf 1140973575)) (node (lf 29140480991253) (lf 9150404794865009737744) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 9150404814656219037748) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434528969722038816768052) (lf 738665109437841416) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 98966046916740) (lf 109964249595928) (lf 882798990016839722) (lf 98966046916740)) (node (lf 2072757) (lf 1080962874132037656) (lf 2072757) (lf 2072757)) (node (lf 51133398294557) (lf 9150512912042392404040) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 1098953083654569992) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832345237) (lf 95668451049518) (lf 1062960569982206008) (lf 14832345237)) (node (lf 119310502125765) (lf 783712102706954268) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 1004393985764278284) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 8117477196528920117260) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 6125057704176870785044) (lf 1335429)) (node (lf 2214830097) (lf 1116991671687872547) (lf 108864805060676) (lf 2214830097)) (node (lf 129207314784459) (lf 8855274910680699322396) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121032807) (lf 1004413778584485924) (lf 8121032807) (lf 8121032807))) (node (node (lf 2885787659) (lf 3391821) (lf 8707809040083765051412) (lf 2885787659)) (node (lf 59926403964941) (lf 819734300642705424) (lf 15838576744) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 1135019264605519916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 14966997074) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224988445433233416) (lf 3375485) (lf 945846088681275428) (lf 1224988445433233416)) (node (lf 1499191) (lf 783712100156669976) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 8855364995867386429492) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130803) (lf 7305676339897124077576) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 918820090991108124) (lf 8707836073776157229098) (lf 31337759285257)) (node (lf 97926090784102505085681668) (lf 109956800512024) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1135028616763637916) (lf 9298140910026889052236) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16980549853) (lf 7748371178268217606156) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 7969741118750436147220) (lf 2483134469)) (node (lf 98967120789636) (lf 927848738104918074) (lf 945863680867319876) (lf 98967120789636)) (node (lf 59929625468997) (lf 9150512887853136592924) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 1004423674323501094) (lf 7181262891) (lf 7181262891))) (node (node (lf 42332338626571) (lf 3539287) (lf 8117315080136474017828) (lf 42332338626571)) (node (lf 11745419407) (lf 702640712344371216) (lf 9003074076237361938520) (lf 11745419407)) (node (lf 64327135158341) (lf 810743596075876398) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175186156) (lf 5460866824533992112136) (lf 16175186156) (lf 16175186156))) (node (node (lf 10403094675) (lf 89619861536784) (lf 882796790993584166) (lf 10403094675)) (node (lf 31339772813337) (lf 102258474057752) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398278171) (lf 8855355989767643299894) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528306077753) (lf 74773770469384) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361555) (lf 107214463729708) (lf 108863597101106) (lf 10537361555)) (node (lf 47834057990151) (lf 117653516222488) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 1117012562409111636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 8117333081340843999244) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1105927) (lf 3326259) (lf 7969795161945964691476) (lf 1105927)) (node (lf 1035927981061849222) (lf 981896882039767116) (lf 13288407110) (lf 1035927981061849222)) (node (lf 130306960629901) (lf 819754091852234796) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722662957) (lf 1004421476105519154) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 86321394720901) (lf 3539297) (lf 8117369123332002562084) (lf 86321394720901)) (node (lf 102816619602099) (lf 783705505637187600) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254343) (lf 1080959575597416494) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 6124985639985762959368) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801155093) (lf 1116999919636250640) (lf 9002956955159259398182) (lf 46732801155093)) (node (lf 16845856947) (lf 963865983540641816) (lf 16845856947) (lf 16845856947)) (node (lf 138003407790235) (lf 1080966172667183162) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615731) (lf 118756383326216) (lf 8389615731) (lf 8389615731))) (node (node (lf 10478164982626875818004) (lf 138551552344108) (lf 909834881834975288) (lf 10478164982626875818004)) (node (lf 48933166964805) (lf 819740897712635932) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 1004400582565707784) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 7453367388276404027404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1677795335) (lf 3547567) (lf 882786897804951572) (lf 1677795335)) (node (lf 1400875) (lf 131954482479188) (lf 8707854105766852788298) (lf 1400875)) (node (lf 1071978770998051014) (lf 102260219002924) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135039063399416036) (lf 1004421477313478724) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723143) (lf 3457393) (lf 882795693897973796) (lf 5301723143)) (node (lf 64325255864357) (lf 8855274904083629555728) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 8855274923874838855732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641320629) (lf 90169080578056) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1677910035) (lf 10939432984) (lf 1062942977796014122) (lf 1677910035)) (node (lf 516155) (lf 918834384642424856) (lf 516155) (lf 516155)) (node (lf 8389369941) (lf 1117002666804412488) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084845) (lf 6567707499954620760076) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270359) (lf 963877534318641198) (lf 852024) (lf 270359)) (node (lf 118760746303684) (lf 6862999529118679597084) (lf 118760746303684) (lf 118760746303684)) (node (lf 15369543845) (lf 1062972117002059788) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 120955675049996) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 7231862348601457147924) (lf 1335431)) (node (lf 270353) (lf 1135014320561684532) (lf 111063828348996) (lf 270353)) (node (lf 8634058124478226456770) (lf 8855337961075482624028) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528037642313) (lf 1004421475165995044) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3490127) (lf 8707836061681529323540) (lf 10403029131)) (node (lf 11068532857727317475340) (lf 927820693310210064) (lf 8707836095766389784658) (lf 11068532857727317475340)) (node (lf 1089990970954113218) (lf 117653516222508) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040714415) (lf 15838576703) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 3473789) (lf 972867686445547556) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 900805692213133336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 1080962874132299828) (lf 5973286937) (lf 5973286937)) (node (lf 16577880279) (lf 8707628889501600137224) (lf 16577880279) (lf 16577880279))) (node (node (lf 84626873552489231146975240) (lf 927848736091652124) (lf 1062942977796407338) (lf 84626873552489231146975240)) (node (lf 125907840344261) (lf 1135017065582231576) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827023) (lf 963883575726997582) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 8707601870102859120652) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 6567806583544469602324) (lf 4630814725)) (node (lf 1026919682161262724) (lf 1080971125435793466) (lf 972885278631592004) (lf 1026919682161262724)) (node (lf 12249124496039062568972) (lf 1080949679992766492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726059) (lf 1004410480452206634) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 3391835) (lf 7231889378995314442276) (lf 24740957921293)) (node (lf 131403384971407) (lf 810727101253910544) (lf 1099008059235991656) (lf 131403384971407)) (node (lf 64327672078421) (lf 837765193840148526) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852679219) (lf 6567671468958578475016) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 783715955024183312) (lf 91266444886054) (lf 14161207443)) (node (lf 66524279136281) (lf 5637505048) (lf 66524279136281) (lf 66524279136281)) (node (lf 50033349713947) (lf 981884780365381686) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445950943288) (lf 107761266884616) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627475) (lf 112163272884268) (lf 118759201898546) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 138546787287064) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 1135043453861691476) (lf 1876163) (lf 1876163)) (node (lf 1056893) (lf 7231925394598193938444) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 882786895388934164) (lf 9597689991)) (node (lf 7046750245) (lf 1117004870861127756) (lf 972886378143219782) (lf 7046750245)) (node (lf 1062970472097464460) (lf 927840484519739436) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792233005) (lf 122608834625592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 702640716170477700) (lf 3260771) (lf 882795691481956388) (lf 702640716170477700)) (node (lf 8929061901273753084066) (lf 7527082309176361648144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713788950) (lf 9150666020136072118318) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68727329415253) (lf 81372987424776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83418980840614172431630340) (lf 10939105304) (lf 9003001991155533185062) (lf 83418980840614172431630340)) (node (lf 1126002723126591642) (lf 819754091852234776) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029609626) (lf 9298239979323086733370) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332411) (lf 134149546344456) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 878301994572759086) (lf 990899676335603768) (lf 86322065875085)) (node (lf 48933166964745) (lf 85767544471580) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 9127321608) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 8117450174931155845132) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899086345) (lf 3260741) (lf 7969885233938512265236) (lf 4899086345)) (node (lf 58827831877675) (lf 1080981571400237142) (lf 9003074068540780544074) (lf 58827831877675)) (node (lf 8781650092016033906830) (lf 109956800512044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399366860) (lf 1004413780866187334) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11745239183) (lf 3178869) (lf 7969885242734605287460) (lf 11745239183)) (node (lf 11363716797751741530132) (lf 9298059812248247402512) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798001593970114710) (lf 900818887158333492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982863588) (lf 8707601867903835865096) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838659603) (lf 119859854393368) (lf 882798992432857130) (lf 5838659603)) (node (lf 565315) (lf 981884780365135896) (lf 565315) (lf 565315)) (node (lf 8389369885) (lf 9150666034429723279432) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419804) (lf 7748299120674179547148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 1080971124630487086) (lf 990907372917112888) (lf 188431)) (node (lf 118760746303624) (lf 810733700471226396) (lf 118760746303624) (lf 118760746303624)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 8117513225325939146764) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155655) (lf 3391773) (lf 9002983962463372509196) (lf 155655)) (node (lf 1269903) (lf 878301994975412276) (lf 1098997064119550008) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 9297969746852769595420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 1099000914557960212) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3260743) (lf 120956211920916) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 1135026965952036954) (lf 120960775323736) (lf 837765199679471754)) (node (lf 50033483997203) (lf 1135017065582231596) (lf 50033483997203) (lf 50033483997203)) (node (lf 7584210991) (lf 1099000917913403462) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3375481) (lf 115459727441956) (lf 13892706439)) (node (lf 134702322573477) (lf 981863889644453904) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901719) (lf 918833285667848244) (lf 8120901719) (lf 8120901719)) (node (lf 1135043461982748852) (lf 7305658325498614562824) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429642887) (lf 85766403620892) (lf 111062083518506) (lf 14429642887)) (node (lf 1630403) (lf 918836583665713176) (lf 1630403) (lf 1630403)) (node (lf 139103053766861) (lf 963882476215369804) (lf 139103053766861) (lf 139103053766861)) (node (lf 14020102025498824900700) (lf 6125057699778824273932) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 1597587) (lf 3326245) (lf 738671709728833556) (lf 1597587)) (node (lf 1351843) (lf 107214598209590) (lf 118760409858116) (lf 1351843)) (node (lf 1679437) (lf 7896125283639350624284) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 122606687027238) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3342675) (lf 1062930883168501780) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 1116971880478343184) (lf 1062964968028962898) (lf 11142112669538808283150)) (node (lf 51133264076883) (lf 1080981565829988396) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132323242088) (lf 1062972121699680338) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 3408255) (lf 9003001990056021557284) (lf 3422724115)) (node (lf 135801968320663) (lf 981870486713761816) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564376776) (lf 9150566944242804670516) (lf 14564376776) (lf 14564376776)) (node (lf 9150697582724241866934) (lf 7969795155348894924808) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 963877533110681628) (lf 972875381952938034) (lf 1269787)) (node (lf 918844288368394372) (lf 1080976068271767576) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 193522637144096) (lf 9150666037728258162766) (lf 193522637144096) (lf 193522637144096)) (node (lf 909375) (lf 7969741114352389636108) (lf 909375) (lf 909375)))) (node (node (node (lf 10000375941) (lf 3440943) (lf 8707628896098669903892) (lf 10000375941)) (node (lf 6912663591) (lf 109964249694280) (lf 9003002007648207601732) (lf 6912663591)) (node (lf 112713566560397) (lf 9298239962830412316700) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1004423674591936554) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 8117333094534983532580) (lf 81000834017446539126980612)) (node (lf 16174669969) (lf 927820693310373904) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045637) (lf 918829987132964910) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 76974940848136) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 900827137522073616) (lf 882796793409601574) (lf 1220629)) (node (lf 1531963) (lf 138546786959384) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 9298276005921082507318) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554777) (lf 9002893888271801679880) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8043618171440365453450) (lf 117660831105068) (lf 972875383026942002) (lf 8043618171440365453450)) (node (lf 118210990497927) (lf 1117012562409111576) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 122606552866852) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 909804095509299212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 81370840236052) (lf 13355835527)) (node (lf 7046897701) (lf 981897981551394894) (lf 118760812511306) (lf 7046897701)) (node (lf 43435743043599) (lf 1116991671687872556) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873101) (lf 122610311200824) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918820095555379332) (lf 3178861) (lf 1062939679261130788) (lf 918820095555379332)) (node (lf 31339638579237) (lf 9150395787665754980368) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 819754093865517108) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 9002677715489687502856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733704834072708) (lf 107214463729688) (lf 97867943788586) (lf 810733704834072708)) (node (lf 16980074677) (lf 98961684070424) (lf 16980074677) (lf 16980074677)) (node (lf 8389369947) (lf 8855355999663247949896) (lf 8389369947) (lf 8389369947)) (node (lf 16980599003) (lf 8707836055084459556872) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345243) (lf 927837191689322542) (lf 108858631045176) (lf 14832345243)) (node (lf 57730333745161) (lf 1134992876326191132) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 1099000913752653832) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 891789699013197836) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 1062926485121990668) (lf 1106053)) (node (lf 1826959) (lf 963877534721294388) (lf 134148204068920) (lf 1826959)) (node (lf 120410416455883) (lf 7527109337371195686940) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108016365720617126) (lf 122606552809508) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 109960827576452) (lf 3162443) (lf 7969939277134040809492) (lf 109960827576452)) (node (lf 8633913991695749628042) (lf 702640708586242064) (lf 14764802140) (lf 8633913991695749628042)) (node (lf 63228026183699) (lf 981896874993221676) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194343) (lf 1004423676739420234) (lf 16175194343) (lf 16175194343))) (node (node (lf 9346855575561) (lf 3506553) (lf 129753378816036) (lf 9346855575561)) (node (lf 16443154581) (lf 9150666003643397701648) (lf 16443154581) (lf 16443154581)) (node (lf 5973385289) (lf 9298077846437966217268) (lf 5973385289) (lf 5973385289)) (node (lf 8121147447) (lf 8707610875103090622472) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346069) (lf 878300893853155356) (lf 134151828045866) (lf 48929945346069)) (node (lf 55531042086981) (lf 1135009369000722456) (lf 55531042086981) (lf 55531042086981)) (node (lf 138553297944780) (lf 1135019264605585484) (lf 138553297944780) (lf 138553297944780)) (node (lf 16980599005) (lf 7231862344203410636812) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1409359877) (lf 3522857) (lf 7231871355800711905300) (lf 1409359877)) (node (lf 1351717) (lf 1116999922186387510) (lf 134153572876356) (lf 1351717)) (node (lf 59929625469003) (lf 9298077833243826683932) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742763) (lf 14966636582) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3424599) (lf 7305658340891777351716) (lf 1155085)) (node (lf 11745452199) (lf 7379400270195359711248) (lf 9003002018643323879512) (lf 11745452199)) (node (lf 51132995625029) (lf 1135039055815114796) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200723048) (lf 1062972122370768988) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570256915) (lf 13086588963) (lf 765703199876530214) (lf 5570256915)) (node (lf 135252212498582) (lf 95660598984728) (lf 135252212498582) (lf 135252212498582)) (node (lf 16644776136) (lf 9298276004821570879540) (lf 16644776136) (lf 16644776136)) (node (lf 66528440295481) (lf 9127264264) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107127827) (lf 1116999920441557020) (lf 1098976173398360114) (lf 6107127827)) (node (lf 1630279) (lf 1080977167783411736) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 1117010363385823316) (lf 843843) (lf 843843)) (node (lf 2056415) (lf 7305676342096147333132) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 7305712375291212873748) (lf 13221666949)) (node (lf 819750800901554310) (lf 112155823800355) (lf 115462009143366) (lf 819750800901554310)) (node (lf 130306960629957) (lf 918829986595848236) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722712109) (lf 1004413779524010034) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 86321394720907) (lf 3473761) (lf 7231925407792333471780) (lf 86321394720907)) (node (lf 32439284441139) (lf 1116971880478507024) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 9298086850338686091310) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 8707493781512778776584) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 963877532305375248) (lf 11140923430) (lf 29139004497941)) (node (lf 11585104751532957843482) (lf 900815587817930776) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138003407855819) (lf 918836584202731578) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712122584) (lf 8707754990291166740488) (lf 16712122584) (lf 16712122584))) (node (node (lf 51129237020685) (lf 136350381572140) (lf 1098976173398753330) (lf 51129237020685)) (node (lf 8486466154191170060422) (lf 1135043453861691416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1004392885984198664) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 1062926485121597452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 7748515297854340235284) (lf 7305658333200028598407)) (node (lf 1333122668064718884) (lf 117660831105108) (lf 134153975529546) (lf 1333122668064718884)) (node (lf 113813078204559) (lf 1080963973643681836) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091597) (lf 1004413780731969604) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3154255887) (lf 3285391) (lf 7748515306650433257508) (lf 3154255887)) (node (lf 64324987412517) (lf 7527109330774125920272) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 7379535397975390371892) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676543674628493180980) (lf 7231862342004387381256) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 810733704834072708) (lf 112161125400600) (lf 11408965674) (lf 810733704834072708)) (node (lf 2072733) (lf 1116991671687872536) (lf 2072733) (lf 2072733)) (node (lf 68725718605901) (lf 963880277192114248) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846119099) (lf 9003074032256896827400) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832345229) (lf 95663149309998) (lf 14093533240) (lf 14832345229)) (node (lf 110514274869385) (lf 9150368772665060474908) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 1004410478438940684) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 8707773006888699510796) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 6272631656766815633428) (lf 1597573)) (node (lf 270365) (lf 1116991671687995444) (lf 7969885260326791331908) (lf 270365)) (node (lf 120410282221707) (lf 9150422815860589019164) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642341) (lf 11006369828) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3359055) (lf 9002956945263654748180) (lf 5033271307)) (node (lf 59926403915789) (lf 837748699420622864) (lf 16375513192) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 113255335444524) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 14967046232) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971784716) (lf 3391869) (lf 8707809048879858073636) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 810733698323546136) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972287513) (lf 9298086853637220974644) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712130791) (lf 93467615510536) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945329673) (lf 918823944650850332) (lf 990885383489945642) (lf 48929945329673)) (node (lf 97926681079912863791333380) (lf 963880277192015896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 138553297830044) (lf 9150666036628746534988) (lf 138553297830044) (lf 138553297830044)) (node (lf 16980484317) (lf 7969732107153134878732) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 8117315071340380995604) (lf 4630618117)) (node (lf 125356406513826) (lf 107214866645050) (lf 8707809066472044118084) (lf 125356406513826)) (node (lf 51132458639373) (lf 9298086840443081441308) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 1099000915765919782) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559941) (lf 3277145) (lf 8707610890496253411364) (lf 15944059559941)) (node (lf 16040452263) (lf 8855139796094808195088) (lf 1062970465587101788) (lf 16040452263)) (node (lf 46734814781461) (lf 9150395804158429397038) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 6051162634893771505672) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 107212047581200) (lf 11140530214) (lf 12013707411)) (node (lf 66524279136309) (lf 109955994976280) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626206978123) (lf 9150503894947532996662) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528305946681) (lf 1062924286098341896) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537361547) (lf 107214866432044) (lf 9002902918560800620594) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 119852807913496) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892581) (lf 1135026961187029076) (lf 1892581) (lf 1892581)) (node (lf 137455464202462) (lf 765688909446594572) (lf 137455464202462) (lf 137455464202462)))) (node (node (node (lf 4764803079) (lf 3375413) (lf 801722104512135188) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 1080976068271767587) (lf 129755660517446) (lf 8486322024707295297670)) (node (lf 1062970472097464516) (lf 837768490630152236) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930637) (lf 1062972119552196658) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787525) (lf 3162467) (lf 801730900605157412) (lf 112709673787525)) (node (lf 100617462112403) (lf 6715425569931664982032) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106488855) (lf 1116988373153251374) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 6272559592575707807752) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 1135014318145765392) (lf 972868785957175334) (lf 46732801187861)) (node (lf 12550758555) (lf 1080959575597105176) (lf 12550758555) (lf 12550758555)) (node (lf 9224371956933029675210) (lf 1135009369000935482) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 120955406614536) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164982626875817996) (lf 810743601377476654) (lf 13153894456) (lf 10478164982626875817996)) (node (lf 57729259987013) (lf 900805692213264412) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 122604673761288) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 107761535320076) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1140924421) (lf 3178821) (lf 8707745989688981749780) (lf 1140924421)) (node (lf 32438747504683) (lf 136352529055828) (lf 9003002010946742485066) (lf 32438747504683)) (node (lf 999912930287337614) (lf 1080966172666970156) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1080994218402152652) (lf 1004423676336767044) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5301985295) (lf 3482023) (lf 8707745998485074772004) (lf 5301985295)) (node (lf 64325255864341) (lf 9297996761853464100880) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 9150422829054728552500) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028069) (lf 7969732104954111623176) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677910023) (lf 13086916632) (lf 1098971775351849002) (lf 1677910023)) (node (lf 516151) (lf 927841584031383576) (lf 516151) (lf 516151)) (node (lf 6241820701) (lf 1135017065582329928) (lf 6241820701) (lf 6241820701)) (node (lf 70926889558125) (lf 666609714423037964) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270351) (lf 981880387217866798) (lf 15838576696) (lf 270351)) (node (lf 972888033719779464) (lf 7379508363183486566428) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1099008066820014244) (lf 1004392886789505044) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326229) (lf 9396092940) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 90169885884436) (lf 1597575)) (node (lf 303139) (lf 878304194132918326) (lf 7748542345840383574084) (lf 303139)) (node (lf 8043708269824413548682) (lf 9150485866255372320796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121098345) (lf 1004423674189283364) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476770955) (lf 3162451) (lf 9002983966861419020308) (lf 11476770955)) (node (lf 1351139264859291660) (lf 79170474541072) (lf 9002984000946279481426) (lf 1351139264859291660)) (node (lf 981902380672499858) (lf 119852807913516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8855513644349823500462) (lf 15839518828) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956873) (lf 3506557) (lf 8707836070477622345764) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 918820090991050776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 1116991671688134708) (lf 8120901657) (lf 8120901657)) (node (lf 16577880247) (lf 801715504221143048) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054144109948558278664) (lf 85767544397852) (lf 1098971775352242218) (lf 84628054144109948558278664)) (node (lf 112713432342661) (lf 927853678659469336) (lf 112713432342661) (lf 112713432342661)) (node (lf 193522637176920) (lf 981897974504915022) (lf 193522637176920) (lf 193522637176920)) (node (lf 1056879) (lf 9002749775282748817420) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 765693304271880212) (lf 9463472261)) (node (lf 1368103) (lf 1116999922454822970) (lf 8707836088069808390212) (lf 1368103)) (node (lf 12249124504285601153036) (lf 1116978477548601372) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943819) (lf 1004413778987139114) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 3473755) (lf 7305676355290286866468) (lf 42333143965709)) (node (lf 131403384938639) (lf 819734300642869264) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076821) (lf 9150422825756193669166) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896979) (lf 630578718380752904) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013756563) (lf 878297594512916496) (lf 1062940778772758566) (lf 12013756563)) (node (lf 3825639449) (lf 117653515894808) (lf 3825639449) (lf 3825639449)) (node (lf 12765561280206010400794) (lf 1080963973643927606) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 113643749955258445950812216) (lf 7748515291257270468616) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111123) (lf 113262784528428) (lf 120958225186866) (lf 14698111123)) (node (lf 118211393167559) (lf 1080981565829988376) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876131) (lf 9150666042126304673878) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 7969795157547918180364) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 9932570644) (lf 10134560903)) (node (lf 3825524745) (lf 1135019264605519907) (lf 9003002008747719229510) (lf 3825524745)) (node (lf 8707854107422429315212) (lf 98961684070444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630988) (lf 122609103093816) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7526974222789667537028) (lf 3309923) (lf 11006312484) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 7600869285471334072336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104419557713690646) (lf 9298276001523035996206) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68727597867093) (lf 7748299118475156291592) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840616371454885892) (lf 4496654360) (lf 1062940778773151782) (lf 83418980840616371454885892)) (node (lf 1532085) (lf 837768490630152216) (lf 1532085) (lf 1532085)) (node (lf 9224371956382669815962) (lf 9298276008120105762874) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266875) (lf 8707809033486695284744) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361557) (lf 837765199141748782) (lf 107759119401016) (lf 10537361557)) (node (lf 57729259986953) (lf 963856087935975452) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 14966390792) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 882782499758440460) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4899151881) (lf 3293509) (lf 111060607123476) (lf 4899151881)) (node (lf 90067113590792198824411146) (lf 1117010368419266646) (lf 118761349382226) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 963880277192015916) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 14966898758) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3277173) (lf 891802893152731172) (lf 13892722831)) (node (lf 12148170917) (lf 918813494458548240) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 8043681235024925491252) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618513076) (lf 9002749773083725561864) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838921751) (lf 131954482479128) (lf 8707746001783609655338) (lf 5838921751)) (node (lf 581699) (lf 1080963973643681816) (lf 581699) (lf 581699)) (node (lf 68725718556749) (lf 9298239987019668127816) (lf 68725718556749) (lf 68725718556749)) (node (lf 14020102025499227619436) (lf 7969660049559096819724) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 516119) (lf 1116988376039227438) (lf 1098993765584617528) (lf 516119)) (node (lf 118760746287240) (lf 7896017197248293535772) (lf 118760746287240) (lf 118760746287240)) (node (lf 7047274535) (lf 14966489108) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 945832894541742092) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 155659) (lf 3440925) (lf 990868890815528972) (lf 155659)) (node (lf 1826971) (lf 918841538447507508) (lf 120953259130936) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 7527091322972686172188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 1004393987374891044) (lf 16577781959) (lf 16577781959))) (node (node (lf 900799099506311300) (lf 3293511) (lf 9932963860) (lf 900799099506311300)) (node (lf 1053944579064422562) (lf 1117024662070427760) (lf 14496366680) (lf 1053944579064422562)) (node (lf 63227623530515) (lf 927853678659469356) (lf 63227623530515) (lf 63227623530515)) (node (lf 7449960495) (lf 14966931530) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892968591) (lf 3408249) (lf 118758262374436) (lf 13892968591)) (node (lf 134702322573461) (lf 1080943082922999824) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401625) (lf 8043699249423435006004) (lf 5973401625) (lf 5973401625)) (node (lf 2023543) (lf 91268592222216) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 107212853051420) (lf 118758665027626) (lf 14429905047)) (node (lf 1663171) (lf 102260219002904) (lf 1663171) (lf 1663171)) (node (lf 121510733389981) (lf 981896874993287244) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105067245805) (lf 6272631652368769122316) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 7158066364012550996100) (lf 3375401) (lf 8707601874500905631764) (lf 7158066364012550996100)) (node (lf 1368227) (lf 963877534855512118) (lf 120959433146436) (lf 1368227)) (node (lf 51132458688581) (lf 8043699236229295472668) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449976939) (lf 1004410480183771174) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624369291) (lf 3424597) (lf 1098959680724336660) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 1134986279256260624) (lf 1098993765584797778) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 1117010363385823276) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242088) (lf 1099000918718709842) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570207763) (lf 3473791) (lf 1062939679261524004) (lf 5570207763)) (node (lf 100617260679318) (lf 1080949679992307736) (lf 100617260679318) (lf 100617260679318)) (node (lf 16644776150) (lf 9298140896832749518900) (lf 16644776150) (lf 16644776150)) (node (lf 2039929) (lf 8117369107938839773192) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 981874339434151964) (lf 990889780730855474) (lf 3959660571)) (node (lf 8412634141899923931268) (lf 1117004865827602456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 9298276019115222040654) (lf 843877) (lf 843877)) (node (lf 14093889000144529899582) (lf 747674510937079820) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 9002776801278559600660) (lf 11074117765)) (node (lf 56628540137479) (lf 1080973874818842696) (lf 1062957271447568452) (lf 56628540137479)) (node (lf 130306960629963) (lf 9298275991627431346204) (lf 130306960629963) (lf 130306960629963)) (node (lf 9224444023324234301610) (lf 1099000916034355242) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017453136398098442) (lf 3375457) (lf 765702103586127908) (lf 81000834017453136398098442)) (node (lf 1974417) (lf 79170474704912) (lf 1974417) (lf 1974417)) (node (lf 51132995510293) (lf 9150503890549486485550) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 7969624018563054534664) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 918841536031588368) (lf 9002893904764476096550) (lf 15944596496403)) (node (lf 11584834533905444192282) (lf 810743593928343576) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 121510733439131) (lf 7527172404258653405242) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905708437720) (lf 108860778528776) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1286173) (lf 119859854393388) (lf 9002983983354093436978) (lf 1286173)) (node (lf 8486466157489772093634) (lf 1135026961187029016) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925315) (lf 122608834625599) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 9395699724) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 1062930883168108564) (lf 11208417415)) (node (lf 7046733833) (lf 1080977173353726030) (lf 120959835799626) (lf 7046733833)) (node (lf 1504262753983479822) (lf 1135006070465789996) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 139104127639757) (lf 129757338239032) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 3244397) (lf 1098968476816965668) (lf 1171471)) (node (lf 31339638579221) (lf 9297969740255699828752) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 7896026217641687826484) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676557187077582389332) (lf 6272631650169745866760) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771907383428) (lf 107214597963800) (lf 801734199140040746) (lf 85771907383428)) (node (lf 16980074653) (lf 963869282075574296) (lf 16980074653) (lf 16980074653)) (node (lf 6241869853) (lf 9150503904843137646664) (lf 6241869853) (lf 6241869853)) (node (lf 16980598971) (lf 9002983960264349253640) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312397) (lf 927848737299611694) (lf 13556596792) (lf 10537312397)) (node (lf 12101532535098123534344) (lf 6641611578635998052380) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 6778560549) (lf 1004384090159480844) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 8707754992490189996044) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 1098955282677825548) (lf 1138821)) (node (lf 122056126677134) (lf 981891933230809140) (lf 1099008059235991608) (lf 122056126677134)) (node (lf 129206509478091) (lf 7600896313666168111132) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 1004410480049553444) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3293515) (lf 8117513229723985657876) (lf 1138699)) (node (lf 24741897609229) (lf 79167790186512) (lf 129757136912476) (lf 24741897609229)) (node (lf 102158438020456222141603906) (lf 1080976068271767596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 1062972121162809418) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035172900632860393480) (lf 3539321) (lf 134151425392676) (lf 10035172900632860393480)) (node (lf 134702322458773) (lf 9298239956233342550032) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901717) (lf 927840484922605620) (lf 8120901717) (lf 8120901717)) (node (lf 7986667575) (lf 765686707202113544) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846103) (lf 878301993364799516) (lf 945849387216158762) (lf 48932092846103)) (node (lf 46734412128261) (lf 918844280247222296) (lf 46734412128261) (lf 46734412128261)) (node (lf 121510666272924) (lf 9150548943038434689100) (lf 121510666272924) (lf 121510666272924)) (node (lf 139104664527069) (lf 7305649320498383061004) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 91269397528596) (lf 4630585349)) (node (lf 3557138469) (lf 1135014320695902262) (lf 7969939303522319876164) (lf 3557138469)) (node (lf 51132458688525) (lf 927827290783072284) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960523) (lf 1004418176765280294) (lf 7449960523) (lf 7449960523))) (node (node (lf 15944059559947) (lf 3473751) (lf 91270471270436) (lf 15944059559947)) (node (lf 11745452175) (lf 7526974222785304559632) (lf 1062968266563846232) (lf 11745452175)) (node (lf 64327672045651) (lf 1135043453861691436) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200706664) (lf 1099000919389798492) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570453523) (lf 117660831105059) (lf 765703203097755686) (lf 5570453523)) (node (lf 1107986125593821334) (lf 98959536521240) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1794139) (lf 7527109351664846848054) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 972852292208754696) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107389979) (lf 1135014318951071772) (lf 107764085456946) (lf 6107389979)) (node (lf 47833655336967) (lf 1117005965339246616) (lf 47833655336967) (lf 47833655336967)) (node (lf 843811) (lf 1135024762163740756) (lf 843811) (lf 843811)) (node (lf 2023663) (lf 93467883945996) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221798021) (lf 3277107) (lf 97866467393556) (lf 13221798021)) (node (lf 1035927981531652258) (lf 112163272949836) (lf 118760544075846) (lf 1035927981531652258)) (node (lf 121509793800333) (lf 95663149137964) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478765) (lf 14966734898) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112709673787531) (lf 3490145) (lf 97867541135396) (lf 112709673787531)) (node (lf 92487031301390908245950482) (lf 1134986279256424464) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 963865983540953134) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 9002641686692668473352) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 981891930814890000) (lf 129753513033766) (lf 46731190542357)) (node (lf 12550824107) (lf 918829986595848216) (lf 12550824107) (lf 12550824107)) (node (lf 120410684874907) (lf 9298077849736501100602) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712106200) (lf 111059801817096) (lf 16712106200) (lf 16712106200))) (node (node (lf 10477894764999764770828) (lf 136347495456812) (lf 9003074055346641010738) (lf 10477894764999764770828)) (node (lf 8486466157489704943750) (lf 783712100156801052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1597603) (lf 1004393985495842824) (lf 1597603) (lf 1597603)) (node (lf 3293443) (lf 1098955282677432332) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3522875) (lf 7969876226739257507860) (lf 1122313)) (node (lf 1333122666856742920) (lf 119857706909780) (lf 9002956974950468698186) (lf 1333122666856742920)) (node (lf 131405532717199) (lf 1116992771199516716) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590605) (lf 14966882372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5301739535) (lf 3375473) (lf 7969876235535350530084) (lf 5301739535)) (node (lf 64324987412501) (lf 7600896307069098344464) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 7527109350565335220276) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187076642734132) (lf 7305649318299359805448) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 98966516703364) (lf 112163272884248) (lf 972870983906426922) (lf 98966516703364)) (node (lf 16980025501) (lf 1135006070465789976) (lf 16980025501) (lf 16980025501)) (node (lf 68725718605853) (lf 981894675970031688) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 6051198665889813790732) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990878240020267148) (lf 107214061338670) (lf 14496235576) (lf 990878240020267148)) (node (lf 119310502125705) (lf 9297942725255005323292) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 1004411577950584844) (lf 16443547845) (lf 16443547845)) (node (lf 3227925) (lf 115458116829196) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 6567779561946705330196) (lf 1138823)) (node (lf 2214797329) (lf 1135006070465789987) (lf 891820485338775620) (lf 2214797329)) (node (lf 129206375243915) (lf 7527172387765978988572) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584161893) (lf 14966620196) (lf 7584161893) (lf 7584161893))) (node (node (lf 5033517067) (lf 3408207) (lf 8117540251321749930004) (lf 5033517067)) (node (lf 1351104630041640972) (lf 900799095143333904) (lf 134156257230956) (lf 1351104630041640972)) (node (lf 120410953375891) (lf 1117005965339246636) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 14967079004) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971784712) (lf 3416479) (lf 9002956954059747770404) (lf 1224996691971784712)) (node (lf 65424633258007) (lf 819740897712504856) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426865689) (lf 963869282075836468) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130775) (lf 7969759126551875895304) (lf 16712130775) (lf 16712130775))) (node (node (lf 48932092846101) (lf 918820090991370268) (lf 8707854088174666743850) (lf 48932092846101)) (node (lf 97926681115941660810297348) (lf 1080973869248479256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827035) (lf 9298239989218691383372) (lf 1827035) (lf 1827035)) (node (lf 1139548161054703836) (lf 8117306059743079727116) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 747678908983590932) (lf 2483200005)) (node (lf 125355399856260) (lf 963877535123947578) (lf 9002956971651933814852) (lf 125355399856260)) (node (lf 59928551661581) (lf 963856087936303132) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 93462716678186) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740152582149) (lf 3293529) (lf 6567806592340562624548) (lf 24740152582149)) (node (lf 96218744414351) (lf 9150287701274697891856) (lf 1098999263142936668) (lf 96218744414351)) (node (lf 64327135158293) (lf 7527091332868290822190) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 6124949611188743929864) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 878287698908119056) (lf 972868784883171366) (lf 14161191059)) (node (lf 3825655833) (lf 112155286667288) (lf 3825655833) (lf 3825655833)) (node (lf 51133398212635) (lf 9298077847537477845046) (lf 51133398212635) (lf 51133398212635)) (node (lf 66527500640313) (lf 1098953083654176776) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550643867) (lf 109962102112300) (lf 111062620389426) (lf 12550643867)) (node (lf 98530627489893313900199942) (lf 131948912214040) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925349) (lf 1117024657037197396) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 9002776796880513089548) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 8707664924895688933396) (lf 4764852231)) (node (lf 3825524773) (lf 1080976068271767619) (lf 134153707094086) (lf 3825524773)) (node (lf 990904631520952460) (lf 900818886352863276) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930605) (lf 1099000916571226162) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479126669) (lf 3195235) (lf 8707664933691781955620) (lf 112710479126669)) (node (lf 133602945179827) (lf 6862999522521609830416) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104419557713788998) (lf 1135002771931168814) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 68727597867123) (lf 666607515399782408) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 83418980732527781374738436) (lf 107212852920344) (lf 9002983976757023670310) (lf 83418980732527781374738436)) (node (lf 16845856939) (lf 1116988373152940056) (lf 16845856939) (lf 16845856939)) (node (lf 8191345281055680184474) (lf 9150566947541339553850) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 9127657480) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164980977407000588) (lf 878300895061114926) (lf 945863679390810168) (lf 10478164980977407000588)) (node (lf 40136939708425) (lf 918820090991181852) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 1004410478170505224) (lf 7852597349) (lf 7852597349)) (node (lf 3383707) (lf 7748515293456293724172) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1677860873) (lf 3195205) (lf 9002893894868871446548) (lf 1677860873)) (node (lf 58827026571307) (lf 138551552344148) (lf 1062960569982451786) (lf 58827026571307)) (node (lf 1071978770998050958) (lf 1116994970222805036) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135039063399416012) (lf 1062972120760156228) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9731956875) (lf 3506545) (lf 9002893903664964468772) (lf 9731956875)) (node (lf 64324987297813) (lf 7527172381168909221904) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 9297996781644673400884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028021) (lf 8117306057544056471560) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691192343) (lf 117658683621400) (lf 7305793452179133595690) (lf 3691192343)) (node (lf 516143) (lf 100061195714584) (lf 516143) (lf 516143)) (node (lf 8389369933) (lf 9150548940839411433544) (lf 8389369933) (lf 8389369933)) (node (lf 70926889558109) (lf 7231790286609372577804) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 221207) (lf 981891932828155950) (lf 16375513144) (lf 221207)) (node (lf 110514207752328) (lf 7527082315773431414812) (lf 110514207752328) (lf 110514207752328)) (node (lf 1892455) (lf 1004393986301149204) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 129751768203276) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 7748371182666264117268) (lf 1204363)) (node (lf 319523) (lf 900827140072210486) (lf 8117477227315245695044) (lf 319523)) (node (lf 8634004080183119200394) (lf 9298059818845317169180) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584161865) (lf 1062972118612672548) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624254603) (lf 3195219) (lf 990873288862040084) (lf 13624254603)) (node (lf 1351139264859242508) (lf 963849490866044944) (lf 990907373722501202) (lf 1351139264859242508)) (node (lf 1089988771729391762) (lf 131948912214060) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974385) (lf 16376389748) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 3539325) (lf 9002983975657512042532) (lf 9731940489)) (node (lf 100617327796375) (lf 927827290380009496) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426767385) (lf 1135006070466052148) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577781975) (lf 7453286321284087955464) (lf 16577781975) (lf 16577781975))) (node (node (lf 84628054252200188107210772) (lf 89620667334684) (lf 9003074050948594499626) (lf 84628054252200188107210772)) (node (lf 125907571875973) (lf 112155823800344) (lf 125907571875973) (lf 125907571875973)) (node (lf 193520221224992) (lf 1080977167783460942) (lf 193520221224992) (lf 193520221224992)) (node (lf 1007735) (lf 6272640659568023879692) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000343173) (lf 3522861) (lf 93468420816916) (lf 10000343173)) (node (lf 3691372583) (lf 1135014320964337722) (lf 9002983993249698086980) (lf 3691372583)) (node (lf 12249124504285601103884) (lf 1134992876326518812) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943787) (lf 14966669354) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217707533) (lf 3490139) (lf 93469494558756) (lf 42334217707533)) (node (lf 1071952929991475342) (lf 837748699420786704) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 9297996778346138517550) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896947) (lf 7231754255613330292744) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 878300893047848976) (lf 107763280150566) (lf 14161240211)) (node (lf 8120639541) (lf 119852807585816) (lf 8120639541) (lf 8120639541)) (node (lf 12765696388745191374874) (lf 1116992771199762486) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 113643491687329514818043960) (lf 7969876220142187741192) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627467) (lf 5637505059) (lf 11946229810) (lf 12550627467)) (node (lf 127007486189767) (lf 1117010363385823256) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 9298276023513268551766) (lf 1925351) (lf 1925351)) (node (lf 1056889) (lf 801717706465624076) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 945837291111645204) (lf 11208302727)) (node (lf 7046897703) (lf 1135019269370642508) (lf 1062958370959196230) (lf 7046897703)) (node (lf 1062970472097415308) (lf 963869282075574316) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110016382146554406048989228) (lf 1826872) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918813498284261508) (lf 3342691) (lf 972867685371543588) (lf 918813498284261508)) (node (lf 8929061900174174208146) (lf 810727103401459728) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104419007622332438) (lf 7379517383576880857140) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727597867061) (lf 7969660047360073564168) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371656237060) (lf 13086588952) (lf 1098969576328986662) (lf 83418980840616371656237060)) (node (lf 1532061) (lf 900818886352863256) (lf 1532061) (lf 1532061)) (node (lf 1810525) (lf 918844280784126024) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 9002956938666584981512) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 878304193596047406) (lf 1062957271447273528) (lf 121506572230805)) (node (lf 57730333745221) (lf 981870486713892892) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 1004418174752014344) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 8707745985290935238668) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499207) (lf 3342661) (lf 909808495569223700) (lf 110510650499207)) (node (lf 90068884478223274941366282) (lf 1135024766928781398) (lf 120960372670546) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 981894675969933356) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211051) (lf 1004418178912763974) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222795) (lf 3309941) (lf 8707755005684329529380) (lf 11745222795)) (node (lf 12148170901) (lf 8855355968876922372112) (lf 12148170901) (lf 12148170901)) (node (lf 5973401685) (lf 8855337974269622157364) (lf 5973401685) (lf 5973401685)) (node (lf 1135043461982863540) (lf 6272640657369000624136) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12282159251) (lf 136352529055768) (lf 108863060230186) (lf 12282159251)) (node (lf 614467) (lf 1116992771199516696) (lf 614467) (lf 614467)) (node (lf 51132995575837) (lf 9298276015816687157320) (lf 51132995575837) (lf 51132995575837)) (node (lf 14020102025499227619420) (lf 8117234002149041668108) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 516111) (lf 1116999921649516590) (lf 990910671452045368) (lf 516111)) (node (lf 1663051) (lf 8043591149838238384156) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1004421474092253204) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 9002956940865608237068) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p34650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41b2819d033096e12cc8375033a11a132c917449f8712127a816d02d2286132c819502d898612fc8165031a7fa40c42659140a7fb12dc259902ca7f716d411b53f9834e074a9fbc4b724614fd626584b724654fce0e080f7041d4fc63df93eb08fe22e445d8923122e231c455938303e707cc26d53ef8f7e143c2ba93e327db085446981d3101b21cc40653eb835e1d7c9f4c47f0a7d4ece9d990ed203612c487843a980860ea29f3c68d0d1617429f2c8cb1213242c48453e3842a15d42d053e1807e020a9c5c5f327154f7e83b923f095648da9eed0a3248a12d495153db86f600e40ad938d072d127e369849ea7b3166438f83c309f1454e81c9153096a451a9ebce051d4e12d473c449f8282127a9eacbb900ee2c229e9c97f00ee254a9e8c5750ae230aa29ec1a908fe14f29e7c3870c8a17429e6c5c3003a094a983c049260d4f2e020805f010520d64388834875711041d553c9809e0eaa9e3c13709414f1600a801d01054f0e9db93baa78300fc0b393bf8032020a9dec5990a4d4eee02f8252a773165c2cc849aa76f182430287b4859f088c16753b5871204dc24f53b3a766407c2569022a767131c25a9110a7630e2424f53af8bda08da9d6c03f01114eae196818301114ea607682aaa74f1914054828aa4b71edc36f877e84fb0884049827c8d331a6434a85d0a42b1344290439386f60e4a140c22101260a027f6caf7182e02ec63c4feb9fd648ec1ee9214905f0a4c4174feb87c60f5c92d4fdb9fb606640ca8f749fb73f240c98f7c9fa73f4c7f58fdb085240227f5cfd31fd6109c7ef4feb885a3f4e7f68feb08663f4a9d2d2e90fb14e8e0258164a7431ea43a64d919b2215946cb539f885e10ac921539d806a4e6e2ef8398905f10dc2ef862d06f608840498035050220bc1cc487d918a21f211cc5f3009e08e29ccc5f10df94e5e093803705ee12dc98192fda5fa056a3f9c8c50fe508ce0238232a72b0d0c37553938bd21e4437e53918f261bfa9c7c37b086a07349849331271b21fc3fac8710fe94e2e0278236a71316fc2e0876ea70f16dc2dc876ea59b182c966538582aa074a9c1c50f0b414e06342837701da0aa29bfc915122e23c29bec6850cae1aaa9bdc7c10b454dc6112830f26e14de62f0862d0442024c98e827f25d2206a9bbc7630f694dd61c2859b0b320f3a9b9c09704fd2136488884ca6e3012c11c536f81fa04829b6c14109450c6e1ba831aa6d713fc2838b9e805f00bc1ca5369870a019408383ce84a3089c03582b504a14d9e27f850717754d96912843325094d8e91284371fe14d8604f841ca6bf06e40da841c9083248c420535d8b4607449adc8c926b3245c402533b8e1a4cea9abc7c10d0611a435692eda5da22523b1c7630ec217429aac5671919039631e869c81c3038400780e4a6a7089c1285351813e107a966c22725994d3e9a7922b2692486a9a7d34f085610a47fb534fa4d610dc7f4534d9eb210a47a7534b835215029a4c43108523f529a3c6850d5911de2cd810708ed4d1604f8420a6873cec7ac84371d894d069a0922b086a3fda9a0c43308723f5299fcff3251e10dc91348cf91a2233a99ec047046d4cee1ba823f0d0a0aac0fd831ca6731d7c0d7834aa66f165c3b687b4a66b1b4c0a082dca6671b0c2e887150e014c862d993210cc14cc617784cb024a0572997c60100b20eea996c11f01054cae3b387b4a653239c40f53278eca1e5a992c8a912461fda991c77908721982990c8e51222235298fc77909921bb298ec21d00660a54118531b8c56197a98cc03d023e037a98bc62d0526197a0edc0db03b6083a98ac355041d4c4e1ca8661262321e4473c90111cd4c3e34f82c8a61716f42db8288905f4c2c41747cd8f9a23f4376530d8e46061c195488d911a4c2e4888874a613178c01c84cb07314c1e22783aaa60b12dc093815ca607179417b8230a6031c8c0c384f6a5ff085410085a1101e248c46352fd90421fc647687f0a5f705e438581a125f31d0497bc7ff11a224320b7c7650ab105a60b7801102d1023604e80da81170234006808a82670e1c09952f582620592099c6450152107a098c1330262083a979c84d122223ea23bc69b08ed4bc62cd869b08f50e961c183a4a58b08ac18392c4a5df166c23b4887918a221a976c92311dd4bae488888c91030e0c1d547c58f8a220296fc38325bd4ba6488882ea5cf089497348a18f9a2282471c44d07551f1e3e388e2a5cf0c24119484f8f9a213a441c7c711054b961c183a8a5c71f4441952e18cc2223448888e4a5bf17bc1d552dd844a08ca447c13502d91f463e8888e846f089411b4831920220c211dc22504754b6e10c807725b3168c96bc11925ab23343f3c8f50fcd19ee0c08185004d19de33d85b70ced4b4e0c1817f004d4b463b281b90ab14b3e0768116a59b01ac12952cb8b2e103423b41ff83fe07e43ab834d0f021f5e432892312251f5634287c101da086c2d188c7119a1f5c3ea88b90fce23cc2a0811508621aaa382c0bb021d1bfe38285b90dfd4b2611382b705094b1e288850f09fe2efa8fcd1f9094a12e48eb51f9a3b212b48fc52c5826a1b2416e4d8f974e141c6c752c3836a06e421051eba58647ac21b91d2a58710c421591dea583131425691fc9e930f541f183df1e914afe25384b9211d4af61bd84c10725) (ReplayFast.packedGroup 6 0x2fc96c424199d634b45b69119207209022ffc05b00ba083a120c4fd06be33d43ab8c65142a284ca108ae5042e01dc3dd85a1118e2324466884110ca23b43f3933f0f02195c3278d29058632d4076827505520a94087834d0bfe090405880b70356508e3e78814a8430b1ca1087b91a5144665b68d2d207208643dd835f19ea1d5c632942115ca347428891190b4207b446388c91f2a219447680bf0f02342c1498587069a06bc69254218eae0b041638cb51a5209d432b82990f0220fc48f52d7a5ae506aa02c20111b54fce10a8c650176076440493590fce2324382941b01da34a41618cb4a787045435587eb8fd623e2675cd0119d64f0a809c68f08f133ae6018d2d0af64fcc1f88b6d18061bfc0b493bd1a3a053c80c90292046406c81283370966097c675901f2026017c2938591030e1c8c2a38545276e0af49a953f396da300c0b48d1d029e144481053f1807a036c9efc01701054f0e5b68c0302d234740a78ed1203209a481253a98bc6503213bca1514260b041638cb51a523194342865705321e1435382770bae1bac308939f91fa16ca9cec68f0d654e6e1de84f8a72f03bc08b538f80824b729c1c7bb0af616829bec8cf0b414de643788d2a6e709cc1a6535d82821b4c16f5341801a00640b6533f8efe17743c041db808a076a989c37b26251f562b187d4a6771c2c9f85331844e4f0a991c21526b94c7e19c933aa5f7142c97d5303844e501295ed03327bd24ae3df938292531ee49be49278bba4c7a492c5dd2645248e9a0933e8e0b084c38249218b2e4fca48bc431273d245621b939c87570e1c1d5491186ee4ea2485c21d272d240e1bd939a92030a549bc402f86f600ba47ac039271d23463199372918b00dc98148bf80724cc2154c377055109fe110827e88170dfc20543b586fa0ed21ddc37d07750c761ba831c85570ddc15542a586ee0a92203c37f080d0c661ba831886930dcc1a442a786ee0a9a118c21d04610b4611182d0872b0dec1ca487380724af21c8c37b07210e661bd839889230e0424843b786fa0eda1dcc37d0771123e1c0848e892b0e0424a480f90e6203a437c87310dd218e4398862909721cc425483f90e620fa416c87310591fae43987ea84032344100480b91a2202a44dc8d1113521c646888be8fd323443f447ff91a21ffa0d8c8710361002e438800a904b21c441247df90e21f7a429c87110a51f3e46287ce916f231445b47dd918a1f72451c8c5114523ce47a88f2913323d444c484791ea211a41dc8f5107520ae47a882a914f242c45348ad921622b2445c90b111523b648b89149177245c45d4893922e224a433c91710cd215e48b88569073245c41c48d9924623623e9c9230fa522e649188b89153248c454489592462252432c92310c9216649188588e2323b438848fd91da23f2461c8ed118522d647688b48fb724043ed4819922220623e1c9110f852276488889c8f4f249c3d348df92561e9a46ec9250f4d236e49487a691b324843d3471192061c422d9c8db0b65235e46c85b291ab235c2d9481991aa16ca40bc8df0b65205646e85b28403205c1004813902a0802407c8190401200640982008fa7203c10041b1900206c2005c7d300151f3e3e7800a8f971f2c00547c98f92002a3e1c7c30015201610a85a31192245c40281a703a624543ab877f118e248c43282ef0695507e22f8420a83b0134440434786e60d1a1a5c37306950d361b9834c880b0dfc202440986fe1022249c38109254afe26092bea81308a4a0448e38706238a1d4c383075105be2cb816ea777089c9dd530787064c1a9e4c38327914f3e11493cea78f0e249e34233844a08caa0dc21b26f54d7e1c3935ea6c30e1c9b0536d8da64db29a2c38726894c261bd9308a63b178498e533986e64ce29a8c38726a14cbe1be932ea5a316249684235844a08d223dc59b08f50a161148284851308a4144428784520a1a1d3c383074d15562cb855487470e0c1d14423870e108a20ec3870839106e1c3841a88eb166c23a44738b3611ca23cc59b08f1126e1c4849a84a7089c129424f844e093a12ac22704a90a2e114828aa593028496442d984560b6216ec22b05b9128e1c484a2893b0e2424e424d844e09321e6c385079913ee2cc84fa89f3166427c44f78b3213da170c22b05c10b6e11582da85bf08ac16f428d84520a321e7c385079d0f2e1c283ca878f0e141e343c9870a0f2220fc387083d10861c3842089430e2425044f38b3213ca27ac59909e915762cb855c8ab3165c2ac45578b2e155a2adc5970ab54b0e1c392c2a7ff0e149ff53cd8bda4cf29dcc38927714e9e11493a68b9f173c9e653718be24dc211cc22504714c062cc9300a66b08ac99a5419809a4b7aa0bc917122a1dfaa0ac14f1a39504e0f58168a2af067c8a3c8cb0ff7242c3fd50398ae63472128c60b04a120464088200a05b40b481c91570982451aa08c039072d503e9c683969053242c41448b191a222c242ec90b10b95036375940b872e23fe43e88fea2a704949ed5031a062454aa04c2af01420a22413c841104d501e3f988fea80b018c0819352a80718243a448e38bd6238aa00c6630cd2174215ec7b5057a083a9ffc06b0c160f3a081c10301fe009a1cbc37b072d4ff600a85bb046d450e2e1801d26a545069f386b2a06740cc25484c3097e)) (q (ReplayFast.packedGroup 6 0x21daa7ac13102d553ce01f85ff004d53c62ff8082a9df50c42d054ed80860e92a37c76528dd0f061e0847483470854288814f03464f8aa75c66d0d6553a696683faa9cf16dc2e28700a9cb17c411a4cb585120a143228cb4a9c74b7411a800f2615538645688caa9bf0f0423c54dd9eae3bcc12d8f06a9b7053c0e854d9a5aa529245dc8bb1191535e10b8077022d53560778114a9a7522c1cb54d18d0603bc9e154a78caa529aa67c3ff08ed1b3645488c70b4906d6366872482eb233c2d1417382ea05cc167884f0f9506ce0d981b5004d533632c86aaa99705dc0d054c98c3e01ec35487eb0231531e107831f057d204e3f38812a98b08f419648979176225aa61c8ef0d55530630f807b285152fe2d281a3a28e068aa5ec5ef0e0152be34280ed118e233442087e711e64e04a5781148fab06bc3af87d4a9775284a0d54b98e361ed2a5bc401296b1a2423354b38d9a1ed2a58c689055152be14986aaa95b012c11d54ab8f8e2072a54c8cf0b49529e0768685278552960768114a94715ec3dd85a2a943233447987e7118e21040768685268e24441308116a93f069c3ab834ca93b18ec143549b84ea0d32a4cc079022d525e0dc946ea92b51043555493843601e428d94918b4a451c0d054338f8250cca0d547d817651f2a47c049074952363fd87e4a917209443f548980f2146c08c9487a5aa1692a3ec0ed04ea04549c0945990821f82a28c75f08021502a27d2d306593ec607a84689f5f15ec6944d2d8eda1572694c2150176506ca2c88cd03f21f9c08a4d258d06513a68ec04501b933d645c8802996b070c2ad4c65a6b2204248fc78104ef203448f424184ee0db41204c03852a3eba572c1af0ebe0d32404cfb1052a464a120cc0328fa2b94a2882151a5209dc12083610586319467a8cb50176069c076827503aa200c40488410fce0a9412c810e9a17505408a42779a5a34a4120827706be319467a8757058e0b0c5728cb5043609d4a428d0b1a3a34948b68265231134762af8d1ca8c3017c9a94d25850e0a149d3866501a2116a68ec7570f76161c6928d1d035e0d344368865119e21c448985a10a7e12a43bf42779a523194a3e8ae5180634b42bd82c3196a03b410d87bb28c21c143f388cd04ee1682a42c7bb0aee196ca41d4330b4552063b287230f6951fe2f583a2a8fb0b1c694547b82f20682a3cc5ed046951de0dc855aa8eb1a0c23354738c160f32a38c205024140e60d4856f0eaa1502694d03906da34a2a37c40d0ab534a66018d2920720d846328cf5034e51bc57280bb28a2516610a9458a8df0904694903918ca0d8467a9451042a1f040d385a31192233c9ac81d5052a0a3c424886d11ee0d343d082c10d4e32d412d82a6a8cf104405550399a5234b4a33835f18ca33d432b946b196a0b04572903928bd51b62068476a8bf1ee4a2f941aa8d71d5c494868504ea50e6477884110ca50e415441ff8eae1e040ff891328d3210415454679a5234b43dc8c030af608542d1945f0cae3192a32c40d16db070c3b6855a8d5f053c0e9427784ee2db2354c6af0f3a1aa2a31c2150b45517e46488cd11da23cca2f546180ee2db2a2fc7810f421aaaa2ec6910d654fce13a82a8848309041b693f2a8b7010411d5459a836515e9ad81d4a7e7300ca2893f2a89f03bc23353f398062db4a278ae500ee34740a793f2a8ab1f9c08b5453834e0752a27cc03289e51462ba8d1ca89f513c601824128a231941b082c119ea32d413a945528a6199c3378287046a4312a2ac233019e0a14862545388b6117c9d382392189513e5b68c030482157ca2794519a163194060821506c20b1c67a8d29034e1f040ea935b0b45513e2af82150b0a349468e81a9029e14440e99359119216843e082c71a5151360608659053d512e0e987f9a6b21fe2a24c1fb0339090669690390481511e0a281eea88350f42d2543983f20d32120cd2d0f762db410c82410a36168446687e7119223b403e943906be319467a87570f02195c694944105862b949678cb4a88b06a43aa93e8a8871a0c35654418f760b1c1608d2918ca32d4494943f8b4650f646788f6a873300c696857b287150ee44a87e0a87309045b68c031a5a1eec108851b0b42233447987e718ca084496c8ae5058e0b046948cb50c3e4d1aa1bc689055550a608b87eb0d59505e08c94158fce202288cc8a110f534063aa853e99d710ac8754753a6fe1e02120cceb1a020d7c6328cf5048208e411a92dd04665052120cceb048234b45b69119043240e43a94ceb980634b41208d0119d608e410a857b28521d4e3dd875309fa168468e88c90db6505aa1ac5a128671e04a18c8ed119150bea0d942da5aa045aa15c0d703dd50a696e804107f9509e43e8814a84b117c22c840d0b2109de2888d1c848334046968241047209dc1af8c65046a4b741198cf5282b16dc2f6800f0082012ca0a8b6ca843236446354159a5a0ff427e94150abe15940f781b91a49505610c87bb0eae50842d08ae5119201dc50988ed1a161e0422f84590cae161c694939d084509de6808277180528563e988c684ef08e4632823525ba08cc2f6804100961eec2bd821507fa13f42d088c9119a20e447688f316da09dc5729415142909de16382771a52053c32b8ee320ce09a485252d980ee02ec08c4a1580ee02ec7594a138436) (q (ReplayFast.packedGroup 6 0x249c0e387710b264aaa24ac1270b6e174c2da80291486449c7b4900d043a0bdc24a88a50fea20940ad9305118a03047a844958d72049c014800f001a124424984cf0a5e0f34210925f24ee015404a84949487174c5218ff4a0ff0bdc10e88a5113a1fd441288fb02b62314376865b1ea301f46af449585ee087435c812707021f0c00588fb114a1252521c8872215242e3fa815a910f1ae4093821d052a0bdc462881b1042227447e849589221bac26787270a510ede1799064876b13f423e83b5079a133c9808887076e3da424a92ba910f403c7658495832a12521dbc127110e06547b583b71df1221e09384952252221c97e931c910f0b8c17582dd2399125609386b9092222943fa815b05c60bbc17b82dd21a90ed61da8fe521fa497c9308f4b052a065448543b5824e13441da83db1ed23dac77c8ecb076f1ae410e8295092257ac46243b589a213f423e8a431abe35b45c981951ed23dac77c8ecb08620a541da882311890ed626884f309ea1ebc10483b5083e2e4c83f81951ea10ed6451888708c211ec1db83b5084200142d5852f092958c621b8394aae31c8cab8562f878e0f3c03083fcac5b00ec11852e1812a18ac21892e1080d4f1e2a193c6ac57087c1218245284558963c89624ac5304bc3608492ac4f17a438156258bd2112cb11c6390cf123a647e88e8ac430b444298816ac3f04dc0b3561d8b6e586e2e286faac331f0c3f656178022007c06f5615802e037a06ec011003e0372b09c4dd075a11e2b08c5b90b8a19e2b07c6552785583639986eaa68b112c9a249258c5a2492204c53108114ca6994865eac170fec9725609832e056ab03c6c7276158164438814ac0716fc33c5601801a08daaf4c2872bd20a12affc5b50b7e19d2afed2f7033d57ee1fb8528a6a318e49a855f98bd21e3c37d55f791fa1baa8a9c4cb22a557d62e286fcabe7003400c816aabe3024c06255658c8a02a41464d8f9b1e55945d04d8f899e14146c754a9a9522182af6c5d705de57b2af7c0f5040157b635d95dcabd7228c41155e98b7e005c12a53458c724d12af3c01701b957960308088abc71384af0c0610799577e04b86330811577639884c30dd54c1e2f79306abb7114444055d98d8e1beaaebc1410da60b82aeac6390ce15726ae480c4aba717c411b55d1850e0a142db800f046d4e5635d81252ba20b3c428884d0fe623ec9ca815aaba30cdc19c95cf82b6501c37555cd8d920b6aae5c093019157263ed881eab8f027414255c587ba17ec02a83baab8717bc1d455c18d8204bc24855bf826e05aaadec5ef2b770fc41d455b985b60b64adbc5b9002208eaadac6bb0dd556ce02095b18be208eaad7c05f049956b634286aaab0f142cac355ab86e61d5c46c54b3893213ea368c6d1296556a638682cd066a0c62ad3c7570f01569682e91f705ee4372a5ac0f52969568e0fc8116ab43028c04c8458aa53086c07795290b49567e38581790432067c3fb88a92b3b13741d683f6ab37070c3b68558aa371eeca8d5599843201e4a5f5597834e56563ab834aab271eec2b285a2ab23158c2009266a9ab086ca6a558f84361692ac6c70f02fa0c72ac5c275293d56262bd81d4ab0f05e438584daab0b217443455838bce0e5a6dfc51d0a0e36faac0d2d3004e0b54195557f8d061aaaabec4fd0a32147428284f3172955ee10a81a90ace515ea2b85a0a4e70cec9395579867605dc386831caad355a49058735257555a63988737241d5576aae8bb90a1a2e626bbd5691aed07ce3859567121a233c45881f30b4955deaba8ca90ace2f92abac5650af62f7aa21c61d288555a628d9568aae7195c3c25571830e13eaa48c219292155be2b28b2aaadb1d54a41556b843206826bbd56b1aee14745ca556b8a0a141c5cc55698a32140c5df55678e161cf2939c1772ab1487e7e98917243e10dc93955658a3a363a09dc13f0276083aab1cbcd0a0a2f02ab0c6590caa32ba1f3c61f07cd557e28d85111ae5557628c850f1725556e2bb85790ae230faaacc7bf04321474a485557836e083aa6fc1050d1e537aaaac1b90826156aa65c0792995554e34d810708f1554647f86e6a8cf0404a33554f860652b2aa6c04d02d5552e04e95498c760a22aa3c865069955160d4856b27094e063af9380a9872364a615541817a5502aa1c0ef2a83084ca9fd4a32a7b4b5408a54d18f82086ca684813902604520c6c21b022e1f843f387d3119a06342d2553b807a036aa0bd417039d28562838179142a1692a95d52b037a0b62a9cc5e90df954ae99a952b05b554de321828aaa6b07dc1a65533829a08440e955318eaa1e023ffc7ff10c154bea8581d2aa5b15ec2bb8c2aaa571b442ac552988ce549e44c88ccaa3b15cc10c951caa4b23dc3555523826a0b62a90c18709f1547e2b9945eaa3b1444a8dc5a128621dfa0ffc27503fd520e3dd9482aa130e241c38556a70309d49c09509069954660fd8116aa2f10540e0855aaa2b1fe40e755138f72084c32b80bb27855236a46819aaa2306f4107550f8ab608149774d578eae1d546ab550d84ee0752a85c80b10d954264338842923f069c3ab891f03a9541e3fd8800a8bf195ca2f550584ee1dfaa81c04501b520162bd8804aa030b2c19554ff840a156aa7ec82904e153ee01a8395018a53e63ef887e90671f3c41954f78f8e) (ReplayFast.packedGroup 6 0x10d401a8e990bb20e6443a889d0a62123c249817b012a21ec46188fd10fe1f7c27e87b107a218bca0686e70eee1d242cb8bc50af60cf4a488077018518be27e8e990e5e1ccc39485b10a62124c0919679015a160c6e2862e8b07165c72a93a3038e160caf586df08ba341a72ac3031c9122c62cc859b0bfa17ec71393ff1cd518be317863111b622c4298848f092605ecace41379d2e014c74c87b10e8e04dc7368e791ce61cc425d8e550a6258ec7384e558b2e36ca09bc7b100a61d1c74b8e991dc604dc719c7311d2904de01a85d91caa501c43b87c71c6604da718c5990b3638c49ff8e809dc73a6477185fd0bf63602771ce991d5600d42ec8e55280e21dc3e387b10e8e04dc756c7371cd13a3601f8e8580be0222741c5310a0a36a272ac4c509723aaa719c0350bb2165c2d585fd0bf6360426294071b6621ec2b296509b0316642cd8e3527fe3a1209bc1371d223aac25c963b0b2e3a9c645c5311b6504de01a85d90b2e1314a03887b11fa04dc6d985650ace1b9c3778dbb187a1ad435d86b905c60d9c728813505bd04de26285d90b32165c1c4936d026e128c35a85c50b721b9c37587710ef20b8ca568d8105da39546458e529b03176470f8e1b19170f7cb1f4a4d8b320f44295448b8bda553a244c5990b3617f42fd8e3327fe3a0a029c0ad1bfa59f474696851cea115c21580351d321764b1e8ea3012a0dfc2cc85970b36322c6c28d871b0229341cc84890916100c43a87c31032014c1d99676991710acb1e8ea31d5a16642cb8c8d08fe322a756d3711c3a0a541478ead1c8a17a477156859d1a58f43d696852d0e5a247494ee38f223b8ab44c4ad1de15a1e217963d0f5a165c73885311de215cc6c987911cee32349b882951c1d5a160568456ad0718ec3395675a87a1aaa746d63d015a3a247468e6d086a12b4b3a8e8f08ae165c6c385650f223632b3ad63d1d123a3473684ad086a02b4324967508ba3222b3ed67d1d0e3a5cb1e8e932d02129474a56818a62165c2cc8da91d32166c74a84d11cfa4ffcb338e2d2cff09846ee567da6e256f474c967b9c2e099c6ee56798a6258a2b3bc5f726ea3a0a183c6c9026a0c1c16f5675852a4dc4709562d8bce58b2b39d5cb29f2240a982c6c109212f1e35c8bc72609576e02485eb2bb559c62cc83f10a4959be9f28740acdb05e410c85070f7659ae8ab85a0a5f70d0c97d56698b6e0a2ab33c5990b36599a3e6c7cd10f5580e2da9602accf01841f683c8accb17aca0e566388560e62b30c399291658b2492c2931249242e485887eacbf165c61f85671b6959762cb859b2cb702a43228422acb31b2416f56578f261642b2ac7710b21594e00b80daac6b1dc4b1a40f38b2e166c20e841b001e16dc44040f181e203cc3e1565191fa1b9ab26c5972c9958e62cc85972c71593e2cc85970b360f1c1e485bf002e108aa03c43507312f1ea0386ec964b2c942b3857b178d59365da85671641592e3648702a96303d4a58547387de51cab24c2152c86168ab23c1a9264559163e0941b2c8750f435656418fb61f22b1fc6230d3e19cab1dc5990b2e58eab1ec6c7277158ee09b849cac730e249b656378f2a58d60f58590ac6701049d74def8e4e4ef26f5cdef27fe37aaaf5c5ed2bbb0c24a56556f8b2e166c31c841aaa93165c3ca858ca8e701841e452fd8f761e1293bcc3f24c3159461c519d80d651ca8afc5730dba24ac9f2873c964b55bc592507f82764ec281bc5d72bb9102604a842f0811231614a88c49e370a3c78d4f6b8f561552451c8a310a13d863a38f518f5e1aca778c47d0abe3bc277bc7650aa93bc62aa8531085e361a774c5311b0d3b8e31d86789dab0ab4aa44ed38b82094a521c639083d1fc628e8b9e876f1b9c1d7c6550c450e8614485bf26a50e7e0248043009e013400685ef0bd60e841cf83af076e12dc7ad800d076e12dc887800d076e12dc13385b5257644a48078f6b14861fc2493c095086203123f8c00d04b2457c9a982a1055a24048ce43b78b6a1fc485290a7204a3b847c083b704b240dc9a982a1055a240482147f18b6a249c7718ed11dca3acc3f8825b1da64d4c15082ad12023b52764c58d03721652761c58d0b2a20d60dc855c876b14b438b8524875f0ed41d78835124f099c80e488785da413a24ac0950c56125241ac5d31dc63b447728eb30d721fc498e882111fa1bac3998ed68fe30bcc76b43af8b7216dc2e985b500520044007800d024e3d4435c907f0fe23bec75a83af114a22743fa883511f6221c17182ef1dd20b7c1a2834f05023b9a443cefb0d724c143768927038e1dc42ca8ef6875f0e042488493099e14bc1e684211dde3bc42fd80950c5610c46af8a4d075e508a3f8c6b9024e0e0410e82f7110e3b347b084910926133c29783cd08423b0476185fb0c5614c42d98ec911fa1fc437693050ee2071c2c94f6185ee087445288a1113a209447d88c50dda1bac309864f0b65221e7ac82f70d72049c443931d1036208c410889d0fe623f424993050dda5774493852f038e1dc42c98f60a0ff099c13490dc850318b414982809ea33d6c133910e892b10c420343b58b7216dc2da80290022003c0069087076a125494a4a4385e2483224ac1270ba600a435c8495255e446c8008f63043a0a5417b907f118a124c41188210a5e1fcc47e93050dda)))) (q (q (ReplayFast.packedGroup 6 0x57ac70b430fa75e37d2140cdfd1b8a385c6fd8e6f1d32014c74e8dfb061e1984244963b2cba0a0446b84a71c81235eb2e937111ae391a492c64b0c45235e2ea803507be012c3988de328190a0674c8e9d0baa00d421b80531bf60c3c24483df072a21e4473887f0fbe21d4974837b0cc213f42af87b10b2e088404982930c5a4dc47268281018a4c4cae5865f10321d1c1b983451aae069c10986a10d4617e40e9880d11bd1986244963b0baa597435a88d7006a10dc1ef839510ea4ba474986b90d824dc472b8e47026a0c0c140834505bd1226b1d965d0912235c49286611c812496b2e86b926e2198472348d7ac7639c435c8e111cf11226737965d0cc2390c6f784888cc310dc01a85d5174618b41498093086e00d433044898baa2494b1d8e4106f6165c259891510f623f4b1a86e6861f37ec74c85d52cba0c3c2448e451c760decb1d8e41095a245443d88fd124e1ae446b4927acba24969b88e4691af1de437347dba9ee0e52244cdfb1d3258ec2448d6f1d3237ecb1d848911ae175449287db0d6a4dc475384ad0d8220bc72b8345026a0c0c16f48d79d3217f42fd93711b011f6e21b803506f618b4149822111ae206499087db10ea572c2c08914924b4dc475744898c5a08842ea892706f624942448ea309661ae4a138914924f18b414982210baa39c44588a4d1ce90c3e6fd8e990baa5974493963b26e20c3c71d8e71116239d473c8221052618b4526c38108721de435c9320861f1c9cb2e8a4d061e391c3998e38861f10dc01a82931cca0c3c3168293086e00d42ea9313072a21fc3ef857b2b950c3e3938eaf149a0c3c72a4e65852610dc01a963b0e4e24947518a4d0d723932493d65d1d32249c3988e431ce63aa4492c37b098a24949888914924f597474c89271c8639cc7558293006a10dc1878e5507a20f54b278e809cab18b439385d5262639343b886b52731249e74c87371cca3a64b2e9371124d393631682210baa0dec1ca887510f22064473860f0cbd249e21c85d51cf2391c01a83df072a0a4c316887f26261f7cae581c7124d38ae17186eb0e66399a6e9c04b25b9372643f87df2be1371674c82651cbd249e2cb957491d70b8c0b4481f84ca39623bbd4f9019119862cb8dc480a7207c0298dfd1b921ddc74e8e071c5610c4315809506fe374c74c85d52c761984726931d04ca096c1718e5511d63a7c730821d0d7239aa475c4310c561754308865f11d61f74493810b1c6539ae2ea85972c6a4c8272ac267043a1754b1d85990b2e166c6ef8de51b9e1ae49ff8dd903d617ec2c88771264139367038e16903f014c7088dfc8cc3165c411881f0fba1982719c03f277e05aa715ce2b1c2500be1f1802e9c573a641328e5c9c0f37746fe4dc590fe21e43ef866191ce032433081c72ca91dde6e480531bfa1ddc7088e991bba387c1478dc51c0d38460f585972cad381e7338e990f623ac43a4873305e609023bbc2951bfa1ddc70b8dfb861217cca564de385c64b723bbcdfd00a63a646e985d5052a1ddc6eec04b25cd374638688d88eef58ec74c85971c1e38640f585910ee21e4c71087771ba212cc35c95509ba700cc70b938b006600d401492e71c1d37266fe8dc900a537463938731277a386a6e4c5972c6d371610587b104ca096c1338e391c4a375417f805f055a0cac1264d6fa6e239e2645c63b05152e8e1ca88c387c60f541ef8e7d1bba101474a477791861ddc74484b31d211dde74c85990f6210ac3bb83950e8e29761e885249187598c743488d8bfa17ec70393ff1c211dde215888d072a29343bb488d88560f7c1ca47779ce63a2c7558ea10966598a397c04106d24b72312c5970f261632246c7c3091a2062029c0531bf904de2cc859b0bfa17ec6fb93ff1bf5014eb1d8e9300a63a5c09b8583895e3a7a245c5990a4904de0298e97026e3a1c298848b0b0602b43d6820d0b2e3bc422d85eb176a56ec0908b0500ee37722c1d63b0f62165c3a385831d2614c42528db28b07165c7558ea1095e322a245ce9700a604dc743963b1bde16642cb848b1d563a9c2528e8289173a643988ea1095e5a02204ce331d5a3aaa09bce9700a602b474c87ad2c7639bc1bd85d9006a10d409b84091d123a4425686b9073221d42c18819043a088c7098e4d09161e5c22e8e8f0ef229722c1c5990b3617f42fd8e2b27fe39ea204ce990bb2160c21a8035095a102444683988b0758ec7494137ac763a4c09b8e86891f541c0ce44058b32166ca39413780a63a7c2d88e97026e39bc2568435006a3a642ec839910ea22742988493091e05ec09192eb012a1014b3c863310f623f443f87df0c4a13f405685830eee230c1338dd31ba21cbc1a7800f0515230e399872709fa166429584570b2e567c5d14777812a13f4056859700de00fc397873308ae55645d1472f8dce1bac3bb82e302ca071c061872981de086c317d487022d160e2d88e97026e39bc2568435006a3a642ec839910ea22742988493025a123c0bd812325d6025420296790c5621ec46188fd10fe1f7c27e80ad0c5e00fc2c186e70dd61ddc1718165038e030c077821b0b4a231c3e98dc52bd637222c1c7330b06385a317ce971cde12b421a80351d3217641cc8875113a59e4298862b0b2e18bc39483e31add1ca66e98de309163732317c0531d2e04dc73784ad0b62) (ReplayFast.packedGroup 6 0x391a40fc3f110a11b3635d82ce8c4b1efc10c86cd2b0d16be17b82ef1c1504de4598e952c7a3a4c5df8a4d0b5e22cc45a8ba309a218942cc87b11b82207c6eb844d026e36ac30e874d1b59375e5d18e968c4b189474b4ba38b5e2efc6e684a509a2157c2cc8207174630dc0f78a4d828a29325d1c56717453736b1e8e92977f22d4b1e8deb0b5e4c1c60e8e97177e3a4c2988e86977f3a4c5d1c5990b2e13442528da8916b22d445985af075a0fcc6e08e2d1d1a381cb3d48b5977e22cc2d78ba3075a375c70e83f31b9a58e440f85d900720e5c43d88b50b5e0eb46fd92151d2537eeb1c87b12af937362d788b31bae37345df881f174617646fd93db05c63804ad98e029c030bac7274dfb824637ec7004e038b5e22cc70e8bbf103e2e8c2ec8039072e21d444e8e0b024a58f47014e1d9bae373440f8bbf0bb222cc2d78ba31c3a394c09293db05c60bacad98e1a9c3b375c6e68bbf103e22cc2d78ba30bb258e47148ea11c36049c9ed82f11cc5380e1758e1909a24c12700c127024a39426fdc5990b2e1b1c2514dd79bae37ae4598e949baf207c45985af17460eb41f985991bd5373640f88b30b5e2e8c1d6859907f237346eb8deb8a0e35b26ebc8b31bc2064c7314dcd916616bc1d683f9103e2e8c5c94bbf977e58f47384bbf977e16bc4598e7309a2207c5d185991ada16bc1d683f2977f014c7038ded1c1e37ac71648b3916637345df888d1bae09a472c4dcd916637346fd95bd1c2e099c6ea4dfb9b9a39626f5c2671af2375a6e6c26504d2383cade8dcc9b9f4e340ae48b39bbe397c1328dcf116616bc1ea85d91bd2014c018881f024e0e5c43f87f51bd6055c19e815c9bd7165c0e396571bd537be09386c105ce4f6c19b82ce9bd737a40e68e1c9bcf0b8c11a4ddf8be20c2c11a4dcfac7a373c7304dd9915224126e7c26504d238644468dde9b8f17a49c987910b8a19ca459c5af071638b41d6848b1af20fda43ec7bf2af521462cc8597277212742dc801125c9207e428963d1b8e207c25a82651cc1207e6e388b3103d21466e385db043a22cc2d7837d01e216642cb859b10a2389c73c82f7096e39c41c4936d093a4ee47258123003e00642e086b50b8a108c73682671bae4eec1899353059e213c2d982ad0c6638ea428cdc7006e176c10e88b3028a16bc1be80f10b32165c2cd84cb098e0f549eb8eaf1c6a0e249b6849d2772395c091801f0032170435a85c505d6108c7488851059e0c4c129485190a2213c43e85b3072a18ac21295491d61371e4598dc71b9e082c2cc87b10b2e37647138e7107124db424e93b9065600647694dd9899613046fc8eaa9b9f371cb1e8e190be2169c73082691bbd371e45985af096a12dc2558e0f1cf239cc44683ad0b320fdc29248b3916616e49dc85ef1d2612dc74f48b3916656ec74a84c309563a4cb1e8e9e916722ccb3d4d81888603ca459c8b3177f0c2c11c48b3809e4b942d783ad1bf20fea458c59914b916be2d78e7c911b0c2cad945af8b32166c9ff8e2c8b5b079ca8145a7808208da0c8c127095658220c5c03d023e021a078c5fd0bf603c4171818b0bfa17ec0c88dd901e20b8c2d3888d2b66360417a8dee8b4f0bc46f744058bde582a0c8c5fb0bfa09a46f7418b80a637046f38dea82b700dc0ad41378f661aca078c5fd0bf637bc0788e071bf503c607885fb0bfa38c46f781970f621d3439b8599177e13fc5dc40f18bfa17ec6f78e031b9e58e42fe85fb1bde169c2d585990f62101473f8e01026e388c71280f11b021d24399852b07a20fc4a0688b081e3373c2fd8e01026e17f46f79671116258e42fd84051cfe389471181271b8e13f42fc85a70b5616b42d7848b07a20e5c9ed887510fe06440c5889d0fea124c248815d09ba06a4459880f01e238ac1828dfa9c57166c6874e298be20c14a2d4e258bf617f425a84b7116256f46c04e239c4600dc4464e239c0e00e49c588b09b9f17f42fd8def1c0204dc6e78e2904161ec419585f7277617f42fd8def1c0709a46ec4dcf8bfa169c2fb85990b2e166c9ff83c726ea10147118dcf07a20fac00c8125032622c49ed84b5093a38ba6ecc5990b3637649ff8dce9c0317f42fd8def028a0c3c6fdc265111937e62cc87b11bef1d242934def8b32166c72d93ff1c4937ae2cc859b1bd522362cc859b1119379e0f381689b9712b42138ee89b8b141428e8b669b83381c0298e991bce37d412d82671bee372c6bcc05f1adf00f49964d578b2e166c04f8422983b165c2cd844526c1230e3248454861f2934187859703d2230c229858e91870c3c52681e90b2e163c74c830f149a355cb1d8047084a35bc4619371183a3a9475884b30d720e4443d88fd1c564b7260ece99149a0c3c6b788c30f661acc0f487b10e924ef43d88749149a0c3c22780470abe014c74c85990b36102460e83f327f658ba60ec5971af630746bc86a32c8d35be2278e6e9aaf17542ec85d71cee3ac4227862497470f641ea8e72949b014c6f8492784364b5a187cddd061d235e1848232861f38041878e0311ae38143bc87ad0f2e3a643d889270ac237e43a487331b75249e7028e990f62165c6fc87490e66370246bc0531bce122602395d2861f014caf593cd1bcd0a0609786c12c41014e2cb859b00a6371414086390846003c244830e8cc3007c00781668913)) (q (ReplayFast.packedGroup 6 0x27442e850d185de4342b70c5110432053c8ab93e2adbf43f41eb90f2adbb031c59796db9676055458856d98cf613e23a1c6c70e011cfe3a1879b0e7d5b3e3dd96ceadaf1d5cb6ac6dd0efd5b46084820e920f16142ad4857859a1c3417c885710aa07dcb68485785f2215442b8865120e0d2c3cc873aada71b940aa84ccada3216473a56cf8aee167292dc8cb11922424476873d0f3e496a5e3cbc70b3d5a7627c969d09e55b360508288a49f4a1c91283d5249d3bc677488971de15b2e2ae820309f539ae0bb8e6a9baf069c9ac8dd6ad931b7436f8b6484ef09dc0e956c78dca0902b62c86710215b0e3ab8348a9df53bcad3568781825a1ab60c18712415afe3dd9490a3c747cc8f183d523a9590623f928283af053c0eb54778372161c2ad45898b1251da064d64101915af646388652b151fe63fc819aabfb57f439e47858f7e196c36f85770f095aee3df85a4ad7302f45ea56b7a2ae167ab5ac2d326195ace0c3832ead6305f426d56afad625abc60056b1829a053c68d56af82a630ea063d6af018e2f42b57c14d029e3172b56c7af0e914fb69f685a2ad574d6c2d056a997e2053c6724887910e443c80e82ef219d2f1e9ad8bc6ad4f0d741708310ad4b3b147fa83e31fa95a8e1b0836b05bd5a863dd85730b415a7e23f84da9c9b39348855325a64a0682b4ec181094145fe837907b07aa42628bcd17f07aa45e2725ce4b2459393672690eaad3705dca485699818215e4b4a569782ee39d2b4ac21528a55a4e2ad8555037a4ec2b48c7bf1fd554560a69514ad1f1c2c26e4feb84323faab46c7c10b495a2e0bb819eaca31f042ce5515842254540cf54a9aca21fda7f5d5790a3a52a27a4cfeb1e915a261f183dd21d15a1e0a681d6ad0b141c6d5568180760e62b3ec131031159ee288851d194159e61de869ca3d704f41074fc5a3d63f347e184291f8959de28e87bf25ef068497b873cacc7061c196566180320212b2bc5130dba1d0ab2ac51b2b1d497e7b4924707ae497ab29c51d2a41594642c831caaeb04f4aba564fa55e400421b923a83b306a4a86953083af075c0f881d8ac8f07dc0e94e2985ee132c71448058f762012b1fc55d0b2136f65e485071b7958de0338252aa3b026ca8e563583da1152b0cce2706be0232b06d35d065d582e6c486571b19582632b86591ad1189623f862491f316143cb483f907e23e2accd599179214446db55ef83860d6aacfc06b26a556760608f9aa5f31c3497c9256ab3314742878bb69e933d8c7a48f3eab13070c0dc8370aafb01a427483ccaaeb0d4416f555d8a3614746bd4efd9dfa5572ab9c65901823e0a72ad0731caa429aab6c7b70dbe1cf2aafc2892aab003c00b8088a80b1c340bb9404aaa31efc10c851d0b49553e0069652aa93443c17490ceaa77141459e55219686141c653551d83c2036aa88c51b292143e61e990f8aa0f026c0f080e2aa072174ac654f986aa0a2aa7bcc670caa3162a65d1570b4952fe0a9819ea96f403c7c082ef1f7d52ce0cf81f7039d52b60f680e0a4330f741f19218a5671ccc95954a38ebe5082a4bcc5d19461b7c6505489803e036aa43c13b0945032eb3785a4818f054c5ed4001819600040635473a7ca1692352c8cd11e61a9215cc2b90d3951be04e80dea8a358640ae54458dca1b8c657540d82720b72a03c17929214fee03083caa7af1aec09282d0a793057400380c8a74704943665399802e0a22140c381050141feb1e907ea72b0bd49ca5375843252fa0f9c50503e5285610c8a14a6db085ca4452d984264b6299dc63d283d3a0e38d8e82a65b175cb064e6b8a3639aa6f5c5611bd539ee3db8e7aa6271594ab653058a365662973c7b92ae54b5e10a9588a5a31eeca8e5257842e532a723c505267539167238e4492f308544bc4e2f843638ba714c5e71c5137ee2b38dfaa42b047ca9d46258a0a1892462c21d1189457e1bb95ee9dfb1474aaf4ef181ea52da774c1af28a13b8e2b594448a7b15ac29e4e8f8bce3a3a745c2931d153b4e38d94b29d5f161caaa4ead842a528a754c58528dd3a8e2c39496922b0dec48a48d184422342187c145061d3a8607e90129d23165c9684e8f80760e52017c5d9005d22ce25b88b29d17024c316827e9d13150c2104e838b9a172c33d8027078a13e2740c06107de4eb273fc7232a4139ee287915e9ceb1c3418d4e7383721562736c2f105ea3bf2735c07d066e55aa1e4c0690791399e10181ee9ccb18f42114e6180ca083a72dce5b0a1a146c54e4e5b952e144457c4e579cae35d42888b9a9caf143428d8bba9cab1314265909e9ca7394c72a8e4707ba48a272ace451e75394e7298e451e71394e72392129c9b0f5487c4e4ba4ae0f5494a4887910e0bac17b91c0910f221c8454e4787c60f5c9294e459eae0f547a34e438da20b7a71dc59b01fa083a71cc227070a182c3b149798ace16824bbc97712f217425d1c505174538d623f856b211d0bee16682fa9c631a4c2e84e2f81da54f4a0d4e2d8cae1ee4355446981de1a0c2344e2b814e152c2104e2980765982713c09d051538963d587969c47165ca884e1d81ae4dba701c077158d380634196449bf706a45e34deb89fe4fac45d859e9baf08540e94d0b8436564a5e3c21503a92efe685945297471efcab348b58be64f22459c03705ee2f1a428ce912cba) (q (ReplayFast.packedGroup 6 0x6404452c7a58e5dec8c5c51d2e493fde59d851b18f5300e601918b1fee0a3c88657cb9676141c64d50bb89fe144459e4fab9f560a5414990ba9f573eac1488f8c9e37449c78d900ca4a7494c90983d92451494e1ef83d324a55f2691284351fe15f1e009801b01115f161de8e7eaf874af481984c1094e4252be0c60308d64fea7a2c05f1e893fa62138fe8af6b029c2a781c4a14f4a9c25a90a6aceb12cc265967504b64242b8bd3f524915a16b3a97b5205159d625984cb203d50fe01c803b2039502e2f180390996502c3774f0d813e112c071480990123c328c5cc032315464e3e096752ca1447688e8bb709fe2ef288ec5112d091a963e0943f0d5518163e086a50b450ae630282b8980744741488c02a23b3e4414990bea18731ec59d850919353bfe78c825f1dfd3ade765825f1d6d400e79a913d04c2482a7cad0e51f9a0a3c8b94f69842a053cb8b4eb99ed23ae2404c80921860a4c7ca4f6985260a547734f0da326400c147911c9dcb3b948ae912704b23da2772cee51df6096c7864ee584ce3b92b5bc2192d6d5efe03e81a09d833b041ea8ecaaf7b12ac25e92a2a11f130c25d84a9211d5eee8889023096e4492b16c38507060fdaa69d62d0bce00eca694ee59dca42d282fd05b20d212cc82f444f889e1e5a9edc127096a4f6aa45d62d29163a3abdcc5db25755ede2ef85d9224d3d7e2ed85e10bce491a7a2c60526a53cf630282b526a53b9613091269dbb3b7426584b523f93b768f084b723ad025e02c821f012e508a76ccf3d1db23b742598ee49e7b3cf426584b51ebd3cf67a284b71e795ed625a9116af671aec37657b189f6149abd7c579178f08545e357adaf5a09a412e914caf5b47cc1309134af535eb4bd48ef2af5b097413190aeaf5747cc89a82611e595ea612b8f06af4f475479683e323e55e9689b920104c23cbabd1d3cd29bb466ca6e57a18c42187c6ca519ba336098413390aea337442c12c914c9d733ae41488eb49e370a3c8cd4ecd9d9a3c6c77d480985222022bcfd0210326437abafc03909964ea2369c6d32ebd5e763e09642af370854bad5799908252c2bcbc27522e55e562b38d86af1f1f04bc7579390d6211ca5857919846144458e578f8cb25252bc6c27529615e2e84784b320e15e2627c8d76ad975b2c2935787a87a1aa2b65d6cb0b1d5e1613a82a69fcb0f5c7f25783863a5dac15357818f825252a6dc21129b55dfe2298120aefb1bdc3a4577b9b5a141c5dc5779819e03549695777841204821fac38507060fd213bc757034e09dabacc7ab03765d641ad427784ee1e02b3cc43d11262322a85cead26f2527aa39c42b23cd48863019678a43f4ce4a85954491bf15dc2d1486f8f7e1414a398ba290c70dcc3868335059a237c431886f1ceb39d40fb834a9fa71b7428785732a35245e7e9921f122e10e421a9220aeeb23b4ad352578a3e495abb9d35d2ae11abe2c086aeaee30d0428e967aaedf1954ad35719ae32527a9ecd3d90ba15db61de84fa926724d449992d2aed7211c42f5769a3e61cc48fb5767a3de5d969458733250d5d8e0d38a14aec323b43bd40cb8f7e1c2c28280caaebf0504250575d807a0212a59c211029a52cab88c62b26414996912928908524992af3c00d2bcd5aa6b8896a8ae873d4cba191eead971eac3d796caaeb7069c5e354ef8af653babacc7b3027247aababd20b1f9610dc8ee57558a5a47bab3bc2192ced5bf61c296fcaea717ac1fb4dbd9b7a14742828bbcaea313841fb574f8c060f3aba6c3bd0a4d5d2e32a9482ae93409c17790d6adfb0e1cb7e974781fa11d2ba2cf53244a0f8c94357438326420aba0ce7f1aed5cfe00f82deae6f16d4b9b573d8dc65b245dd573ba0fa4224214906aadb35b8cb6c5739a4ca489493e8dcb25095cde2db869cadfb170cb7e57358c7a107ab99c09b0132083ab98c04901b54c563d996e72d9a4c52b97c00d001e0422b96c13d06a20b62b95c06507955ca631f8288ae4f029410757258a0a2ecab91c00d002e038aafec33b2bf95c8639992acae3f1edc28e85770b415c76288859eac8f053c2c087bb0a22591ab8dc75725a15c663eb95a6ae2f14442ba96b6ae2b56141a354a3a94625e2b89c5770aca341a92dc6df0f7e496ab55c56703524bfa96bc57b2d564b5ab73c63f050d145e0bc870b0a2e0d04b7355fd8f6e57f2b88c14d02a63022b87c6570cb23432afec2110a2e053c36e95fcae1b08540d3968d26f20d1ab85c3f108a95c26b7081f727df053c9f7562fac5e0fcab83c5110a1a2cd2b82d58d0ffe55aab35c7bb2cd55c0e2e085c50d3957f60bb870d2bf95c060d3915e9c4b19b471256ff86560ca40c19352acf71eec0a6857b2c8d27464e8967b16855bf62e3869c8503088c14056fb834e4e12b35c2190a22054c2b9966aadf30ef427956f7843239eab7ac6350ce55bce113822b06515bc69f2873eac8f08442d088cb11921fec9ac9647033d496e92d85a0addf1d5c489877eaddb1604a97d597034e54ba718c6971c615bae3db86dd0e795ba62ba814f0b3e451e8a3819ca0eb424c2539074a0f7005401080e28a2b41bc83d83d71dbd144e2898c831686145465045138a26147c28b8c7a8a272cd42898b3aadcf054c37195fcadcb01140b356e387120e1427949d18a1e59ec59d495b92b6257c2e849cd939a) (ReplayFast.packedGroup 6 0xa2c907973d852645d2ac2cb3b16a20db45dd865b06be0da45c38b650eae09d41178299106e20ec420886512360d341a481f905960b3415282a916ee08f43ce83290efa1c64b9e8bb8aa6b1d5c13a953503f207ec1a69585063951a60fa946911dd623e3e08174ae4f0a140509726aa6b09d43ab82a5108a210c42e88672a6a0c72bb5d76b063162368c5851d09fa3ab45dd836106d627445c38b65034e0b0c91a8b5120a22ddaa2cd459022d622e415885eb1131bdc3a758878e321d32a46c33d00ee085c0a6948d25b1621628d85a4b1071a14a57c7c12c866012a3ec7c1295e601282fc21328f93b7676e905eae2b16fc2e282df2dfd3fe6b8a8ff8b1030cf41a18240b0ff1b4cab8587d87e253b24b7c96f12da009ac20c47f2b0d60c62128383247a4d3a880c12f306133ae6759100ae2b48b421b9296acfb48a421b9292abab1ebc7a2832cab5359f410754739f8e51cc8ea52798b76172c52d8a4f14b2297c529861d0dba1bec93c556d88ae5fdc22f5561886e4432aa2c6590cb636e294dd5611956196c6e1523d8b8e16ec3385075852a41d291ace7f2b3e598a8f5c17f23d645f638c832a9fbf0b541934fab9f5645f487a828f1fbd013e02791c38be60e9a83ad075213648f425a929aa0eb41d426084ab24694146166823f04ea5c54ad44e75984615ec6c64863ac6604823f7c22101261f0a32fc0173081124e35c849285f70bec82c84b320a10bee26584b5238506ae2f595d482af0cd4166870d0eae1edc36f8e7510aa241448982fb05f255b439d877f0efa00dc25e85d52a8a21a4acb834b069206ac316829110c61a8428e81570fde239c2bb865eaa8b1b7c3ab87b7059a0cd473a870d120a1cec42a82f910ba096c18c4e7590b2219473a53eb8af60854a8d45698ad24faa67ac56b2a8a33d49f5587b8e2e13caa2bc21528ad61e61868168b0ef1614a8b58678382619ac1bc03d306d61d63c88678aa1b54343bf587387d661a2c32c47330ca4bbac38c7170a464e6ac29d85307e561be2f486b2b0db0fdc29652f786864bdac35c301261954162c095050d5d61a62f783a2b09f0e1c2f4984eb0a7614c4405867837a009ac32c20508da157297cc33b25f1618e1b7858eb0c311cc23a87af041213eac2fc7650ab95bb60a796eca9ff11cc23a87ab29fd34b60e18d2c8ed71da43b585d0b0bb1a3c977585b81fa11e2c2cc7af08d613eac2bc0130046059ac2ac2ad2b3d614e02183fab0a3011c06d584f8c721742c26c6b10f69578e1f795e2abcb0104af2584b85ea4cb2c24c7170e8d16ae2d58622b08f027c98c583580c260d2c22c01902cd610e02183ed2fcd5cae236972ab083003c041583fa5c21b9498e4f0d808a3c32c1ec44b3077027c06f561f807e587ac1cc7950ced60de04f80268133026404f92eeb06b0fb40445833808202229ecc38307364f62786c1e71e1960c636082cea9c31a0c2ba964889bb5a34a7084dc82bf03d40af5565adce5594977582f8de21bd471856df8e321ed297dc22f0cae439297cc51f25f145de10b807725f53bbe0358eee9fc71c5c3a44f11a2ee45ec1ee8f109fb33f647f183d520015ae605e80bf17a15a2605f96b89ddb3bb4b4496deb05b2d7c03b8ad89ddf182c1e54eed9df23bb41ea8eeeb05701f403d8a90b0531b7c64144f98e3e13e2a9bc3572a6d609e36882dab04b609453b8a8b0dc6286ac12d6c714ea1b7c50556c78dba5b1ac11c6cf0d961ed2c10c4af21d9607e25991108faf1f5c1a6581d971e01dc57b581b8d8a1b0c3da5819842602ec0ea58178be21c0ac0ac76706b5604e3aa85690ef560460b08163020550de07a94369cc7398c10749118d1208fc488580f8e2a1c4c2e8580d875a554ac05c70b0a161d02c04c717077a4e6c1048478ad1f05e4285968eb00f041c34d97df08ed4d1ea209346ad3b1d943b087a90a461d1c37a969d07861d8ac02c7c12b1d600e1de9552b0031ef4ac788cb119a242447987390f461ab2bffc6f10e8d5ff6117829eaff71c5c27c5673886e59cabfcc68501da5302bfbc63908455fd630387b4afe716dc21157f18bd64b92953c4ad098a4a9a72ac9b927ea3952befd3a7057d49e693c92b70a624a9aa5ac2752fbd057e34494b502be0aaa83cd079210d5fbe92084b12465586e2f4961b0ce5429e363849a9373429c92449b7936e26e401357ed8b6a16fc33957eb810e016c0308478afd308bc30e833f21c55f9e0308086afcb084c05d81d8afc701341d257e18c6e19cab06c1871cfe4c04acf960cafbf52c4a5a815f913621220acc1371d31000e0af800302b159263e09648a0f341ac1ea9078afbb187c35448b38bca22ca723c5611c8d0ae631f82b8af6f179cbdb569786765a5a7d8c6891f6116263b28588acc71c8cb31559f8c16567a769c1811da53abe3b58eae891b0e042464def896a37bab10c2232c4105ce0bb8172af3b3bf48f75653830e1492a9dd79d2d1942c6a9d826504be42c2a9dd11b04ae4552a90d5212ca654eabedd0e5227a096c90557d9a3e644d412d90dcafaf47d47e3843723a95f56149916cafa70a5485c53118f7e168232ec65d26220e426e4cdc90729451e10c9146a26f437c89b825b24015f467e3916d051e4372be7d14d2f9b095c88550b384be0994859577b886a3f1a89cd139240e096c87057258022))))) (q (q (q (ReplayFast.packedGroup 6 0x55925dac5b70b8a1c0a123c84d043e1aec09288190f86091c3664bb382b2606a5d5c5992971200eaa3880296ef1b4417048bd8f72583a44cc57f2df5119e200875f035e3ba427788bd03ea22642334973834e0d1a42bc6b9024e573a42ac2b326a504661a882e08227044c0fa81188a830dd40bb880e89df168c45d854085f32ddc17c8a9d167613bc59080bb10ae2edc42a8bb9042625cc4ba8bbb0f7615ecaa18bab0d1e0b0c5a880ed2a822e7c35986490cd61994bf2891f301e2ed499b8b8696ef0be454e8b3b09de2c8405d8857176e0dac0b48b6517662ddc8c58233046a4b742da85b90be2003400896a3296e09a413082c326a63e828c5cbb316760dac5b2822f06c22e1c17c8a9d09de2c8405d8857176e0b0c5a894dd01da09d411e82a5052e3b9e41c884297672cec1b58b65045e0d8417c8a9d09de2c8405d938f1766020c00b805f01b63e147cc825f1f152ece5c382f9153a13bc5908b3b0176215c5db800f007a0b0c5a8828504ea3e1a5bbcb3b06d62d9411784ef02d20d8417c8a9d164202ec5bb8233046a3acc2f88ecf05ea3af25bbcb8705f22a7459d84ef164202ec42b8bb71d6a0b0c5a882752b8e3b9a42bcb3b05f24c3c17c8a9d09de2c8442b8faf1775215e17c8a9d09de2c8405d821310ae2e7c32c857926f653444648bab1126216ea67843c90af21545dc84ef164225cc4ba88570abe159c5da85970eca216c3cb86f50de21a643da8717301e104e209969290b713bc59088570ace2ed43b2859705f22a7405d8855177225cc4ba86490cce19bca68980f17561a6c3da485785f22a742778d291641215617c8a9d09de2c8459d8855176e34a442a8bb71766187442d8b9f05f22a7459d84ef16423ebc5dd80bb0e4e157c2b38bb531261d9432487970daa0d841b59801170e2d9427e918b1dfa0cfc117885716ee39fc1d683bd17564d5e077935697670be454e8855176e2cec2778b211f5e2eec5a8905f3121216e17c8a9d10aa2edc59d84ef164219642bc861d2f0d215617c8a9d09de2c8459d80bb0426215446687e7294a0b0c5a848558f7e1c9cc4685a486330974130874085f32cec16082f916a209d45c3831917720d841ae8bbb16ca1bfcb64831917720b1c5db861d067e483218cc2f906320b045a88b3b04ea0d745c3431985820c645dd8b3b05f22d4413a989086330c6459d48278f725dba18cc8270cae1ee45b2822f09de2c84a9a877105f209cc1b882c116a221545bb8331047e2ecc3c095310f3e1d445da958906b60b2c99a83191a5a216c42f8839108e5134a1b8b9f081a2eaa5d9c6571232244c48d8829108220ec1359437053e01bc5d580ad26dd215627787b9164254d442a891d119e621c27e82150b41215638c92e70daa1d2217cc2f910aa2eeca9a82c116a22cec5d98719058e2edc3dc86850cae07fc5c3835d16ca08bc14c883b0e92246c36a92e697672cec42a8bbb2a6a13bc5908bb90f6e2ecc1ae8b87293e219448995a70cae209a5d9c85517762ee43db8b3b05822d445b282c7176e1a1432b822f0c3a20fa42ac2c110a916be6fa85af1c41215617c8b3b09de21541b5871902d22d94163822f176e0d845d99481273256166ef8748a9030a14143801f2e294e66704901521725b7c17a878921912ece277836116762d9411781692dce0d845c3871909de2c84c43874909fa377c80a90b905ce5c3242acbb910aa18744134855904e0be442a836b177219f43d78bb2a0a30ef4ba34bb389de2c8410a87bd16ca0cfc35680cb11ee2ecc467968d06c213f4b06485597722d442778b21058e2edc342861d10aa165c5da85672c9121565dc82c7176e0be430e8b510d0a13bc590836b16ca0cfc10a96490196159c5d99481176920fe14c883f0d4d0be617c8827858e2eda17cd39917762cec5bb905106d62d94198822f312e561438387a30e1e2ecc17c976b047e0a9c413826c85f316644b989750c3e2e4c291969d0f6a1d1cbff982f0daa1bd45d582f90d322154bcc8b50b12f0dac5b282cd31230d845c35585a7322eec5bb836b16ca0cc4ac2976b85822d42ac2c685047e5dac1535051977213bc5909585170e069c9cc8bbb16762ddc1608b5120a20dac5b25585a7320d845dd5399a7322ceaa9ac4ef0af62c829ccc2c7176e195c2778b2116ee0b045a8823f0d0a0a9c421883910ce0a64a4f822f170e0d745b243498eae08fc13a953506921e8c4358847054d13bec488bb906d22d941b684ef176e0b1c1618b3b153a2d44ac2822f01da2e7c1af8b8704ea625c332866b050e08d49cc5897b12e62666ef8f510e91625e5a88b3b170e09d454e80ed16ca08bc9cc96e70d654e665dd8b870eae2d445b290b906622ddc38c939905960ba4b7f90c9312b16d42e08702a73338241a490b710d6211c15282a9047a19f4196817f1c853a8e127824d0b7e4e62277c36d17760d7c59d8b8709de51ac5a844ef86da2eecc488bb906be2e1c3ab837316760b0454e86570f72086ca2f85770aca157c5cf8bb50372624c05681ef09de2eac341957f2f0223bc47884fd11b223b4383877d0daa1d2a277c1b90b2e1a6c0838ea3081a083c09887690aae11ec27793b0b1275344a368baab1230da4c485787af0e506ac48cb3b06da2eec5b296c90e4e1bfc117833f21ce4b74119823506be003c7e785b70bda) (ReplayFast.packedGroup 6 0x4543f193593032514c0d48a3b1a5a2a020ecc1d30176084c2af989f03b2225c5358bbf147d225e05d82130f72195c48f9475146507661c483871a5a074c1ae80bb0426225c50d8a0f0f72195c0ec4897845e3e2c7cd833d0cae260235ec3f50586074cc4f81c70042005406d87710abe16ec2e38383070e0d843ca836b05161af42c2934f231626ea35ec6bd13922a0453380bb29aa50546fd46bd84260de43e08d29283624b44de89c7136a231c07786831c0206a43af837311b21a9423386170c22225c45d86bd2e212efe0778bbe928729442a095711441173e1c3983083a7074c161895083a7173c49b82150abe1f042d188c926b259bc0e98942ad6f192435541d387120e1c696894f035208542af81d2acdf08542af81a703a7074c4a5814f1269494632b95a693332504ab8894c92731874b244933aaa224d22e7c2c30abe173c4a08369127e0cc42dd80150476627c4a4838712a21a0c3e089330b160d9c2c489471286119c4a7493392aa25442dd85c7127219cc97d45cf8b9600942dd80210b8e00542e7895306d21c6449f823b05860db41af8951127219cc4aa82df25f60cac19e89328b9f62bc1c283892ae2253438585050f7e0cfc16189510c3a59bc2ce43f58b9e0b0cc4f894900420e0c00a838712a21a0c1fa84fd126a0864bc089390c925e3c32b894712aa11741b680da87eb0fd44a098872fd10fd64a889990f8249449e283f4a4a313f44a5893524a205dc19b96b7315a054cc57c369127d62b649a89372dc2252abf4c95312a218744a8989f1292252c4a987bd0d06143c9289279ac8616724ccc94b128a2664928c5750ac224dca84894e93330e0c1c2922724a20f5494645cf8b9e266272ac7bf0f822a1a2e7d5090b9600942dd85c707060e249fe82c306da0d7c1b4876f0e060b7c72a97990b9e49e4bf493b31dba095c81857e9804a00540b552798b76171c33993fd1386282c5398a2514ee0cc497d4e558b960db42dd83690e06171c33993fd2a1249e40f38e5527fa270c5058a732fd229d272ac38307124ecc76e82651ca949e61c183870712117448b9278b15710a493349998042005406d899894132814504896501de15024d2c98f2ae22692c54c0bb2a8526661c3838308ae2662c4bd12521a60ba48705513870e0e2477b4a078d065e024ccc9990b76171c16186749333627c1c183870712117448b8a4b133203bc1618a590d064ff44dd80bb2a26297c1b58a07045e3e5c7c98f8d095a625ab5cca07131a283c12096b910f951d607786832a254d2e2bd85731345225ea3a88972695629e29196e38e2e5b8ac52c8cd0fce5352c51c5872a11628632a86aab13f1a6c1c28387020e11eac4ed29f096a427ac4dd299247212cc956550983725422c4bc383070e117448b8a4eb1271a3c23957e5870a0e1c07680ef2fc9623628e8507311a29d438b8a6cb1230e141c4817702f26122c46c4fd0a0e5b8c53652f1820e4bc2c24ca252ae229b2bf2ca6125e227babdbd65926ba04f40b757998e320cac194820b03063cf43da57878e320ca4a0196feaee7148cc24576f8caa1a92bb5cc4706862caab9ec7b50a9a0022b8ac5190a3a2d7ab86c6f90e9d5b4619686070e465782b64c78b2fd95aee0d385790182515ab59c57528ad4896912928b0996420ab4ed08b096a4a0ab44c57b042a520ab3ec5250e99583e30387172bc157d631a86370f69573e28e8177067655aaae3d7332da1414e84e902105da414aae2d6af164e05545b555658a861642a9ac6f90be954c62db95f4a99f10a48f354b98d8e128287ac7af0e993d7e7af97b721ea1754879544d8de21bd42e8541da2361ccc88f52b3a5664abaa07d077097641c29e3c1eb02d94e660548458a6f759f47fa53518e2e13da9a3d07309864922992c44b26a146fe01c839489330e141e18181093146f635d82d0893313dc24c85d0a36f438c39890e6a3673e640e690249b9f00e421a84c71b9e0e528d7d35d26193c9e2858179264a5a3a744c68f2e9d249638b874c873f0e941cf83a291ab08542b385a2913f19642bc86a487cf5a34465888b07cd221630f87c10a364d1a441c21b2d7520863bd937f0d4d000ea078002903b207403d807d151d2076560807716691f3e39196b28dcf150c3694645877a616a240d20f2e7a3f3a02ac305261900ae02a85fb070200ac2ea8221012618b446a881511061f3c24095c4800b10dc00291ae8ba75a2456043b78c82152421043af815219141444009b0461282002c3af000a413c21297e2800b20741d78431087210941e891bd209e46dca0e94190ba616e42f991c1237e4f1c86791b9000a46ec1f882671e41001626885fb06fa1cc425486b9076e002400283bb110a1f1444188fd11c2235449286e6903b10941d78821237e413c8d9941d07da17cc40e8f2090435f8c82743b78d7217ec2ee84d10e62124444f889d0f8e23ec1db43afa37e0ebc21288b5103b099c86743af884a051421884391d123c9c79083d1084a22d4c3e804307da433c8df91bb23664b7c2f085fb110e470498e87311042207447e87c7075e1bba793cf2130fa010c8dd92df09864702791c6c71e3f150c2504e89874653b41d285b71e4e3c7c007839f1d123c8a0ecc56f03b14cdebb9930ca317036c11d8c02917708542b3937b117614fa5dcc2850202)) (q (ReplayFast.packedGroup 6 0x296c1c28387139a163c54189531d4256445344953935a273454181a912a629d40e88a5b0ae239549219322939b0e1c1c48d2d147a254c4d6821514ea074452d85710a325d6a4a9c9ad03a2296c2e585bb0b8e170c06089cc9187254c53e81d114b629d42b885190436167c46687e7017e52944ff989f29aa29a229dc38707121574764855483a329d41c1838703a22a1c72a853b1506158451688cd11e6074c4ff8bbf12a638bc46195ac977f074c4ff8a2d119a23cc46388410a762a0c0e88a872f86395428c947514d21aaca58864914fa195c1498a8b2af620844d64a7d8b9616ec2e385c3139928b653a853b150615840e88e550a3216724bfd47514d114ee29d98a3135914eea828a8b07120e1c6968a3d03a2395428c838312fd074628c8383070e0e240e88d2d2a0a28f454587bb0a76161c4d6897f842a069ca7792d7118719244bf453b83a2541454587bb07120e1c6968a3d0a320e0ca8489ad042a230ca7741d1939229d428c802107060e1c541856103a214ec54587bb0eaa55b422a8649145a247446793e32b1e26b406b8952945b1eec3c0453b977e0746541853b0b1626b410a8a750ac214642cf81a9042a29d42b088c926b2490c3368383070e07444bfc0ad08b114ee53a8a830a32172c2dd83890df62a2c2c882c70a7629f423f852724f91b6e1c183892446132c941453b870a0e24ab88a2d0eaa29d42b0851912a6342c46588c70ff622e429d853f03ee25fcba4928314ea1b6c372852d07060e241e890812ebe488a4bfc953043614640a2897f27a6067229dc9c914d2342c46488ed11a6086c07787550f7629d42b08383070e63440f484590c921dec259921b12fe14ec2a058d194ea0e0cc6884b7096a48b2c68ca750706633e84584b320d5490e0a7897ea47b172c2dd86fb14b62a1c53a838307122a2c91e857d0caa4a8492184b32571633610c94ca92f31efc4bc49df86e60ddc4ef58cb81de03b44cd989f13156326342868312c6627c4b858c78422085c49b58bd870a0e2438598bca08f405481d82ed208d51f610d947cb18b022472949778b9616ec2e385c3070a0e24385870d12ee55c44b358c3b10225fc19f8964ae3f0864b8f58c1843650b244bc3870712225a51dc4250b76171c1c183870cf228eac5fc0950015288e1c28389144655c45314999870a0e244cc5711870a0e240bc81772e212e8e3df8519070a0e2439e8ba3317b1c34b8858b9870a0e244ed957113e562d61c283890e161c344d258af8a3226dc9fe985f004262d2c47ca792ae228a2bb0d761119112ae2559230b11b129483657e9b11e23dab71c67d08e51466c468518949303bc07697e88a3362e427e96e30a3262f4c57851d149162f61c1838507e625aa302c6830c09146628d84fd2dc614644bf58b994da172c2dd85c70b8662e2c5dd89f13dd623627f988d12e962e62888976a2eb439c8ba828f1f9d62de1bb81d313ad62d690a8808b167081c3da53c7861a4f1ac58c719065162960e989eeab836294c024671939219c2938c00b1122102a4dbc9b707a2617c00e801501111af600a84250d79101e1c1838724e248fa1d9c12f072621d4975889d0f86101c1d995c0936f0084012801d002a26dcc57c383070a0fcac56c7bb25ad617ec2f8f2f1ec609949fe8ef4b0bf4ff48f7826304d2446a9e3c025002a4f1a938d005085649c2c18c6850d065fa64f1989f14955f0e342868314d2627c4ff574987060e24819923f213b427425a929cae2328bcab88a7eacdf1a14bc74ef18ac63bc2a9ed50500420e0c2c580d72ad954162c29512a8eb0e141c39746977f19b45df5429870e0e24c2f541589fa5f0a08ac21b0229462e10d8efbaa7a168a700c21b0d492efe1c1838708a928ee83d934e93930e141c39892937b084450d98252a0a282a4adc525076a13ea0e9c2c103a520861c1838701ae162c22e46bd8042037a1fac7bd12b5076607794d683a707641fa81d30abe1af4410836b058626f41b489aa937b627c4de8369133526f64de89c89423195cbc049c981de085c03b81170fce23342d149bd8f720da44d7495b81de1a0c30e942890430fd40ec86bd137a07641fa855f313e0da44cd89af058626ac34189870f7238b447888ed06ba49444c846bd8d7a272450885bb0b8e0b0c33980150476157cc4f85cb004a170c0f5835f05be256c4b8898112d225949e2897d045e195c3ab8efb0f721a0c97d974904d22082508c5bb002a2634161823b135626bc2dd85c7130e19cc11786572219272635e89bd92ae009400e85bb0042171c1c18015070e0b0c2c580df0cea4d3c4b748bb86da255a35ec1d30d7a4f1445d492d8cea4d3a45dc5bb002a08ec012836d131a059403b833d1dae3bac17b87931e6d1af635e81d3278a01dc2dd801504760cf445d85bb002a08ec2e58025130e3bac0f5835f1dae0b7c1758f1c917708bc77546bd8b76005411d81d30042171c4c68a1b13664f1403b82c303da0d7c3398a110516195c76641d987ea1af40e981d9038e008400a80db0b76171c1c18387117602f44dd82c30ce6116245ec1790a0e524245dd89f137a03bc4e982130b76171c1c18387058619cc4e48683117a11644dd41d98586076244bc97b1a5a25a20ecc5bb0b8e19cc0e980bb038e008400a80db0426157cc4f838707124ff40ec8a6701de) (q (ReplayFast.packedGroup 6 0x86c489894f03a656aca3a89f70d1229923aec02b0c2a26bc44c81d1317a0dcc28c875d2a12157c3df883514d6167446388d90d12074c5014835805618544d78387071220d43d5838508e51d760158a850c2a26bc44c81d1317a29dc1b987bf0ac2230c46388d903a61d7450148c3925608644c04899870e0e243a8875f106a2a1230ac6150056074453b81a727de26023aec6890d0a29ac4e48a888c2b071c9a5861512ea18544e198a5312208440d3958b10da202c8af98190eb72984a3a894a8c2b07443db8757038e172c2dd802b0df6009400a86dd0efe244c43295970596059c30a81d10dba00ac3db87570efe247440589191212069c28c875b2a66630c4bb873c8eb726f44b24615a7fa0c42307c1c7147500ae0e8802b2a0a544c2af860f0c2a0b1ca3a83891d2241ec2dd85c707060e1c33a82c1269e292c4f18a590d1224e230ac02b2a26157ca1483891d220dcc0e889a30f7e14642ce88cb11a624243df98b5034a14644ab82190a820d0c0fd873d29961b5425b86da8c1f00aca89855f285206941c48e9106e6074428c860f126e1efc10d85a111a6632c4ab8541870a0e2450a85411349183e010802b2a0a0054a1481a506e6074428c8025003a183c30a89470f7e08549f18a4911a625bc384c385071228544a1461586d600941c4802b1d2200540b3860f2a2650a410281a52a0a074428c85cb0b760e141c387012e925b2c293847b2ae21efc10a93e31192234c9ac8899141224fa307c02b2a26157ca148205034a0dcc0e8851912965f943df92ff312225d22c7c7bd0c364be20b6c1d1070a0e24497402b83a200ac0b689c70f7e14641c183870b1e294c33689c914ca183c4a784591042115405689a90abe069ca2b460f8a32563c463884103a65e344fb458f8a32162e163894f0c1e0d9e0e989f682db00ac16381d100560d9c3df858903a6162c0e885190b9600942dd8383002a0e241b6836b0b1e1c040b693dd0dc65ae449f460f8436220c05f94d88b1700841a285c7051a005452789ef138609d4163894b01be4ff48a18a13017e3e1c12c8f9e8b1315842b18a4e86cf00ac33681d10a320e0c1c383670b12268c4bc856711924d6422c80ad2d2916263368383070e16221b3c66d07060e1c1b385898b1611521b3c56103a21efc4e4875f06e60d9cc5a899b03a6262c34488d9118e24ac10c895686cf074c0e88e47139219b41a280210b8e0a34c57821503a21efc0d7875f06e6162416383668b1314640e8897911a608540d7858913ce62e4077854112c516260e887bf06e614641c2838901da5aac0b8858914461a24a5187072f61162628c897911a608543df81af06e61c342a094a30d1225c21b3c949127a266407a8689280a24d2015c1d1070a0e1c1c48e5500560d9c5398a811c8e29ec2c481d313f61a24c308a668b130e141c48e4714f655c4515870d0ebe15841b98519070e528c46c89ab118e24ac10d98612a7a25421b3c02b084a39543b8837303a214641bc836714e224c44bf858914ca627ca3a89f7129e1a1410d980528fa620c46397810c1e185446c875b0eba4c822c4c58910821a0c0e989f701ea4fcc4e345898d06146446388ef27c660144d4894f2d6e2082233c47f2d610d9e72a84670b1251d4384868306cd1c2672a81d1070a0e2438488c3125f1c2c386984891870dcc28c94a306da268a384ce5503a2158430e851924f116263af837303a2252c72389990e1a162446c88c71265162634186851292627c49e4467835e1d7c1b981d10a32086cc0288c708ce1c2c6f5858888cf1464c0288c703a20e141c4846714da55c4512870d0b132364341868531762982233c519300a231c45c821b084a1dc42b084ef0a7e120c233892f0b121c3446c86830d0a298cc4f89f28b131464c0288cd11e6231c1bc87d511b21aacb2287090c561854990947d03a662e2233c519300a234c463821b070a0e2423387d511b21c1c27d8171101e03b407785888fab1a0c34285899446627cc5c44678a326014463870d11b21a0c34281d3070a0e1c1c4986113cd00ae72a837303a20e141c489530056293c52c983114a6251c72385610ebe506c4618a50805707441c283870712119c2c4802b14e62a04723986114f500ae2338589313e3954015875f313e39541b981d10a320e141c385630b3a233c3ea96e311b51f56385870d31721f544cc402b86e6074428c8383070a0e1c1c48a7113ee25fc4a785710b3a03b4c418685043638bc46388cd0d4a210446c87e7086210dc154875b022e4844015921c88cf395428c838303a626b4341846714e227dc4a78571043654a471786a5015a4d224d6ca811de227ea4a9d4750b12254c0e989ad0d061a244fd49ad9caa14642338a71150215c4b2888cd11e653344e3497f870a0e24385870d311d254e72a837303a214641c28389149e2964c188a531c8e15843af8a512ca2230eab888c71ba22882233c56308cd162672a837303a214645308a6714ca391c2b0875f1446167438688cf11b60d9e34281d313cd07460e88589147907464d681d1070e0e2469683670b1a48f21b3c36712a5162628c81d114b626b45438a750ae2594446388b912a6230c1c389cd151616245418ee912fd273628c81d114b626b45438a750ae2594446688f32f863954c5049ad858e230a4a9c8c303a2) (ReplayFast.packedGroup 6 0x289204bc35d06c20e241c38d2d070a025cab8833d143626345078a0d042206a477188c1101a1aba04bc5cb06c216ec3818025002a059c0e9801d0706170c1c482dd04aa40c404b8333062a263417d814f2095025e2e5802505ba0d842dd8703002a059c517898f140a1b940a7905905ca08ec814402b85a60e241c3802b1a5a025c0bd821903a21efc28c8025070600541c2812f02ce268cc5a81d51256232c3fd885d12121d0439e90330a4e55c44c7957904c2573a015c09700562644097c36d02d9025e0e887bf02f605b404b802b0a32068c51a8a3127c654144658a39115a0b84b70833b308204ba170c17b005605dc0bc812e83470e241c38d2d03a21efc0bd851903a60b4c0d1838d14e262444f796ab01da03d43ad41a383a21efc0bd851907060e140d1806f30da617a169c17b068607420eac5610aea26a20bdc02b12d20d840b6c1d30a3207440b682d30ae6075446488ed119624240bd87bf06f20b84b7543798a3207440b682d30ae6075446488ed119624240bd87bf0b9616ec37d82e10e72450c1b3c25f22a10b863cf877e85a705ec0e8851902da0e241c3802b147e34b4542856103aa232c4848ba30b9616ec37d8385067228bcab8964114fd05ee0e887bf071e05b4015851907060e141c383890dba1b8c37086d9304a28fcc5e8d2d150a15840ea88cb119e22b4170840302f628bc1ba846714fe0b4c25985392426118c46d42d382da172c2dd86fb03a21b6c1b3417b87120e1c51f8d2d150a14641bc83852ae20b4c53f847f249a136c8dc83b102f658821c7c16d0b9616ec37d802b03a214641c1838707120e3c203922d25064a2c25684b52522633c21487b70a7628cc69681d514ca164446481e911da116432498128a770e141c3838930c2149a214c385070e0e2451f8a6b1a5a6184542847f14fd101e0b6802b03a214641c2838707121b7437082e1147e29ac696989f28ea27242398a8514062554544867d0ac251f4717821b25c21a921c7c16d0b9616ec37d8097005607441c383891462297c69686dd0ae61634948416d805607441c3838902da28d453b8d2d0f6e29c43aa838d071e2264530438f8a32074453b8389070e00ac51a8d2d14e215940ea87b7118e1d540b6838d126223621c6c37731490d9e1c283892ae228bc28c898111860864b88833b22ad0d8e386893283ab1efc2ce409783aa025c1c183870712486c93182e1096a12b4936907d278e499a170c383070e0e2490d84b324c5075604b857105c20d8c1c483871a5a00ac7488991042a50a40d281d10f7e14642ce88c926b20e241c38d2d132226d406081d486c707440158389070e0b8469687bf0a32025c21285cb0b760e0c37d853b147e1d4436e836724590b86170802b13920d8c4b88401112d0d8e0e882e11392025c1b1838d08021894511438d83a20b8428c8385071228a4ab885270b1626da1b1c1d10e1a14643df859d24e63fac465890906310b8617084250b76171c1c1838712590b8628c86bd023e617c1c2838330d904be1c28389146e55c450e4097812e29dc01583611469025e1c3842500420e0c00a877105c2025c1b182c7025e037c9a7436393461dc42b442e18ee2183a04bc5cb0b761dc437d8389070e00ac51a8d2d14e215b44d182e106c66092015c02b0b9616ec37d86150eba07443db8589012e0e34c12836913450e362128383071a0e3c097924a871b10943ab851906ce0e341c7c65b13850e361c3812f24f50d9e2bb84292ec25b3a170c4250b76171c1c183870b25025e2c4875d0b9616ec01586fb068a0744012801d0042171c1bc83830b860e141c383890dba15f41b382e103a60a3412a892f012d04be2dd85c70cf1025e93a92a3248a49748e4919922b61b04097838d071e1804319809686cf16243ae857d03a21b742e585bb00561bec0128383002a0e241b384072a12059c9ee4407870a0e24ab885890eba074436e84250b9616ec01586fb0b2a149c28c840703d25d221b3c3130b121d740e886dd0b9616ec01586fb07060d9c385897f245a0e1c93684250b76171c2008429144619c494b43678b121d742be81d10dba10942e585bb00561bec2e38383070e0d9c2c9d275248a10a433c92b886cf0e141c495710eba07442c484250b9616ec01586fb0b260d9c2b4c1ed0b9d0d9e2be87b70eae0dcc4e4856914ca1f5c46c868906cd1f5e36e87b72ddd15a62be86dd0f6e15a45318ee9117224da2b4c57d0eae0e0c1c3838908fe15a491b926f117210a4489877a8b13162430a81d10eba268c36e934b0f6e1d5c41a8fd30efe07c43eb48358c2a074c4c58275130d162649795090eba07442c4893914e2159441a8a2502ae0da4505493983a21d742e585bb00561bec1c1838707121b742b993dd03ce115a2c4d5090eba172c2dd802b0df60d140e880210b8e293c52985890dba074c14689e3233209d44dd493386765bda497c55f03a21d743db875706e6146449981d10eba157c3ab86dd0f6e14643bf892f123924de48996d6906b07443ae87b70eae0dcc28c8835126705b444c8a61125e236c498c689314924be467859c91331464c4f9475139227bc4a58a73300a1a14a1048358eba074436e8385071255c418987b70eae20d453c81af138a1dfc48981d310ca526cc5c48358eba0744723870b0dba1edc3ab8fd30efe)))) (q (q (ReplayFast.packedGroup 6 0x4374173901c80270074009425984b6439200ec2c10039006e00d89a70ac2267a00dc5670aea29ba009c01b044a089c009808329b9008e27383cc803b26c44b0853913b2129400e89dd004608941148337080e15044ea83691312096428c96e522e9096629c89d912c20cdc29d836913120dac5008177003a2774113830d13d6053c2c0902b04b2118a29dc36913122584252822521ce0c3429d9018880f101c29c89d9003a27742a089d4880f27f429c89d912c20dac1b48a01080e262229cc9610456089c3e789f102f200744ee8023044a08a400998b106520c9c4fe87070f5e0824285853914020db41b5898902ca27544d881a7029a0d0480c9515051e40f229cc96113fa142c0bc84a5003a27743ab87b70ada27e429c8569136114e64b0801d13ba0dcc48c8913115a2364b478683075a14e22b6c961094a0b1c49d821700ee4bda2b4c7b90cae1df22a0c2cd0a8114ee0a789ea894b14ec4ea84a514021b7c4fe801d13ba08ac11398b113b20b344d8854184560894198822f21951296252836d131114ee2528369131114e623c89e4894b1294500853906d6275229cc9610a7227f40e3802300260b8c1a0814d02ca08ac112904905da406229cc6d5094a28041b5801d13ba071c011801312c2059428c44a5838e12944f545198456089411398b1062227644ea8333059a053482444a58daa08ac11286e530ae0c444ea44678f724942231c2110ff24fe200ec35d0039101eafe89ea803b27541af8989003a27d40d4802300260d8450089b10ade1d544b081652a660534405891d140227542e6822b044a16f411489eb0e061b94823902905221e0a00ec1c300390eee34a82be8763147492d438d84ea1a14a1c86a687130844acb857b10da54bc467819702f50e1e41d886a870b00e42f19394870700548a0435bb0163764b4742e196d6195c5b741e98e8a1ed20e9c1e9013e3472043c4c7096a47ea042c7150c1900ae81992bd282a4272012c4bf095248c2010c4bb0972129491b401d845608a43b6835a802b00744e1801d12be00ac00e8085004a0e0c00a838900420da40b38edd0dee261cb2389d28043007401089b2803b074c8a1801d27fa466a00ed3fd003a00540e99143010e0224a6e408783a6450c04382e10709021e0108965010e632428c836906d6255c4c0821514210b162f183968043021c28c83870f82008410a8957058a16742af950912f615844ba42c5870e008410a82c5010e074c4b188cd11e624a445d898080430e1c0438519058a074c4b1947d126a1f04c648025003a008400a968d292a5e3c46388c90c92195c4b7884126b22604a3a88212a0a25c44ab897b29620a4c6fd4387858a021c042851903a60864b4688cb118e232446688d30ff621049ac88f30f820e1c0fd81f703fa05dc0bc87d5317251f449482a9292a5e3c4cc97110526192438494b3104215021c3c519010a52448a185bb002a0b8c11d919a870b021c042802b0a321f04b4d949102e205e40978a26858b0ec41c38519136e021c042802b070a0e24ab88523143e29144b581770f820b121c3c0870f82021428c89c51386257c0bc82c582a663320bec3dd23a1021e1c382c5080e021428c838d010e0b840e982c71282253449e893502fa08fcb824087871a0e1c1628407010e0b1c4a2408783a600742e18253070600541c282c71282021c49e823f1e0a3c2c1ea8f02871b14e42038a2b058a021428c82e114f625f4387817d2ad61fdc42c838d06390e1e08593c5070d0e3611f81d313f50e1eb168015003a042c0438407070d0b16037962d08c6007420385c304a60e141c68a4712d6287c162807313c208fc1dd914904ce4ff485643bb880e287c52382c513c208fc1c28ea11482119c8a685d90775119e1c1913e877708fc042802b0e4e17ec31188e1286e1f14422950307750e36037838c88c7118c233896a8a7325f4042801d002a291c044848f80fa3cb2233c07b1269118e03e8077128910a61eb83e323c9101e01581d30e32172c01285bb0b865bfcb51874908070c043814085810a0ec61e8801d070600541c298c486f315d4b7d408586f202144b58383070a4f141fb438f8f1e19e21bcc08506f2259c19881d312ca258c163836b12fa0d744af838f13010de6042802b0b9600940e9837922860b1c097897d2d46257c4b1820b13025bf4b6f8353071f51ac4b4438d87060e14729437980561c642e181d32dfd02161bc8085003a0e1e2e1825327fa53721bcc3790a320214c2f8385071255c42924379810a58b204bcfe30a4a1d3a042c085023e0b1c9fe80970042171c14583870b760e0c1bc86750ce61e5422b437987060e1c9a78459180626ea042d3c501090b86c53802a810b1464c2f8097010a00ac38c85cb004a170c0e996ff05be0b4e1808748810b0b4c0e98369012e277c042802b0a461464c638337143a289c4a08a2513b6263c0bc807701da069c0a7848e85a70cf419b8a0483ab03bc317408583a64ff48a1801d002a0214bd441d19d723b320d1c3e3230105b611e82aa825f1c64196409786be025c4d1835f012e04bc19e816c82f71eec2d0416d84220e241c38d2d070a55c4015871906ba0d840e985c31436283c4eb98b7136628342b781a902f205b449f82c722865bfc196835304165bf4b6f416d81da3194c0c412f866e) (ReplayFast.packedGroup 6 0x166c3cb84092fee360400f849d09aa14d475384ad1cf114d625789a889ab1eb42af836f0f2e03cc204859b264a59741ff86490cda08342cb8535193a36746d88e3f1be20c3c14784d5160914d611d87ad0abe0dbc3cb80f30cda10241ff965d0b364c942b38649041a166c6178c3b17b60c3c71f8df115660a3c26ac8631c2d0dbe11d84d506de597a26ac5610b2e11962ba85731881102620485831d2658ec4d644098c9208ec079859706de597c3368e87081230e461d85350a6e0d8460883730b3630bc34187c10b3230dc10587b10d56530c477870f10ca3024a80834a881308ec1b7965f01e619b432485990b2e166c2b382151b5236746d887c10d060d846a88373034e10242329525119e080426a85a48813165c2cd8d9d081223dc44d84691f622c141608cd08813165c2cd8d9d0d061f04355436f8476165c2bd9260861f1a0c3e08d2525da1aaa11dc30f1d0e26cc4d7830f08120dbc079855f040e26ac0f780d91336071c212859b2cba4c946ab8c1d0b6e171411d93b9116626c442881271c820a4475249b186de03cc2af8207135607bc06c8d570b6e26c2428c0390bce5a0443f87f502ba0bdc42882911d6122ce73c8e711cee383c3bc88b29367157c10389ab03de0c3c07989b308963a1a4d9c55f040e26ac0f7830f06de03cc06b80d9133626cc74e829106da2ed46ab96191c7926ce2af8207135607bc2448e16936308ec70b430f9362385c1b7855f061d26c64d88573136215841b7899b0b2e08bc1b68d26936326cc4d889b308120dbc079855f040e26ac0f780d7015a166c29a853706be0db468f8da316163554175834b10da1fa4a6a49b386de266c2cb8565136526d607786830cae4f0a4d9c22f1a3126c62cb836d1b6910264d58dc086df157c10389ab03de1024180963d09120dbc74c8dc102b2096c10587b10656165c7058e191c1a12c418a8d410aca34ea204cdf9081126be4d589ad9b82132474f46b58d6a1ae435d93b91ca110261b789ab0b321ec42cb874b258e3aac6ff84c91d3210246d985651b7526ae0f38a4c82d7003c00f816a93531314738499b9336165c2b9856106da32a24cdc597193a15941b68ca2931b328c2b28c9c8b5f15cc2b08ca881e703cc4cd453186e603d4b62949a81e703cc1b789aa81e7165c4c689ad1346266c2af859b136203cc1878e0f0a6226a470c956f2cba4d842568e1f1c1237a41498c888a6316642cb963b2c72429c2d7430f840e08cc18781ee81e7266c4c6855f0f5a165c07988b5135e384c3cb963d283238642988df4936326c42b0822f191926c61178c88935f081caed966503dd26b668385611a0926ae4c68597134526a62cb8e191c1e372c70949a7a6d62e842888d849347268c2b985611b2526960bc98cc934736342b28d86933f5c4c68645318a6212c46c3499b931a165c4cd85752f29266e6138561184526662e285b90ce9263e3c88676931b263474384271cde263c4c68e87085e576c6f8498daade26324c8c00d2c29263e4c68e9d085a3a1a4c6c5970b364d84079898d1cee10e46f6498d886610d46f9498b8a1e4f8a4c4c3a5074600342da83ca930f1eeca494981a0220a3c8cf497f8cca19ac2e8497d807a53c24bdc6f90de61742481c2f50326215a248c127096a12423e6c5e3098a10cc3bc87cd120525e615487a1293525de05d953e92eb0f3472949719f163f3c1768fb892df1d9447c496ba16e0a4c86b4969852644aa4b3d097257e41c24b2c7c10d59258e9ac981892c309d4bc9958a80db082c106806c92bf161c0dc942a92af589c3a34955a1765f2a4a9c0691cc125463e09462929f230c0f7494d836607ba4a5c06f26dd25260828026928f086c7e94945ab3e11dc7774943835208542774941843650ba222c09f0092111406f85eb0c7224fe1638674877358141dc493da66e3bbcb31489f842a227a49dc0cf024124e62bb976e926f0134adf46038c065fd200ac015289924d600a98368ed700543b54933802a619a0d9c015036524c600a980e925f0054c08492d802a513a48cc015305d241e00a977891c3005471848d9802a560234cc0150d31230e00a94f29183005498148bb802a500244cc01527cd225e00a9376910b00549994763802a1d8a425c01525a519ee00a867a804f005401345d1802a174241ac511297d20866e28240901b10342c947f98dca15cc3bf47d59f0a1f5485a47d79f0a1f5614990a88b87170c22c47cf84be3a623e2c7170a461d323c1cfa104b63f2a338c2150ce11d7610a98ac8c5f144431744bb8f72529a1bcc21506f1009625d80248eb70864c42473984322212384c5233011185615886148c0308643004119827a0462370c765120d1b6e0bf8fde8357110c0d546d988a652b235ec7132ffd040e00a82a10026040a357c21527d919c63dd94ee8c5f0844b744173844605ca312c2110d5d185631f93148c1f1efcb8446018ae25c722fdc7b72cad173e363907e83e71efc0f945cb89865ef22e3c33b24ad170e22f8587084516ee0d793808b2703f4977458b817e19649e14589909623022bec0352b9515b6115822731611506150930e8a7742c489b45398c3a1ab20eac21b00ee075228cc7cf0a4d129681382e721ad118e28796a0880f101c11282272fb2089411397ce880f089411397d904be0994857401da19e)) (q (ReplayFast.packedGroup 6 0x2fc5564a0ba5de3bbc7294a0987ee13a41fe4a05834e1d72501c0a71485036e04d80da940317b4b4149ff8b6a094a4fec1990326426a4fdc6ab064222242e849f98e46061c3d988d893ef094c0d9884b040d27d63d4874893e7078c10349f193b240724f7c189040d0e3e2f4838e93d71d343a785e91261279e09a802689b3046c10344d79196231c45688b909ae13643cf81f70a7d27960d487552a19278e4f189e51522055454649e5829e054c55549e3953a2b7c0a68ab293c31d8c3cb49dd93ba208a4efd7150481277601887f30fba4f224edc1390311276617882f5221d275e35582dc8aa7154c4ea49c5938a275c7f3828f2305275e14882951f59275632084228aa31544c59455b8ed6156a4e9c7650389014e04a8052882b24cc20a80aa939b414c17b82eb238d27264e482f105ca413a4e4d05d05d6468a4e3cf8b21c2073480c49c59f1e43fc14990bc938743147cb8293224506ee0df81bb004d26f6929924e93771a14bc249b7843201f41f349b3b0b65faa0acc58102b126c636e858125f9040e08182be90230ab41d747ef80ce018c1034781840a4d7c961869308f1015e2f180350d760df409284cb2612083417782c510ea21ec10893a90392213447e93a305a21bb40bb87570f6e1e04b8c88ed0fde015c40844918d7212424d7c2e30471076e02e807f00b6076a4d6c5e3282122fe17793a2858b132c45f938d058926ae4d589ad212a131483649ad895a12bc83b49abaf16428a4d4c1072025266e052820692fb1c643a449538eae4faa4a7c0ef0d065302485c90b190231e432a8c84921758246b2865b1af91b0e2f49627176a1b0c36288b10ce523ae475890b0332065480c490b9dd6065c76848ebaf3e3bd2005c00b12a5238e00594f09187002c4be46038016180a459c00b129d22c6005984c83d3002c0f4489b8016609a44bc00b2b8d222600595f490e7002cb9e400980160022431c00b2b51214600594f4903f002cb9347f580162dda3e7c00b23d51ed60058e428f67002cb9947b18016608a3d6c00b30351b4600596de8d6b002c99546ab80161b422ffc00b2aad04ee005813a8b33002c46145978016531a29ac00b0bfd0af600582bc83b7002c0ed44d580164eda268c00b266112a600588968703002c97a4131801604c2107c00b0f69081e005820e82b31edcb6a41378016608ca4340f186d208d200dc3af16d9002e00d88b10015006e00d8e948017006c74a800b026e4ef439380f11d2658f4b1d96391d3e13546fe40f19d32081c74f80f102b1081e9de8727001604dc25986b92ebe4ea4703803b1c2d03c612f8e5e8037166496384fd0a69002e103801b1d2e39bc02188e31cde006c74b8381088213440058e9f1d3a3a1c74a85dd0c5612a40788e9289a339bcb3882068953002c7378e9f040e599c73e84d109523a6427e800b1d3e16643d887310e8e36b2078c2072cce39f41be81372c7658e440f8dfd0d6a393c74a82231d3203c49cf9036870339bc00587b107021d1c09b8e990d563a7c398824100363a5c2cb98630b191aae7378e95070361f41034143807a047c9ef80de80b307b490a4053a63a00ccae4400b801605643e78e58801758f410395bd1d263a5410396671cfa081c00d8e97260e010c2f783ab25ca37c40298127070200c40ac821f07a204dc0a180591112002c3fa80950322397226ac6b52ebd122e27f851117290c566b68507172508362f184d484171aec18a93a325e6612a103c599040e082c29392c71bc209a474c420b89161ec43a44207891616643d88df7091608341058599040e1ec43a592c71cc5166e27f8b668a6f049411d44178b821c0209bc1370f621d2429b8599041a082c10392c70a4e398a09bc5371d32056409b825b1c1904de29b81371c921b2417187b10416056411e832d05ba0044ad841378b363a6429b82ef1cd20bac70681370be20b8ca2d8537082d166e6e0801b1d2e07ac4754583801a4d4a29bc53705c63a6470382f50f9e05649c782691bc914de171801b1d2e14dca0985828a6f05643d8820b047a0cb429b801b1d2e160c3c9963d05c6165c2c88dc1038e07b417882e71bd2386470580310d921c0cb1382db0bde387c1a78e0f1c1212d414996728b07160c71082f51be9160e17882f31c0914de3d885830e924ef43d885830a6e1d2c2cc92c68b07006c7088e968a6f3aac1798e1a89ab0bbc8a94409a61221d442681250d764e8c2f1930900da21ec19d95f68727065c01c890b10e50e46006825286df04940e68dce800700e4001423b807205749c683928287134499740f38bb200e41cc406da61200e4485401b8812056474c825f0812056411e87b104160cb403684fd1d3203c400d84d506de08ec07984250b3239642ec85270286149439386f707a205a41c88dc110ee5aa43e386230f820984b4d406d8b3214d4963840902b2082c74c820d040e01b229ac7b10e99122e74c967f02b1105e1308dd48287135411d964c803710240ac8e99003608341058599040e1ec43a692c700db097c731401ba77a1024ade848b07d6056411e806d0f661ec430680f3073a58f41b785970476006c2af86f70de200540b486670286116c24494dc82871ec4105832d040e105c013814306c20b6a26ac40909aa12c411d98791b8113566e6840986de157c3d685990b2e) (q (ReplayFast.packedGroup 6 0xdc7bb4f4d8e7231b27a1c4ad25392c8661b850716413cc62dc86729e334aac91c83d524b13c4ec2784569acf238423c45819ace18746b245458a9a151422b42778422053c2c082769e2330a430e8c2a9e1717a444486749e0b4e2426a492d945a24b2781c011277d3bc630e8b0091a3234497195de83b7005c0ed420b85ea082a204c2ef0811269628389a4805b12dc01649438ace250a774c5812da51fe63dd87f8906b086441a4a31ae1e53da4dbc4c3146124ee28d89b6858b00e416240f781ee24ea1c2c4cb07093b9610a93829dc700ecac1497f880e25fa0e9c44903a53b4e2dc84a09d9b0bf41a785b90b6e3b06b9f828a9d7319a433184070ba13ac61bf927090af12dc42b4eab8f7a510a753c7232c192366b7988d88c1b22643064ea5ab420422750d4cf23e9310625c8c40945f3a84517940e9d4348e491f84c920dd310625f8c409d3f2764ad24e9da3aa417426591f68847108c22c411982320c4274cc1a72a65228eb1488a322013a5e19596f310953a569338ff30856489a526c4b1149a48da496d6f312593a4e8fa91d5086647c24f8c9f1174d3a4627e97888a1b14345cf4e87af924a1239dc7b70dbe1cea029c43100a50296052828c94974f7452593f7135539d6aad8e749d0704ec0044e759cea15cc2ba8c2c9cfb1eecbb085a29cf33d5491383e325191c7e38f820e87af093c1eb824c9cef089c3d48a2d09a11076053841c9ce31fbc9a94e6fae0e3fda4c5c7bf0dc65bc44c54e69ab3e0fda731c765041d058e5a28577166d05860b08163004d398606b81209cbf0c04b29917c84b3096489e4e5da1be48041338f2e9cb327448f74e558d161a344bd96ac9ca3566c24f876c9c9f13541274e499ec21bd41c14e478a921632721c4432c4511962b084649c83080c055884a9c7f0334069832e9c7b02641e74e318cd2198c4988a0f0f0e22c2717c5e90df506fe0e081bf0edd0cbe4258027040e04f41974e21a8e6371270fca21040d02161f780849c1b17a47064e1b803e290a70ccf31240e099c8704e178f7650d23edc5d90fb6188a541d47126de2a0a709c25b2cea4a524edc11913b53846098816693df14d44f74e0f89fa0fec52d4907920e5dda706c7ad0df508ee0e6823a9c17010cc1a4e09a266436c12d91dc9c0f097c13290aa9c0b5dec8f847838f063e2a6ffd16b1f860a3c86d4ceb99d63e426fec5912ad937ee17e938e9bf308942f8897b046937d60068017261608da3f8c7f11b1537ce130912c9be309947cd47d98fb2030a6f6c291052a3ed26f5c7492b7a1d326f4c52b23dd36b66d681d09bcb07446d68d549bc33f2c1338f8a9bb33a149d54583846a4b742da85829bab16d42e086fa8847108c2a5845e9207495491583d5252500b6016890281ab0354013465d8bbe13143bc865c9ba33c541488ef2850f190c143405791ea015a6e7d1df1f860a4c8b54dcda2da3f1c14991f49b9748d496347d79aaa0744131825d0fae3b926e2c2410a3a2d826e0c29523bd36ce14a911a9b5b09a41318f1b1b3b3e6414990c69b270a14510881e94a33ff4889828f231d0f5e2da9600834729440d1829307ad361e11a92dd0b6e003c20f4d81a2de480c1498fc89aaf446c1348ef49aab3e546aa82932fa535567c582911f5129a633186690ec629a26a8c78b0c6e19e269dc717031127c65d48b8502ae2dca4ecc9f113b23476179908a9a17342c17482f5209d342e8458d0785ce47022d6c6610b5932a602697f0993b18dc3b74c8d814a53e2502c0bb140901b6265806c89333a0c24c8ed28e831ef43a04c6580560be2620ca2f214530e60a69062983b064c8444647813e191a5dfc65726250d561aa881e975746ec943922523de452c945820b21052e8e31c80aa892341748f691f723aa4c2488c8490972b1e445bbc5e9160b22243394aada8061d2438c825494ff190c53f476d8eda57ba545c03d2a3a230a071c7b301c52a26337866714592a1e3d69538950b17242de86729443005c5104a8380160f3a45dc603079a1c6c45d4a81a61a467253fc357050d29f63d893b094f7104497743b184320ec253cd6af2b8a2eda53bd1af260129d68008733200929ce05d8c0094e31fbc1264a6f8f1a083a536d693093529ae33186690f1629a6516820e94cf1ea41a9832a94a3294476083e31fc9299696e8235001e59a2531ca09040d298653083f6944b4394512906694c30ff4291974e94bf1c64bbe49ffa5ba08d400689fe94b713f4ba04a5989aa094a529c20f09aa28b41294a519fa23f741ee8ebe949f4b34c3593fe949b131c4d54a4b9356132c9ee471f97561c7c2e84a498af62fda4e6d053139a434488f4a47a1f243a41ec90f2928f14b47f185248f3f086c4a3879f1cf529162b99482948355a49594a3f8f6228f609d93b094773f243988fca947307b40464a378b2a559422c4a35946a131c26491e0946b476c2659208946713148314a318996132491c4a2f8982130c25e9244945b1c8438e85d0945719041074a29a5be1d3a513d1470eb5289617591aa9447446c87783d521f5288600f8188943f2ecc9c9435586aa081a1b2c365274d28763c5820e93b7276c1034a1b81420422508d17923110f5e92f92191e860f547a641a39e220f5c0d18f1287af0f541eb8f188ec319e43b085d0941f24c43a44a0d8182) (ReplayFast.packedGroup 6 0xfe42f7836b2bb11ba6028820d06163f3c46086e900a2083437b892506d242b486448c180a20c34106439187f23bf217fc2ad1d4501463a78efd00a24464a6e42d5841e180c39240518e9e0834028938b05fa372a128c017038a1fba0dfd7ed07224eba028c74f1f9e0834770836b06ba0bfc37483111cb20c7c16a8051037e319477e832107f2567c12882b31d06165a0dfc7b3044e0124013806b1c1d0146106831105aa0b5c1908fcf044e1d3c6d697ed160a22242f592c700a239fc91a88c100d609442cb8027037e083a72cd5d709e64b1a17fc20d1f9e0bfc72c836906d63b848a485ad1b594526bf68253228f0034c225141963251ac5894a2d945a0ca2864c2f909fe45024b4cf9d12d243228a1d553059145065918a9f177a3ebc5e0513781de25da88dc5d90bbe482a7d0c657179937ce8b88df31e1d09867e58ebd04c23e82868cb970cae2e6a7e7c20d16fe3f3c832d38b0ddd3f3e185874e9dc30ab41ae8ecd94fe57a4b7392c9041e0c941aa48eb83ce16b602285ad02ce046c09846e98332065c37488ea9cb34c349634dcb9dfa4b1c1fc930d25991bbe1fe8efc8dd3099477045a98dde16a43744d5785862d3a51dca3b1f9d2dfe8f98f2d0a07099c86e420d841a140c1fe83fb271653745b1c2c32b3d0836868820d216e3962106d0d10a060f445bf82411aae2dac30e8dcb27164b74a7282351ba600442dc820d16b631945b193b0841b374c11a94e504664e2c10691ee9b9743445bf82411aae2dac30e85031b962d6c5b188212236098c7b14b63a46a5f1473f82c116c60eb49ab8a909b9743445bf82411aae2dac30e92010a1e2d926abd0d116fe0904c40851d23dd2dfe8688b7f1aae620419f8bc89aaf2dfc868959923dd2dfe28191191d9a08bc6ab90d11d9a0cfcc40833116fe41941b68dcb067e2ca45528d290aea3ee2832d0d11d9a620419f833116fe41946e5c2c11b954196c40833f179a2a94a8f8fb89d9b140c88c9136841b17b430e956923ba3f2c9069065041a0a4c8d48ecd22e144de11790dca2334e2c1fe50ff9e62589a87dc2b12e5143e6bf486a8a1d345b48fa829121b9435e8fb82ed21b94346281874f29ca5374c4394e8a18b2cbc03b8aba9deb1c244aa4e6f8e2e2552673c8e10b25337e2888ce496f34b34b1b97fa96e3622c18e4b6789e646724efccdf06620cf45b845038a06277c28990b723dd277e2818ce713be3bf45bc49df96ce140c8f789df045e3bd25b3c50316ce2d7ec408b99067e2d7a5b3c5032f3913ce98092cd09e613d430496368a07339ca72850316ce39bc72e4b678a06339ca728e5d218a43441178b66a1a3339ca72850321b9431628191ef0a063cb41f291f28a07339ca728503217542f6a6e93a1310e0b0c7274b79a9ca42ea281c503310e2de466f450396f2621c3a687170a052de6c43874d0e2e2de285dcd5704c609947b150ada9ba4e84c4382c11c9d15a62b48e2c9ea7195c35445698f4215a2673c74f19ce5e7227cd235049a567c127818509f13bd677a83e507c2438c9c591dc9deb3bac799938b07be3caa673c74f1dfa620477a824116be1884673982b1ea5339e1608f6304c60974673911a9deb42dc8569881067e3bd45cc807b15493bd67b382f305ea3bd46e98edea16f62045a1833f165d42b6c4082c7045e0cfc5cc8bc90c3e3d8c88d825d0582339e2c1915496cf2d7c2888cfa8a07339c2818b6699cf142419b8ce696f30cf41988b710a062de2855c33d06622cc266fccdf066e2d7a854cb2f00fa315a7fec13d05bd3816c40833f1ff918f670291d48a9f18f420f854f08de081a851c8e108e5259ea45910a897b108c29a44aba57e12ac25e988c89574afc255896698833104517509da74e11da84dc54f094136ce8008db3255d42562a3854f08ad275622f84590a92275283fcfdd21e60a549234f318b8a3cc27f4c7bb0e513a5642688be885f3a547f4842ea0df188ca55906ea0fb13fc2888bc0a0f7148c73f5077a2163fd414a92928cf7101c33d4fdf8a465fea1ddc5bf27760eea709d03120e2384c12d8fdea0e35a148754fd7858e19da7ddd02f210e096c80e4f7782aa054c58e481ba6ce36ba3eecf7720de522c40d8823109a1f740628fd722023eea837cf7704613fa621a8fe8853b030414e4da99b5e15946d4506d83ca081a349c47530b61a4c715505392661572197c719065d413e0f0820696b72d6c120504785be5c0c3da4c6f86860cdc6374a4d89fa19c2525d30107de55c2523c3371a8926ae52589ab09922932511ca4714452d6e1a18b5aa06f320c30e8c8085d7419487182eb235140ce2f488890f0e19ca815c1791f72524220dc63d08353a0e2a88e82827b04f409c8206a0330904310861d19fd1606bd08580a02318f42104ffd86622dfa7fbc7eb2afd3fae30e8ba6945743acab08f908c7b18f45154fe793aa39943684fe59e8a616a217cfd5085e486a7efd71720e53ec69148fb124d13f4e3688a58989b31e46478b370e723132254c6f509513f4662c833d166d3ee619e82f896b70ce45ad47479e161d1a7c7cf8f075d3dde01d8f769f6310ac7fa4fada76200aa1dbd735076e083a7cfc343066e34fa204c4cb0811236638c88d88dcf149c98686e72ae1143628d850c9f2b13fc5bc4f8faaa604ca7c3d23b2132132c9584f778066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a7410749498202252276bd295245a0f8c7ad4ec7827a1fd270dc49b2762386cb49459b8a22166a0efc1df040d1a7626a869c9d7b49a41f18f4e86b3081c1ac8ffc9d6b3c149a94e839d6a3a0c75e4eb78f624ed2012d2a71d6d008601080249d7b608487b4eb7a46612bc9244eb5a24a607c8784ea5a56e4904259929e9be7347c2b28d188043008475284c51be53a960108f43247d3a8e2b085731a4d3a865c9807715f10096c4d8025248a129c9514e958c3a1aa2744d4a1300904fe09f97b49d07131425691169cb302f40894e5585b65c0c44d4e41806a3e42707c7a90f5e1c7a702c13d05b937f6aa992cd07f537ce257922e93a73ad41348f988ecf061c39181bf2ae1093e12784d50ece093c1268a7109aa005c00c89d2937326e49fa9091096641ca69ac76b0ab9321e39a8737201d25de10d89769817581c2ae499b8142266a561c291207d28d600894888ba7174c7f6402d8e66175c0164a0da9ca5372214c84510921fec100819f034a511a028c05108523cb22e9ca0d0ba528ce94084b521110b4e271887284bb3b7476c825d2061002e16994dd28f2002cc4c94dc94134ec476e441b8f1207a2169c41b001662c438c82d28e4b41b42ca441baf560da41b5872514120b1c00587490e261c544bf80e11fc6101c72a94dd04c217b46ee93af141e004431c82c701c2165453e842f135631bc20d4a09861653724fed2ef214604141e649f980f2086ca16875a8ed31eecbb0817a8e4b002c316c4071caa1aca30ac21b02f5106e6348337166d0f163168e0e864f0d745ad417d946a416c519906880a347740be8f2a8017002c29689f88017002ca6e947929ba002c9e682fd001617b41fb83fd0d620da41b593af001a0144b0196111aa219e4458863909ce0f3c39292ef04120c9a028c00f00a10ede1048e4080a301441fe40a39dfe09a412e912e80a3149c33283f7080e0ef41e1871f1bfa1da44bf400b80160f142128f5112464d3c9ce841b076e152c051400b85860f1472e82c71ea24e740058ac313fa18543eb889706d20dac0284897b1022d8419f8ba680a33814c4082fd065201440fa8c0a8c2b1acc3458c8d0c2a282444b49fd93fa400c6f9829304c127f64fe94dc95872cdc6488c871586298e03b84238f7e1ca2051c8970146298a005c6b30d16116400580a70845002e1fb82c7112e002c5048ea5040d0f1601783c50a4d225e35983f700163a221e2c2c3058e4e741fb8a09078a225c0f08e5929b9302e1a1833715d6302c6a295411a6939be10d82151519381658e8ba9153262a45ce4b5b9c0a2d6a72ec4fd005d39663d998508fe31fc4288850f174d38f68ee8f2b04ce436a707c5e1265208c26f0cf3705ee3b5a6e5c7b10935122e00683cc862b122c18a4dad9d4247526c0d2cd0496061c71e884a84a300641284d738c3e32aa67ac21319e931be63780c1017e2aca637cc2301762bf25d5c33916e529a6ae8835d29c527f616189fd29c5290626a8e7089e313c451e43c99dde0f224fdd0d7234527461f28f3889e729fc10742839bc23af2106d0c11f260a4c88a41a385060afa017c02f041a1d3c0d1830b09e5230634d92f1020e5f7a017c1a313f200bc2798a692716230452089fb17563d8c40e82c113a12eae30f903694833cbc90091d907c640da4fdcb41068632aa4fcc9f90e9a1c5487a93a10da2068c161824f14d127e60d182c7005e0b0c460881d1e5e13cc534938b13a3567c7a48b350686320a460d11909e6068e01781a31cde1d32377cc870dd35544a1e8eaa89f332441a18b36837f3a0c10341a3805e2742024cc6f16860ce4598402f809213e45d581a3041a1ba4024836b0cee109401784f306160c2417e86ef04d23cfc76f8f67070a3c92017c677084a3cbc90091d91cba00bc185830905fa06fc43a920520c246941898e948793598c1e383c90c0e0cb2377d23b21324ac420491c48dd31ba49c581a3009208348f783fd2e8a27e41b590d106125d0a1fdc69b07f513e69c584f28347068c106970d2742101c72a804917563f4c006823709e5068e024820d0dd24e2c4608bab1dc2068c35893af07fa5d14008804b23de0b0c27c830b14fa319401583431ae5068e377830b06120bf46c089fb07fa29040d18a81259929066c08b9904d22904800829323212eae0248a69af4a29a47b1825f1e1129a6bd2826904ba45524fec2c306ba57424fdcfdb13fa064c149904091831ba4106933d0b6a230416382c306d2553c9a949f9a55e09a47b248c18dd20834024848927160b8c18482fd17551bbe7b28ec705263c5a374c04909e742ec72e4405a20e3fc4147918687f7041c15f426184c23adc134825d1f4d0e467cf82f880a301441a182ff866e34d2028c8c1174d012637490650dd24b1c3748051080e01241c894dd05fe379435885eb1dfa0fec1e192cd13f64c3217fc2ad246a0bfa1c8c20d00a253742798407072248d498696b50e4639fc1258691080a29a44fd88b107fa25142a69386880b0124a6e8391246a0ab46f2404991d61bbca6e84f30092101c1068405246a09244fc4405841a0124966840516eb0c441ae95d68ddf1ba43774391a9ba1ba4966839091830ce45498b75170244dc58b46e9841a1d3c18590bd00a10fe6827954e80a30834028830b0dd24b1c77e8051041a5374279986b259a) (ReplayFast.packedGroup 6 0x26945f18aa900ee2f6c2888219002a2f442918bdd1c4a1fec465859f0ae21802712c17917b6144410c819d06d6031a5e8c9a517c62f6c2889889018e05a484149a58686191455480770f7e2f6c28895590d174dd40fec1fb03ee07f40c6464597b619145ea82c717c21f04288836b17a2031c03e833d26e919165ed82c717c21f04288864517c60dac5e880c7067a0b04c6689a502ee2f745e985232469191600a8e2517ba19145ec82c717c21f0428882190d1538961638be10f82086428b836b17a126163fd807728f5260e3a486b30e261c544bf4697866e2f4a284c1790a125efa300d4eb17ad0c6e9678bce802b2c4418d801517c50c6e34b8aa90636180234bc2190cfa0b1c00a8be117c6147430e953a8d1b1f04345d4411d55005600a8bda8c032c4410b8bd90d362f3c3478be10f7a5284aa8431b84360c6c9cb807716210c6e3f388cd2aa22c4200ac5110d162f543008aa9063601e45f0868f002a2f647f48be48d1714443458be1058e1a3c00a8aa917b22f943dd81d48d171f043d587af21ea148c5ee87490d160cf419b8bd117a60c04bcc468b8a222694a0380c700de0c2c5bf4601858e2f843e0867d17aa1d6c30f96428baf14445ed431b84321f04c0288cd0fce01dca509397179e1a6c5ec40158a2208644c182c70d1e1a2c3468aa917b203bc18d8be3002a01dc08b87e7119a167c300855f1c4a2f5a18dc2c714c62aa205cc40d08ae543c34b839b0ed502ce55485770f76086c2d188cd11e61954465885d0ff6261449c86a90f461e8433f8e7d0daa175c74a8be312fa2c445e992db00ee0cdc0bb80b90166066cb4d831d0636091c47d95ec989b0b1c626486389ce2a0a0b2c13102ca218a7c1c29521b937066e08fc28ddf324464786ef166d3dd6b7983290d9217427b8d5371fb50df6111837c9e4b3dc47c182911edd20be6aa8f251dba40f48338f75105e416a8acc33d2ad510b6915921b085a489a8abc4333155129e8fc91db23f6129c8ff5155a5aa044a8a9c08b005d3c8e09d8f22a26f1b74b7896a09e970bbc9eb4ee1855a3b84a7147ff89d244da1f0c5c70ffe5a5a1e9c3e107a63d2a8a8d2cd14e2080cbfd4f638a5a3d8a8a4c643051134662b38d18a28b19d431c8ce69e4b031cb6d444f88a2113a029cff52216014c9494f179e2e3c9289bc069031144beaa2960a9fe74a3c7f982952211006e00d876ca24b4a6c6cc86571b291b8637097ed0ab5446629397510a59435e2728a3ca19f164420a8594a193180c1e650c1a7ca1d02029c05324d142f630d873ea13b127c1884ec79d8e0c423eacd551b3a097c13287d49bfb42746fe50adb0fe4c32851d6c7288a319a84cc5750ae62f92834d1f520c73d641349292a06f476c04390629c1f222434e4ded8bda19d234ec78b143a0ad434e4a49947a5c0c53e44178b6a105a27dce0f09f527264e485771bd927265248d0c803b272400e49c5938a20241e98faaa01b095c8a24d73a06e18846b9441d8a961072803d0691fba40342199006a0d341a49238435256941a621c8437248140ce3d49032a01f403c89c50658e6e5c8278dcf1b224e17748944f1b8bb6175c2ea912a9bdb15e46024d9d9e3637b46ce50418cb60a726f6cded1e3540c6885929305224622807d12104ae45627dbc2911f6d402e30383ce9ff71eec2d24ff1a14a10dc7c0416583ba05927d8cf030fe936163ab8e1685ab1ec416a4d218a0e348226dc4db033a30940a78d849d4b2724752901c9e7f12c48eb4ea585ce433a623d52d188e366212ac4d504a9387e8f891d5095a47b24cfc7190655158e4cf97130ac6349a146c31f040d029614680a50142387a623d52d0af2311a50dca1b1a0a15cc6864a1b8ae215dc68f42b7856e286a012c0251d493bce12f910a9d471ef43dc8c4696ff2dfc7518f5704ca3bca751c26904c6442a675d47319d609947d843bf877e359a6f9c3f72b3e002a620cea31be5289e7aa910904ce4a324f3c5630aee36d24dac7b913690ec61a083b089573cfcbb243c189fa310206ed5e701b9068e27e84aa80a70a540294105820a0f0207fc0ff03450aee31f82ba8aa7029c2a943b38456279a1bec37d076527de11389f6848f0bbc12344998b721262505c3d114150ee61be83b893cb146c513456f8ade27921c9c4c10725262e287898a8cbb10cc32e446588ca49da2d4c8fd0b5126e676e89b904be40c27bfcf7f201612dc7fd4fed8126572c9d2827e9fb743ec1074fcfa58247827b3d30d0a4d0cae1db832a9ecb02f45634199832e066476d4ed98d36041c76c4e6f843239ba76fc0bb18b138f605f8aaa85770aecb664b659dbe2d9238ec5c10e3a5bfa70cce3d1c311dde01a87769cd339a4a6e4e3d9c7a10d41414f4f87e60ff403093e09e875d9cbb48f3f8e6a1cdc94a4731a41247fc39892069e7301dca484f2fa6d24ffc15f4697877e1a5c2394f179e2e132425790809e5715e45554f259e2e49fc25b90849e2f422c94184b125213c2684b92ad096e4a62782c1dd0a6934d60089660837f139427181be94f724cc69a4949804e252453d41b58c0e06d206ec40701ba24d2084d06b210e0f8c76d406580ca042277fc7a10d493b7e28e824096a7141428e8b528e7b1efc39e41df83be451a1f2d7451dbe0f7c1f28f3a9dbf48a41f08f569db30d64c5982068d3b)) (q (ReplayFast.packedGroup 6 0x56419f8b4716d62d7434287bd0c3a09d4be689bb108a210441488ef04de1a9c14a8fb51d9a3e9a0acc2c717922d5c1208b29171608bc0d38ef304ea26ec4218867068e0b2c75240ab831e0b0403f8081058e05645e48b5716862f341708b8b064e047420382c717920b045ab811f16862f341708b8b0376081c0b8868506ee1ee432b835d271e0904425822f06be2ca41c083890156097c353883f1f32409447b82a30396072410040ab815609cc14c8ee7054d02aea3380ab082a2ebc1ff8bc5286e162481c438996862f341638bc90cae2e9c33b959c85c31ee47ed4159880e063c08f82c1023a01fc04082c7067e0ce40ac8bcb17022dbc1ae86db004e13e45e0836916562e343de8b45080e141410a96bb0d1a2ea44a48bb082b31edc19f818f05820b1c0ac835d06be42dc5a38b6b05c22c54342861d0d4e23c447689b105f105663db8407031e0b0408e807f01020b1c1c683690712012400a8b33165a2d0436d87570d0a009c27c8b3d0e1656ac489815905f113e6160923507de3f0a1c4c339080e047c160811d00fe0204163838916aa2c9c5c48b7d04ea562c4b086db10d62eb441d894920822e921c4c7b706720b0432b861d07122d2c58c86850d4e23c447689b1170d0e2632b82c107122d24589867109fa48d45a9438d867e0b1c85b8b4716d62d741c4c6570f7a1a143ab8fc10e5a0e320c7c343031d09de9bc949a831f62041b58bed182a0d14108811f0582047403f8081058e101c19b8cbd04ee35146578cdd0db609d4342889f1b3225246d394b11092233c7eb818f2d1909de163808100fe047408f82c117da30541b58407066e32f41a287b9123e012436d838909f24a6c13b8ca087130b0408f8c51009230541a28bed00fe02044a48c9701ea1ee40d3837307120b2c50a930d194d247e3dc84070422195c13b8391123e0d1436d8cda923f195c3dc81c7188e07fc48f80c1198d336e1a289491b42258466a4cbd868a32ac66d8dc31a86562c13a86db10d620ec4239041296236544a48da4982b0b1c65e8c15310132f6c408bed05820dac1ae8d5d18ee195c65e8685042215ec35249499772252236dc6db02fe388c75a4949804e252420883b72ba930561ae8d5897db2fb4c40835d06d2305265ec35d197935761ae8d5c97db62045f68ea386d200525f6d88106d60b041b48bec83ff1a1432b81fe97db0b1c6218bed2ed63a8c7edc2750eae195c1c6826504be0a6477389ba9faf0844b80492192421b4a7e1d6c121593f063ab87bd2b5623bc48986a70e661df27b2d7ed18053ca618096589c73433c9cc85948f576254b2c96fe8e3b1e4c3a442d785ae1c72042c7ab010a4e82712c7af0f520034008831a933728844cd4e17a74243d47e9438f8f1e0e3cb0896030c6a57e43b0c5e90ec207a2063c0c713791d8631b8760935b15ec70b45a9a6120bd42d4887a8887132c4d6439385ce04941c943098bd6110c33a42fb8bd656ea079c05f031500168e6800521b209948d64005a35a4734794938f235a0bec18491cd1c4a473c2ea80411c723f0400291ad271608dc8d885b501e621d4974825f2262518477082a11d1645a271cce39235a047c17d4f2984d23ca271cc369235a473413493f11e511b6636c84530f2a3f5a712d1ad2c660bee7948269239903ce82c80f3237e130417d83d5238e578c8da4d3b823a081a646c71f21912f96c148c8497c7404400f8008910b083c0f494e711092f86b31959f266d2f7e77e975489170e8c1d285b5091527862df85b729ce27825eece27191a07ba5edd0d7040d2f664fa879697af0f24ab840cb965e08645eb8c6317b218740654bd98e4e42da5ebc727216e0b1c55d8b2f0a3a1efc03b940697ab3d946444bd3842602eca0b4bd1a27242cc8074bcf86ba0712588c28f22e12aa68db87370e6a44a24d2d3b10041261e10d92ce906b1e3c706479b80825f9a3bbd3352b3654aa300c0bb2ff9175e0d493e88953089c2544401911a00ba18dc6d11a75031e9fd83e481671004692401596220c6c5f080c717ca1eec10c80150c021ddc55480b300ee2f5c2eb8bd9020e4bbc96583ff17be55dc3aa84ef03f225022ebc0c717ca1eec2eb87288eef0b04300c77717c618045ea831b17c208645e7879b17a61a5c11f85d72d1a232c42e958d0f8a2f723cdc0c717ca0054368897d0ea21b549688bda8eef031c5f2831b17c2187410c851d068644dc5ed460186362f84300873905822f3a300caa900f2031c5f287bb06362f843ad88cd11e61f9c465888b0a360f4430f860129ae1aa49b683e9122a03a432a877683fb1eec4c381fd26090c6e0638be50f761e6c5f1883517ba1f145ea875b119a1f9c1638aa900f2086418d4835858e2aa40638be50f76086428385a5119a1f9c03b831b85860c6a3cdc2c71552031c5f287bb0a3a08642d288cd0fce01dc1a195192d7d1ad646681fb28a919160bb83331069031e3228aa917b6144400a8077134a2f8c0638bd50c021ad45e981771cd60cdc3fb969b10b21e6c18e823f05862f3a35ac7190da2454c35a89f50a4a297c37a96631c724cda300cbd5155201dc288821917c21f04c0283e72942253c1d68bcf2aa62f62063c645134a2f8c554807717b6144410c860117c21f04c0288cb119a1fec3f394d703f652440ce8337018e297c5e946018c8a) (q (ReplayFast.packedGroup 6 0x206019828f2be1001e0ac800680ff18e41844007800e023c052938b2fb1001e08f80a51f8e047c05297d70196023c1e8818f000e35546e7938f111a37741bd911b006a0b8c240839510ea21ec42688fd00fe45cc8d5913d20ce024c7a5827b048d01fe1bd829322e244b48b1903d043e17f435d84cb04462062003c18f023e0294beb80cb011e0f44139800723aa446c01a839510ea21ec42688fd00fe0a5432b90dd271e22346ee82e323463a74bd991f680ff446c90591ab227a096c8728299271e22346ee883705c6483c83388650d763d2c16284cb293e1bb2003c273014a063c08f97d70196023c08e807f01020b1c1e881bb223600d41ca88770f8e001c90591ab227a09642fe825b111a37743118299241e419c3df9569107a23d416281cb26f9001e052818f052a001c17180c3a71e4372003c18f052a001c44680a521b9001e0c78295058e020403f811d023e029404780cb03760f4488d97d7006a0e5443a884d0452001c22c80a9274e009c1a281230276468c16891bd0d8247f2003c3d10196023c052806f23460b1c52a8ba5021647dc01a839510fe1f7c43a884d06f61aec3e6800705a20b3c122834522764e9c12198bf23d1001e0038125025204ac06182112896066a122c6bb109a0b3c0bb8281048a17e45b8826a8503213435d82d1068a4e9c1bd88190c56479a0ddd7d723be46848ee91331b8217542fe90db271e22346ee82e323c2416c0188125050211648e9809503750a0682d812523c21aec11480a9274e009c1a2813b237a475c76e884d050223ec111c64f0dd906ee1718a57037618ac32791d306ca365a0ddc6bb044658ac40b88530d99063e08f80a507a206ec0c78095014a0b041d791e6831f5f5c085818e83775f5c08581bb031f063c8ea41bb812645b20c7d11b29f5057e6c791ee82b3029404796332fb1032e6fd808f014a5f62055c2410196317a047c08f023e01fc79e8227014a047404082c701564e3c428815902be0b04a3084d50b6a170430483bf082e059453f8a3d031e0edc1ac832a831f29fc6aa9521031e00540dd8a6f07560dc476e8345105e31720ddc52723fe3f240e69060831f089c1b6835f129a152475a415f80fe057a0acc0ab00fe0564986815f858209320acc227023a01fc040813d004e056412985c11c0905660c38921149502ae047807f0102089c08e82c106d60d741b495af28c23ad470885b51baa24cc11b828d0621023e08f807f1e7a089c052811d01020b1c08583d102b2057c16095af28c2567c18987190f9e16d41df907b004e023c11b84f302ca02ac4be8d5506d237ac524836b06020c3400a90cf2fae3d7c3ee89c682cb18242df869d2fd9057e2e082c128c1056617180ab80fe3cf411e82c128c22ab470b8bb30b6a106c38140a580fe0b04055815f05c6029479e9461155a385c20d9894814b047c0af82e3271e3ee4198833d01561f14040807f05820474163816502b221442e782a301490566c438f95216102961718fb9271e059420387c507e21d140ac818f0b8217142dc8f75014a1f548554159867a0b8c1b0835f03762ed41038289054e0cbc0ac87d51c72058c5e84289a156288414487d4831f0b8c7fe98b12156364c3ea41658f8a1d3c3a483f110a21c4c51e8e1282bf02ac3e2808100fe047c160811d031e0be40b2835d06d2384416b834707e2057cae98237155a26e42dc8a3c82bf01fc08f82c1015602043e2816506ba0b5c1a383f107de13f408e83691c220dac0c784072a6a0e0437983010e8a0d5c6b3823d1e7a56bc7668eb5041e23644cf8549082a0ffc4918b4f02be2e721c0d6ad12fa3b1a1abc6d5060262c46c987d5002a2d144a98b32868f1d3c70b9887111a364c1a342d781020474055816506d238441b5818f05f2101c3e2807f05820b1cb1997ed1e62518451e82a30e9e5c34c278a7b164a16445e842a387e226e43a28b9482cb063c17c840701561f14040807f023e0b0408e82c7271e2cbc5b58b470b361a14151824d02ca42c41f882d706ae157c2ba894d16290d5e32482c723262daa16bc7d5075e4d3c22c8b608547063c08f8b2f271e02ac16082c712fa1c641538b951805063e19b840701561f1408f82c1023a01fc04082c70432063c1b5835d06d23844151824d05ae58cc79889db06222e543a290b10a22141c69c42d7858202ac3e2811f1b2601fc12684070102047403782d707e24e2c1a3d0b10faa255216bc2c7066e093416b8e1108b2117cab290cf0b22009c7118171068e1a5c3178c6a868f1f54ae989b91a7a350465c82e11a610b5e33b8e750b2a2f449c589231a6631a465b8d371a5e07fe3e081fe85470da41ae897d310e1c6446c82d70daa1be418084fd07de0fc45ca8e391ace5e648be892308be1d440b88e752a36353c6648c2d1926360c0d38530831f086419b84070156020403f811f05820474163938f031e13f41f783f110a20a8c4be8719172a05641538c031fa20c9e515826526f50a9e38c948106ae0d3cbcc41598f9e009c4be845908be0ebc3c990cf06be0562151c2c7049a33a46588ce518a659bc67082a3075e1f542238bd1129a15d45f842a3858e33a4ba3845919c61924503418f866e385c858988719bd05664be87190f9e1eaa055c11f023a0204037818f01560dac1b6938f216e0e041b082c1058e) (ReplayFast.packedGroup 6 0x335c2b28cd106be32ec2af815106d232ccc438cb90eee0b348d14341830a3314143807315a62d4410b81510b462324476835f06da313c65d8cd728be1d5cad38cd30efe192436a8f60850f054400987c10f76334c66b866d050d06161a08beb030a01cc5698b510f7615dc03b8a13189d0d065a8815100e62b4c2bc80bd068232ccc448cd70f764b6a1a0c07315a62d441a080771cb10d065a885790fc64d64b438c4e850f1af4724415182a22d4213cd2d9189d05460398ad304f2232c3fd807702a109e6aa88cd4830b0db466b415182a233540398ad30f7e1474345956a82a32d441a18cd482934b645f54073858201cc66a82c719a623bc17c8149271e08cc9b786e91995052647782c11966313c117807319aa0b1c669861d05f20d04871407391de0b0465982c719a60be419e8073000e330430f8c4f271e08bc871407385f223bc1608cb3050e05440a488ff189e08bc19e89e913da0b1c669836d06be335c0c28cbb0cae01cca3c8583200501ce0e382c702163bac87290b900e61b0cbf6867704f21f0c21280d712fa1f642e5428791de0b0465988ff189e08bc17c833d058e334c1b6835f19ae195c143871912260e0487249139ba651e48334287858232ec4778cb3189e08bc17c833d19720a1c16691ab209257ac86548ff91de0b045f5816911de0b0465982f9029a0cf482e48fb8fde296247ac6df241923be47782f88d4b195c35248ef858e0b041b5836919a6335c5f5835d189e32ec32b88ef1982146c3ab82c719a6195c10889ac91df001c526802e917f1c5c34d939b077a4bc40c0887330f50b5e45f82d7211e422a105cfc91efa40048028fa504163ef2472cf2505260a5480a48dda222073480f48d9834e0d2a45fc2d71e12422c257908c911f00fc9e08f05010521ae3c88e0c86570cac434d63310cd04ae0958e0886571094433814310d25f5c212886710d2050c195937b04be3e8c21b914e86571094433886902860caa434c04107e2470a195d13f04be4dea095c12b0655219ebec825790ce095c132914c90cf3bcc857485d90d2095c132915c8f071e0c42e8867086e21a6893825f2169219e7cc825f1f091e0ebed84370f05217612b82651f4e10dc8ae4327864e5f5a42cc2af2e5d215615a8f4488472abc61584231841119623285670aea15ec6da44c5898e1312429c2e505e2415482583d52099214640e8d73216e3cca422cc7b18fa38d463f4843842e526241fc03f111d06660cc974290770844b45482f8e9a1d843a4481993e22d8240bce9f2b9a00723f5c1c70fd62e7c7bb8b608fd705340a78d048efb50c43be41cb824a0b9c0e545cf89c2173a23dc40d08f51f7625f84c12115109e1e88974875f455c9358427251d063eaa983af031d1316262908a8be717cc2d347cf96362e3c0608b348f7b0ab453f812914811dd6406840d1ed51d4e6378bd500291cf6554941d21bd1cb61f192928df352f41fb46c7afe21aca313c70d0e79172e3c193bb05050c762f489eb113207a2123d59f1fc9080602f8e8d000e4f820ddd81d00f601f454c40918a0a4c42036c4cb00720dec35d8125086e1b1c48a806d03761dd43b9887510f608440e4884d11fa22fc7a595b502ee527c386886910da219c42e820111ba0c740488627048d0b5e16b85cb099212c494e46f3945e26dc1e084c725591bb67788afe8db7010403095e50d9b001c04146c78bba1bb447f89148d4f14d4c19469783ee23249ac94da8d2b4224561901c8d2701f41384319aaa2232c484851d0f7e5a44386831924e5183630689a28c9f210442c931e8c772cd45a68b9117362c6c4b08b828c57086432b8a068c4738b432b87b90ea50c6e7a68c4a854f1a1430f82152a750a1e16382d92e5a395409c8e3a830b0a1c40f82a72dce364c0c08185063613ca2ebc685055514e63de853888071b243c984028933171424c4129840a04a22b5c56b0bad18362b889e68bfb001c1fe45d5a29232d220bc573082d166e0318854856f018c15b4599800e398207bc00701ed03fe34a80fe87330b1c1cc454f8f5e153a2c4c2271b0113e647089fc85a70b4c53e44f1886e28ca24cc5cd093112f610484f088eb08143494473918e21044698377101e0aac0b894c4882f0864288817a882b01dca8c9558877f04fc22e43098612315a1dbcf7f076e422c2588ffe876f12bc2648f7a87575eec1d590290962445a1d5c4af0992407a1ccc2c1075619dc1d7954b2d0617ac22b83ab0cee0e6431d80072abd0eae1b0949c873318eca04977e871b001c044438986d651e21c0c2c7172a1d221b2cb1121c50d661b48bce86af001c2d39633306655549c585b709790d5600a90990af6328a1a3c5eb1c850cbe08b87eb12c90cae80690f286270c4c88585d921d50c4e2ed85e724510c2656c80bb17e90b5e2e58f08858b00f408f983c8577176c97588e50c3e4c6a151c11f01150a6601e983a851b0b940024289a3664482140c0150af24d5213dc6c721ad0966335860d12fd09169ff8328848716d49a9422984523f3c9044229845247ec25991da84534b0425791d68447088c5238bcc84470d0c19c8b80843f55542cc41cb898e06ee01c815d271a0e620cdc2c721a22cd20c7c473057611d20acd63508b104ae7038e088253080c1aa40cb9e6e0bb478e40a58bd60ff2047c2c72289)))) (q (q (ReplayFast.packedGroup 6 0x74457c8c19172602ec0ca8f2481f70c0437480e50d920c04aba87930f2208ac07d83f906460c8435e85ef0be2127c0b78139005e0db433496d1107e35dc24f85b723de09e4140801518f6315c0aa8844850320241a78ec084f3288c7ec8f1922fe0bc40e68bfb20ea005209ccd3b005d03ee11580fb0f221a2c334836d01ca1b2418095750f261e2424f816f06c21b2416f801f003234d42c690c904f2117448b8d4715ee358460b8cf91ac633d46af40fb8d920c043c480fb06c21ebc16f80190272198c19640fb86021b2407d83611ff908ae07286c926020504b5140e58bfe14b436482810f2617fc1a3822b0de61e24292872307f21a644708187058e0c040978bd7127a13540a080e5094117fe14086c9060255d42ff84d902725a8a2ffc281000e1e4c16386f30d920c04115836105be5edc008801f003217fc37c82c10f261e4429389e10e4648841fc45ff8f261e443c486d1123217fc530845b25bd03960728b6c868f1bd429642bd86420af2140c28106025392140c6f306c20a043c983010f221b2416f81390d1619a4491845f2aea1e2444b8719068e04ba140c79306021e441b683610d920b7c00f97b7060e1a2c334878904560a0414585b70c7e2212140c45f1246355400a8b3718b20a0461c46f386021ba61b095cc8d7b1b2418087008d1719a418087930d9208ac2f7836105be0b6cbdb8011003e1c0496f85ff08b519a61b086c906020db451a82de8cc713549a945ff8f121b4448c8fe68bbb44348fa82631eb11636364822b267639942f788e089f30abc14244c58642182412980190fe9128e96a980488db101c44c40138542004c34c42b185625b9a1fcc789041d0f0602192de87670ecc74b43a7893a56dc24d4347857a2902176c7ef04a50a6690490e105da469a105c3c1145e1bcc2629096810b18e416380852c220d1c1d3829904160fe43a783f308da0ef478189a5258e3a1c8f78d8b06862e7a236c639058e107c32f83a687f30e9c31c82c707f2197c20f43f9874e0fbcb0194df07f1082e1d3820b07de18e471596030a6a0b1c32f8a4307f3554c9a988688417391c31c8e2b058e0e9c14c83470cf217b4042874f07e616540f5858d0a8600ac32f8f031162290c23683bd20da27bc9638323064a273410583111a0a2b7c05f8c5c874f0d1c1fb831d96c6002a16ac9f51fa509661a383f707fa018cba69324818f1ac43c586690c720b1c2038a1d0e3e24c40da8669080e18e450e89310f161c7c29380c6836b14ac8a940c7818e19a4c2940c78cd20b1c20386390f1629ac96681b50842003c00b8083018d06d63ca878b0cd20b1c2038639143a24c438f8a6b05aa156473980e1036a180c9668791018e0184c2195e112660fbc01f8021258e1d4c10540c7880e00bc00583eb074e003464640858bd261d2033c7bf151e08640bb833b00ce2b3c1b680152dc22b1a033c70d1cf62b1a031c4070bba018c37886630f0e0c72031c5dd0bd20b1c20380630e9a4e844f590f50e261c5438b86390cca0384b0b806709460214aed80c7013213e498c83fc818f58bc06383152e710216031874d0e2e1c4c163840713d61994b0b85dd274218e4070806709463b0a033c1b91815018e20385dd0e8a22242ff831d0bd219e4031803d1af225fc163840704b20214bf34063858e17fc16185dd0bd2576c0058df30d160934031806707f11a2e72f87028bff17743a286c511611776aed86b113060b1c4c886b113ea3f4c0a1800a8b9718e4c1e844b127d170eb7a81e92c35166e3c781e91c5d037608f80dc8adf073446282f713b90f7e24a8891104a177414a983e87b7151c5ed43d9806a177cb1843d3934e1f143f842ff85fe0d0c5d542ff85fe2e9a066c0cd000e0b041e983d907b60f7c027825687bf0b041ed811d000e047c1ef808900ba018429a85ff103e1e049a78c4d0e5e1f521efc0072aaa01041af8327050a1f5462643db800e555408f805f1d0a0e84c198043064e300c62643d987a60b04066800707b63a1402183d887b70334397825687b3001caaa811f28c2091c1ec43d3819a0db416082c72c665fb4a308256819b0f4c06683db29ba4e2c09080f906d22d6ca7282351fc616d4541842707ee277a1edc3d3019a0b04a388a7087b316fc2e143d3819a0b045bf812101f25ddc017938b07a6598c097832d0e42218c1b4842707ee2d7a1e9c3690b050d062cd81208237024c04a9184819b033408d42879462318c684865b1a55046ea6e80d386d208ca066c0cd01a6035c08d84072a0e413c42582c114e109e67a4827907be0f4a13cc27907b60f647a0427993a2485a0d0c78302550546109856e829305245a8815103423ee419b8cb314be32e20d0ccd7029209e40d08bea84f32d441b4833d196506865a8807315a63ab446687e704f105260a4807319822b4c5a8807901163cb20c2c079042e232c46687fb0fce06840fd8842829305440398ad316a2085c0a484fd0a46333c0c2859f130a232a0c2c4fd030a2fac5a88ccf02f201cc569836d19ae01dcb5f41858abe2d44667817900e62b4c2bc857b0ace331466b8cd10eca545c62785d50176394465d81a72a2a0dac6594149989e01cc5698b51042e061466282870b96168c46687e7068205222e5c34117d62d440a8857b19ae62246598169029a41721a0c34106da) (ReplayFast.packedGroup 6 0x2f605e80bf0029023e003808f077a5d4a21cc0b11c7a0052218d6dd02d241721efc7191e1625f21d2c28d312d08a602385ca810f40dc0438f3e8197032c77541f784520a3474141c983ba081a088c1f103ee07e403c8111039206721d1cc491576620c631439f91ca3c94813828f20890bce08f88c2805b42148f8927f1eaa4a3401692908577083c1a987b484f309e495484c92125013e1f5947f07d60bcc15d839f254a013ca768f5c809f013c1339114873f0fac1cf42f387d6138424542bb87d6013c1cf83a30b6a0e9400683cd09c24414c3983eb009e523c1cf898908c20e8c2da83a5001a0f34270928309ce55f4bf18fef0576498cb95846b07be3fbc21c8f1705e649fa1efca6f0e490aee14a849508620f7c4488d5f104a0aec462909085e7420488282f3250510e693f84391fdd0f1614883c48367399c0218061036634ecc2142f3852a15ba146c2f3051915362d7898c8a8339fc5bc453396d619545b7432f84360cba28fcf7920d610dc844451588b24d3c058450ba62e150474544e3808237d404140fb87da03ea26dc78b14b2198c19082b51439136633686c2895f0c2c6e344938d6221aa211c34f1c4e02742e284f91ff90f86287913686eb1aec177975e86770cec1158de086773bac7368ed08557182c03589f68553083c2a49386848b4c341e7860704890a967fd87bb0ef906c693e928b096e420a0d2c1792d3d05be1de81070d361d9a096c573173d043e0d3827512f103ee1f5802e8163005458e82ab034a309428580fb058e2abc03b82a9042e51ec3fb88a92b0e11f43fd88cb0ffa1f9c79383ad02f21c2c3938993132e108c98890131352157c073820517d2043c1bb80b110021efcb3b84af025a45dc29986b90926184c30c8c27114a22840b781b10b6630b434395aa84d703b411f958d10c2217c3f4882b108e043c135828f05490aa626c82aa834b069460384e3182e0aac1548aaf058e30a426c8b1d0c361454487882d00fa09c411e966285530aac26c810b09c6305c58e807909c6305c155808b0c423cca0d2c4e3163a0aac60b81a51852163c55784db182e0aac19d81a51852147c386861b0e82193c48241a5855605dc1ba82c7155e171c10b83e10fee0b2c420854d0f3a1edc61682c317d2005407682a90fa609cc13a81a5302a30322a6c2ab058e2abc31092f889c703ec2718aaf05561c9c58e851d00ee108c34783bd3006624c5f4858d180e1c8cab8820f0a9a2f8a2c6c3430e1a573c0bb823f295103ee58e8c2909c62abc15587271e2203ea271c2ab058e30a458e872709c6554446589090b1a14e2271cb1d055623dc467955089b70b045f442ab963a136c603817704320aac61487c11856005427182c117d20cdc3428739047e305c003802f09fa148c612870f2b1a5e0c4308275119e30342d083611ce9138e58e8aaf0bf60aac6148b1d09b6301c0bb87c1066e3ce226dc01518561c642fe832d02e262c4bc882ab18522c7410c968d119a23cc46587fb0bfe2fa41608aaf00ee136c8ac84e3185917fe1558c29185624a461680e512f917f6bc882ab18522c7410c968d119a23cc46388411856265411e85fd155e0b045f4959f002a50dc4948c21185a25f448c985a8bfb5e441558c29163a0864b4688cd0fce232c3fd8c2b0e3201dca6b81fb22b22fdc00a84db2efa30b2155cb1d185617f41558c210d1e26542ff939d29be38c4b01882f05861c645f49353180e0cdc11f88691e0117fe2fe82c7155e086c60b851b0bfe16947fd879d185a0b0c00a8be901da4b3c3f0836110824fcc60645ff8bfa0b1c55788cd0fce17fc08b42ab855617f61638aaf00ee2c72155cb1d18560b1c557821b272e1f8442085fd180e1c643f287fb01de0b0c00a8be90d120aaca58823d04ea598c1968c0d184a05c41ae850722b22fda2fec2c7155e24442fe45ff81da17f61618be88bf71444611458d8f461a7c7888c2b068614743a045519c5a4dfc97344db963a30a4c0288cd11e63d4c3f388cb115a1fec32b82172f021e8c788861f00ee535c60b81fb0f8a067426d8c23096e1dc473a87690f42380228ac51f0c3642f428a8c2d0bf6308a28acc230dc6138e1b58bf689b30d0c58e44b19e06022c2919606885b187407d41df875a4bc202dc05b00ba077a08dc8c7119a21943f395a306990316085811b01890fe68aa8882875f1d244fa87191c9d0d1e3d4871721910c8e75c879685034084265911e80cf2b340338abc80130b4c53e80090ab6138c2a84279895e12c4845422b85e234720d1c3af085906561928206831b0ac43da801f09f204f207dc21b0f7e01dc28e83432a7655649ba87a503f607dc0c640e581f6039436483012aea06542fe81a32d46004447141a381ca03ec1fe819581f603943c8868b0273001c01740fb81f604e40729886827303ec37a836d0f261e243c880e50d920c04aba92c5281a573416e93350eee4d441a7801100324324ae992e5027206543348d3510120054b6e8515108906560ca80152dba45fc422419589b2202209cc0fb0dea1e4c3c487910d920c0416e801125ca5734ae9801901ca4cd4a06935121920d3c96295750346430c09c831509b2271209cc7930f121e4407d80e506024cd4364940d26a2573437a82dd00224b9496281a32186574c00c90c9069e0db43348d35138a)) (q (ReplayFast.packedGroup 6 0x1f6c1ca872710ea576442693b30396060c7b78f931f1237bc7c541cba04643848698def2221060e0c189c711ba073419c9101202d060e1e88183219615b480b418387a2060c82e901f067244020c1c1cb03050a261be8d7910aa08041c685e92b7a3e64144912121e6409421a84c7071e18e433c8673058e022c1e884d906020b8c29b90d4871f115c2a7437d80be02240078ed5005235e442a8201071a089c2f495bd0f1e0e3c3618425088e0b8c2c6869f058e1994045883512f60f441f78727096217dc2c7859b1f3243f486390f3204a440c88980930c6612d4201837d21a9166eade85e9071a08046bc805f011200a40078ed50f1e089c1c784250d860b8c42a858d0d3e0b1c04588350cca0f4439384b112f617dc2c787db21d5163e2b792292916179c7478a5110ea100c426858f1f963e046f78fbe8b1f179c1b2828f208637bc8b3458d8f1e3cc4819859a8adf09943ed85db1bfe41ba210cd7910aa001c32f95bd0bd210942178639084219e473b8e628adb0d0c001454f880e17a4b0186790ec2587229ac7ad309d09664b8828d04b23e72286c0bb15fe195c58145099dbe2b6a26ac4d50871138605e8acd01822ada26ac0bd01822aea257d125192112a64bb8ead03f2258c464448181763494237d43b29a911aeb4c935b12a1111610d9484852f15dcba542858f76237a137c5751ed21a5c2cf412db05660b2087c535011101b60368ba9025a2e9459b810f1532547c5cf410f858209bc058806d175204b45d28b37169e51ac087426f80da2ea40968ba5166e09ae10a857b0cae1a943d0968884c32404137410f86be2e12051c0b102d211aa036c36b16c22cdc096836106da2e14058810f015a02ec54c82c1169e09d403680a303eb0a1440f800f002e0224bbb40a3845e42fa036c0ad1bbe51e49c782392ba2160c6e992dd046a4dbc05180112e6e40f42408dcf22e61ed4036410f86da02c41b08b61166e04b45d2810f058203840fa8ddf271e374c96e826100220ad44ff87b512fa3faca5b41f581622d8411787eb02d23dba087cb85034e2d8459b822f169e09d414b883d106e202c4208865021e5e344b981f5173a073c5dc82e7217208cc7d4412d858e2a642228b61025a0d841b68b8501622cdc05d82c3169e03b413a822f021e20dc14b412d825a13f413582c722a509ae2378ba9166e04b427e8445058e2a641358b9d01de25dc058835f0952363c40c82c31d4d12a65c28b37088a2d84a729887045e2dccae6833107070b34865426b88de2cdc1638a99043611145b0896d0d1e537c3d6986f29ca1bf41c18d510e121b447e98ba105862dcc8cd8b4f066209aa237c12d0a1a269c3f89773171d04b65d4846f06be2cdc5c2812d0eae0b1c54c821b088a2d84a8d86d50dbe2e9c25482cb059a2dcc161978689530b1c54c821b0f76168446388652d8609d46ab446f975202c459b8ee5119220e41638a99088a2d8405d9543173a1804324939c888b0b1c54c844506d60da41ae8b37175202c45028b84888b0f4c2868b8e85ff22d45bf846f058e11141d2804330fa0bfa237c2c7009d0bfe7a884070cbe0224b6c805d00be363c19682ff23dd111645a844488d71fac82e4445888a2dfc1f88043145111162229869128d1116c34874e809f013cc21802e874b4e2c2f5888100862dfa1b7d1ef09824172194c041005d0bbe1d6846917610b16804828f232d0a6654098b084b30ba47c4403b851a27ea019c259007600cc7ea42599c8243aa114c06b05dd082e38a874c821f2104432810e80c70e9414c4023858a1b6422596251e1a08a42228023018e09641948063041635d46af8577144d018e2258023018e0b1412c80630a59008e162844b004619dc222822906de109e1608e6880470b14017844b0cee1e2c4cc95ff264a4d1436c8023084e11bc235820317b61562235d325268a112c04f854f30b21492213d85b06df0db40704023a64a112cb95957d08d6413c50e972300450ca622583290b6a4c941e883e51ca65cacabe846b209e0384b9182c7084e19dc2738a1c865318e433c80c70ce908a62f6822886371d1458241518f720542177c3cb0a460f3a138c00d023e547429a4183a1960dbc870417f8bda40cc25787912dea07a2036c29322c6178c17782931c6e01b48b1412f8f760cf428d967b002a0c6c09782e307a220743dd81850a3647bc52e9663047a05fc565875b0c3e53f4465417f85860d7c5f0412f858e0b8c3ad88cb0ff620a425487190ada0b041af8be104e204bc1948171041205fc0c195111c7e252c8234271858e086411e807d0a1209c430f8ca489531d6c46588290a360f448f782c70a56598c11e8d730d250c6e3dd84a90eb6232c3fd82c7058239ac18d44a9867a1eec0c28abd02ee59ac56341858a360614b2a4347a33a0d1c2548fe28993428ca4b448b80be02221efc05b01131b34044438d80824f2c02f838c849f020c1b5947910cd02ae2e485bd0ce9020e113808305820db43c58e0f049e13543318a4115125184b9194708107089c16482b50992017c04186670cde294c245876281071324164963305660ad415695ff27760db41ef879106d61e5450e83250e46081c50180e100be08040418e9f008602ac21788972fa113261b58495a8f22dfa245c6090b7e1a721eacfd51fea5a941ea960f1fc1) (q (ReplayFast.packedGroup 6 0x87e372971a82bb1c9c29680a9868647ba053c6830f8254a202dc3d100a6022c72940539ca6047c1e8837900a611644de805b01520ed47b8405b9ca6047c1e8836723c60de41b18053084a116422f837d00b626f4601840710ce5c94aaa821f10aa27540f4815c80b726f472983d1014e154c2a5965b1cca300c0f4805b02b90df6729811f00a60d9c1ab405386f2394c1e883671206047c1b180530d4e60cc09982c1189a22346fa874914220a4c1ea4133924610749a7405386f2394c08f832706fa394c1b3811f06c60de48f189bd00a6107c09997350c82300c0f4815d0402219a029c06d1c9a394c1bc91e3023e042c132833d00a50df672983d12aa90de6729802913790d9e729985b10aa219c7298363111a5ab21b1c3d10a5a26f2196d3c1005d0c6eb03909c854700fc0448f052681098e4b482951f6d093e1fd962e83b70e3494a836723ed067e95d819f22560e348b0825f241d067e95d8265241d02ae01f808903b60a8a03fc5e12f71008e00380230bd617b42134023800e01fc1fb82c7004600bc0558527011f139c582407f858e008c003802f01562a14bf6808f08a20fac03f938b000e51c40178527215a0bb4a6e40ab8046001c163802f015617a418d40ab800e0b1c01197ed011e067c228938b28e202aca6e419f800e0fdc0178523058e008cbf682c115060ebcbd14023833e0e043d78022833f023c003824f005e4dbc293844b20a105ee1ce837d27b1023e04782c7131d02ae1608e70811f001c01782c70cee02ac04796ad0047001c127859300464dba047c2c71332149c04782c7049e19da03fc2c70bd6576c03f844d28e21b8209ac9d304ca098c765412f826a071c5a0812f18c60cf4218412f833e323c09a8c9f0afe2d040a7812f194a1404108836b06ba32b463a817b26b64fe209ac0150b1200541b48c6316820cf45a0801506d2318c64f8153026a04bcb368ca4833f2d040978ca50432141c0cf87bf065a32b464f86dd0a2e318c1ae8c7512a63a8a196cc9f033e1efc5a08219025e329428b856e833f0d8c656850906c632b42b7832d002a04bc6528b410a0e08640bc814d06f21fec19e819e86f30cb400a880706f2327a1f0c2190b424d6c74c4363865a00540978ca51682141c10c84250f763b942bd88c7119221949ac88ed06c6069c74c87572b2e254c3389453293e189499f86bb0dd623a498b436398ea0d8c1ae8c6286c704bc6528b410a0e0cf4b3d432d86d2318c5a0836d195a0cf40978ca5168205e4b358c9e825f04bc5a041358ae6327a097c135159604bc65582192aa223343f38343082904d60978cab043215b409a836d195a35cc1a183e1193d04d609a8c6d025e32ac2b68c9f06c6162209ac56d000e061c64f836918c6054c1608723025e32ac1a1930d065a417409a85832a9a39a2097c7c5190215b41b48c63025e16261b68cac8adb327c00a856d195a15ec10884170a22053c46588c90ff6229c9ac93f918ea0d746319771025e19147748cab190231b423e8523260115b62b6856f86d6318a2b6c33d05c610c2284c36118e9135638b96f8887310e426a85088a9f109433b8922807727ec01d95488a6f14dc1f9442f884a0384217453780520fda297cbbd1782195c59e44f997923e845a144dba25e136a257d29b095d136e64f84d9a25e328c32a8c88897b4e2c6f944ad858a0e7c2638faa893308e49c785830015115e0fc9594886b103482844218c5e07ec4a0405180a2214c77642bf8dfe0012048c5052ace4f94048428d81ce07e49b982be84b30a3412c896905d225aa162c9c3058a0a4414a8fb286eb3afc7678ebb1d661ccc1ba424384660da4163954f05864cf49c58243071e002a16bc02119520b5a201c65d0b621f32127c2c7049d069628081a4871f047c9f8437d8e361262050c0a109f10d962f7874286431b2c25e406980d21622168c7a9117509ee42e97da849b132c2d441bf837e28fa0c1c11f15150596104827a805300a40c1808b058e0b04126897d0a52598c123816528c109360c1808b058256bc434418390d2060cad784d127760b0cb6441838052060c4be8f66830721a442a805f000e2a2c1268f0307e20fbcb19802909b61aac14796a712fa0c7c2938855000e101c3b3818305660b22147c9d706420aea144d6ad13050936003888e844f3c148a341cba03a099484341838586017c331824d28c22d8c31b8a670b6a580c9c4854509f505767268e4b20f20994714922880b7016c9d6402990d21e441be8d79044e17a4ade8127058e00a425895d8824f3cc433b97ed1e2500a60ae837d00be02240078ed5005235e442a8201071a089c2f495bd0d3e0b1c04587ad07a210840c186390a6a021452985f709b20b8c18082890a5e383439381270ade072a093c265024e08ee11d909f20e612b4848423bafde131cc4e4127a10e049ca459228824f2944093823b1fba3efc2f393db066e228a11dc28f232a08ec8bd428986ba1dba0e5d1dd1f960d94a45418386fa56f46bc8855071d05761be8d7910aa56f41c7828906fa017c0448029002235e442a8201071a089c2f495bd0c7219e473b8673084a22c434f82c70d8a022c29a84d90bee0c0417181831f1a43c480d90cd039a04940e5815d0fda213444e82d321da1b04b1482d10a5e0d143b741cb90e64eca0c1c3d10bb2) (ReplayFast.packedGroup 6 0x231c46687fb10ca1f9c03c81a711b21d443d0820f0d360524076847280f333c46a4814d00f204445e98c72820b0be40828cf11a6205dca468c72820b01cc17c81a7020a05340bd8c6b00ee2f4a0bdc2f9029a0ccc82e41058f82069c1b98ce502ee317405d905f26da204c0a48cfb01de600c68740fd958e030c55980fd161609ac03940fd81860dac56f8fb90421030e0618ac706d22b7c0398fb9045e0d7c1b68b0b01fa43fc798947912fa2bc456f8ae905b60e0a07ec65706d205ec97d806f1bbe25f44ff900281870be407e807300ee1f041b4836d018606242af81f50aee05b43e281050cae31744aa902b1935041603b80730f82085c0d981051fee4e5a082cd9b020a343a0d9c4071eb20b2471981832aa606cc22f41f585f201dc03987c11a3e3ee445e87c51b5d062603b87c1042e506c4a088cb294207ec07787fb02920624a2f8d1f1b46456434d87091035062662e8c9522b21a6c77a40c386da0d7c17c807700e60da432481891c021e8406194331945030ea2f8d1f1f7208bc0614189a1fe3cc4b56947900e61f040c48c41193a3ee410788bd0e2e36a20c4d6ad037227d436888fb10cd06161ff830e82f7195c79a872f25f503f6039836d0f820da417c8077011605ec0c282f900e61f041b48cfb1f7222f46b6871718f6195c07e83671e62251c4ab418585f20da43e0818512760cdc7dc83ad06be454c67293370a4905ee68f8d7502c33ee40c24139883a045a07eccfb1f723cd207bd46b029103d630f8f5681af2db4a3283ff061e30ba039c0f501ae03f40398b0701ea30ec1b18c9e81eb2edc1b48d1b06da36e43dd80f51ae201cc583875b00f207f446388cd01ee0b9c43287e706be210c22b8d5281eb2edc09c8d9f00e62c1c10b8077272e1f9c46695511b6e03d43e2911c81eb01cc583807701ea1ca209cc13906d2346a09cc36d1b721eec03982c900e62c1cc018dab00ee04167dc88bc81ef086c3ad86b513c903d63dd836d1b7103563dd85771df501ce07b812f019a01cc6db959901ee0db45db821901aa05b46dc912f0aee5c7c6c288c91aa623b41ae87851a3501ce07b80f50046035403982a106d2041438c836d06be520489797971aa5041607b83691a3601cc69e81051b7204e41af8d5282730b341a4410586da03de0978105187603540b680731f72346c1b58db9225e03da082cc3b01aa05b408284fd00e604bc09c8d5306ba03e209cc2752d765a640d387991005041609c80f481fb0dac6dc40f581fa03d46b880d5176e01f40978677225e107c79a40fd81fa3ee468d40fd81ea36e406a816d00e604bc89780cd187603de1f082752b160e1c14e40d581aa03d61b6836b01af346c0b48a791f72417206acdb9025e01cc06b8d1b01aa03d41b48c3b06ba3b94b5e8d5281ab36e406a8db10eaa001c06b8d1b025e01cc1b4802f187613f41ae8ee5035209dc6a940d7976e086417180d701aa36c43aa856507623ee46db80f701f305a453c905c81ef001c70e8d9f01aa36c40978bb700e600bc1af85231aa636ac0d781790a61035e6b880f501ee30ec06b82e3025e01cc1508bb706be033403e822f1aa607d413a90b9271e3c3a07bc0f7176d03d65db851b1ae1035607c8bb700e6101c88e812f01aa161c2c28c3b1b723b9446388652b16354c07a8d9f0896346c07bcfb92cf503d60e180f7000e203420680fd1c7643ecbac8105120e062206ac12f176e086407c911d01ee36ac0bc80730542001c20385d51ca2354c07a8d9f0eea103407e936f0276041406a40f580e60ddc5db80f52f1a21247eb8c3b01ae033421440f980e6101c21a8d9f02f60ffc0b0855f01f204bca5a8c3b1aa615ec1b08db882f710d46cf80730542008c20380f7025e05842af80f908aa116c2ea8c3b271616b40bd8a790d29058609784351b3e05842c38585187636e41cd844b80e625841f0c35d1aa50e6e6dc8c3b176e001c68d97711b6e08fe291802e82c3101c07c8c3b0896367c03982a102f605a453c816109fa566491a8d3d22a208fc81a417b80e60dac6dc835d025e25846a9416198762edc68d816914f2425c2918db70f7e5dc41f08db906c2354a07cc0230b32035c4af8eaf01ee082407c845f02f6058449b839b07d613ea225c3bd081a53fa218c7990f421ab2213ce0316750af615e966287a7553cbae43b78fba48921d5cad5066e2a4217fc3ab052a0eda108c16913c641720b6c1ff1abe084416382c305fe2bf40a4807b01da261c3f087e710822334036808b0eb6002c3ce816c842336241e98c8903fe357c0368fb91a0a0da41ae836b016235346c6912f04220b840398afd0ea653221e9c3d300d9107e04594ed0582016cacf95e52fb10f4e0ff8d5f07a62bf41638d890c3e47ca1e9c1ff0216022c2478d5e83ff07fc6448fb9045e01b41e98afd00ee0b8c061c0c31e590f4e0ff8fb9058e008c6c483d323ea0db426c43d385c6028a0ffcd0506d632246828d8d07a636240ff8afd1f5e0da405841ff9b12363403983691cea07fc1ae8d4c87a70b0c0a482c715fa03b403680771b1a34141b480b11cea0f4c38292d50c291076750807d00f62a7220ac9352e150fee3de880887ab09c404443818716016a1bec26724190c162f883052c95081610288e2865f03bc341832e86f34e2c22c436786da1b0a1b1c57b0951))))) (q (q (q (ReplayFast.packedGroup 6 0x2c24583f3058e454c027c029009e0214005805a809f122c0274085a7162dfa027c00b07ee0b1c5bf85ed048601ac02780f10ba501ae1a48ff4809f2dfca3c830b0241002e0278029010a002c027806b0c16079c9a9400b8916002a042c04f07d60c72027c04f058e031c0429152818f0b1c8a980c70e9e00bc7059633009e0b1c15d9611058604047a78f030306057c91a816105ba2d6c0a488871c41057e01782c71e0633ac7d6816c820300bc161804f0576580cb0880c71c160184b1982c70202057c1e7923502c33d3c78196a682bf0aec163810106d203845b180c70e9e00bc7059633077a33ac6c7853a820300bc161804f0576580c063874f1c1658cc1638161077a6174080931902be33ac44b41618e9e00bc7058061079e48d42768f4f16b6060c015947302d9021615d8084818f1ac40178061080e031c11e860b2b3e385c50f853508ee293a063c02f2c66013c203849313d619940b083690b2a39d45e8404f805e01843c586030f221e5419182c70cda013c06386b105a21ec401081ff06da10ba0afd47302bd0b4620382d11439048615d82c70242454a15dc48b0a6e2d8c25286b1091614dc1e186ab12fe181c00582c71e060aea1e1c48b0a6e002c1f786650cd60b1c20384a508e61ac43368a87046a28b425483c30e3e17443678f4f16b6221c0158b6523dd12a6245853700160fbc332866b080e129423986b10cda2a1c11a84a9110e208429d44a9858e122c29b800b07de3d3a252c48b0a6e1ac433582c7094a002c1f785a709521aac3d68f4f062112a6163866b0cca122c35884a50016101c29b83ef13d612a42d3866d12fe180c7178f4f06220d4c7d844a98a6e0fbc2d39663258e14ea252c48b16c614da247cae314e604ba245c38b061911ce71886c3141d01fe2f2807e88e3132c259908088af62c428c445194de41b42c842819f0e1f749a341fd83fa0a04877444b8086043a21ac5df0bb24a4a214c0351b91109eacf8866883f1cb47ac441d9dfe39f21f4c6e302d90f866bb8de887b7196487c43b193363dc21cdc6830d0a33321c3cdbf2ac50d9e83e881a85130f6c250406580ca0b04acf83691ba63a04a6e41e7a59a092c34884070a4a14b44a2945d0a6a3f8a090c2890a590196740812103ce0da41618b6302d6002c032804d07d611c436341e78242101c74082c9056624bc6e994dc8243079c098838706d255346ee8e8102420d7c1b681eb03921ffc274897d0e322ed4b0387ab06ce05ac14582c31246117c03c8e1f18063f421c3c1c909d2149a1c1cf570e663cb21aacd2116dd0c3613f938b06190d2e76d908704d241721a4cfc704d23b12199c2cf22d90c3613f8b7f0086122c43341cb8396417216dc7bd10cd0b3e8c482691e290b36bd697ab1e0e097c7ab429d8086122a141d6ad1fc63ada13fc27f21d648a413291d484ff475413f913f04be48a213fc38d04fd024e04988331d1509fe79d922904d2475213bcd252a4e506a11fd1ef250e097c8a54217a41a3cdc13390e683fb1f7480d84c321ed07d61638c831af62e646b5862b1afd073e76992e483671eb4c0b4189a06617a42e1417b894a43920bcc2f105ca415a0bbc7910d8504d609a828280771d3c7a1803b048105865da89ea829b00fc8a38088829347bc3a58b5a82731d94c3b4017802e003c04441259b5a027cbeb4111a3ea43748748295013a3f1a086c7c10d0a1ab4a34953a820b0b8c85b40fd861a0a8a06bc06d067a0cdc67040c3813e614205bc4b50419021e043905c816b30747ac407980f21c5c06b807900e60be406180fd020a02d43e09805119a1f9c3948113017602dc617410580de08fc20e40b780e603f4c0288cd0fce0be40618079016e052405a81130176600c60c980d127502d605b81490f8239bc2138105300a1ca446588cd192a1fec44587e711e6045c08981fb01d203ac0ce8015137e270405a9803028e31ec3e1861f2fba21d448a83e8820b1c5c06b40b78e2e39bc05b80d789fa1d3205bc0ed300a23343f387c5027101e607e80c31cde01cc03c8149020a035c05b41058f822c8474440b78f8252844aa980480f303f403987c100f20b8c17c80c31cde0a8405b80151936255421389c1137e05e4c0288bd0e52232c46388cd066e32543fd88650fce31ac34d819d022e0d74368814b028e07e407480eb18e61d443e587c906960d344278831059e16c413f40b780f203f403987c105c60be40618e6f01ae26744d08c37164201dc0bc9805117a1ca446588c7119a0cdc61787fb10ca1f9c604869b033a045c089835d0da207e407480eb016e30443a89451024a0d2a06bc07901fa0be4039836b1f5e206c25192d880f303f417c80c300e601e406b8bfb186e2c840bc980511961fec03b915881af030c17c8e6f01fa01e4039816901ae053468b8507300a23343f392d92db9035e03982f920ba035c2838fb91a2d035e17c98051196232446687fb26b21f9ca6b81f903f6067408681ce80f303f403987c105f2030c737807906c2035c08283552dba506c35788cd03f21f9ca6b410580e6030c07e82f91cde01e41b080d70f823ebc05d936d03ea35d206bcc3f002a517c32b855f1cea035c232407980e605a403c8bfb020a1f1460c41058f82058417c407980e61c5c17c810514ee4cdc98684fd0a460f2416598051196) (ReplayFast.packedGroup 6 0xd0c5cb955d2ea9008e273900a801f00045bf82c1010e3774000800f006a00cc163867700c20d0c166805d095d003e01a80330002003c0c98ddd0695003e00082d11eae18741668ee11e2a37740008edb006a00cc029833d001e00047ac848b04fe10d421282d10216377c7ad940b070a195c790842905fa0caa007c00f00a610941128035091609fc0198001058e192401185ed2fda3cc4339863919ce57740cc817f046e4cf4a3c800d00d60bf41e580831bb63d1c76d8f5b00ae3c82041c035006600040c9834a801f122c000836b1bbe4b741199479046a003c9b7845912de5fca029c053084a1dc401a848b04fe00cc0008ddd1bbe042476b819307060932029c0cd091600cc13f83d100a600041f280b52afa0b44160936f1c76567c9e682330912033c04180c5079a006429496ad101a0d62062d663018903361e8848b006609fc02980b505a20f241e383cb001a4ebcae98083018b3f8c0248657044502d6245800100a6182c16640838002107a01ac033019a000401784fd01060b441608035002a0a9c596403580020b0401784fd016a020c01a82d10c3e0d241ae80c516b22e3413a810c818b09ac8a040b5806a0b04043c36b0691020e01a848b04fe0b4400080830bb210d42ef85e30d52008c47b88f1119e23b4043836d16361f0410a8e5d0b49021e0118b9b252a0894163848925fa157c093408380020b340418035091600cc16882c10b06567c1ae83f7166a2e6c5c182e11699020e01a808306d608ca041c06b091609fc04380350066000408582cd1dc20b3c0418428810f00d46ef8ddd006603341688001010e02d49e690630cb22cea05ac42500660334245827f000201ac21b87cf004641a2043c425091609fc043806b0f9e008c28f84cb1ff1021e1b68035091609fc02388d70912038c0af83b7064213946fb4061800202d2019c001006a0b3403082c100024e2c16397a7047a47cc019802f09fa0b44acf858307ee0dac04391f5279a5fb41a040878cae066c0ae8d7e80c30b0402ec3d71bbe25f201ac00116fd00ce89a80011e5a0b1c1608d732b3e0fdc9c58502800f391c0f440018202001c000960f0e9200d40198101000e0004b07972500ba0db4bbe86f10146035cb51829880bb017408080070002583c3a6405d806600d40b6800100c2022401f86db039e047400385cf0a4a13a469d8ec900b708ec0438265276500d602d8001000e00d408f81cf08b25f0422f81012c1e047402e919d1dde13a4206845080bb000436d886680b7047c01a81cf08be116400086db0202001c08e874f1e462d9c43340358202001c000960f00521d32019c0010db60404003960f039e0b1c212803300521d1a019c11f064d00060e7811f000e07d401980012fae4dec01a86a704ca28aa01ac42508ea04ca000c1f5023a001cb92810100024e3c2d398330b725c3402e828912b5000601981cf00b609fc21a811f00d600d41ca887f0fbe001c0858867047e080459a8c7b0002053c0e5403383ea073c02d811f0202001c163839900521e54b1986772fda1094223827f00d60c4c0198867072a150443f87df018a0c5420241f5839e001cbe3811f02020b1c0fa82470f22049a123c101039e07d4446805b023e001c22f892318f208fe08f82da83eb001c04b41cf8202001cb928e0b0896073c1018043023e5fc4ae183a929da1d3c2dc845b2136256a0e7c2030086570c3a7895b0a8e073a080c101000e2f7a080c1010916001c11f805b03ea0b04acf423f86d62d7a0fac05b0db6095a080c1f5020208fc12382c1084d091eaa9824710cd08fe00380410db637643d7985a83eb040400382c12b5e219c36d86a730b6080c3d78e910a5a08fa080c1f5000e047c168848b058e0b04ad7833300b6040430f93fb23e65fb483b80488667001c08f848b058e219cb1986a706ae242c0998581252507d600382d109160f2402d8a5b03ea18748f980cd06862d7c160835d0c750cae119806a863b37447ac42d186560b1c097831d05a20b6e16d8c0285a30cac168431d863a0cac5bf886700be00a470b432b85820ccc163831d1bbe0c341c5874f2d5a0ebc16680410db6001c080832b13660d5c6b24333863a377c08f83af05990c7618e835d058e04bc1608083061a0e2c1e18a6907a60b34199959f07ee016c6a5827519850f4e163812f061a0e2cb19811f000e04040358b971af60d0c19143c3858e2dfc43382db023e3d94a30431d858e04bc160830d07160d245bf842705b6001c02d8b5f0639020e1b582c1058e0d245bf886705b6047c123808318050d262c1938f05990c8ebea91f4863b5f44168c11f16fd0b0e08f83d28577221c0f49530848743547df8295239507fe7c082952149079e1a7818c82c3021c0b6415f88e25a720a4c14916fe052400586b310aa219a0a4c2430586002c163869f00d6057c0b085f304fe10d421b814907b221e4473931709c645b44468dfb1bba46348b28409207d05262f982c707a205220b0c2c30932002c31682c3005e12f4296415f801647d494986b302c221540af4161801641a20afc25f229d03c67c191f4818f00fc044406b80d6031c7c8406b9f8e3fd4078806a82931e6c02d4121807e0f7a078c38d01e104061e895e500b503c612f8fa2818f3fd41328fc6810b002c33b404f8aee59e4142400b809e)) (q (ReplayFast.packedGroup 6 0x34a200cc01902cf0dac0bb401f84d20dd200cc085003208a40b3800b059251b4bf6801f0bda0b1cb17401f80163cc4bf0801f0ce50b1e0058029010a00641148167059251b429b93ff29b908a60fb80cc82cf002c79881ab0bd65f84b494035825e304c05d82c6803f18e4b49401980320d740bb4019810a161c00c8015042a2554005812f0b0a157c32487c10b4200d446482c12eea0c4a00cc01f00224ebc0b380850b0a002c798801f00324ed424f8229031200ba114c31102ed059e1e5801f810a161400597ed089a007c0b381f7059251b4b174167805e007e00f80850b0a002c79893b12fda113422385270a4a0624b5689f530ca14dc11489b900f1007e042858500163cc49d897ed0b0e11342238167228e00fc00f85270a4a06241fb89f52d5a61941e7401f810a161c1964019810a111c696858500165fb4008801f00320f94645841f0bd217b44fa808508a64b1c2938404806b02142c383d70abe192470087c128361e8c3d087a50cfa1a144659483115a0d9c1ce8cbf07362fbc5ac8cd9006a5d8a1cec55f0c9238043d094830d06161ca368c351a52326216ed19d2afa139c76c930c85b300a45bf424f856a0a3a045c0e1011505de01d8029092900ee0178177049e58cc01d424f849e0e7416e82d900160d84798439d879600ba127c00b07120b24042802f002e0eecb31824f0b8217142dc86ab078e1a6c1ce962e849f00bc1e582df06c2002cbf6802f0776598caba81e70896093a1ddc02f07960e9642a828e871300bc0fbc029084d07361dd82c8826b0214223963e818b6304c024085878200a4042408b887201aa042c0850f22002c16483c1039a031429183a5010a022c50e87a9001626641b6879500f20dac0b489ab037e041c70d40c5810a0db406283890109032e0fb816c818b002cc1c83a5010a022c50e842b06c20dac09a820108720cfca6e8e19098a032c1f480c4826b10ac09a408b801618d46f6808b059110ae2398084839b021423983a5010a2dfcaf5800b1bda18e4035827f08561e541b683df016204240e68e78885710ac75e836d07bd0f061e08084895328ec6438a74894b1cc483292b70e6a4aaa1e0c47300d60f043a7836d1e86080625280b1192202ec100447386da03821e0c00b131d0efe2b2945e8313002c0c441f9a64607e48c541c5838a151c1df439f82be09fa1bbc37701da203a106c099242907965cd8077048d02de0a482a3016e1924ad9835f06da005c1e584a903ca161c37f8bb5297201e4225828b1aaa0e7c6ce8fab096a099410640b78c9256cc1af836d05460524143822f0592005c25881e5078212cc83680b72a6212bc145833f1aa902de1af864902920db416484b3021e0f2c00b80010f8a27bc71298871ee211cc1cf8fab016e136a259c0a105661f52258c2a306da19240f795890c1a12c2254c6492b660d7c1b6801707960a8c79483a91cce562425884b309523552259c36d18820cf419f833109f245f45bd8565170112c6ad9835f06da0b14254cbb517b9019e19f861d0a721e8c39d400f801e019a247c00f091d105600790c48187003c061412d801e04b2102c00f040901e60078078880f101c20a43ab801e0eaa108c00f04210c260078308865b003c19644a5801e138224cc00f0a1910e600784388747003c1d14493801e142a23ac00f22850026203800888e7003c25841b5801e06d2238c00f10b111460078752886b003c428442f801e1bb2214c00f2e6102e620380b8884f003c8a9441f880e414a20bc00f1e9d0ade00782b68813003c79543e5880e29ea1efc00f0ba50f660078a3487af003c73743d3801e26420ddc00f03750f36007954e8797003c78143c7880e24b21e1c4070ab50ede0078a3881b7003c06d43b5801e278a1d7c00f28dd0ea620388b283a7003c0e94399801e20721cac4070ed50e1620389308707101cb6c437d801e52b21bdc00f1cb50d5e00793d4811b003c04640df801e037a070c00f01c10b2600782c88697003c54e4349801e2a8a1a0c00f15bd0cce0078ad68657003c5734327801e2b62190c00f1521009e2038026862b003c5634313801e2b3a170c00f15750b6e0078a8e85a3003c56642cf801e2af2163c00f15e50b060078abe854f003c57a4299801e2a52144c00f15a109d60078aee84c7003c5624257801e2a6a126c00f154d091e0078afa847f003c54b423b801e2b02112c00f15d1087e0078b088403003c58041f5801e2b720f4c00f15c5073e0078ac88397003c56d419b801e2aaa0ccc00f153d064e0078a9282ff003c552417b801e2ad20bcc00f151905760078ab68267003c5754127801e2c3208fc00f161d04760078ab0821b003c55c410b801e2bb2080c00f1605038e0078ae0819f003c55040cd8a4a00ba062c37d21cd02d6b318a3d093e17142dc85cd1459025e32c816c81170ad4a6e4087944a05e40bd40018002022a041c2e329c901861bd942707b101764b482631301015e1c7802e80a7002c359403581ce07ecb09403380a600cc0398b970a2247bc1da803501f2015cbbe8d7c80af014c5cb80351836591c0394053972e00cc0298d7d067a33fc37b809680a72e5c03980531836053c2ba8219082e23249ac93f91a96015c1ae8cfe80af0cf45cb4053972e00d6039836d1afa0da41af8cff043e352a019cd7b172e) (q (ReplayFast.packedGroup 6 0xdbc186411781d6045a088c2b70fde065412a4109848a4b32079c05f055a005c1d040a58f5e43d41c192c68103437414a811100f348540354055852a3a2c040857d01da175c10994588017122c0a4800904fe00040058e4502da0db40d5400b80020524164800907921a6c02a836d01c201ac1ef97a700160b340368249233a0294016988080ab052416483c908ee1a6c079800104fe109c00480550e321d2400381ab021239e4263807880ab00040a48009034a01540d5c90b20d101560a48581000206d4b31800900aa002a0d2c1b5029200248f992931eae242c25781bb00fa00b419f853282db038403583df07020c32079c14901e6061cb3182c905660724016816881e7052407987192cf903ce186838b001235dc2959287251216049b1936503a6499202ac02d01e608cc5bf402d8292122c0d2816d2cc606ac9868009030e0ff41fb85232232567c159830d20d22dfc21b843300aa0c0c035802d13e603820d5d30d2cc600240c38723053a292c6bc88550da6248c73181f6834b00045bf805512fa14b4213416dacc606940b681ab030e01b403b877103ee07341b48e7483ef3b2410382b3059107368f88f5504ca0e3488441ab82da01b403b966305c600241868f57000235e41c683d120ee259a0b6c1a5261a0b2c1ae810b00da08641b4816d2dda02c20d2c1a506d604020d2c18706d6365c0d281ab1b0601b40778077085a03146cc84fd310d06aec388d99085a01b20d2cd970f82086c6b497f9129e33246c19553075a24ec036419f80261d3a012c025200e05b20b9d4af2d1a1e8c86040af88de11a2010c5050e1613740fd8020812715eca0d88c911da4d64463886511a61eec1b995a72b2e069ca2987572a1602bc3bf86bb02e60ddc04987d28313004c47c41618c7a0582049c0eb0125059e070806a817b038405e806a811b004c4b7816c8047059c1b5802309fa06241b0836d0012004c676832706122fd40d397af011a33e44b78cfc83130dac0a4836102ce00241b684fd002606240f4819b06661f0430f8215034e5aec2d2953b0396231c46687a112de2194479834d01c65f74149957a83130db427e821b03122fcc600807b2d1a187c46694af0fce23cc3d081132fba0a4c08d4189843613f404680bb031223343f3807b02250626009968d0b3e348c2af932682cf0dac011836d09fa315c1708015215208540a48361025e3154b4687c10c3e0f9c19781a71196231c46697f9074652bc1d68c5b105221943f388f30f4223041a681132fba08f413040e585fe09e485092a1096e4ae2046c0bb058d008e1b5814900f20db400480530abe008c20a8b2f05c20054210812e80a7004c5ec40238abe004c1b6814900f20d84291800912fa1d243838023011a02ec5fe8053162902361d5821080471e34164801300d637f41be844f071e0f3401183f680a713f41eb859f119622b400981a5011625bc5ff818918c1010e03b81ca807701941fb4013802600bc0cf841a802700ec20d86f706da05a43c986f50de2004c01d8135000205dc07295bd06c256ccb73804301c2248c256801d18b1010e22f83d9079a101a01dd0f500a61bd437881350f26249437b874d070a1c6410593bb27420234ad9803b02ce010c0d584a68087010c96f845b040a4f3c0e641ab97a204ac25c90b082cf0e145369607214e0044b92816708324b7cb17408d8dee00ec37a838506da00f490a808d0c8d067e37886f5002611b4164418996d2038c691814f030302ec3e081f882cf1c5c2098384826b052403c40918f7e0242042c511010904661b68bb4822b1ebc26240fb833e3db2066c001086903060049424814b182c1a3408f801228da042c21504dd01a6171881680af01a4acf402b8182126200cc523117d002e9bd827f07c64d0a004c0570056059c00c800905b2002cb1985ed011e0fda004c0570056059c00c80cd010a11341f8800908ca0292004c00b0bd65f84b7a844d03565fb42aa8497001102968f8928d04d23d5202bc02b02ce06244a3402b8712033402b816700163cc400c802b030e0604104817701f619ec05296830ce6073401740a5865217a4052803f2d4d03ee0b3800b1e6200640158187030203340bb866101f617a42f696a681f70824101800b2d062e8c339402b819a0cb41c4801901f6059c0058f31019a05dc08a930126a213dcb0d87a9005e58cc1f68119005604d42ac8374822b00bc00c80fb09da0e240b3800b1e6203340bb80852c660fb4164838f0796128484a8545022a2dd415e8310822b002c5bb40fb82ce002c1c48019019a05dc7ef84f51cfe586c01796332c3e2dd2066c36902ed00660bb80190016059c50085ed2dea5fb43398639019a0b2423b8f2e819b0064066938b0a6d033600c96330199008625181148033059c0058f3102ce0064005849b0042149c1b480790b2207dc2d680fa83ef062478b40fb83ee059c010800b00320da42328591010a198451382fb07de11d4ab6402183ee008424583f280430b5c0fb8019093603ec0b3801900160da42c8802106eb01cc3a78465094a30f46dd821f1f5e328216bc167003217a437d83690b22119400597ed310e00bc9dd8bd083ef006424d81f705ae00bc0b3818885af149416b8d7703ee42ec1f042d782ce0064005836900f2164416b42c78352159c5e342298ace) (ReplayFast.packedGroup 6 0x155c49b845c813b01fc1b6821b29a253544da832f2e1e1f843f484fd112a23dc69283ff28ee4e84755824080ff0d7c1b6827904aa081403f80898ae601ca03fc7bb01de1d5c10d85a32316520c149811b00ee084a02cc21b00b201fc1b6808904f209540d282050eae06bc07787bb2b26159498988c723160a4caa34089811234541df8d1081131a0c04e88f7011238b4693409d8f82086c4678c410b45022607786830f82086c43688f71c5a55fc3568a17143233dc329864d06e606bc3af8ae52672236c14986bf0bf20cbc05788130b661cac26983170e2101fe10d805900120dc415b8bf917fe2fcc3e086830ebe0dcc03f88f711b63aac38382410e3a014a03fc0ef0fd2535c58a405986be0d8415b8bff177e301202ac01d000100f601f8f2c80733cb401f8000806f51b40ca4029875a0d6a013c30b0365005e00b80008007005c013910b002e00fc4ec8027002e007424581fd0e7a002478d803f07a209fc80e910d220e3854887803928165d7c35086a3032e1de43b986b7000650844a84027807e00742558027007e00741329286804f005c0138029053a3eea014c027002e00fc115800907a200a41329073214a534c1488fbb0f7a410a014c01d006e00fa013c03f0052009a01bc265050100a626182652529009e01f801d0012005c1e8848b032e08ac3a78241062201fc02a802904ca009a014c1970456090400181c70051009e01b807f20fe4924923803d04e2215c148923322f6050404e802680ab065c01b822b0e9e090403f823129a6208c3f988b70322056c2908123099e099418d9232807f00fc02a8017001235e413d403f80aa0f440548089007e005c004806f061a3b8c43a92e920ba037417b805901f5037618694d31aaa03cc13d405985c6021c02c8fcd032a0a840f391731aaa09f202cc3450796596202ac3d10012005c02a8183061a02240548ee310fe209401f887911ce21d497485e707163f2cbab931d09260b8c17581e722e101560548073061a0e2c0048055024a3a4c02c97d680ab022412d806f061a02241e880a91dc621fc3ef887525d20e2c00b801d10ce0fcc02f985522da01546b7806a8113005c86e403f807e089c04440ab8c3a23d2054c30d003a47bc0b684bf097202a409092088153007407e816c814b07dc19b8244808305fc19b8132802f223405585f3003a076c397801701c212a4228814d02da1ccc14040178e5e00740558195008208dc2db938f001217cc1c6814d0db6005c1e5838f06ba0a2c0878103038a02940548c6481af073405d8126815702ac00e85f30e5e0e340a6816d0502097c81640ab803a1d3c650938f0e5e00a610f8c3d06c60dac6dd401d81ae00a400e842507de0fc405580dd111a169c2dc80f108b2117c1c683cb1e3e149c37389b9099e0e4424840f181ba01041ea40dd81ba219a055c0290156048422f40dd9af206541f7955301ae007400b83f10052275422f845907de1b9c26840d7805200741f783f10a46005c0ca955301ae219c02f8d7910aa27547e940d7826a0f2c446938f071a5ab41b48a7d029a26e205ac2a103290076014814300d60fc400e836d016a248c029836b01460dac100833f087102d6035812106da1e4c1b5938f1d3e10e200ec3cb002e00a40a1806b07e209fc1f781952aa602d418480d7026a03741d4836903720a8c397860d1fe6007206ec06d029a39d4058814f2109035e03580d700da0f2c00b83a9037203748f991f523e20bec193842d058d03761b48896816b0fbc0a183f10169035e100806d01620bfc1a1802b23e902d609081952aa6005c014806b04fe16547648369021e1cbc00e8c0301ba03c42388f8f0f7a54dc06b80b51d8500760ca83cb0052219c12782b310aa00740df8c5909e2317206ec42501ba300cc23837d034503762128f8f269e027498c4081825e2d0c30e821b02e500e61a485d901ba132c221887b11fa21dc3e3834d052a00e40978e9f0806020407891f103da01aa14ac0dd03b6132c03940dd8692037482e825f071a40ba06ec0dd21124074097829500d600f4844943f203a0dbc1e2903f06ce0e2c1db845510223eea1b7c2e3110e04bc211869486cf0ebc34a812e81bb42241c584252e76147c21980dd03da42121a6c2f5265a1ccc2d5434980e64a542659086868f554c0ca432f865e0812165c3670cae0b2a197c32b2b823452123c24d0cae0af20f2c1530cae00ca04bc09700e5054e0f28b9b0066091c10d8e572d1a031446581fb0ff606746ba814f02a6307c1b48d02829306d40a98072806b052401a4033829200ca196c149091d01ce0a4807281f3052407c4329829214ba193c149095d0c260a4854e825f0524097402b829200aa181c14914f10a1e0a4828685ff052437740cd8292033217dc149085d0b660a48d7285af052480c42b982920ae2165c14922390b260a48dbc858f05246c842bd82920d2215bc149180109e60a48cf284df05245c4426182922d5212ac1491a2509260a48bac848b05245e441e9829207a20bdc14902f5084e0a48b6a842305245de420b82922df2104c149164d049e0a48126823f052408f4205829234aa101c149186107e60a48bc283ef05246a141d3829231120e6c149188506ee0a48d08836b05245e541ab8292356a0d2c1491a4506560a482c882bf09fc88c815e82db)))) (q (q (ReplayFast.packedGroup 6 0x1b8c002808b012211f43938065093e02740f940af83e6066204ec2e305ce0db415f409181160014032850f0e4e149c0a282e306da1bfc0d8408b800a024c37183d716460cfc43740058126143c3718727012200140bc8209300a232c4638909112a022c58b8723030e55c498083ad0a5a11a4bb68b1e800b0db40024091800a0db400280930a1e1b8c171817904126014465890901162c5c1b091ae80cf187439f400581261b8c03380af1192233447688f3000a2cac104856900290016048800505c60d7c9ae40058dc6143c03380af1196242439382e30dfe019400282e70f3e1cfc30e814881231c9c17186ff00ca0514049850f0dc6024404e83350c4e243446780af049a05e40ab835f053102be287821b300a118c0da409d8326082c5c0857328be2cc2048d571260214b400e83eb02bd0196057806500cf093404e86e30a1e1efc15e859d1192233447688f30ad20b6a032c6e30a1e027410d892b119624240458067041602bc45384cd08fa0b8c39386ff211605a4048930100ca55c2048c0670436027437180910421019e04e80b1043624ac46588cd11e6242403340b18dc6143c04e821b1256232c45384cd08fa242404588c7112a1c9c0578b8101622f04048c33f012102c69808723030e55c4296976d05dd027637180af0a1e15cc126809d036902be049850f0dc60db4104809d02f1024e37182e30e4e071c0aa857502d2422c17186ff02aa071c0b487932109022e19a86268087010c0a386ae8087506c46493590436024c0a593f8806300c40218c5c8063010c05c808b05c2506c46488ed015e00543e0836d06be319c62a8757104e569c32580430172022c170941b119a1f9c46587fb043602c40578b2f082a1444a6b8113023607ec7f68031033902e62b980af008600541b68c66816302bc02180b1017215cc0218c668173010c170808b0f82086ca5d40b186da0052057c04305c2022c2ba841508422cba038c071022d023631487550eb24c82045c043025d01fe23f84d680b30dfc02c840b1d624bac3e88875102a121c1cb4079843a088414d4059891a21d41cb84850906508a021c043038e0164135807906560dc4694855f1392159c693946516da34541ff848080f301643e08043038e00241b0807f011601e419981a7015e072c20680a71d5204e44b78585011a3bdc0de8365038a02b4b598340815f0d8403c833300b2010c0e3840908d5023600480a70482143c1a040798116010c02c8d290af200242ba808d04821d942af87970daa01e427e809d8c3a600203cc08b008601646948579001215d40468241017601fc0e3802f00de0fe404e81c100f102767548dc4811701fc1b080590f82010c04e833301c6069c3af88d51286231c1ff8865293611dc144407f80b2010c03f808b0d06027407185672c92187412080a98046067a04ecd290aea3462045c1f50452344203fc04300fe02ec045407f80fe022e0fa800900860164341889f0396029c120861d29c20d0203fc059008634a42ba807f119a1f9ca6a8d0e80ff010c02c8d290af200242ba808d042a601427e802f1a1e01bc1fa824080b3010c10a81c703d20cb402c825506c601fca6a40598086071c19681e9042a0164017806f06c6044c03fc2050fc60d849ac827928a615d403940598086071c19684fd00fe00dc0d281a910fa1d7402c407f8086071c19681e903760d8cbd78205034e0d8413c4059840a008c120404380b2010c0f482b706da0d7c10282790eae11140dd819528da010c15b836d040a06940f4835f04f21d5c22281bb0f7601fc02c8009035e02740ca40438086022c0cd836d0655022e021808b06da1f0402c8195015251b468680bf16de286c96d40a980fe010c045836d06be33dc0ca87c100b2002469381af0ebe02746868563017e4b6c5b7409d820e1a6c05480d101b208cc23c82ab10cd022e0218059180a0d845f9809d17fe16ec5f3808b04661a6c1068b7e811701fc04e8043180a0d845f98bff0b762f9c045875f035e1f0402c8009015311dc18683ff0822103c1c584ef0abe507a04ec043180a022c3b28059001210344b78585014e15541b28454808701fc02c87710cae4c4c04e945f0abe010c5ff837128ca2722021c35f013a547c02180f719e1010e1af809d2a3e33c404e945f0abe1dc4021802f0546060c0f795891881010e03f809d00b21a6c054810728be15dc32b877109fa5a3446588c9119a1fec41c87e711e63d4c02180ad0226099c14f40438abe31040dc80b9040e07bc0368171028a010c0ce40a98eae195c004812d0002109c27e968d054a031446388cd02361b5443287e711e609cc14681131ea602b416b81d112fa27fa04ec07f0cae066c1af83330eae29141a0407f8432086c190405980b207a40fa819b0d060db41af832b06661d5c31185730681016610d805900fe0adc5fc87c10d0603bc2c580b1013a157c2c286a51809027615b868304361f04077858b0162002404e80a7180a0dc432b818516d9029e009896e813b0adc120868d0482143c5fd407f86da01fc04e8d152a3e343a04ec07f0f820d7c1b6821b00121a0c077858b013a02b40538d0d050e33bc71697811d361d5c47984fd0f4e3714383874c814f03bc3e081b906da00242c381ef01520ffc053830f0cae2dbc4fc815306aa14743e282408153) (q (ReplayFast.packedGroup 6 0x1a2028cd79005d012e0048454808f002c0ca87bd11d600cc15a82b3008a0454107813d049e1fd418f859703c2092c3d9842906b20e5400485f4808b0c4444380308017005c017933d0b6a4f340ca84890466011c9c58007001601140f180da808b0acc15a820705da015c0c3897d2bf5002e22a836901c1001e005806d000d003615982fd027a093a003c00b032a0ad400b802f000e53944ff92dd12fa00441478f66800f002c1b4800700124e2c22f835d001a1fbc2a58250801b002c1b582fd06d2005c017800700124e2c22f8195056a16440608549021229647e986e6801700240058d79001a204418e400d801a2044874400d84d22044818400b9022300a003c007004a002c6ef80070012204402a8de4800f001c0ca82b3056a002c0048811080200bc3d6805f308e0fec6aa8d9d0e6e0994006809b04021e4c7cd8f9727a2025a006c35f06d2031c0188ffd016e021a003c007005e017c70b4007801a002c0098195056a00244088007004a35541628e7506d200c419e805a804b038400fc36900a100366ef800b808a01740ca82b3056a4e2c00b800b001a4b7411b85b50b6e37741b5835d05fa009400f8e2b040e0bb419282a8804b04ec09f8873040e0c94176401f801226ac2288073004a058430f801e801b00340ca82b505aa01140ca82b500164e2c00b802f0096004402e85270a5a0b4c044836b05fa1654986816113560e42044c9ff02de361a02ec09f008e037a005c045002e00bc0ca836913fe361c4be800b02de149a022c05d013e037c02280e106d23a7c018405d90220224004805d1aaa36743998195056a0acc098809106d20dac04d897d2806026204dc00904020c9c6f8409980124eec6f240919aaa00c41478258811302240018000811300244088de480db034c061406987ee07942ee405b809e01b2028c05104660db447580330dfe04d437f803100b64d740b2917d00d1016e0f6848b00b50146475803104663a7a019c03306be16b2019c03306ba08ca019c35d06c202640bb808906be024c04886d500620f6424580ad29ba1ef40ca824f056a021c3b687ad0066014430592cd05ba3bba019c1e5190a31fc11d803302a2005204cc08906be024c1ae83610062038404c819528da11dc2248a272aee2c94117833d21b90266044835f01260d741e683d9091653740ca824f02120fda049c01d058502461af835d006206541ec8887049e5372044c089036e026c90a802e81130bcc0174079825e10b4657406586ba00c2002c005036a04bc032820906c60062032c005036a0da401880650eae0d7c137406580e600140da87bb0032086c03287f902ea2472032c005011206d2002c073000a15d41b68208800b013c036812f0032086c0398065048a24ac00288c900624d6403c8369041101e600c821b0176514c1b0826e80cb006410d800900e6004c05381f906da0d841b5820904de00c40b480f90606487c174908a809f0064212804f025e02fc03281b506da059a032c019009e086c09780bf050a15dc32d80d5119203b4077889304c2216c124405986d200c2027c019009e02fc10d8091168a24e43d08296809f0654049801900f20194049804f00321964a68836d1761013e049865900ca006410d842500b202641de92f107fe0db40278019015e0274a0d40af9192224c21e809d8ae22eea04cc69b001201ac1e9818b0132037c02385dc80b3024c02c809d01222f0204ec01900f315dca2f40598126196400c842500f2016445588af1152224c3f388c702266014037847709fa0ff41ff838b087501e634d806b2aa60f4c0c5809901be467402394dc80b30064049806507a201642bb857106da2eea02cc65929a2086c3e0941b07b6284c8c58e01119207ec07480eb00ea1e8c340867f1072224c03c843f087a176402c83ff03be137a049c019043610944ac8091168a058c32a82850976232c4648b2d115a224c21f843d07fe024c1e8809d08c24bc41d683bd167a035420e893903f603a407585e30f461a0433f84df124e01d402c409d8032086c0488b45050a233447986550f8255fc59c4093884a02440b18b450caa006410d82851192224c21e83ff087e231c44a84bb165a002459a806b08ee0f4c0c58b39269a11a41ee860481230db4032c019084a02f200cc2db06960af43e0801902f2019406788d511924d64135824d0ace08540d4938501170dac0184067b0060652032c06706d60192033c01902f20b6c15e826b04990196032824d0eca00c400482db003205e415e834b076a05a4049817f031201b4070957280cb0b6c00c817904d60af200cc08b012201941b6824d00120da401882bd05b6091c0ca8067119208bc1a586e50ae602742c3806d2d9e154427f86830332006412b409da572448cc4a81191bf1019e476836d049a0da4018835f05321d5c3fc834a80cb0274032877100cd0196067836900620194372834a80cb15943aa809101160af43e0877b1cfa247448d81f1119e21c4479859d1a0213f423e80af0332135403240af89fe0d2a048c369012200c2045c08b013b0db4126409182fe00141a5408b811623dc46782bd0f820dec2ce85730695022e3b8823f057a0b6c12397dc80cf091c16d4065aafe095a002c6e30e4e143c03280050116024423e849f013a02bc0588211300a232c48480668163) (ReplayFast.packedGroup 6 0x5e007801d16fd003e09780030732000401c833d006a2cd2001c003001a006c017803f002e001c004853b04f6003c01086570116007a010c2c92cc6012a00fc2232cc60e1a007c0a90f8a0b2a001c08b004200bc21380230066000c16880190a3a003a001c017025e007c5a1861d0005007e0978065085a272c4e78c77003e016400a4023805e109c3e2803c8043022c27e8041004600ac010823b001f04bc168861d0f820064026800f06861a34131805100a600b41a38029039d00860158017025e13f4c0288cd11e6086c0198027006e01145a18959008e187474a8539068e019cc00864b06521a041d6830d0dae01840104045825e13f4c0288cd0fce1f0403b94d7085a3cb439480e70092325c028802d0a4d00de1cc8c83166a0d0c796402380460c4c27e8059002a3b9446493590af6085400c8135029e4fe403282c08047010400b80b509fa016400a8215008a04bcc0288c710ca1f0402d804f12ba25645a2857b00aa148c09a8b3d00462cfc01b8b390d0654a4468949f00ca2cca02ac12f073203d459a4045825e601446687e711961fec02c8015008a053c09a404180aa2dfa01ec01712aa00f201ac0410c3e015a018c2e3006900b6016803080bf0b8c06640038006442a02ec00304d9015e0018ef880a7041c0ca40518d36065201ed1070007000c1168b7e8007122c001800100aa105a001c03d0002015400483d1030601bc01c805100060994171822d0602014c0038db303fe090c0d0839280a7522ca698ff10982593a028c06f0072099401e82e30012060c116812b248e3f743de917b016a240201ec2a300620f2c0378051007a00e413282e504560d7c7949054807b00c403782f100790146018822f2dba00c41e5806f045a00e413282e51f760e9482a403d807a0002021c00d003600bc05d81c7071e01aa016c3bd008600b2026c21b04320062025c0a506860ce41054047825e2d0c3468b38808b01dca2494d6807701dc040403582d20db4022801b006a132437f801d1ba642dc10b403582d257cc0b58045003a00d438c83b3009a00ea01ad413008a006c00e8dd302d20d7ca91836d2be600c401a89f50506018c739854c808b57cc0b493ad06da0d7c292894726e20c1c9868035b12a094ca6e402b87a200ac3108001008200d2021c47b2159010603d807d003100d677e8f62805700ac1e88efc805706541e8800d025e0f440068035001a0b443e0802b129e0eb4aa98c96806b086c1684033968a01e41894023919a1f9c03888f3118e22e42b5853d00fe10c43ac86310c2e184430f8023077100ae03d83e6804f185c32886a8804711fc2b0941b119a1f9c03888f3118e22e444a87c1272e535413b80b32afe01d404a808d0ad614fc0d680c8803f069c3dc857b100a010a00dc02b0a4e008c019802b003e0024003801d026a0d841ae801b004e0d3c18287d6804f008c1b0835d003e00ac019813500361d14004800708ae0ec43b6859108ca5394162401b82d200c4020888704721d244fa96ad0e26006c2c881c3011e00d200dc9ab02fa28f46e58027055e006a020c1690012127c1a88353006a26ac11c80e4806b16542c8855d08820e7a011c02b003e002400e80350082014409a802306d6014c0b48047009608e44be96ad11360112025c36b02d204d4004804b093e221c53283a7004e029c2a18fc50145012e1b58edd045641c4532897d2b72009a023c1690012001c24580e107b2029c24e825c808300d401580130a4d00d6015801f09fa149c1eb8135032a012c02396a10ae61eec464935911da015c002803502f6080c020872880af195c2338a0704ea3ebc607404780ae1f04023810d1656075461a405783a6047c0d5857501765e6a023c7c10aea4f8c694804711920a9c0a78dd6806b075c0a793f90069014601585268083001403b817a805713f400f8523008200ac03383d700a207341018a6302f501460288c33085a0472028d68d119a1f9c34681d902b900ae002802b1652600c1eb868d163d0106020804705f10106291801f09fa0144020805700e610b418c822480af0d0c30740418082029403980d701090146003966280831f040208d3f06ae3e7cb4d40418f82053c2ba93e311961fec0c08041107604ca023c575008d00ae589820928fa006200fc00d06d20d7c0158a6505620634018836d00a2190c15d802b000e065402880ff1ee216dc2df836906be299405082b1031a4e9c018801f001207ac0ee81c90262553448b845b078613ac09b8119019501461af836900562994145816b031a00c4003888717ba4e44291874531620ec2015c36900620d7c00f805100ae377411a92dd0b72004416f80270055015e006801d003e00246f240278012009c84582e91ee640ec149905680a30da4003800d003a2832025c007300d011e0028d29003100ae0048dcc804f0bd46834025802e09ea006c00d002e001c166400d800e0004a6e400b8e9e43d401340078016001c004800d06f2002c3de800918050036012985500190096012800d8012002c0038c0300d6005c9c58ddf1bba0c8c0ca802f269e13f40068d0b00620dac1b4835d0a2a02ec01581010ce2042a012c2ad031e29fc09482b9022213ca005c051004a011c004803300a2122c0058007009605643c983d9079a024c7948195056a0acc23b8a0b0212))) (q (ReplayFast.packedGroup 3 0x4097800300160c4c1b6801500220b4419f861d13160c52005c4fd000204bc001800b00560b4411d833f0c3a1b7c00e873f121e20b402e823d29ba020c0554001801e005c000400f8002003c0018011005e067cc43803f066231c2000c00f0006017c0018427073200040188039067a42ac5a287190026561419d400f801e002c00bc003002e00bc082803e802f13f40018105007600e2007c00b0ee204bc001851300560b645f298011905002e007877100160046001800f002e1f144d78031026a378c6f38083002216e44be90ab1411005e001800f0732020c01c897d2155003e0078003002e621c01790ab007d) (q (ReplayFast.packedGroup 2 0x2c00d8003005e00fc198833d00122f341b68b2880130014000800b0036621c0cf8b80800f00fc0174005800e0004005801b00060014017833d007d001e00086570016006c0048007004a00ba005c00d00030004001800b005e003c01582d10476004619f803e801f00bc0018427007e621c19882ce8017) (ReplayFast.packedGroup 1 0x4005801b000e0014001833d00310016000800b0036000c0028011005d00160008043000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34650 : (runProg 6 (evenMask 217) (s34650,get4 s34650 0) p34650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h48 h76 h84 h86 h88 h94 h96 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34650 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3449,(R Z7028 u116 116),(R u1 Z4 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z4366,(R (R Z7679 u92 92) u116 116),(R (R u15 Z741 15) u47 47)⟩,⟨Z1873,Z5112,Z1873,Z1873⟩,⟨(R u49 Z2610 49),Z6156,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z180,Z3642,(R (R Z7152 u40 40) u104 104),Z180⟩,⟨Z1048,Z4700,(R (R Z7821 u40 40) u104 104),Z1048⟩,⟨Z2087,(R Z5379 u86 86),Z2087,Z2087⟩,⟨(R u63 Z2811 63),Z6584,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3854,(R (R Z7265 u40 40) u104 104),(R u79 Z341 79)⟩,⟨(R u94 Z1321 94),Z4874,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2246,Z5549,Z2246,Z2246⟩,⟨(R Z3015 u106 106),(R Z6767 u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4120 u76 76),(R Z7458 u116 116),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4990 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2367,(R Z5789 u106 106),Z2367,Z2367⟩,⟨(R Z3201 u30 30),(R Z6898 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z7048,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4436,Z7746,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1922,Z5157,Z1922,Z1922⟩,⟨(R u20 Z2667 20),Z6232,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3703,Z7168,(R u65 Z232 65)⟩,⟨Z1129,(R Z4746 u76 76),Z7838,Z1129⟩,⟨(R Z2134 u106 106),(R (R Z5401 u86 86) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2860,Z6656,Z2860,Z2860⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3880,(R Z7287 u116 116),(R (R Z401 u80 80) u104 104)⟩,⟨Z1382,(R (R Z4914 u76 76) u106 106),Z1382,Z1382⟩,⟨Z2266,Z5576,Z2266,Z2266⟩,⟨(R u127 Z3062 127),(R (R Z6811 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z590,(R Z4163 u106 106),(R Z7568 u92 92),Z590⟩,⟨Z1757,(R Z5023 u76 76),Z1757,Z1757⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5821 u106 106),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3238 63),(R Z6920 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,Z7077,(R u65 Z64 65)⟩,⟨(R u20 Z923 20),Z4560,(R Z7763 u116 116),(R u20 Z923 20)⟩,⟨Z1955,Z5186,Z1955,Z1955⟩,⟨(R u113 Z2743 113),Z6328,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z267,Z3741,Z7196,Z267⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4789 u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2151,(R Z5466 u106 106),Z2151,Z2151⟩,⟨(R u49 Z2932 49),Z6722,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4000,Z7356,(R u65 Z452 65)⟩,⟨Z1410,(R (R Z4949 u76 76) u86 86),Z1410,Z1410⟩,⟨(R Z2319 u47 47),(R Z5637 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3096,(R Z6845 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4287 u86 86) u106 106),(R (R Z7617 u40 40) u104 104),(R u79 Z659 79)⟩,⟨Z1798,(R Z5046 u76 76),Z1798,Z1798⟩,⟨(R u113 Z2531 113),Z5868,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6970,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z7113 u92 92),(R u65 Z118 65)⟩,⟨(R u20 Z980 20),(R Z4624 u106 106),(R Z7795 u116 116),(R u20 Z980 20)⟩,⟨Z1977,(R Z5335 u86 86),Z1977,Z1977⟩,⟨Z2778,(R Z6472 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R Z297 u86 86),Z3793,(R Z7234 u92 92),(R Z297 u86 86)⟩,⟨Z1287,Z4821,Z1287,Z1287⟩,⟨Z2217,Z5512,Z2217,Z2217⟩,⟨Z2979,(R Z6745 u116 116),Z2979,Z2979⟩⟩,⟨⟨Z491,(R Z4062 u76 76),Z7397,Z491⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z4970 u76 76),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u48 Z2349 48),Z5755,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3151 127),Z6874,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4332,(R Z7651 u92 92),(R u94 Z705 94)⟩,⟨Z1833,(R Z5085 u86 86),Z1833,Z1833⟩,⟨(R u49 Z2548 49),Z6012,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R (R Z7002 u40 40) u104 104),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3455,Z7032,(R u1 Z15 1)⟩,⟨(R u79 Z751 79),Z4392,(R Z7684 u92 92),(R u79 Z751 79)⟩,⟨Z1896,(R Z5120 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2635 113),Z6176,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3651,(R (R Z7156 u40 40) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1072 u86 86),Z4728,(R (R Z7825 u40 40) u104 104),(R Z1072 u86 86)⟩,⟨Z2095,(R (R Z5383 u86 86) u106 106),Z2095,Z2095⟩,⟨(R u63 Z2826 63),Z6608,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3860,(R (R Z7274 u40 40) u104 104),Z349⟩,⟨(R u94 Z1331 94),(R Z4887 u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2251,Z5556,Z2251,Z2251⟩,⟨(R u63 Z3023 63),Z6774,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4130,(R (R (R Z7471 u40 40) u104 104) u116 116),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4999 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2384,(R Z5799 u106 106),Z2384,Z2384⟩,⟨(R u94 Z3210 94),Z6904,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨Z35,Z3510,Z7052,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4452,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,Z5162,Z1930,Z1930⟩,⟨(R u49 Z2705 49),Z6260,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,Z7173,(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R Z4752 u86 86),Z7842,(R Z1153 u24 24)⟩,⟨Z2139,(R Z5411 u86 86),Z2139,Z2139⟩,⟨(R (R Z2882 u24 24) u40 40),Z6676,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z420 1),Z3885,(R Z7291 u116 116),(R u1 Z420 1)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z4919 u76 76),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5584,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3073,Z6817,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z622 15),Z4172,(R (R Z7575 u92 92) u116 116),(R u15 Z622 15)⟩,⟨(R Z1762 u106 106),(R Z5028 u76 76),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2511 49),(R Z5838 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R Z6934 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,(R Z7095 u92 92),(R u65 Z68 65)⟩,⟨Z960,Z4584,(R Z7767 u116 116),Z960⟩,⟨Z1959,(R Z5313 u86 86),Z1959,Z1959⟩,⟨Z2753,(R Z6404 u92 92),Z2753,Z2753⟩⟩,⟨⟨Z272,Z3759,Z7201,Z272⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4793 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2155,Z5480,Z2155,Z2155⟩,⟨(R u113 Z2947 113),Z6727,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z462,Z4020,(R Z7367 u116 116),Z462⟩,⟨(R Z1469 u30 30),(R Z4953 u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2329,(R Z5665 u106 106),Z2329,Z2329⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6851,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z676,(R Z4304 u86 86),Z7629,Z676⟩,⟨Z1813,(R Z5054 u76 76),Z1813,Z1813⟩,⟨(R u113 Z2536 113),Z5946,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,(R Z6977 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3593,(R Z7117 u92 92),(R u65 Z129 65)⟩,⟨(R u20 Z990 20),Z4644,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u20 Z990 20)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5343 u86 86),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2790,(R Z6492 u92 92),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z302 15),Z3814,Z7248,(R u15 Z302 15)⟩,⟨Z1292,(R Z4831 u106 106),Z1292,Z1292⟩,⟨Z2224,Z5518,Z2224,Z2224⟩,⟨Z2988,Z6751,Z2988,Z2988⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4076 u76 76),Z7422,(R (R Z508 u76 76) u106 106)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R Z4974 u76 76),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨Z2354,Z5760,Z2354,Z2354⟩,⟨(R u127 Z3162 127),(R Z6881 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z715,(R Z4341 u106 106),(R (R Z7664 u92 92) u116 116),Z715⟩,⟨(R Z1844 u40 40),Z5093,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2572 113),Z6036,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R (R Z7009 u40 40) u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z7036,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z4412,Z7733,(R u15 Z759 15)⟩,⟨Z1901,(R Z5131 u106 106),Z1901,Z1901⟩,⟨(R u20 Z2654 20),Z6200,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3670,(R Z7160 u116 116),(R u1 Z195 1)⟩,⟨Z1083,(R Z4737 u76 76),(R (R Z7829 u40 40) u104 104),Z1083⟩,⟨Z2107,(R Z5388 u86 86),Z2107,Z2107⟩,⟨(R u127 Z2841 127),Z6628,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3866,Z7279,(R Z375 u40 40)⟩,⟨(R Z1338 u92 92),(R (R Z4905 u76 76) u86 86),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u48 Z2255 48),Z5561,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3042,Z6783,Z3042,Z3042⟩⟩,⟨⟨Z577,Z4144,(R Z7480 u116 116),Z577⟩,⟨Z1733,(R Z5013 u76 76),Z1733,Z1733⟩,⟨(R (R Z2397 u106 106) u112 112),Z5808,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u94 Z3221 94),(R (R Z6910 u40 40) u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,Z7062,(R u1 Z40 1)⟩,⟨Z889,Z4480,Z7755,Z889⟩,⟨Z1934,Z5169,Z1934,Z1934⟩,⟨(R u49 Z2717 49),Z6276,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z250,Z3722,Z7183,Z250⟩,⟨(R u88 Z1159 88),Z4760,(R Z7847 u116 116),(R u88 Z1159 88)⟩,⟨Z2143,Z5418,Z2143,Z2143⟩,⟨(R u88 Z2889 88),Z6712,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3954,Z7331,(R u65 Z434 65)⟩,⟨(R u20 Z1396 20),(R (R Z4939 u76 76) u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2300,(R Z5591 u106 106),Z2300,Z2300⟩,⟨Z3085,(R Z6825 u92 92),Z3085,Z3085⟩⟩,⟨⟨Z643,(R Z4254 u86 86),Z7596,Z643⟩,⟨Z1782,(R Z5035 u76 76),Z1782,Z1782⟩,⟨(R u49 Z2518 49),(R Z5844 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),Z6941,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z87,Z3560,Z7101,Z87⟩,⟨(R Z966 u84 84),Z4600,(R (R Z7778 u40 40) u104 104),(R Z966 u84 84)⟩,⟨Z1969,(R Z5325 u86 86),Z1969,Z1969⟩,⟨Z2764,Z6428,Z2764,Z2764⟩⟩,⟨⟨Z282,Z3763,Z7222,Z282⟩,⟨Z1260,Z4799,Z1260,Z1260⟩,⟨Z2191,(R Z5489 u106 106),Z2191,Z2191⟩,⟨(R u113 Z2956 113),Z6731,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z473,Z4040,(R (R Z7382 u40 40) u104 104),Z473⟩,⟨(R u94 Z1479 94),(R (R Z4959 u76 76) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2340,(R Z5688 u106 106),Z2340,Z2340⟩,⟨Z3124,(R Z6860 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z693,(R Z4308 u86 86),(R Z7643 u92 92),Z693⟩,⟨Z1818,(R Z5074 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2540 113),Z5972,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z6992,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3613,Z7133,(R u20 Z147 20)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4656 u106 106),Z7811,(R (R u20 Z995 20) u24 24)⟩,⟨Z2022,(R Z5351 u86 86),Z2022,Z2022⟩,⟨Z2800,Z6548,Z2800,Z2800⟩⟩,⟨⟨(R u15 Z315 15),Z3827,Z7253,(R u15 Z315 15)⟩,⟨Z1302,(R Z4842 u106 106),Z1302,Z1302⟩,⟨Z2231,(R Z5525 u106 106),Z2231,Z2231⟩,⟨Z2992,Z6756,Z2992,Z2992⟩⟩,⟨⟨Z512,(R Z4092 u76 76),(R (R Z7431 u92 92) u116 116),Z512⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z4981 u76 76),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u48 Z2359 48),(R Z5771 u106 106),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3177,Z6886,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z726 15),Z4346,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u15 Z726 15)⟩,⟨Z1859,Z5102,Z1859,Z1859⟩,⟨(R u113 Z2576 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3417,(R (R Z7017 u40 40) u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7041 u92 92),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4419,Z7739,(R u48 (R u15 Z765 15) 48)⟩,⟨Z1911,(R Z5150 u106 106),Z1911,Z1911⟩,⟨(R u20 Z2662 20),Z6212,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R Z7164 u116 116),(R u65 Z221 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4742 u76 76),Z7833,(R (R Z1098 u24 24) u30 30)⟩,⟨Z2125,(R Z5396 u86 86),Z2125,Z2125⟩,⟨(R u127 Z2850 127),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3876,Z7283,(R (R Z379 u24 24) u40 40)⟩,⟨Z1363,(R Z4909 u76 76),Z1363,Z1363⟩,⟨(R u48 Z2259 48),(R Z5567 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3051 127),(R Z6790 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z585,Z4156,Z7485,Z585⟩,⟨Z1737,(R Z5019 u76 76),Z1737,Z1737⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5816,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),(R Z6914 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,Z7067,(R u1 Z44 1)⟩,⟨(R Z914 u84 84),Z4496,Z7759,(R Z914 u84 84)⟩,⟨Z1944,(R Z5173 u106 106),Z1944,Z1944⟩,⟨(R u113 Z2732 113),(R Z6304 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z260,Z3733,(R Z7190 u92 92),Z260⟩,⟨Z1168,Z4767,Z7851,Z1168⟩,⟨Z2147,(R Z5436 u106 106),Z2147,Z2147⟩,⟨(R u49 Z2920 49),Z6716,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3988 u86 86),(R Z7339 u92 92),(R u65 Z446 65)⟩,⟨(R u20 Z1403 20),(R (R Z4944 u76 76) u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2312,(R Z5632 u106 106),Z2312,Z2312⟩,⟨Z3092,Z6839,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z648 79),(R Z4276 u86 86),(R (R Z7612 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1788,(R (R Z5040 u76 76) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2527 113),(R Z5851 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z6959 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7106,(R u1 Z104 1)⟩,⟨(R u20 Z973 20),Z4612,Z7787,(R u20 Z973 20)⟩,⟨(R Z1973 u104 104),(R Z5331 u86 86),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2769,(R Z6456 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z291,Z3769,Z7226,Z291⟩,⟨Z1282,Z4816,Z1282,Z1282⟩,⟨(R Z2211 u47 47),Z5498,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2968,Z6738,Z2968,Z2968⟩⟩,⟨⟨Z482,(R (R Z4057 u76 76) u86 86),(R Z7392 u116 116),Z482⟩,⟨Z1492,(R Z4965 u76 76),Z1492,Z1492⟩,⟨Z2344,Z5705,Z2344,Z2344⟩,⟨(R u63 Z3136 63),(R (R Z6867 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4318,(R Z7647 u92 92),(R Z697 u30 30)⟩,⟨Z1826,(R Z5080 u86 86),Z1826,Z1826⟩,⟨(R u49 Z2544 49),Z5996,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,Z6996,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3635,(R (R Z7138 u40 40) u104 104),Z159⟩,⟨Z1031,Z4676,(R Z7816 u116 116),Z1031⟩,⟨(R Z2028 u104 104),(R Z5373 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2804 u86 86),Z6568,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3832,(R (R Z7258 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R Z1310 u30 30),(R Z4861 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2240,Z5542,Z2240,Z2240⟩,⟨Z3006,(R Z6761 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z519 15),(R Z4100 u76 76),(R (R Z7446 u40 40) u104 104),(R u15 Z519 15)⟩,⟨Z1659,(R Z4985 u76 76),Z1659,Z1659⟩,⟨(R u48 Z2363 48),Z5781,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3194,(R (R Z6894 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),Z4358,(R Z7673 u92 92),(R u15 Z732 15)⟩,⟨(R Z1868 u116 116),Z5107,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2596 49),(R Z6124 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3433,(R (R Z7021 u40 40) u104 104),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z7029,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z4368,(R Z7680 u92 92),(R u79 Z747 79)⟩,⟨Z1885,Z5113,Z1885,Z1885⟩,⟨(R u113 Z2632 113),Z6164,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3644,(R (R Z7153 u40 40) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1065,Z4704,(R (R Z7822 u40 40) u104 104),Z1065⟩,⟨Z2089,(R Z5380 u86 86),Z2089,Z2089⟩,⟨(R u63 Z2814 63),Z6588,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3855,(R Z7269 u116 116),(R u79 Z343 79)⟩,⟨Z1322,Z4875,Z1322,Z1322⟩,⟨(R u48 Z2247 48),Z5550,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3016 u106 106),Z6769,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4126 u86 86),Z7459,(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4992 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2373,Z5795,Z2373,Z2373⟩,⟨(R Z3202 u30 30),Z6899,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7049,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4440,(R (R Z7748 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R Z5158 u106 106),Z1923,Z1923⟩,⟨Z2668,Z6244,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z233 65),Z3704,Z7169,(R u65 Z233 65)⟩,⟨Z1141,(R Z4748 u76 76),Z7839,Z1141⟩,⟨Z2135,(R (R Z5402 u86 86) u106 106),Z2135,Z2135⟩,⟨Z2870,Z6660,Z2870,Z2870⟩⟩,⟨⟨Z406,Z3881,Z7288,Z406⟩,⟨Z1383,(R Z4915 u76 76),Z1383,Z1383⟩,⟨Z2276,Z5578,Z2276,Z2276⟩,⟨(R u127 Z3063 127),Z6812,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z591,(R Z4164 u106 106),(R (R (R Z7571 u40 40) u92 92) u104 104),Z591⟩,⟨(R Z1759 u106 106),(R Z5024 u76 76),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z5822 u106 106),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u63 Z3241 63),(R (R Z6925 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,(R Z7079 u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z925 20),(R Z4561 u106 106),Z7764,(R u20 Z925 20)⟩,⟨Z1956,Z5190,Z1956,Z1956⟩,⟨(R u113 Z2744 113),Z6332,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z269,Z3746,Z7197,Z269⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4790 u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2152,Z5470,Z2152,Z2152⟩,⟨(R u113 Z2940 113),Z6723,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z4004,Z7357,Z455⟩,⟨(R u20 Z1414 20),(R (R Z4950 u76 76) u86 86),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2326,Z5650,Z2326,Z2326⟩,⟨Z3097,Z6846,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4288 u86 86) u106 106),Z7622,(R u79 Z660 79)⟩,⟨Z1799,(R Z5048 u76 76),Z1799,Z1799⟩,⟨(R u113 Z2532 113),Z5872,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z6972 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R Z7114 u92 92),(R u65 Z126 65)⟩,⟨(R u20 Z984 20),Z4628,(R (R Z7797 u40 40) u104 104),(R u20 Z984 20)⟩,⟨Z1989,(R Z5337 u86 86),Z1989,Z1989⟩,⟨Z2781,(R Z6476 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R Z298 u86 86),Z3794,(R (R Z7235 u92 92) u116 116),(R Z298 u86 86)⟩,⟨Z1288,Z4823,Z1288,Z1288⟩,⟨Z2218,Z5513,Z2218,Z2218⟩,⟨Z2981,Z6746,Z2981,Z2981⟩⟩,⟨⟨Z502,(R Z4064 u76 76),(R Z7411 u92 92),Z502⟩,⟨(R u94 Z1532 94),(R Z4971 u76 76),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u48 Z2350 48),Z5756,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3152 127),(R Z6875 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z706,Z4336,(R (R (R Z7653 u40 40) u92 92) u104 104),Z706⟩,⟨Z1834,(R Z5086 u86 86),Z1834,Z1834⟩,⟨(R u49 Z2549 49),Z6024,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,Z7004,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7033,(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R Z4396 u106 106),(R (R Z7685 u92 92) u116 116),(R u79 Z753 79)⟩,⟨Z1897,Z5125,Z1897,Z1897⟩,⟨(R u113 Z2636 113),Z6184,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3654,(R (R Z7157 u40 40) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1074 u86 86),Z4732,(R (R Z7826 u40 40) u104 104),(R Z1074 u86 86)⟩,⟨Z2096,(R Z5384 u86 86),Z2096,Z2096⟩,⟨(R u127 Z2834 127),Z6612,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z3861,(R (R (R Z7275 u40 40) u104 104) u116 116),Z353⟩,⟨(R u94 Z1332 94),(R Z4888 u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2252,Z5557,Z2252,Z2252⟩,⟨(R u63 Z3024 63),(R Z6776 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z568,Z4132,(R (R Z7472 u40 40) u104 104),Z568⟩,⟨Z1712,(R Z5000 u76 76),Z1712,Z1712⟩,⟨Z2394,(R Z5800 u106 106),Z2394,Z2394⟩,⟨(R u94 Z3212 94),(R Z6905 u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R Z7056 u92 92),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4460,(R (R Z7752 u40 40) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,Z5163,Z1931,Z1931⟩,⟨(R u49 Z2706 49),Z6264,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z3718,Z7178,Z244⟩,⟨(R Z1154 u24 24),Z4754,(R Z7843 u116 116),(R Z1154 u24 24)⟩,⟨Z2140,(R Z5415 u86 86),Z2140,Z2140⟩,⟨(R (R Z2883 u24 24) u40 40),Z6688,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3886,Z7292,(R u1 Z423 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z4920 u76 76),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5585,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3079,(R Z6819 u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z630 15),Z4180,(R Z7576 u92 92),(R u15 Z630 15)⟩,⟨(R Z1763 u106 106),(R (R Z5029 u76 76) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2515 49),(R Z5840 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z6936,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3543,Z7097,(R u65 Z69 65)⟩,⟨Z961,Z4592,Z7768,Z961⟩,⟨Z1960,(R Z5314 u86 86),Z1960,Z1960⟩,⟨Z2755,Z6412,Z2755,Z2755⟩⟩,⟨⟨Z273,Z3760,(R Z7215 u92 92),Z273⟩,⟨Z1235,(R Z4796 u86 86),Z1235,Z1235⟩,⟨Z2156,(R Z5481 u106 106),Z2156,Z2156⟩,⟨(R u113 Z2952 113),(R Z6728 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z470,(R Z4024 u106 106),(R (R Z7378 u40 40) u104 104),Z470⟩,⟨(R Z1470 u30 30),(R Z4954 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2330,Z5669,Z2330,Z2330⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6853 u116 116),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z682,(R Z4305 u86 86),(R Z7630 u116 116),Z682⟩,⟨Z1814,(R Z5055 u76 76),Z1814,Z1814⟩,⟨(R u113 Z2537 113),Z5960,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,(R (R Z6979 u92 92) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,(R (R Z7130 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R (R u20 Z991 20) u24 24),Z4648,(R (R Z7801 u40 40) u104 104),(R (R u20 Z991 20) u24 24)⟩,⟨Z2015,(R (R Z5345 u86 86) u106 106),Z2015,Z2015⟩,⟨Z2791,Z6536,Z2791,Z2791⟩⟩,⟨⟨(R u15 Z305 15),Z3816,(R (R Z7250 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1296,Z4836,Z1296,Z1296⟩,⟨Z2225,Z5519,Z2225,Z2225⟩,⟨Z2989,(R Z6752 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4084 u76 76),(R Z7424 u92 92),(R (R Z509 u76 76) u106 106)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z4976 u76 76),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2355,Z5766,Z2355,Z2355⟩,⟨(R u127 Z3164 127),(R Z6882 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4342 u106 106),(R Z7665 u92 92),(R u94 Z716 94)⟩,⟨Z1846,(R Z5095 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2573 113),Z6040,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,Z7012,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,Z7037,(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4413,(R (R Z7734 u40 40) u104 104),(R u15 Z760 15)⟩,⟨Z1905,Z5135,Z1905,Z1905⟩,⟨(R u20 Z2656 20),Z6204,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,Z7161,(R u1 Z200 1)⟩,⟨Z1086,(R Z4738 u76 76),(R (R (R Z7830 u40 40) u104 104) u116 116),Z1086⟩,⟨Z2108,(R Z5389 u86 86),Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R (R Z6632 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3873,(R Z7280 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,(R Z4906 u76 76),Z1341,Z1341⟩,⟨Z2256,Z5563,Z2256,Z2256⟩,⟨(R u127 Z3045 127),Z6784,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z579,Z4153,Z7481,Z579⟩,⟨Z1734,(R (R Z5014 u76 76) u106 106),Z1734,Z1734⟩,⟨(R Z2399 u106 106),Z5810,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u94 Z3222 94),Z6911,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z7063,(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4484,(R Z7756 u116 116),(R (R Z911 u84 84) u86 86)⟩,⟨Z1941,Z5170,Z1941,Z1941⟩,⟨(R u49 Z2719 49),Z6280,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z251,Z3724,Z7184,Z251⟩,⟨(R u88 Z1161 88),(R Z4761 u106 106),Z7848,(R u88 Z1161 88)⟩,⟨Z2144,(R Z5424 u106 106),Z2144,Z2144⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z6713,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3974 u76 76),(R Z7333 u92 92),(R u65 Z437 65)⟩,⟨Z1397,(R (R Z4940 u76 76) u86 86),Z1397,Z1397⟩,⟨Z2302,Z5622,Z2302,Z2302⟩,⟨Z3086,(R (R Z6826 u92 92) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z645 79),(R Z4260 u86 86),(R (R Z7598 u40 40) u104 104),(R u79 Z645 79)⟩,⟨Z1783,(R (R Z5036 u76 76) u106 106),Z1783,Z1783⟩,⟨(R u49 Z2524 49),(R Z5845 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),Z6942,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z88,Z3561,Z7102,Z88⟩,⟨(R Z967 u84 84),Z4604,(R (R (R Z7779 u40 40) u104 104) u116 116),(R Z967 u84 84)⟩,⟨Z1970,(R Z5327 u86 86),Z1970,Z1970⟩,⟨Z2766,Z6432,Z2766,Z2766⟩⟩,⟨⟨Z284,Z3764,Z7223,Z284⟩,⟨Z1262,(R Z4806 u106 106),Z1262,Z1262⟩,⟨Z2197,(R Z5491 u106 106),Z2197,Z2197⟩,⟨(R u113 Z2958 113),Z6732,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z475,Z4044,Z7387,Z475⟩,⟨(R u94 Z1480 94),(R Z4960 u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2341,(R Z5690 u106 106),Z2341,Z2341⟩,⟨(R u63 Z3125 63),(R (R Z6864 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4312 u86 86),(R Z7644 u92 92),(R Z694 u30 30)⟩,⟨Z1820,(R Z5075 u86 86),Z1820,Z1820⟩,⟨Z2541,Z5980,Z2541,Z2541⟩,⟨Z3327,Z6993,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3620,(R Z7134 u116 116),(R u20 Z149 20)⟩,⟨Z1023,(R Z4664 u106 106),Z7813,Z1023⟩,⟨(R Z2024 u104 104),(R (R Z5356 u86 86) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2801 u86 86),Z6552,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3829,(R Z7254 u116 116),(R u15 Z318 15)⟩,⟨Z1303,Z4846,Z1303,Z1303⟩,⟨Z2236,Z5529,Z2236,Z2236⟩,⟨Z2995,(R (R Z6757 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4094 u76 76) u106 106),(R Z7432 u92 92),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4982 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2360 48),(R Z5772 u106 106),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3182,Z6888,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z727 15),Z4348,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u15 Z727 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5103,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2577 113),Z6096,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3418,(R (R Z7018 u40 40) u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7043,(R u65 Z26 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4420,(R (R Z7741 u40 40) u104 104),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1918,Z5154,Z1918,Z1918⟩,⟨Z2664,Z6216,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z225 65),Z3686,Z7165,(R u65 Z225 65)⟩,⟨(R Z1099 u24 24),(R Z4743 u76 76),Z7835,(R Z1099 u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z5397 u86 86) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2852 127),(R (R Z6645 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3877,(R Z7284 u116 116),(R u88 Z382 88)⟩,⟨Z1364,(R Z4911 u76 76),Z1364,Z1364⟩,⟨(R u48 Z2260 48),(R Z5569 u106 106),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3056 127),Z6791,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z586,Z4160,(R Z7486 u116 116),Z586⟩,⟨Z1750,(R Z5020 u76 76),Z1750,Z1750⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),Z6915,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,Z7069,(R u1 Z45 1)⟩,⟨(R Z915 u86 86),Z4504,(R Z7760 u116 116),(R Z915 u86 86)⟩,⟨(R Z1947 u40 40),(R Z5175 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2733 113),Z6312,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z261,Z3735,Z7192,Z261⟩,⟨Z1171,(R Z4785 u86 86),(R Z7852 u116 116),Z1171⟩,⟨Z2148,(R Z5447 u106 106),Z2148,Z2148⟩,⟨(R u49 Z2921 49),Z6718,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3990,(R (R Z7340 u92 92) u116 116),(R u65 Z447 65)⟩,⟨Z1404,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1404,Z1404⟩,⟨Z2313,(R Z5633 u106 106),Z2313,Z2313⟩,⟨Z3093,(R (R Z6841 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z656 79),(R Z4280 u86 86),(R (R Z7613 u40 40) u104 104),(R u79 Z656 79)⟩,⟨Z1789,(R (R Z5041 u76 76) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2528 113),(R Z5852 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6961,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R Z7108 u92 92),(R u65 Z115 65)⟩,⟨(R u20 Z974 20),Z4616,(R Z7788 u116 116),(R u20 Z974 20)⟩,⟨(R Z1974 u104 104),(R Z5332 u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2773,(R Z6460 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R Z294 u86 86),Z3771,(R Z7228 u92 92),(R Z294 u86 86)⟩,⟨Z1283,Z4817,Z1283,Z1283⟩,⟨(R Z2212 u47 47),Z5506,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2971,(R (R Z6741 u40 40) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z483,(R (R Z4058 u76 76) u86 86),Z7394,Z483⟩,⟨(R Z1499 u95 95),(R Z4966 u76 76),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2345,Z5706,Z2345,Z2345⟩,⟨(R u63 Z3137 63),(R (R Z6868 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,Z4320,(R Z7648 u92 92),Z702⟩,⟨Z1827,(R (R Z5081 u86 86) u106 106),Z1827,Z1827⟩,⟨(R u49 Z2545 49),(R (R Z6001 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,Z6997,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3637,Z7140,(R u20 Z160 20)⟩,⟨Z1032,Z4684,Z7817,Z1032⟩,⟨Z2029,(R (R Z5375 u86 86) u106 106),Z2029,Z2029⟩,⟨(R Z2805 u86 86),Z6572,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3842,Z7260,(R u79 Z334 79)⟩,⟨(R Z1311 u30 30),Z4867,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2241,(R Z5544 u106 106),Z2241,Z2241⟩,⟨(R Z3012 u106 106),Z6762,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4104 u76 76),(R Z7450 u116 116),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4986 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2364 48),Z5786,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3198,Z6895,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),Z4360,(R Z7674 u92 92),(R u15 Z735 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5108 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,Z7023,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z7030,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4372,(R Z7681 u92 92),(R u79 Z748 79)⟩,⟨Z1893,Z5114,Z1893,Z1893⟩,⟨(R u113 Z2633 113),Z6168,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3647,(R (R Z7154 u40 40) u104 104),(R Z189 u76 76)⟩,⟨(R Z1070 u86 86),Z4708,(R (R Z7823 u40 40) u104 104),(R Z1070 u86 86)⟩,⟨Z2090,(R Z5381 u86 86),Z2090,Z2090⟩,⟨(R u63 Z2815 63),Z6600,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3858,(R (R Z7272 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1323,(R Z4884 u106 106),Z1323,Z1323⟩,⟨(R u48 Z2248 48),(R Z5552 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3017 u106 106),Z6770,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4127 u86 86),(R (R Z7461 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4993 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,(R Z5796 u106 106),Z2382,Z2382⟩,⟨(R Z3203 u30 30),Z6901,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R Z7050 u116 116),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4444 u106 106),(R (R Z7749 u40 40) u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1924,Z5159,Z1924,Z1924⟩,⟨Z2700,(R Z6248 u92 92),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),Z3706,(R Z7170 u116 116),(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),(R Z4749 u76 76),(R Z7840 u116 116),(R Z1150 u24 24)⟩,⟨Z2137,(R Z5405 u86 86),Z2137,Z2137⟩,⟨(R Z2880 u40 40),Z6668,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,Z7289,(R u1 Z414 1)⟩,⟨Z1387,(R Z4916 u76 76),Z1387,Z1387⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5579,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3068,Z6813,Z3068,Z3068⟩⟩,⟨⟨Z618,Z4168,(R Z7573 u92 92),Z618⟩,⟨(R Z1760 u106 106),(R Z5026 u76 76),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z5835,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u63 Z3245 63),Z6927,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,Z7080,(R u65 Z66 65)⟩,⟨(R u20 Z926 20),(R Z4564 u106 106),Z7765,(R u20 Z926 20)⟩,⟨Z1957,Z5191,Z1957,Z1957⟩,⟨(R u113 Z2745 113),Z6336,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z270,Z3756,Z7198,Z270⟩,⟨(R u88 Z1218 88),(R Z4791 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2153,(R Z5474 u106 106),Z2153,Z2153⟩,⟨(R u113 Z2943 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z4012,(R Z7359 u116 116),Z459⟩,⟨Z1447,(R (R Z4951 u76 76) u86 86),Z1447,Z1447⟩,⟨Z2327,Z5652,Z2327,Z2327⟩,⟨Z3100,Z6847,Z3100,Z3100⟩⟩,⟨⟨Z669,(R Z4292 u86 86),(R Z7624 u116 116),Z669⟩,⟨Z1800,(R Z5049 u76 76),Z1800,Z1800⟩,⟨(R u113 Z2534 113),Z5886,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z6974 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R (R Z7115 u92 92) u116 116),(R u65 Z127 65)⟩,⟨(R u20 Z985 20),Z4632,(R (R Z7798 u40 40) u104 104),(R u20 Z985 20)⟩,⟨Z1990,(R Z5338 u86 86),Z1990,Z1990⟩,⟨Z2782,(R Z6480 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R Z299 u86 86),Z3810,(R Z7236 u92 92),(R Z299 u86 86)⟩,⟨Z1290,Z4824,Z1290,Z1290⟩,⟨Z2219,(R Z5514 u106 106),Z2219,Z2219⟩,⟨Z2984,Z6747,Z2984,Z2984⟩⟩,⟨⟨(R Z506 u76 76),(R Z4068 u76 76),(R (R Z7416 u40 40) u104 104),(R Z506 u76 76)⟩,⟨(R u94 Z1533 94),(R (R Z4972 u76 76) u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u48 Z2351 48),Z5758,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3153 127),Z6876,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4338,(R (R Z7657 u92 92) u116 116),(R u94 Z707 94)⟩,⟨Z1838,(R Z5087 u86 86),Z1838,Z1838⟩,⟨(R u49 Z2550 49),Z6028,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,(R Z7006 u116 116),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R Z7034 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),Z4400,(R (R Z7686 u92 92) u116 116),(R u79 Z755 79)⟩,⟨Z1899,Z5129,Z1899,Z1899⟩,⟨(R Z2645 u116 116),(R Z6188 u92 92),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3661,Z7158,(R (R Z193 u76 76) u84 84)⟩,⟨Z1075,(R Z4733 u76 76),(R (R (R Z7827 u40 40) u104 104) u116 116),Z1075⟩,⟨Z2102,(R Z5385 u86 86),Z2102,Z2102⟩,⟨(R u127 Z2837 127),Z6616,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z354,Z3863,(R (R Z7276 u40 40) u104 104),Z354⟩,⟨(R u94 Z1333 94),Z4901,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u48 Z2253 48),Z5558,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 Z3025 63),Z6777,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z569,Z4136,(R (R Z7473 u40 40) u104 104),Z569⟩,⟨Z1729,(R Z5001 u76 76),Z1729,Z1729⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5801 u106 106),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u94 Z3213 94),Z6907,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3515,Z7058,(R u1 Z37 1)⟩,⟨Z864,Z4464,(R (R Z7753 u40 40) u104 104),Z864⟩,⟨Z1932,Z5164,Z1932,Z1932⟩,⟨(R u49 Z2707 49),(R (R Z6268 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3719,Z7179,Z247⟩,⟨(R u88 Z1156 88),Z4758,Z7845,(R u88 Z1156 88)⟩,⟨Z2141,(R Z5416 u86 86),Z2141,Z2141⟩,⟨(R (R Z2884 u24 24) u40 40),Z6696,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3910 u86 86),(R Z7295 u92 92),(R u1 Z424 1)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z4937 u76 76) u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5586,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3080,(R (R (R Z6822 u40 40) u92 92) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z631 15),Z4184,(R Z7577 u92 92),(R u15 Z631 15)⟩,⟨Z1765,(R Z5033 u76 76),Z1765,Z1765⟩,⟨(R u49 Z2516 49),(R Z5841 u106 106),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3255 127),Z6937,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,Z7098,(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z4593 u106 106),(R (R Z7776 u40 40) u104 104),(R Z964 u84 84)⟩,⟨Z1967,(R Z5318 u86 86),Z1967,Z1967⟩,⟨Z2757,Z6420,Z2757,Z2757⟩⟩,⟨⟨Z275,Z3761,Z7217,Z275⟩,⟨Z1236,(R Z4797 u86 86),Z1236,Z1236⟩,⟨Z2159,Z5487,Z2159,Z2159⟩,⟨(R u113 Z2953 113),Z6729,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z471,Z4028,(R (R (R Z7380 u40 40) u104 104) u116 116),Z471⟩,⟨(R Z1471 u30 30),(R Z4956 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2338,(R Z5673 u106 106),Z2338,Z2338⟩,⟨(R (R (R Z3122 u92 92) u116 116) u128 128),Z6854,(R (R (R Z3122 u92 92) u116 116) u128 128),(R (R (R Z3122 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z689,(R Z4306 u86 86),(R Z7631 u116 116),Z689⟩,⟨Z1815,(R Z5056 u76 76),Z1815,Z1815⟩,⟨(R u113 Z2538 113),Z5964,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R Z6980 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z7131,Z139⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4652 u106 106),(R (R Z7802 u40 40) u104 104),(R (R u20 Z992 20) u24 24)⟩,⟨Z2016,(R Z5349 u86 86),Z2016,Z2016⟩,⟨Z2793,Z6540,Z2793,Z2793⟩⟩,⟨⟨(R u15 Z308 15),Z3823,Z7251,(R u15 Z308 15)⟩,⟨Z1297,Z4840,Z1297,Z1297⟩,⟨Z2229,Z5522,Z2229,Z2229⟩,⟨Z2990,Z6754,Z2990,Z2990⟩⟩,⟨⟨(R Z510 u106 106),(R Z4086 u76 76),(R (R (R Z7427 u40 40) u92 92) u104 104),(R Z510 u106 106)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z4977 u76 76),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2356,(R Z5768 u106 106),Z2356,Z2356⟩,⟨(R u127 Z3166 127),Z6883,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4343 u106 106),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u94 Z717 94)⟩,⟨Z1848,Z5100,Z1848,Z1848⟩,⟨(R u113 Z2574 113),Z6064,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3412,Z7014,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z7038,(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4415,Z7736,(R u48 (R u15 Z762 15) 48)⟩,⟨Z1906,Z5136,Z1906,Z1906⟩,⟨Z2658,(R (R Z6205 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3680,Z7162,(R u1 Z201 1)⟩,⟨Z1095,(R Z4739 u76 76),(R (R (R Z7831 u40 40) u104 104) u116 116),Z1095⟩,⟨Z2109,(R (R Z5390 u86 86) u106 106),Z2109,Z2109⟩,⟨(R u127 Z2847 127),(R (R Z6636 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3874,Z7281,(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,(R Z4907 u76 76),Z1343,Z1343⟩,⟨Z2257,Z5565,Z2257,Z2257⟩,⟨(R u127 Z3049 127),(R (R Z6786 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z580,Z4154,(R Z7483 u116 116),Z580⟩,⟨Z1735,(R Z5015 u76 76),Z1735,Z1735⟩,⟨(R (R Z2400 u106 106) u112 112),Z5814,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u94 Z3223 94),Z6912,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z7064,(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4488 u106 106),Z7757,(R (R Z912 u84 84) u86 86)⟩,⟨Z1942,Z5171,Z1942,Z1942⟩,⟨(R u113 Z2727 113),Z6292,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z258,Z3729,Z7186,Z258⟩,⟨(R u88 Z1162 88),Z4765,(R Z7849 u116 116),(R u88 Z1162 88)⟩,⟨Z2145,Z5429,Z2145,Z2145⟩,⟨Z2912,Z6714,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),(R Z3976 u76 76),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u65 Z440 65)⟩,⟨Z1398,(R (R Z4942 u76 76) u86 86),Z1398,Z1398⟩,⟨Z2303,Z5623,Z2303,Z2303⟩,⟨Z3087,(R Z6827 u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z646 79),(R Z4268 u86 86),Z7604,(R u79 Z646 79)⟩,⟨Z1786,(R (R Z5037 u76 76) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2525 113),(R Z5846 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z6943 u116 116),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,(R Z7104 u116 116),(R u1 Z92 1)⟩,⟨Z969,Z4609,(R (R Z7780 u40 40) u104 104),Z969⟩,⟨(R Z1971 u104 104),(R Z5328 u86 86),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2767,Z6444,Z2767,Z2767⟩⟩,⟨⟨Z286,Z3765,(R Z7224 u116 116),Z286⟩,⟨Z1264,Z4813,Z1264,Z1264⟩,⟨Z2198,(R Z5492 u106 106),Z2198,Z2198⟩,⟨Z2965,Z6733,Z2965,Z2965⟩⟩,⟨⟨Z478,Z4048,(R Z7389 u116 116),Z478⟩,⟨(R u94 Z1481 94),(R Z4963 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2342,(R Z5692 u106 106),Z2342,Z2342⟩,⟨(R u63 Z3127 63),(R (R Z6865 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4314,(R (R (R Z7645 u40 40) u92 92) u104 104),(R Z695 u30 30)⟩,⟨Z1821,(R Z5078 u86 86),Z1821,Z1821⟩,⟨(R u49 Z2542 49),(R Z5984 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3335,(R (R Z6994 u40 40) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3632,Z7135,(R u20 Z153 20)⟩,⟨Z1025,(R Z4668 u106 106),Z7814,Z1025⟩,⟨(R Z2025 u104 104),(R Z5360 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2802 u86 86),Z6556,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,Z7255,(R u15 Z320 15)⟩,⟨Z1304,Z4848,Z1304,Z1304⟩,⟨Z2237,Z5530,Z2237,Z2237⟩,⟨Z3002,Z6759,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4096 u76 76) u106 106),(R Z7433 u92 92),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4983 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 Z2361 48),(R Z5773 u106 106),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3188,(R Z6889 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z728 15),Z4350,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u15 Z728 15)⟩,⟨(R Z1866 u104 104),Z5105,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2593 u116 116),Z6104,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3420,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R (R Z7046 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4424,Z7742,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1919,Z5155,Z1919,Z1919⟩,⟨(R u20 Z2665 20),Z6220,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3697,Z7166,(R u65 Z226 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z4744 u76 76) u106 106),Z7836,(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2131 u106 106),(R (R Z5398 u86 86) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2855,(R (R Z6648 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u88 Z385 88),Z3878,Z7285,(R u88 Z385 88)⟩,⟨Z1366,(R Z4912 u76 76),Z1366,Z1366⟩,⟨(R u48 Z2261 48),(R Z5570 u106 106),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3057 127),(R Z6806 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z587,(R Z4161 u106 106),(R Z7487 u116 116),Z587⟩,⟨Z1751,(R Z5021 u76 76),Z1751,Z1751⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z5818 u106 106),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u63 Z3234 63),Z6916,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,(R Z7070 u92 92),(R u65 Z62 65)⟩,⟨Z917,Z4508,Z7761,Z917⟩,⟨(R Z1948 u40 40),(R Z5176 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2738 113),Z6320,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z262,Z3738,Z7193,Z262⟩,⟨Z1174,(R Z4786 u86 86),Z1174,Z1174⟩,⟨Z2149,Z5452,Z2149,Z2149⟩,⟨(R u49 Z2926 49),(R Z6719 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3992,(R Z7341 u92 92),(R u65 Z449 65)⟩,⟨(R u20 Z1408 20),(R (R Z4946 u76 76) u86 86),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2317 u47 47),(R Z5635 u106 106),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3094,Z6842,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z657 79),(R Z4284 u86 86),(R (R Z7614 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1796,(R Z5044 u76 76),Z1796,Z1796⟩,⟨(R u113 Z2529 113),Z5860,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z6966,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R (R (R Z7111 u40 40) u92 92) u104 104),(R u65 Z116 65)⟩,⟨(R u20 Z978 20),Z4617,Z7793,(R u20 Z978 20)⟩,⟨Z1975,(R (R Z5333 u86 86) u106 106),Z1975,Z1975⟩,⟨Z2774,(R Z6464 u92 92),Z2774,Z2774⟩⟩,⟨⟨Z295,Z3773,(R (R (R Z7231 u40 40) u92 92) u104 104),Z295⟩,⟨Z1285,Z4818,Z1285,Z1285⟩,⟨(R Z2214 u47 47),Z5508,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2977,Z6742,Z2977,Z2977⟩⟩,⟨⟨Z484,(R (R Z4059 u76 76) u86 86),(R Z7395 u116 116),Z484⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z4967 u76 76),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2347,Z5707,Z2347,Z2347⟩,⟨(R u63 Z3139 63),Z6872,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4322,(R (R Z7649 u92 92) u116 116),(R u94 Z703 94)⟩,⟨Z1828,(R Z5082 u86 86),Z1828,Z1828⟩,⟨(R u49 Z2546 49),(R (R Z6004 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,(R Z6998 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3639,(R (R Z7145 u40 40) u104 104),(R u20 Z161 20)⟩,⟨Z1044,Z4688,(R (R Z7818 u40 40) u104 104),Z1044⟩,⟨Z2083,(R Z5376 u86 86),Z2083,Z2083⟩,⟨Z2806,(R (R Z6576 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3847,(R Z7262 u116 116),(R u79 Z335 79)⟩,⟨(R u94 Z1319 94),(R Z4869 u106 106),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2242,Z5546,Z2242,Z2242⟩,⟨Z3013,Z6763,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z531 15),(R Z4112 u76 76),Z7451,(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2365,Z5787,Z2365,Z2365⟩,⟨(R Z3199 u30 30),Z6896,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z736 15),Z4362,(R Z7677 u92 92),(R u15 Z736 15)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5109,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2598 49),(R (R Z6144 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,(R Z7024 u116 116),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R Z7031 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4388,(R (R Z7682 u92 92) u116 116),(R u79 Z750 79)⟩,⟨Z1894,Z5118,Z1894,Z1894⟩,⟨(R u113 Z2634 113),Z6172,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3649,(R (R (R Z7155 u40 40) u104 104) u116 116),(R Z190 u84 84)⟩,⟨(R Z1071 u86 86),Z4724,(R (R (R Z7824 u40 40) u104 104) u116 116),(R Z1071 u86 86)⟩,⟨Z2093,(R Z5382 u86 86),Z2093,Z2093⟩,⟨(R u63 Z2821 63),(R (R Z6604 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3859,(R (R Z7273 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1324,(R Z4886 u106 106),Z1324,Z1324⟩,⟨(R u48 Z2249 48),Z5554,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3018,(R (R Z6772 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),(R Z4128 u86 86),(R (R Z7469 u40 40) u104 104),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4995 u76 76) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2383,(R Z5797 u106 106),Z2383,Z2383⟩,⟨Z3208,Z6902,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3508,Z7051,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4448,(R (R Z7750 u40 40) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1929,Z5160,Z1929,Z1929⟩,⟨(R u49 Z2701 49),Z6256,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3710,(R Z7171 u116 116),(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),(R Z4750 u76 76),(R Z7841 u116 116),(R Z1151 u24 24)⟩,⟨Z2138,(R Z5406 u86 86),Z2138,Z2138⟩,⟨(R Z2881 u24 24),Z6672,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3884,(R Z7290 u116 116),(R u1 Z415 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4918 u76 76),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5580,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3071,Z6814,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),Z4170,(R Z7574 u92 92),(R u15 Z621 15)⟩,⟨Z1761,(R Z5027 u76 76),Z1761,Z1761⟩,⟨(R u49 Z2509 49),Z5837,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6929 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,Z7081,(R u65 Z67 65)⟩,⟨Z937,Z4580,(R Z7766 u116 116),Z937⟩,⟨Z1958,Z5192,Z1958,Z1958⟩,⟨Z2750,Z6348,Z2750,Z2750⟩⟩,⟨⟨Z271,Z3758,(R Z7199 u116 116),Z271⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z4792 u86 86) u106 106),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2154,Z5479,Z2154,Z2154⟩,⟨(R u113 Z2946 113),Z6726,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z460,Z4016,Z7361,Z460⟩,⟨(R Z1468 u30 30),(R Z4952 u76 76),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2328,Z5663,Z2328,Z2328⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6849 u40 40) u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z671,(R Z4296 u86 86),Z7626,Z671⟩,⟨Z1812,(R Z5050 u76 76),Z1812,Z1812⟩,⟨(R u113 Z2535 113),Z5918,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R Z7116 u92 92),(R u65 Z128 65)⟩,⟨(R u20 Z986 20),Z4640,(R (R Z7799 u40 40) u104 104),(R u20 Z986 20)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5339 u86 86),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2787,(R Z6488 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z300,Z3813,(R Z7237 u92 92),Z300⟩,⟨Z1291,Z4825,Z1291,Z1291⟩,⟨Z2223,Z5515,Z2223,Z2223⟩,⟨Z2986,Z6749,Z2986,Z2986⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4072 u76 76),(R Z7420 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1536 94),(R Z4973 u76 76),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u48 Z2352 48),Z5759,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3154 127),Z6877,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4340,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u94 Z714 94)⟩,⟨(R Z1843 u40 40),Z5088,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2551 49),Z6032,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,Z7007,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z7035 u116 116),(R u65 Z20 65)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4404,(R Z7687 u92 92),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1900,Z5130,Z1900,Z1900⟩,⟨Z2652,Z6196,Z2652,Z2652⟩⟩,⟨⟨Z194,Z3668,Z7159,Z194⟩,⟨Z1082,(R (R Z4735 u76 76) u86 86),(R (R Z7828 u40 40) u104 104),Z1082⟩,⟨Z2104,(R Z5387 u86 86),Z2104,Z2104⟩,⟨(R u127 Z2840 127),Z6624,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3864,(R (R Z7277 u40 40) u104 104),(R Z374 u24 24)⟩,⟨Z1334,Z4902,Z1334,Z1334⟩,⟨(R u48 Z2254 48),(R Z5559 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3037 63),(R Z6781 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z575,Z4140,(R Z7476 u116 116),Z575⟩,⟨Z1730,(R Z5012 u76 76),Z1730,Z1730⟩,⟨(R (R Z2396 u106 106) u112 112),Z5805,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3220,Z6908,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R (R Z7061 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u20 Z875 20),Z4468,Z7754,(R u20 Z875 20)⟩,⟨Z1933,(R Z5165 u106 106),Z1933,Z1933⟩,⟨(R u49 Z2712 49),Z6272,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z249,Z3721,(R (R Z7181 u40 40) u104 104),Z249⟩,⟨(R u88 Z1158 88),Z4759,(R Z7846 u116 116),(R u88 Z1158 88)⟩,⟨Z2142,(R Z5417 u86 86),Z2142,Z2142⟩,⟨(R (R Z2885 u24 24) u40 40),Z6700,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3950,(R Z7304 u116 116),(R u1 Z426 1)⟩,⟨(R Z1393 u95 95),(R (R Z4938 u76 76) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2295,Z5589,Z2295,Z2295⟩,⟨Z3082,(R Z6824 u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z634 15),Z4188,(R (R Z7590 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1774,(R Z5034 u76 76),Z1774,Z1774⟩,⟨(R u49 Z2517 49),(R Z5842 u106 106),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3257 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3559,(R (R Z7100 u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R Z965 u84 84),(R Z4596 u106 106),(R (R Z7777 u40 40) u104 104),(R Z965 u84 84)⟩,⟨Z1968,(R (R Z5320 u86 86) u106 106),Z1968,Z1968⟩,⟨Z2762,(R (R Z6424 u40 40) u104 104),Z2762,Z2762⟩⟩,⟨⟨Z277,Z3762,(R (R Z7220 u40 40) u104 104),Z277⟩,⟨Z1259,(R Z4798 u86 86),Z1259,Z1259⟩,⟨Z2189,(R Z5488 u106 106),Z2189,Z2189⟩,⟨(R u113 Z2955 113),Z6730,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z472,Z4032,(R (R Z7381 u40 40) u104 104),Z472⟩,⟨(R u94 Z1478 94),(R Z4957 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2339,Z5679,Z2339,Z2339⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R Z6856 u40 40) u104 104),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4307 u86 86),Z7632,(R Z692 u30 30)⟩,⟨Z1817,(R Z5073 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2539 113),Z5968,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3325,(R Z6981 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z7132,Z141⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4654 u106 106),Z7807,(R (R u20 Z993 20) u24 24)⟩,⟨Z2019,(R Z5350 u86 86),Z2019,Z2019⟩,⟨Z2796,(R (R Z6544 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u15 Z309 15),Z3826,Z7252,(R u15 Z309 15)⟩,⟨Z1298,Z4841,Z1298,Z1298⟩,⟨Z2230,Z5523,Z2230,Z2230⟩,⟨Z2991,Z6755,Z2991,Z2991⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4088 u76 76),(R Z7429 u92 92),(R (R Z511 u76 76) u106 106)⟩,⟨(R u94 Z1545 94),(R Z4978 u76 76),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2358,(R Z5769 u106 106),Z2358,Z2358⟩,⟨Z3175,Z6884,Z3175,Z3175⟩⟩,⟨⟨(R Z719 u80 80),(R Z4344 u106 106),(R (R (R Z7668 u40 40) u92 92) u104 104),(R Z719 u80 80)⟩,⟨Z1853,Z5101,Z1853,Z1853⟩,⟨(R u113 Z2575 113),Z6068,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3415,(R (R Z7016 u40 40) u104 104),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7040,(R u65 Z24 65)⟩,⟨(R u15 Z763 15),Z4417,(R Z7738 u116 116),(R u15 Z763 15)⟩,⟨Z1907,Z5148,Z1907,Z1907⟩,⟨(R u20 Z2660 20),(R (R Z6208 u40 40) u104 104),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3682,Z7163,(R u1 Z213 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4741 u76 76),(R (R Z7832 u40 40) u104 104),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2122,(R Z5395 u86 86),Z2122,Z2122⟩,⟨(R u127 Z2849 127),(R (R Z6640 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3875,Z7282,(R (R Z378 u24 24) u40 40)⟩,⟨Z1357,(R Z4908 u76 76),Z1357,Z1357⟩,⟨Z2258,(R Z5566 u106 106),Z2258,Z2258⟩,⟨(R u127 Z3050 127),Z6788,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z581,Z4155,Z7484,Z581⟩,⟨Z1736,(R Z5018 u76 76),Z1736,Z1736⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5815,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u128 128),Z6913,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R Z7065 u116 116),(R u1 Z43 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4492,Z7758,(R (R Z913 u84 84) u86 86)⟩,⟨Z1943,(R Z5172 u106 106),Z1943,Z1943⟩,⟨(R u113 Z2731 113),(R Z6301 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z259,Z3730,Z7189,Z259⟩,⟨Z1167,Z4766,(R Z7850 u116 116),Z1167⟩,⟨Z2146,Z5434,Z2146,Z2146⟩,⟨(R u49 Z2914 49),Z6715,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3980,(R Z7338 u92 92),(R u65 Z441 65)⟩,⟨(R u20 Z1402 20),(R (R Z4943 u76 76) u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2304,Z5624,Z2304,Z2304⟩,⟨Z3091,(R Z6828 u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z647 79),(R Z4274 u86 86),(R (R Z7605 u40 40) u104 104),(R u79 Z647 79)⟩,⟨Z1787,(R (R Z5039 u76 76) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2526 113),(R Z5850 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),Z6945,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,Z7105,(R u1 Z101 1)⟩,⟨(R u20 Z972 20),Z4611,(R (R Z7781 u40 40) u104 104),(R u20 Z972 20)⟩,⟨(R Z1972 u104 104),(R Z5330 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2768,Z6448,Z2768,Z2768⟩⟩,⟨⟨Z288,Z3767,Z7225,Z288⟩,⟨Z1265,Z4814,Z1265,Z1265⟩,⟨(R Z2210 u47 47),(R Z5493 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2966,(R Z6736 u92 92),Z2966,Z2966⟩⟩,⟨⟨Z481,(R Z4052 u76 76),Z7391,Z481⟩,⟨(R u94 Z1482 94),(R Z4964 u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2343,Z5700,Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4316,(R Z7646 u92 92),(R Z696 u30 30)⟩,⟨Z1822,(R Z5079 u86 86),Z1822,Z1822⟩,⟨(R u49 Z2543 49),Z5992,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3341,Z6995,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3633,Z7136,(R u20 Z158 20)⟩,⟨Z1027,(R Z4672 u106 106),(R Z7815 u116 116),Z1027⟩,⟨(R Z2027 u104 104),(R Z5361 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2803 u86 86),Z6564,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3831,Z7256,(R u79 Z328 79)⟩,⟨Z1308,Z4859,Z1308,Z1308⟩,⟨Z2238,Z5531,Z2238,Z2238⟩,⟨Z3004,Z6760,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z518 15),(R Z4098 u76 76),Z7444,(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4984 u76 76) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2362 48),Z5777,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3189,Z6891,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z731 15),Z4352,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u15 Z731 15)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5106,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2594,Z6108,Z2594,Z2594⟩,⟨Z3432,(R (R Z7020 u40 40) u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,Z7047,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4432,Z7744,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1920,Z5156,Z1920,Z1920⟩,⟨(R u20 Z2666 20),Z6228,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3699,(R Z7167 u116 116),(R u65 Z227 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4745 u76 76),(R Z7837 u116 116),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2133 u106 106),(R (R Z5400 u86 86) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2859,(R (R Z6652 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z391 88),Z3879,Z7286,(R u88 Z391 88)⟩,⟨Z1381,(R Z4913 u76 76),Z1381,Z1381⟩,⟨Z2262,(R Z5571 u106 106),Z2262,Z2262⟩,⟨(R u127 Z3061 127),Z6810,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z588,(R Z4162 u106 106),Z7488,Z588⟩,⟨Z1754,(R (R Z5022 u76 76) u106 106),Z1754,Z1754⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R Z5820 u106 106),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u63 Z3237 63),Z6917,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R (R Z7075 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z922 20),Z4512,Z7762,(R u20 Z922 20)⟩,⟨(R Z1950 u40 40),(R Z5177 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2739 113),(R (R Z6324 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z263,Z3739,(R (R Z7195 u40 40) u104 104),Z263⟩,⟨(R Z1181 u95 95),(R Z4787 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2150,Z5453,Z2150,Z2150⟩,⟨(R u49 Z2927 49),Z6721,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3996,(R (R Z7355 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R u20 Z1409 20),(R (R Z4947 u76 76) u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2318 u47 47),(R Z5636 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3095,Z6843,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4285 u86 86) u106 106),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u79 Z658 79)⟩,⟨Z1797,(R Z5045 u76 76),Z1797,Z1797⟩,⟨(R u113 Z2530 113),Z5862,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6968 u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R Z7112 u92 92),(R u65 Z117 65)⟩,⟨(R u20 Z979 20),Z4620,(R Z7794 u116 116),(R u20 Z979 20)⟩,⟨(R Z1976 u104 104),(R Z5334 u86 86),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2776,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z296 u86 86),Z3774,(R Z7233 u92 92),(R Z296 u86 86)⟩,⟨Z1286,(R Z4819 u106 106),Z1286,Z1286⟩,⟨(R Z2215 u47 47),Z5511,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2978,Z6743,Z2978,Z2978⟩⟩,⟨⟨Z485,(R (R Z4060 u76 76) u86 86),(R Z7396 u116 116),Z485⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z4969 u76 76),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2348,(R Z5754 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3140 63),Z6873,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,Z4324,(R Z7650 u92 92),Z704⟩,⟨Z1832,(R Z5083 u86 86),Z1832,Z1832⟩,⟨(R u49 Z2547 49),Z6008,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,Z6999,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z174,Z3641,(R Z7149 u116 116),Z174⟩,⟨Z1046,Z4692,(R (R Z7819 u40 40) u104 104),Z1046⟩,⟨Z2084,(R Z5377 u86 86),Z2084,Z2084⟩,⟨(R u63 Z2808 63),Z6580,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3848,Z7263,(R u79 Z340 79)⟩,⟨(R u94 Z1320 94),Z4873,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u48 Z2243 48),Z5548,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3014 u106 106),Z6764,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4116 u76 76),(R (R Z7454 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2366,Z5788,Z2366,Z2366⟩,⟨(R Z3200 u30 30),Z6897,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z738 15),Z4364,(R Z7678 u92 92),(R u15 Z738 15)⟩,⟨Z1871,Z5110,Z1871,Z1871⟩,⟨(R u49 Z2607 49),Z6152,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3437,Z7026,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34650 ok34650)
