import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s26134 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620666875928) (lf 8707854105766852788298) (lf 57349)) (node (lf 133603213615283) (lf 123153356161048) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 120952655151140) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 8560036929110215540756) (lf 16577781975) (lf 16577781975))) (node (node (lf 13422895238) (lf 100066497790006) (lf 13422895238) (lf 13422895238)) (node (lf 1531963) (lf 981886979388424232) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 972852292208394248) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 97860561813540) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 810733698323546128) (lf 14429905047) (lf 14429905047)) (node (lf 4899528773) (lf 900819988549009462) (lf 4899528773) (lf 4899528773)) (node (lf 1925315) (lf 7305793433487435923464) (lf 1925315) (lf 1925315)) (node (lf 3457327) (lf 7969876236634862157862) (lf 3457327) (lf 3457327))) (node (node (lf 1269903) (lf 138546787287056) (lf 1269903) (lf 1269903)) (node (lf 7315628045) (lf 1135030259721961556) (lf 7315628045) (lf 7315628045)) (node (lf 15906726091) (lf 1098969576328445964) (lf 15906726091) (lf 15906726091)) (node (lf 3260777) (lf 9003056044246666379320) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1204363) (lf 10939727896) (lf 8707908158857985982556) (lf 1204363)) (node (lf 29140480991253) (lf 810733702350274588) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 129749620613180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 882786895388966932) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140973575) (lf 1008916278633300040) (lf 1140973575) (lf 1140973575)) (node (lf 33539064504349) (lf 117655261069352) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321693) (lf 8559955857719852957704) (lf 6510321693) (lf 6510321693)) (node (lf 17249050849) (lf 127550328635428) (lf 17249050849) (lf 17249050849))) (node (node (lf 3959660571) (lf 5637472272) (lf 3959660571) (lf 3959660571)) (node (lf 7047028745) (lf 8043708267617806041160) (lf 7047028745) (lf 7047028745)) (node (lf 15906709733) (lf 8707773004689676255240) (lf 15906709733) (lf 15906709733)) (node (lf 3178821) (lf 7305793452179133595690) (lf 3178821) (lf 3178821))) (node (node (lf 319523) (lf 900805692213133336) (lf 319523) (lf 319523)) (node (lf 6510207049) (lf 119854821408858) (lf 6510207049) (lf 6510207049)) (node (lf 16040943823) (lf 127550328635404) (lf 16040943823) (lf 16040943823)) (node (lf 3424633) (lf 1098993765584617532) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221568645) (lf 98966985670696) (lf 13221568645) (lf 13221568645)) (node (lf 134702591025301) (lf 8043744272225569259548) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332377) (lf 972888576562495562) (lf 53332287332377) (lf 53332287332377)) (node (lf 68727732019261) (lf 8707754996888236507156) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10403094675) (lf 117658683834454) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 113255335444526) (lf 581699) (lf 581699)) (node (lf 794719) (lf 6272640657369000624136) (lf 794719) (lf 794719)) (node (lf 3408145) (lf 1062960569982205988) (lf 3408145) (lf 3408145))) (node (node (lf 33537051025421) (lf 138546786975760) (lf 33537051025421) (lf 33537051025421)) (node (lf 1044953874296242312) (lf 9298140907827865796680) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911047) (lf 81366276538380) (lf 16040911047) (lf 16040911047)) (node (lf 3342675) (lf 9002956961756329164850) (lf 3342675) (lf 3342675))) (node (node (lf 126456052375714) (lf 138546786975768) (lf 126456052375714) (lf 126456052375714)) (node (lf 12396716473472877395984) (lf 1098953083654496264) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16443662515) (lf 1044946171204288524) (lf 16443662515) (lf 16443662515)) (node (lf 3473791) (lf 8560199085085080240196) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7305658333200028598407) (lf 13086916654) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1107986675685277846) (lf 927840484519739432) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133398278219) (lf 1044956066809110620) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 8707908119275567382548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99516339626131) (lf 85763786211344) (lf 99516339626131) (lf 99516339626131)) (node (lf 98531217821735768226848834) (lf 8043681235024925491252) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1153045214564909216) (lf 7969795155348894924808) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359007) (lf 801731997163995174) (lf 3359007) (lf 3359007))) (node (node (lf 120956816408724) (lf 109956800512016) (lf 120956816408724) (lf 120956816408724)) (node (lf 614413) (lf 981897976518230094) (lf 614413) (lf 614413)) (node (lf 108807751488355205353373736) (lf 4026826764) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440987) (lf 7748515317645549535288) (lf 3440987) (lf 3440987))) (node (node (lf 12550758539) (lf 109959216431128) (lf 12550758539) (lf 12550758539)) (node (lf 48933972369429) (lf 134148203995148) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676543674628493180980) (lf 801722100888141844) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 107214866432016) (lf 9003056050843736145988) (lf 107214866432016) (lf 107214866432016))))) (node (node (node (node (lf 155655) (lf 107214463729688) (lf 9002984000946279481426) (lf 155655)) (node (lf 8929061901273753084066) (lf 138546787581976) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 134148203995172) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 801722101559345172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2885804043) (lf 102265520816186) (lf 2885804043) (lf 2885804043)) (node (lf 67623924883483) (lf 109958679560232) (lf 67623924883483) (lf 67623924883483)) (node (lf 6510321755) (lf 1098953083653816328) (lf 6510321755) (lf 6510321755)) (node (lf 2105583) (lf 1062947375842476068) (lf 2105583) (lf 2105583))) (node (node (lf 48929945346069) (lf 85767544340496) (lf 48929945346069) (lf 48929945346069)) (node (lf 7047028807) (lf 100063075008566) (lf 7047028807) (lf 7047028807)) (node (lf 8929278100447367282850) (lf 8117450172732132589576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 7969885243834116915238) (lf 3309875) (lf 3309875))) (node (node (lf 1318945) (lf 117655797940240) (lf 1318945) (lf 1318945)) (node (lf 113813078204559) (lf 8265123247394833252438) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 1098976173398310924) (lf 16846250187) (lf 16846250187)) (node (lf 3285391) (lf 945863679390810172) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 1089541) (lf 1089541)) (node (lf 33538930286613) (lf 8043681221830785957916) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348821) (lf 972885278027612228) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599019) (lf 990873288056471572) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 113262784806990) (lf 13892706439) (lf 13892706439)) (node (lf 1423171021246464028) (lf 123152819290152) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 68725718556701) (lf 765686706262540296) (lf 68725718556701) (lf 68725718556701)) (node (lf 3187075) (lf 945863679390810148) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 7516520464) (lf 10537361555) (lf 10537361555)) (node (lf 128107668906183) (lf 981894675970031688) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 8560235080896750436360) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 828760191998033970) (lf 3342661) (lf 3342661))) (node (node (lf 1400995) (lf 100059182333976) (lf 1400995) (lf 1400995)) (node (lf 6510206993) (lf 138546787582064) (lf 6510206993) (lf 6510206993)) (node (lf 7584211053) (lf 945863679390810124) (lf 7584211053) (lf 7584211053)) (node (lf 3187075) (lf 1062970465587003452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 117658683621416) (lf 4764803079) (lf 4764803079)) (node (lf 134152768102548) (lf 9298122869240100470812) (lf 134152768102548) (lf 134152768102548)) (node (lf 66526963769417) (lf 1062960569982378058) (lf 66526963769417) (lf 66526963769417)) (node (lf 68726792364093) (lf 8707773011286746021908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161207443) (lf 119857707090010) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 7516880942) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 7231871349203642138632) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 1098993765584617508) (lf 3277077) (lf 3277077))) (node (node (lf 51129237020685) (lf 963869282075574288) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081278475) (lf 1135017065582559304) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 81367887151116) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 9003056040948131495986) (lf 3359063) (lf 3359063))) (node (node (lf 31338833174565) (lf 1008905279020367896) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020456222141603906) (lf 6375637004) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 1062964968028782604) (lf 16846315699) (lf 16846315699)) (node (lf 10938941456) (lf 8117513256112264724548) (lf 10938941456) (lf 10938941456)))) (node (node (node (lf 40133852209159) (lf 878301994975412276) (lf 40133852209159) (lf 40133852209159)) (node (lf 31339772813353) (lf 98963563118632) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439179) (lf 1099005860212703327) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606910172) (lf 801731996492808228) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 98966516703378) (lf 100059182202896) (lf 98966516703378) (lf 98966516703378)) (node (lf 118211393167559) (lf 927840486801653812) (lf 118211393167559) (lf 118211393167559)) (node (lf 942187) (lf 7231952413996934955016) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 828753594928267302) (lf 3522847) (lf 3522847))) (node (node (lf 221207) (lf 109959216431120) (lf 221207) (lf 221207)) (node (lf 7315628107) (lf 113257751642190) (lf 7315628107) (lf 7315628107)) (node (lf 128108541542600) (lf 115454224138252) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408225) (lf 8707746009480191049784) (lf 3408225) (lf 3408225))) (node (node (lf 1933482) (lf 113257214492696) (lf 1933482) (lf 1933482)) (node (lf 64327135158341) (lf 891794096455729172) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908754148) (lf 909808493555646484) (lf 138554908754148) (lf 138554908754148)) (node (lf 13086916624) (lf 9002983994349209714758) (lf 13086916624) (lf 13086916624))))) (node (node (node (node (lf 1138821) (lf 109964249595928) (lf 9003056058540317540434) (lf 1138821)) (node (lf 1482805) (lf 85767544438812) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 882798991828877354) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 8707664924895688933396) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476885643) (lf 102265521045562) (lf 11476885643) (lf 11476885643)) (node (lf 138001260109995) (lf 1008919572671741992) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 6567707497755597504520) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 972878680487821348) (lf 1958111) (lf 1958111))) (node (node (lf 48932092846101) (lf 85769423388688) (lf 48932092846101) (lf 48932092846101)) (node (lf 5973286981) (lf 1135007169977909302) (lf 5973286981) (lf 5973286981)) (node (lf 7047258181) (lf 7748524298456525225992) (lf 7047258181) (lf 7047258181)) (node (lf 3506487) (lf 9002956955159259398182) (lf 3506487) (lf 3506487))) (node (node (lf 2214797329) (lf 119854821228560) (lf 2214797329) (lf 2214797329)) (node (lf 999912930287337614) (lf 1008923971792142422) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389533805) (lf 990893079265738764) (lf 8389533805) (lf 8389533805)) (node (lf 3506545) (lf 1098986069003108412) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630585349) (lf 963877533110681628) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864341) (lf 8265069172313467502620) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 1098986069003329604) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315707) (lf 7453367392674450538516) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035172900632860393480) (lf 123158389325908) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 516155) (lf 138546787516456) (lf 516155) (lf 516155)) (node (lf 139103053766813) (lf 882780298319003656) (lf 139103053766813) (lf 139103053766813)) (node (lf 3318163) (lf 1062957271447273508) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 100059182383120) (lf 12550627475) (lf 12550627475)) (node (lf 119310502109321) (lf 1135017065582329928) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 8707836055084459556872) (lf 7047274567) (lf 7047274567)) (node (lf 3293511) (lf 1044932977064640562) (lf 3293511) (lf 3293511))) (node (node (lf 10773348921001831055364) (lf 119852807553048) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 598033) (lf 74773166325768) (lf 598033) (lf 598033)) (node (lf 7986913395) (lf 1062957271447273484) (lf 7986913395) (lf 7986913395)) (node (lf 3416479) (lf 7748524331441874059332) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 10939662376) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407757334) (lf 9298167905236374257692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103972048137830297584173128) (lf 1044950569250971730) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 114852565098911132447113276) (lf 8560235087493820203028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1220629) (lf 123158389456992) (lf 1220629) (lf 1220629)) (node (lf 97926681115941660810297348) (lf 1008926169741606958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 1098997064119549988) (lf 3408153) (lf 3408153))) (node (node (lf 85837127537679366701088780) (lf 98964099989520) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314768011) (lf 1008919572671791182) (lf 129207314768011) (lf 129207314768011)) (node (lf 66527500738601) (lf 945837291111350284) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539287) (lf 909828284765143096) (lf 3539287) (lf 3539287))) (node (node (lf 57728185999399) (lf 100063074762776) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020456222074355730) (lf 108858027065356) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867123) (lf 1062968266563715084) (lf 68727597867123) (lf 68727597867123)) (node (lf 13086556176) (lf 8117540277710028996676) (lf 13086556176) (lf 13086556176)))) (node (node (node (lf 40134926082057) (lf 963869287243235380) (lf 40134926082057) (lf 40134926082057)) (node (lf 66524279136297) (lf 100061195714600) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 747672307484426248) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 909818389160312868) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 117653515730960) (lf 1237015) (lf 1237015)) (node (lf 118210990497927) (lf 8043744285419708792884) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 8707691939896383438856) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 8707691956389057855526) (lf 3260709) (lf 3260709))) (node (node (lf 188431) (lf 113257214492688) (lf 188431) (lf 188431)) (node (lf 892997) (lf 117655261069396) (lf 892997) (lf 892997)) (node (lf 7449976939) (lf 129749620129804) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 9002956965054864048184) (lf 3514795) (lf 3514795))) (node (node (lf 32439284441139) (lf 8053751832) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672078421) (lf 990873288258060308) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135041812513980596) (lf 1044916484390027284) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 123156241842192) (lf 9003074066341757288518) (lf 123156241842192) (lf 123156241842192))))) (node (node (node (node (lf 1138823) (lf 123156241842200) (lf 9003002018643323879512) (lf 1138823)) (node (lf 64325255864371) (lf 85769423487004) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441649815) (lf 107758515421244) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445145505848) (lf 7748461254658811691028) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946263563) (lf 109964249694280) (lf 1946263563) (lf 1946263563)) (node (lf 137451504287914) (lf 7516880936) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510321749) (lf 7453151213295266594824) (lf 6510321749) (lf 6510321749)) (node (lf 8658067553) (lf 1098979471933243428) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054252196339615170568) (lf 100059182333968) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 48933166948361) (lf 102262098264122) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 9002902895471056437256) (lf 7315693605) (lf 7315693605)) (node (lf 3244349) (lf 8560280133385698639910) (lf 3244349) (lf 3244349))) (node (node (lf 15100813469) (lf 8053981200) (lf 15100813469) (lf 15100813469)) (node (lf 647241) (lf 1135024762163953750) (lf 647241) (lf 647241)) (node (lf 138554371817700) (lf 107756703416332) (lf 138554371817700) (lf 138554371817700)) (node (lf 3309941) (lf 1062960569982206012) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2483200005) (lf 107212853608476) (lf 2483200005) (lf 2483200005)) (node (lf 64324987297813) (lf 1008892084881096732) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106505241) (lf 990900776048754758) (lf 48934106505241) (lf 48934106505241)) (node (lf 9298289549712696230074) (lf 8560172037099036901396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422724115) (lf 981902377450422358) (lf 3422724115) (lf 3422724115)) (node (lf 2105529) (lf 1135007169977434158) (lf 2105529) (lf 2105529)) (node (lf 1135030266232520860) (lf 990866690986508296) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293449) (lf 945866977925742628) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 117653515911184) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 972888033719779464) (lf 9298122893429356281928) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040927463) (lf 9003001974662858768392) (lf 16040927463) (lf 16040927463)) (node (lf 3162451) (lf 8560172053591711318066) (lf 3162451) (lf 3162451))) (node (node (lf 30239724216359) (lf 138546786926616) (lf 30239724216359) (lf 30239724216359)) (node (lf 7584096329) (lf 945830694914506760) (lf 7584096329) (lf 7584096329)) (node (lf 7718199347) (lf 1098987168514752524) (lf 7718199347) (lf 7718199347)) (node (lf 3359103) (lf 9002902928456405270596) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13355835527) (lf 98966985670702) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 123151745138728) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034163414) (lf 1044953867785855064) (lf 15034163414) (lf 15034163414)) (node (lf 139105067180253) (lf 8707836061681529323540) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46732801155093) (lf 10939727984) (lf 46732801155093) (lf 46732801155093)) (node (lf 1026930679425286276) (lf 7379535397975390371892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564942040) (lf 7231889363602151653384) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 1099005860212703268) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682645) (lf 100063074762768) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053962173196812426) (lf 8265105228598277226574) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66527500509225) (lf 1062930883167813644) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293529) (lf 1044936275599523896) (lf 3293529) (lf 3293529))) (node (node (lf 57727112224777) (lf 963880277192015896) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089988771729391762) (lf 122610042732556) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329169461) (lf 1062977062656868364) (lf 68727329169461) (lf 68727329169461)) (node (lf 107214463729680) (lf 8560280149878373056580) (lf 107214463729680) (lf 107214463729680)))) (node (node (node (lf 79791760605869320014209028) (lf 837769597188259894) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 66524279119897) (lf 100063074762792) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407855771) (lf 882780298318807048) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 1062940778772611108) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 8053260304) (lf 12282159251) (lf 12282159251)) (node (lf 8486430125394151096454) (lf 98964100481076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 990866690986704904) (lf 1990887) (lf 1990887)) (node (lf 3522857) (lf 1044926379994873894) (lf 3522857) (lf 3522857))) (node (node (lf 1319067) (lf 119852807913488) (lf 1319067) (lf 1319067)) (node (lf 892941) (lf 119854284357716) (lf 892941) (lf 892941)) (node (lf 7449960491) (lf 882796790993436684) (lf 7449960491) (lf 7449960491)) (node (lf 3309923) (lf 9002983986652628320312) (lf 3309923) (lf 3309923))) (node (node (lf 102816619602099) (lf 117655797940248) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327403610133) (lf 107758515421220) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 747678906030800916) (lf 8121147447) (lf 8121147447)) (node (lf 13087146000) (lf 9002956974950468698186) (lf 13087146000) (lf 13087146000)))))) (node (node (node (node (node (lf 90117) (lf 10939072536) (lf 8707908148962381332554) (lf 90117)) (node (lf 102816619585683) (lf 1135030259721961496) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632900) (lf 127550328922148) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 8707610881700160389140) (lf 16577781943) (lf 16577781943))) (node (node (lf 13422895236) (lf 107214598438966) (lf 13422895236) (lf 13422895236)) (node (lf 33539064487979) (lf 102262098051112) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 990866690986311688) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 882803388063301668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 963870385950048390) (lf 819740897712504848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259987013) (lf 900819989085880374) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 7453367386077380771848) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 8560172046994641551398) (lf 3506479) (lf 3506479))) (node (node (lf 1826971) (lf 981902372551442448) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 8053981268) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 1044928579017981964) (lf 15906726059) (lf 15906726059)) (node (lf 3309929) (lf 9003074058645175894072) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335443) (lf 13087211544) (lf 9003056064037875679324) (lf 1335443)) (node (lf 64324987412517) (lf 8043600157037493141532) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061472918) (lf 891820484734795844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 891794094777925652) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154255887) (lf 109964249923656) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860085) (lf 117655797940264) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 8707529810309797806088) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105597) (lf 129749620326436) (lf 2105597) (lf 2105597))) (node (node (lf 6107144219) (lf 117653515862032) (lf 6107144219) (lf 6107144219)) (node (lf 119310502125765) (lf 8265069196502723313736) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 9002920909869565952008) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 7969876238833885413418) (lf 3195205) (lf 3195205))) (node (node (lf 352291) (lf 85769423388696) (lf 352291) (lf 352291)) (node (lf 7583948873) (lf 123153356292192) (lf 7583948873) (lf 7583948873)) (node (lf 16040911055) (lf 129749620326412) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 1044953867785797692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 100066497314856) (lf 13221666949) (lf 13221666949)) (node (lf 101167217918100) (lf 8265105201110486532124) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526426865737) (lf 1004421477716131914) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727329366109) (lf 9002902902068126203924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013707411) (lf 117660831318102) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 1135020364117164078) (lf 614467) (lf 614467)) (node (lf 778331) (lf 6567788562548890320904) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 1098989367538040868) (lf 3457297) (lf 3457297))) (node (node (lf 18143888187405) (lf 900818886352863248) (lf 18143888187405) (lf 18143888187405)) (node (lf 6107553867) (lf 1008916275210747976) (lf 6107553867) (lf 6107553867)) (node (lf 16040911015) (lf 747678904554258444) (lf 16040911015) (lf 16040911015)) (node (lf 3375445) (lf 8117540267814424346674) (lf 3375445) (lf 3375445))) (node (node (lf 126455045701766) (lf 819754091852234776) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 1099000913752653832) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1062960569982205964) (lf 16577880275) (lf 16577880275)) (node (lf 3506559) (lf 8707773037675025088580) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 10939662382) (lf 1122313) (lf 1122313)) (node (lf 1107986675685179542) (lf 98961684070440) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 104575551798932480008470554) (lf 1062970465587028060) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513900345131228) (lf 9003056024455457079316) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99516339626117) (lf 2684551184) (lf 99516339626117) (lf 99516339626117)) (node (lf 98530627489893313900199942) (lf 8265042163909842763828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942181) (lf 8560090965708674318344) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 7231925408891845099558) (lf 3408159) (lf 3408159))) (node (node (lf 120957017759892) (lf 981894675969933328) (lf 120957017759892) (lf 120957017759892)) (node (lf 6241738821) (lf 1008919573745631310) (lf 6241738821) (lf 6241738821)) (node (lf 128108541542600) (lf 107756703219724) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490139) (lf 7969876246530466807864) (lf 3490139) (lf 3490139))) (node (node (lf 15772115115) (lf 963883575726948376) (lf 15772115115) (lf 15772115115)) (node (lf 51132995625029) (lf 81370236092436) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187076642734132) (lf 828743699055018004) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 109964249595920) (lf 9003074065242245660740) (lf 109964249595920) (lf 109964249595920))))) (node (node (node (node (lf 155659) (lf 100066497314840) (lf 8560280157574954451026) (lf 155659)) (node (lf 8929043885775664726162) (lf 810733698323644444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 801731999512805414) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 7231925398996240449556) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5033517067) (lf 963872585778118714) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550665754) (lf 109959216431144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 666607514057605128) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 1098976173398310948) (lf 2056439) (lf 2056439))) (node (node (lf 31337759301641) (lf 963856087935844368) (lf 31337759301641) (lf 31337759301641)) (node (lf 4899528713) (lf 8265123229802647207990) (lf 4899528713) (lf 4899528713)) (node (lf 1876069) (lf 8560172030501967134728) (lf 1876069) (lf 1876069)) (node (lf 3326259) (lf 7748542329347709157414) (lf 3326259) (lf 3326259))) (node (node (lf 2214830105) (lf 1135024762163740688) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717199) (lf 981902374027870294) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 882806686598234124) (lf 16846250155) (lf 16846250155)) (node (lf 3375473) (lf 972885277557686332) (lf 3375473) (lf 3375473)))) (node (node (node (lf 872488965) (lf 878301993364799516) (lf 872488965) (lf 872488965)) (node (lf 64325524332597) (lf 900805694897848348) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106603593) (lf 990899676537126980) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599003) (lf 1044916484390223892) (lf 16980599003) (lf 16980599003))) (node (node (lf 113259295359110) (lf 113262784872526) (lf 113259295359110) (lf 113259295359110)) (node (lf 1423205656064114740) (lf 123153356161064) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 8389369885) (lf 801715503818375176) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 972885277557686308) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 8053391376) (lf 10537361547) (lf 10537361547)) (node (lf 119310502125705) (lf 1008916274136907848) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 9002956938666584981512) (lf 16443547845) (lf 16443547845)) (node (lf 3162439) (lf 9002839868166017318962) (lf 3162439) (lf 3162439))) (node (node (lf 1466531) (lf 109955994943512) (lf 1466531) (lf 1466531)) (node (lf 7583948817) (lf 74773166129160) (lf 7583948817) (lf 7583948817)) (node (lf 7584194665) (lf 972885277557686284) (lf 7584194665) (lf 7584194665)) (node (lf 3219847) (lf 1062977062656868412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 119857706909736) (lf 2617368583) (lf 2617368583)) (node (lf 1499191) (lf 8265123215508996046876) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 1098989367538212938) (lf 53332287234073) (lf 53332287234073)) (node (lf 114852675792889672658419804) (lf 9002920916466635718676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013756563) (lf 119859854573658) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 8053751854) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 7748380183268449107976) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 990910671452045348) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569877) (lf 981883680853491728) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291233317385788735498) (lf 1135017065582624840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 882786895388639244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408215) (lf 9003074055346641010738) (lf 3408215) (lf 3408215))) (node (node (lf 22542605918217) (lf 98963563118616) (lf 22542605918217) (lf 22542605918217)) (node (lf 102157552558725185994768402) (lf 97862910623756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 1098993765584617484) (lf 16309182643) (lf 16309182643)) (node (lf 89620666875920) (lf 8560235113882099269700) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 22541666230281) (lf 837768497676632116) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772813337) (lf 1135006070465789992) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139091) (lf 1099008059235991647) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548161054703836) (lf 828753594659684388) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 98966046916740) (lf 109955994812432) (lf 98966046916740) (lf 98966046916740)) (node (lf 127007486189767) (lf 963869282075836468) (lf 127007486189767) (lf 127007486189767)) (node (lf 106994141370981130044981282) (lf 7969822176946659196936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 7231952430489609371686) (lf 3178789) (lf 3178789))) (node (node (lf 221199) (lf 1135017065582231568) (lf 221199) (lf 221199)) (node (lf 6241738765) (lf 1135020364117442638) (lf 6241738765) (lf 6241738765)) (node (lf 15638249672) (lf 118753161674764) (lf 15638249672) (lf 15638249672)) (node (lf 3440993) (lf 9002893914660080746552) (lf 3440993) (lf 3440993))) (node (node (lf 11142328850567594852366) (lf 117653516222488) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 46734814781461) (lf 909808494965243924) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980596) (lf 945837291111481364) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 117658683621392) (lf 8707854103567829532742) (lf 117658683621392) (lf 117658683621392))))) (node (node (node (node (lf 1204357) (lf 13086916632) (lf 9003074072938827055186) (lf 1204357)) (node (lf 33538930286643) (lf 963856087935942684) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415315) (lf 882803389875388466) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943320) (lf 9002812830075578630164) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13624369291) (lf 107214866874426) (lf 13624369291) (lf 13624369291)) (node (lf 138001260109979) (lf 113257214492712) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369947) (lf 666607515668217864) (lf 8389369947) (lf 8389369947)) (node (lf 1153058960071049438) (lf 990893079265738788) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 84626873552489231146975240) (lf 85769960259600) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7047028805) (lf 1135007169977974838) (lf 7047028805) (lf 7047028805)) (node (lf 7047258149) (lf 7969885227341442498568) (lf 7047258149) (lf 7047258149)) (node (lf 3522871) (lf 8560262118987189125158) (lf 3522871) (lf 3522871))) (node (node (lf 6509830169) (lf 123152819290128) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998050958) (lf 1008923972329013334) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13429788193594314408036) (lf 1044936275599491084) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178869) (lf 945864778902454332) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1409392645) (lf 1008895937198424092) (lf 1409392645) (lf 1409392645)) (node (lf 33538661720085) (lf 927827292662120476) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 909835982755938374) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 7748515297854340235284) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 7516880931) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 138546787581992) (lf 516151) (lf 516151)) (node (lf 139103322218653) (lf 909801896485879816) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326211) (lf 1098986069003108388) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 109955994992656) (lf 14698111123) (lf 14698111123)) (node (lf 128106595131529) (lf 8043744296414825070664) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 9002983960264349253640) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 1098976173398392882) (lf 3342663) (lf 3342663))) (node (node (lf 88255274414891845003001860) (lf 123151745089560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 925793) (lf 747672311309844488) (lf 925793) (lf 925793)) (node (lf 8255348851) (lf 1098986069003108364) (lf 8255348851) (lf 8255348851)) (node (lf 3441021) (lf 7969885260326791331908) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11208302727) (lf 7516741672) (lf 11208302727) (lf 11208302727)) (node (lf 101717107957927) (lf 85769960947740) (lf 101717107957927) (lf 101717107957927)) (node (lf 103971162662587912732344344) (lf 1062964968028889170) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 114852675792886373586534460) (lf 9002956945263654748180) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29139004497941) (lf 123156242038880) (lf 29139004497941) (lf 29139004497941)) (node (lf 125907571875973) (lf 123152819290158) (lf 125907571875973) (lf 125907571875973)) (node (lf 106390194929471084095537184) (lf 8707610875103090622472) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3424537) (lf 1044956066809085988) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 1135006070465789968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173398212802) (lf 113257214541902) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642313) (lf 972858889278226444) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178841) (lf 945857082320977976) (lf 3178841) (lf 3178841))) (node (node (lf 57727112241161) (lf 100063611633688) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361377491) (lf 111057050353676) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 1098997064119549964) (lf 68727597867093) (lf 68727597867093)) (node (lf 10939121680) (lf 8560262135479863541828) (lf 10939121680) (lf 10939121680)))) (node (node (node (lf 79791760605864921497911300) (lf 1008905283517022260) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524279136281) (lf 963870381587218472) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139035) (lf 765686706262343688) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056879) (lf 972868784883023908) (lf 1056879) (lf 1056879))) (node (node (lf 3691192343) (lf 119852807421968) (lf 3691192343) (lf 3691192343)) (node (lf 127008023109831) (lf 963869283820683316) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 9002839845076273135624) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 9002839861568947552294) (lf 3309861) (lf 3309861))) (node (node (lf 778263) (lf 113257751363600) (lf 778263) (lf 778263)) (node (lf 565261) (lf 117655797940308) (lf 565261) (lf 565261)) (node (lf 7315742795) (lf 134148203511820) (lf 7315742795) (lf 7315742795)) (node (lf 3539297) (lf 8117540271112959230008) (lf 3539297) (lf 3539297))) (node (node (lf 63225878470707) (lf 981902372551442456) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133264076821) (lf 1044916484390510612) (lf 51133264076821) (lf 51133264076821)) (node (lf 138554908639412) (lf 1062930883167944724) (lf 138554908639412) (lf 138554908639412)) (node (lf 123158389325840) (lf 7969939306820854759498) (lf 123158389325840) (lf 123158389325840))))) (node (node (node (node (lf 1204359) (lf 123158389325848) (lf 8707908156658962727000) (lf 1204359)) (node (lf 33538661834789) (lf 819740897712652316) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 118753631862844) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 8117396136133673811988) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1946296333) (lf 963880284506996808) (lf 1946296333) (lf 1946296333)) (node (lf 137451504287898) (lf 8053751848) (lf 137451504287898) (lf 137451504287898)) (node (lf 68725987057749) (lf 7748299118475156291592) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034801) (lf 107756703416356) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252200188107210760) (lf 102258474024976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 57729259970569) (lf 102262635364410) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 7748542312855034740744) (lf 7852564549) (lf 7852564549)) (node (lf 3277117) (lf 8707908129171172032550) (lf 3277117) (lf 3277117))) (node (node (lf 1843361) (lf 138546787516432) (lf 1843361) (lf 1843361)) (node (lf 794703) (lf 1135024762164019286) (lf 794703) (lf 794703)) (node (lf 1957999) (lf 111055640952844) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 972892974139195452) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 89620667629596) (lf 4630683653) (lf 4630683653)) (node (lf 101716973740181) (lf 85769423847452) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882073) (lf 1044943972181205062) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 8707745989688981749780) (lf 2072701) (lf 2072701))) (node (node (lf 5570207763) (lf 981902379597906006) (lf 5570207763) (lf 5570207763)) (node (lf 17181376672) (lf 109956800512046) (lf 17181376672) (lf 17181376672)) (node (lf 138553297944732) (lf 1044909887320260616) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326217) (lf 972888576092618788) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 123151745138704) (lf 1286173) (lf 1286173)) (node (lf 1044945627757707400) (lf 8265123239698251857992) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577798375) (lf 8707908112678497615880) (lf 16577798375) (lf 16577798375)) (node (lf 3195219) (lf 9002893911361545863218) (lf 3195219) (lf 3195219))) (node (node (lf 30239724199943) (lf 5637521432) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510157841) (lf 972852292678778888) (lf 6510157841) (lf 6510157841)) (node (lf 16577896691) (lf 945866977925742604) (lf 16577896691) (lf 16577896691)) (node (lf 3383707) (lf 7748542345840383574084) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 100066497314862) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 7516569640) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564376776) (lf 1062968266563772504) (lf 14564376776) (lf 14564376776)) (node (lf 141304224719085) (lf 9002983966861419020308) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 46732801187861) (lf 13087211632) (lf 46732801187861) (lf 46732801187861)) (node (lf 1026930679425286276) (lf 837768494254080052) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976714764448) (lf 8560054936911655288840) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391773) (lf 1099008059235991588) (lf 3391773) (lf 3391773))) (node (node (lf 87971467575444) (lf 1135007169977434128) (lf 87971467575444) (lf 87971467575444)) (node (lf 614469) (lf 963883577471844430) (lf 614469) (lf 614469)) (node (lf 108807751488355205487820872) (lf 1098959680723648524) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342681) (lf 1062950674377441336) (lf 3342681) (lf 3342681))) (node (node (lf 57728185999369) (lf 981894675969933336) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970752647314) (lf 120952655151116) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389300) (lf 1099005860212703244) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 100066497314832) (lf 8707854102468317904964) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 9195012228) (lf 107214598209590) (lf 9195012228) (lf 9195012228)) (node (lf 66524279021593) (lf 100063611633704) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 891787497707765768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 1098969576328445988) (lf 1007711) (lf 1007711))) (node (node (lf 14429642899) (lf 138546786795536) (lf 14429642899) (lf 14429642899)) (node (lf 8486466154191170060422) (lf 1135006070466281524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 1044909887320457224) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 1098969576328626214) (lf 3162411) (lf 3162411))) (node (node (lf 1319063) (lf 123151745450000) (lf 1319063) (lf 1319063)) (node (lf 7315628101) (lf 1135026961187029076) (lf 7315628101) (lf 7315628101)) (node (lf 7181262891) (lf 972868784883023884) (lf 7181262891) (lf 7181262891)) (node (lf 3342691) (lf 8560280143281303289912) (lf 3342691) (lf 3342691))) (node (node (lf 100617462112403) (lf 1135024762163740696) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045637) (lf 108858027065380) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 7231871355800711905300) (lf 7986667575) (lf 7986667575)) (node (lf 10939727888) (lf 8117540281008563880010) (lf 10939727888) (lf 10939727888)))))) (node (node (node (node (node (lf 155653) (lf 10939121688) (lf 9003056054142271029322) (lf 155653)) (node (lf 133603213631667) (lf 8053981208) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632852) (lf 129749620351012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 9002758786880050085908) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 100066497855542) (lf 2885787659) (lf 2885787659)) (node (lf 67624059232307) (lf 109956800512040) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810525) (lf 1044909887320064008) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 972875381952888868) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 900805692213133328) (lf 13745439023113) (lf 13745439023113)) (node (lf 40136939708425) (lf 8265069186607118663734) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 7748515291257270468616) (lf 1990819) (lf 1990819)) (node (lf 3162419) (lf 8707745999584586399782) (lf 3162419) (lf 3162419))) (node (node (lf 1237135) (lf 1008923970718318608) (lf 1237135) (lf 1237135)) (node (lf 5302214727) (lf 138546787516500) (lf 5302214727) (lf 5302214727)) (node (lf 16040943819) (lf 97860561813516) (lf 16040943819) (lf 16040943819)) (node (lf 3342697) (lf 891820483057057852) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597587) (lf 89620666974236) (lf 9003074078436385194076) (lf 1597587)) (node (lf 64324987412501) (lf 7600959364060951412764) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 909834883244310596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 909808493555843092) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 1008919577168183374) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860061) (lf 1008926169741606952) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369941) (lf 9002677715489687502856) (lf 8389369941) (lf 8389369941)) (node (lf 2105569) (lf 134148203708452) (lf 2105569) (lf 2105569))) (node (node (lf 6107127819) (lf 119852807553040) (lf 6107127819) (lf 6107127819)) (node (lf 128106595147973) (lf 927851481917931592) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 7969939270536971042824) (lf 15638241477) (lf 15638241477)) (node (lf 3260741) (lf 8560172049193664806954) (lf 3260741) (lf 3260741))) (node (node (lf 417827) (lf 85769960259608) (lf 417827) (lf 417827)) (node (lf 5302198289) (lf 1135030259722092640) (lf 5302198289) (lf 5302198289)) (node (lf 131407344877774) (lf 134148203708428) (lf 131407344877774) (lf 131407344877774)) (node (lf 3506553) (lf 1062968266563715132) (lf 3506553) (lf 3506553)))) (node (node (node (lf 107762072748165) (lf 102265520603176) (lf 107762072748165) (lf 107762072748165)) (node (lf 134152768102578) (lf 963856089681149980) (lf 134152768102578) (lf 134152768102578)) (node (lf 48933972287513) (lf 990902975072010314) (lf 48933972287513) (lf 48933972287513)) (node (lf 68727329366077) (lf 7748542319452104507412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161191059) (lf 117660831383638) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 117653516222510) (lf 680003) (lf 680003)) (node (lf 778327) (lf 6789149491433807593480) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 972892974139195428) (lf 3490065) (lf 3490065))) (node (node (lf 33537319477261) (lf 927840484519739408) (lf 33537319477261) (lf 33537319477261)) (node (lf 7181295691) (lf 1008916275747618888) (lf 7181295691) (lf 7181295691)) (node (lf 16577781959) (lf 801722100888010764) (lf 16577781959) (lf 16577781959)) (node (lf 3391829) (lf 9002983983354093436978) (lf 3391829) (lf 3391829))) (node (node (lf 1035927981061849222) (lf 900818886352863256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618231379) (lf 81370235961356) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1098989367538040844) (lf 16577880243) (lf 16577880243)) (node (lf 3539327) (lf 9002920942854914785348) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13745036271623) (lf 10939727918) (lf 13745036271623) (lf 13745036271623)) (node (lf 1107986125593821334) (lf 963869282075574312) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608357357961242) (lf 1098999263142862940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975724) (lf 9003074038853966594068) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 810733704834072708) (lf 3087204368) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 98531217785703672605851654) (lf 900818889037381684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876647) (lf 9002812823478508863496) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 8560090982201348735014) (lf 3440927) (lf 3440927))) (node (node (lf 270359) (lf 1008916274136809488) (lf 270359) (lf 270359)) (node (lf 7315480645) (lf 1008919574282502222) (lf 7315480645) (lf 7315480645)) (node (lf 15638249700) (lf 108856349065228) (lf 15638249700) (lf 15638249700)) (node (lf 3318163) (lf 8117450199120411656248) (lf 3318163) (lf 3318163))) (node (node (lf 1053944578863022218) (lf 981897974504865816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045651) (lf 81370236289044) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576181) (lf 81367887282196) (lf 139104664576181) (lf 139104664576181)) (node (lf 113262784528400) (lf 8560235114981610897478) (lf 113262784528400) (lf 113262784528400))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214597963800) (lf 8707854110164899299410) (lf 77978150488493595035746308)) (node (lf 8929061900174174208146) (lf 819740897712603164) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215151126) (lf 882796792805621798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 7969795161945964691476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476787339) (lf 1008908582051905594) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558541550600218) (lf 1135017065582231592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869909) (lf 6124985639985762959368) (lf 6241869909) (lf 6241869909)) (node (lf 2056431) (lf 101159096746020) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 981870486713761808) (lf 31337759285257) (lf 31337759285257)) (node (lf 48933166964745) (lf 1008906379606097974) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 8707745983091911983112) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 8560199068592405823526) (lf 3359031) (lf 3359031))) (node (node (lf 2214830097) (lf 1008926169741606928) (lf 2214830097) (lf 2214830097)) (node (lf 131405532684431) (lf 981902374564741206) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 909828284765110284) (lf 15772246187) (lf 15772246187)) (node (lf 3441009) (lf 1044942872669356092) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409359877) (lf 927848736091652124) (lf 1409359877) (lf 1409359877)) (node (lf 31339638464533) (lf 900805695434719260) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 1044942872669577284) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980598971) (lf 1062930883168141332) (lf 16980598971) (lf 16980598971))) (node (node (lf 1140957193) (lf 117660831105108) (lf 1140957193) (lf 1140957193)) (node (lf 11658900734477227950108) (lf 1135030259721961512) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 139103322218715) (lf 828737101985251336) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227907) (lf 990899676335603748) (lf 3227907) (lf 3227907))) (node (node (lf 12550643867) (lf 138546786926608) (lf 12550643867) (lf 12550643867)) (node (lf 128106595147913) (lf 109958679658568) (lf 128106595147913) (lf 128106595147913)) (node (lf 1099008067021611204) (lf 8117540244724680163336) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3211591) (lf 882803388063383602) (lf 3211591) (lf 3211591))) (node (node (lf 10773132748219717271556) (lf 5637472280) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 794697) (lf 666607518017028104) (lf 794697) (lf 794697)) (node (lf 13577380161132323242088) (lf 990899676335603724) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375485) (lf 1099005860212703292) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4765048839) (lf 123156241842216) (lf 4765048839) (lf 4765048839)) (node (lf 65424633258007) (lf 9298140883638609985564) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526963769369) (lf 972892974609006674) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672658288700) (lf 7969939277134040809492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161240211) (lf 119859854639194) (lf 14161240211) (lf 14161240211)) (node (lf 1728707) (lf 117655261069358) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 7969741112153366380552) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 1044953867785797668) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569869) (lf 1008905279020367888) (lf 51131384569869) (lf 51131384569869)) (node (lf 129207314800843) (lf 963883575726997582) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 891794094777597964) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 882806686598266936) (lf 3424599) (lf 3424599))) (node (node (lf 57727112241189) (lf 900819985864507416) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438002440724053245970) (lf 6375833612) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 990910671452045324) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 107212852920336) (lf 8707809066472044118084) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 40133852274697) (lf 900827139937992756) (lf 40133852274697) (lf 40133852274697)) (node (lf 66524279136309) (lf 837769590141796392) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439131) (lf 666607512983797768) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609204256988) (lf 91263491948580) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 810733704834072708) (lf 113254932348944) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 113812943986823) (lf 1008905279020630068) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892581) (lf 8117396129536604045320) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 7969822193439333613606) (lf 3195173) (lf 3195173))) (node (node (lf 516123) (lf 113255335444496) (lf 516123) (lf 516123)) (node (lf 7315480589) (lf 981902372551442516) (lf 7315480589) (lf 7315480589)) (node (lf 15638233288) (lf 120952453365772) (lf 15638233288) (lf 15638233288)) (node (lf 3473761) (lf 8707773031077955321912) (lf 3473761) (lf 3473761))) (node (node (lf 11142328850567594819598) (lf 123151745450008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158293) (lf 945837291984273428) (lf 64327135158293) (lf 64327135158293)) (node (lf 138554908754100) (lf 972858889278357524) (lf 138554908754100) (lf 138554908754100)) (node (lf 119857706909712) (lf 8707908146763358076998) (lf 119857706909712) (lf 119857706909712))))) (node (node (node (node (lf 1335429) (lf 117658683621400) (lf 8560280160873489334360) (lf 1335429)) (node (lf 31339638579237) (lf 981870486713860124) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 972875382422962226) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 828743699323617300) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624500363) (lf 102265521111098) (lf 13624500363) (lf 13624500363)) (node (lf 138001260044443) (lf 117653516222504) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869853) (lf 7231790284410349322248) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 1044936275599491108) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054144109948558278664) (lf 3087335440) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4899512329) (lf 900822187572265018) (lf 4899512329) (lf 4899512329)) (node (lf 7852630117) (lf 8560181037701221892104) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 8707836071577133973542) (lf 3359035) (lf 3359035))) (node (node (lf 6509830161) (lf 123153356161040) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998018190) (lf 9298167937122211463254) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980484331) (lf 1062950674377408524) (lf 16980484331) (lf 16980484331)) (node (lf 3195253) (lf 1062958370958917692) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2483134469) (lf 1008913529384468508) (lf 2483134469) (lf 2483134469)) (node (lf 64325524299813) (lf 963856087936303132) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332287348761) (lf 945864779774967878) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250171) (lf 7969876226739257507860) (lf 16846250171) (lf 16846250171))) (node (node (lf 1543675923) (lf 13087146068) (lf 1543675923) (lf 1543675923)) (node (lf 516143) (lf 1008906378532012078) (lf 516143) (lf 516143)) (node (lf 138553499295962) (lf 945830694041714696) (lf 138553499295962) (lf 138553499295962)) (node (lf 3178761) (lf 1044943972181000228) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 113254932529168) (lf 14698111115) (lf 14698111115)) (node (lf 128107668906121) (lf 8265105225299742343240) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 8560280116893024223240) (lf 7449927719) (lf 7449927719)) (node (lf 3162443) (lf 7305793456577180106802) (lf 3162443) (lf 3162443))) (node (node (lf 10773348927598900822020) (lf 7516520472) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 794641) (lf 882780300131205128) (lf 794641) (lf 794641)) (node (lf 7852679251) (lf 1044943972181000204) (lf 7852679251) (lf 7852679251)) (node (lf 3506557) (lf 8560181070686570725444) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13355786375) (lf 13087146024) (lf 13355786375) (lf 13355786375)) (node (lf 101717107957911) (lf 98959536537640) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 1098993765584724050) (lf 123709622509769) (lf 123709622509769)) (node (lf 139105067245805) (lf 8117540251321749930004) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46731190542357) (lf 123158389522528) (lf 46731190542357) (lf 46731190542357)) (node (lf 125357748953282) (lf 8053981230) (lf 125357748953282) (lf 125357748953282)) (node (lf 141302345474265) (lf 9002758780282980319240) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490073) (lf 1062970465587003428) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280076) (lf 100061195714576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 981897982089117834) (lf 113257751412814) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642281) (lf 990873288056143884) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211609) (lf 972878680487854136) (lf 3211609) (lf 3211609))) (node (node (lf 31338833158153) (lf 1135007169977434136) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089990970954113218) (lf 115455096930316) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867061) (lf 1044956066809085964) (lf 68727597867061) (lf 68727597867061)) (node (lf 13086605328) (lf 8707836088069808390212) (lf 13086605328) (lf 13086605328)))) (node (node (node (lf 79791760605869319544422404) (lf 98966986162228) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339638497305) (lf 981884780365135912) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003407855819) (lf 828737101985054728) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 990883183660941348) (lf 1056863) (lf 1056863))) (node (node (lf 5838675991) (lf 123151744958480) (lf 5838675991) (lf 5838675991)) (node (lf 118211393151111) (lf 981883682330198068) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876131) (lf 882780298319200264) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 882796790993616934) (lf 3326245) (lf 3326245))) (node (node (lf 516111) (lf 1135020364117164048) (lf 516111) (lf 516111)) (node (lf 893021) (lf 1135024762163740756) (lf 893021) (lf 893021)) (node (lf 7315742763) (lf 828753594659684364) (lf 7315742763) (lf 7315742763)) (node (lf 3162467) (lf 8560262128882793775160) (lf 3162467) (lf 3162467))) (node (node (lf 92487031301390908245950482) (lf 1008923970718318616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 1062930883168428052) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 1098959680723779604) (lf 2023543) (lf 2023543)) (node (lf 10939662352) (lf 8117513259410799607882) (lf 10939662352) (lf 10939662352))))) (node (node (node (node (lf 1335431) (lf 10939662360) (lf 9003056061838852423768) (lf 1335431)) (node (lf 33538661834773) (lf 85769423536156) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571270) (lf 120952655151164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 8707691946493453205524) (lf 2056315) (lf 2056315))) (node (node (lf 9887580933094851559428) (lf 981894680869027912) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 137451504222362) (lf 138546787287080) (lf 137451504222362) (lf 137451504222362)) (node (lf 53332555767837) (lf 7969660047360073564168) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034785) (lf 118753161871396) (lf 8658034785) (lf 8658034785))) (node (node (lf 84628054252200188107194376) (lf 109955994943504) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7047159881) (lf 927851480038883400) (lf 7047159881) (lf 7047159881)) (node (lf 7852564517) (lf 7969903241739952013320) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 9003056034351061729318) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 138546787581968) (lf 1335331) (lf 1335331)) (node (lf 925775) (lf 1008926170815397978) (lf 925775) (lf 925775)) (node (lf 7584211023) (lf 115454224334860) (lf 7584211023) (lf 7584211023)) (node (lf 3375481) (lf 1044950569250865212) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 107212853674012) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025331) (lf 85769960718364) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287332425) (lf 1062958370959122502) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727732084845) (lf 9002893894868871446548) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570453523) (lf 1008923975214694486) (lf 5570453523) (lf 5570453523)) (node (lf 1597507) (lf 1008916274136809518) (lf 1597507) (lf 1597507)) (node (lf 138553499295900) (lf 1062924286098178056) (lf 138553499295900) (lf 138553499295900)) (node (lf 3244301) (lf 990902974870536228) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 7516569616) (lf 15944730714125) (lf 15944730714125)) (node (lf 8560262138234951729288) (lf 981894677446475848) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 9003056017858387312648) (lf 15638257863) (lf 15638257863)) (node (lf 3277139) (lf 9002902918560800620594) (lf 3277139) (lf 3277139))) (node (node (lf 88859811120682653817520134) (lf 123151745138712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583899665) (lf 1044909887320743944) (lf 7583899665) (lf 7583899665)) (node (lf 16846332147) (lf 972888576092618764) (lf 16846332147) (lf 16846332147)) (node (lf 3408255) (lf 7969903274725300846660) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13355901063) (lf 102265520603182) (lf 13355901063) (lf 13355901063)) (node (lf 828762948696850582) (lf 819754091852234792) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15034163400) (lf 1062972122102333528) (lf 15034163400) (lf 15034163400)) (node (lf 141304224719069) (lf 8560280123490093989908) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980840614172431630340) (lf 138549404860528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 125357547602052) (lf 9297996781644673400884) (lf 125357547602052) (lf 125357547602052)) (node (lf 9445746397716005191840) (lf 9002776794681489833992) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473693) (lf 7231889380094826070054) (lf 3473693) (lf 3473693))) (node (node (lf 990879889489084564) (lf 102260219002896) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 761931) (lf 963883578008715342) (lf 761931) (lf 761931)) (node (lf 108807456308923179341512744) (lf 91262015537164) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359067) (lf 1098979471933276216) (lf 3359067) (lf 3359067))) (node (node (lf 10920940896786378440712) (lf 1008916274136809496) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48933972369477) (lf 127550328922124) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676557187077582258228) (lf 1099008059235991564) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 107214597963792) (lf 9003002007648207601732) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 109960357789828) (lf 1008906383028650038) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416639157) (lf 1135007169977434152) (lf 12416639157) (lf 12416639157)) (node (lf 8191345281055680184474) (lf 909801896485683208) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 1044928579017981988) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 85764591550480) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489704943750) (lf 900819986669961270) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892515) (lf 1062924286098374664) (lf 1892515) (lf 1892515)) (node (lf 3244331) (lf 7453367402570055188518) (lf 3244331) (lf 3244331))) (node (node (lf 1319055) (lf 7516880912) (lf 1319055) (lf 1319055)) (node (lf 6241689613) (lf 123152819290196) (lf 6241689613) (lf 6241689613)) (node (lf 16040960235) (lf 1044926379994693644) (lf 16040960235) (lf 16040960235)) (node (lf 3178857) (lf 9003002001051137835064) (lf 3178857) (lf 3178857))) (node (node (lf 133602945179827) (lf 1008926169741606936) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995510293) (lf 111057050353700) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 7748380189865518874644) (lf 16577880279) (lf 16577880279)) (node (lf 13087211536) (lf 8707836091368343273546) (lf 13087211536) (lf 13087211536)))))) (node (node (node (node (node (lf 90119) (lf 98966985670680) (lf 9003074068540780544074) (lf 90119)) (node (lf 6863008549520194945170) (lf 138546787516440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400518164) (lf 129749620613156) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1112522164304265398) (lf 6789203541226405904404) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5033271307) (lf 900827140340645946) (lf 5033271307) (lf 5033271307)) (node (lf 33539064422427) (lf 1008916274136809512) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555817045) (lf 1062924286097981448) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 1044932977064558628) (lf 2105591) (lf 2105591))) (node (node (lf 31337759301653) (lf 927827290380009488) (lf 31337759301653) (lf 31337759301653)) (node (lf 5973286983) (lf 1008906378532257846) (lf 5973286983) (lf 5973286983)) (node (lf 1597603) (lf 7969876220142187741192) (lf 1597603) (lf 1597603)) (node (lf 3227955) (lf 9002893904764476096550) (lf 3227955) (lf 3227955))) (node (node (lf 999887088542466190) (lf 117655261069328) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 131405532717255) (lf 138546787582036) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 1044932977064558604) (lf 16040943787) (lf 16040943787)) (node (lf 3244397) (lf 909834881834975292) (lf 3244397) (lf 3244397)))) (node (node (node (lf 7158066364012550996100) (lf 89620667023388) (lf 9003074085033454960744) (lf 7158066364012550996100)) (node (lf 33538930286629) (lf 900805693018800156) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 945863680263340100) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 972858889278554132) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 1008919579315667022) (lf 13892706443) (lf 13892706443)) (node (lf 68723570810909) (lf 119854284357672) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241820701) (lf 747672307484622856) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 909834881834975268) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 123151745089552) (lf 6107389979) (lf 6107389979)) (node (lf 110514274869385) (lf 963880277192114248) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 8117513223126915891208) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 9003056036550084984874) (lf 3293509) (lf 3293509))) (node (node (lf 1368227) (lf 98959536488472) (lf 1368227) (lf 1368227)) (node (lf 7584096335) (lf 1135030259722158176) (lf 7584096335) (lf 7584096335)) (node (lf 62129856946281) (lf 909834881834975244) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539321) (lf 1098997064119550012) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2617319431) (lf 109964249595944) (lf 2617319431) (lf 2617319431)) (node (lf 134152566751380) (lf 963856090218020892) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426865689) (lf 1044946171204460618) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727329235005) (lf 8560199058696801173524) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013723795) (lf 1008926174237950042) (lf 12013723795) (lf 12013723795)) (node (lf 1614019) (lf 123151745450030) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 747672308961034248) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 990907372917112868) (lf 3178773) (lf 3178773))) (node (node (lf 33537050976269) (lf 98961684070416) (lf 33537050976269) (lf 33537050976269)) (node (lf 6107521035) (lf 109959216758856) (lf 6107521035) (lf 6107521035)) (node (lf 16577781927) (lf 828743699054886924) (lf 16577781927) (lf 16577781927)) (node (lf 3424597) (lf 9003001997752602951730) (lf 3424597) (lf 3424597))) (node (node (lf 1035927981061849222) (lf 98961684070424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618214931) (lf 122605478772748) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 1044950569250865164) (lf 16846315731) (lf 16846315731)) (node (lf 109964249595939) (lf 7969939303522319876164) (lf 109964249595939) (lf 109964249595939)))) (node (node (node (lf 22541666164743) (lf 138549404860462) (lf 22541666164743) (lf 22541666164743)) (node (lf 1515577) (lf 1008905279020367912) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 1062977062656868447) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975708) (lf 765703198936973348) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85771907383428) (lf 98959536357392) (lf 85771907383428) (lf 85771907383428)) (node (lf 98531217821732469624815622) (lf 9298059832039456702516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942183) (lf 828737102253850632) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 9002812839971183280166) (lf 3490079) (lf 3490079))) (node (node (lf 778273) (lf 109958679560208) (lf 778273) (lf 778273)) (node (lf 5033730061) (lf 9298167932724164952142) (lf 5033730061) (lf 5033730061)) (node (lf 128108541542600) (lf 111055640756236) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375457) (lf 8560172056890246201400) (lf 3375457) (lf 3375457))) (node (node (lf 1941675) (lf 1008919572671741976) (lf 1941675) (lf 1941675)) (node (lf 51132995624981) (lf 882786897200971796) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461493) (lf 882786895388770324) (lf 139104664461493) (lf 139104664461493)) (node (lf 10939432976) (lf 8560262136579375169606) (lf 10939432976) (lf 10939432976))))) (node (node (node (node (lf 1106053) (lf 102265520603160) (lf 9003002015344788996178) (lf 1106053)) (node (lf 8929061901273685835922) (lf 837755296490520604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215052822) (lf 1044926379995160614) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 8560090972305744085012) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13624270987) (lf 1008913531397734458) (lf 13624270987) (lf 13624270987)) (node (lf 102816351084699) (lf 981897974504865832) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 6272559592575707807752) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 882806686598234148) (lf 2023663) (lf 2023663))) (node (node (lf 48929945329673) (lf 1008892084880637968) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729259986953) (lf 100063612108854) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 8707773021182350671910) (lf 3424567) (lf 3424567))) (node (node (lf 6509830173) (lf 119854284357648) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998051014) (lf 9298140915524447191126) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941613) (lf 972878680487821324) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 1062957271447273532) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 963859940924637212) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864357) (lf 7896134290838605381660) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603545) (lf 1062957271447494724) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315739) (lf 1098959680723976212) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214731789) (lf 123156241842260) (lf 2214731789) (lf 2214731789)) (node (lf 1423205656064065564) (lf 8053981224) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 123709890977949) (lf 74770817515528) (lf 123709890977949) (lf 123709890977949)) (node (lf 3285391) (lf 1044942872669356068) (lf 3285391) (lf 3285391))) (node (node (lf 14698127515) (lf 98959536537616) (lf 14698127515) (lf 14698127515)) (node (lf 128107668906181) (lf 109959216529480) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 8560262102494514708488) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 972875381952970802) (lf 3260743) (lf 3260743))) (node (node (lf 10773348927599102173218) (lf 117653515862040) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 925769) (lf 1004384089891045384) (lf 925769) (lf 925769)) (node (lf 1990771) (lf 1044942872669356044) (lf 1990771) (lf 1990771)) (node (lf 3391869) (lf 1099008059235991612) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9597689991) (lf 7516520483) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855638) (lf 1008892085954936860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426767385) (lf 990907373118521426) (lf 66526426767385) (lf 66526426767385)) (node (lf 114852675792889672121417788) (lf 8117513229723985657876) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161436819) (lf 123156241973344) (lf 14161436819) (lf 14161436819)) (node (lf 1613893) (lf 1135024762163740718) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 8117315064743311228936) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 1062968266563715108) (lf 3375385) (lf 3375385))) (node (node (lf 85835946946058649289785356) (lf 98963563118608) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 120410416439435) (lf 981897974504915022) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500754985) (lf 909808493555515404) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473751) (lf 891813885987225656) (lf 3473751) (lf 3473751))) (node (node (lf 31338833174537) (lf 981884780365135896) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020455122562727954) (lf 107758515421196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 1044953867785797644) (lf 2007157) (lf 2007157)) (node (lf 10939072528) (lf 9002956971651933814852) (lf 10939072528) (lf 10939072528)))) (node (node (node (lf 40134926016521) (lf 927848737702264884) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772715033) (lf 900819985864507432) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139083) (lf 74769206706184) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 882796790993436708) (lf 1056891) (lf 1056891))) (node (node (lf 98966516703364) (lf 5637341200) (lf 98966516703364) (lf 98966516703364)) (node (lf 127008023060679) (lf 98963563380788) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 8560117987306438590472) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 8560118003799113007142) (lf 3227941) (lf 3227941))) (node (node (lf 778267) (lf 1008919572671741968) (lf 778267) (lf 778267)) (node (lf 761925) (lf 1008923970718318676) (lf 761925) (lf 761925)) (node (lf 1925227) (lf 127550328438796) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 8117513249515194957880) (lf 3490145) (lf 3490145))) (node (node (lf 1466419) (lf 7516880920) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 972858889748545556) (lf 51133264076869) (lf 51133264076869)) (node (lf 134706416615604) (lf 990873288056274964) (lf 134706416615604) (lf 134706416615604)) (node (lf 119859854393360) (lf 9003056051943247773766) (lf 119859854393360) (lf 119859854393360))))) (node (node (node (node (lf 1597573) (lf 117660831105048) (lf 8707854113463434182744) (lf 1597573)) (node (lf 31339638579221) (lf 1008892084880736284) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 882806688410271800) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643491687329514818043960) (lf 7231952420594004721684) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 909820593553129611) (lf 109956800512035) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 102816283967642) (lf 123151745450024) (lf 102816283967642) (lf 102816283967642)) (node (lf 68725718605853) (lf 7305577260705321746440) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 1062950674377408548) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107210772) (lf 98959536488464) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57730333745221) (lf 900822188109135930) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 8707754990291166740488) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 9002983976757023670310) (lf 3506491) (lf 3506491))) (node (node (lf 1319069) (lf 1135030259721961488) (lf 1319069) (lf 1319069)) (node (lf 8781650092016033906830) (lf 117655798153302) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 1098979471933243404) (lf 16980484325) (lf 16980484325)) (node (lf 3277173) (lf 1044946171204288572) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630618117) (lf 89620667564060) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299797) (lf 981870486714220572) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882121) (lf 972886377539240006) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846119099) (lf 8117450179329202356244) (lf 16846119099) (lf 16846119099))) (node (node (lf 1812111379) (lf 13087211604) (lf 1812111379) (lf 1812111379)) (node (lf 1515681) (lf 100063074762798) (lf 1515681) (lf 1515681)) (node (lf 123160135155868) (lf 972852292208590856) (lf 123160135155868) (lf 123160135155868)) (node (lf 3211529) (lf 1062958370958917668) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 5637521424) (lf 14698373275) (lf 14698373275)) (node (lf 1044953874296258756) (lf 963880279473832008) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 6912794663) (lf 8707854069482969071624) (lf 6912794663) (lf 6912794663)) (node (lf 3293521) (lf 7969876243231931924530) (lf 3293521) (lf 3293521))) (node (node (lf 1368103) (lf 8053391384) (lf 1368103) (lf 1368103)) (node (lf 925713) (lf 891787499385962504) (lf 925713) (lf 925713)) (node (lf 7852679219) (lf 1062958370958917644) (lf 7852679219) (lf 7852679219)) (node (lf 3539325) (lf 8707755023276515573828) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208351879) (lf 10939727912) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669491) (lf 5637521448) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866687688) (lf 990910671653404760) (lf 123159866687688) (lf 123159866687688)) (node (lf 139105067245789) (lf 8560262109091584475156) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46730922074117) (lf 1135030262339436640) (lf 46730922074117) (lf 46730922074117)) (node (lf 109964384813188) (lf 138546787516462) (lf 109964384813188) (lf 109964384813188)) (node (lf 123709890961569) (lf 765686707470549000) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522841) (lf 1062977062656868388) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230805) (lf 1008906378532012048) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053955576127045770) (lf 8043744299713359953998) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129453998121) (lf 1044916484389896204) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277145) (lf 990893079265771576) (lf 3277145) (lf 3277145))) (node (node (lf 57728185999397) (lf 109956800512024) (lf 57728185999397) (lf 57728185999397)) (node (lf 981902380672499858) (lf 118753631862796) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305913909) (lf 1062970465587003404) (lf 66528305913909) (lf 66528305913909)) (node (lf 98966985670672) (lf 9002983993249698086980) (lf 98966985670672) (lf 98966985670672)))) (node (node (node (lf 79791760605869320014209030) (lf 107214464221236) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 66524279119913) (lf 1008906378532012072) (lf 66524279119913) (lf 66524279119913)) (node (lf 120410684874907) (lf 74770817318920) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 1044926379994693668) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 7516389392) (lf 5838921751) (lf 5838921751)) (node (lf 8486466157489772093634) (lf 1008905280094470196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 972852292208787464) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 972868784883204134) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572614215221262) (lf 117653516222480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 761869) (lf 1008926169741606996) (lf 761869) (lf 761869)) (node (lf 7449960523) (lf 91263491948556) (lf 7449960523) (lf 7449960523)) (node (lf 3260771) (lf 8707836081472738623544) (lf 3260771) (lf 3260771))) (node (node (lf 92487031319405306755432466) (lf 117655261069336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972254741) (lf 1098959680724262932) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 6567788569145960087572) (lf 8121147479) (lf 8121147479)) (node (lf 7516741648) (lf 8707809069770579001418) (lf 7516741648) (lf 7516741648))))) (node (node (node (node (lf 1597575) (lf 13087146008) (lf 9003074076237361938520) (lf 1597575)) (node (lf 64325524299827) (lf 7379508363183486566428) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191327264458147414166) (lf 127550328922172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615723) (lf 9002839851673342902292) (lf 8389615723) (lf 8389615723))) (node (node (lf 1171471) (lf 981894683016511560) (lf 1171471) (lf 1171471)) (node (lf 1126002723126591642) (lf 1008923970718318632) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389402717) (lf 8117233999950018412552) (lf 8389402717) (lf 8389402717)) (node (lf 8657969249) (lf 120952453562404) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269787) (lf 113254932480016) (lf 1269787) (lf 1269787)) (node (lf 5973286921) (lf 7896134315027861192776) (lf 5973286921) (lf 5973286921)) (node (lf 6778560549) (lf 8560199052099731406856) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 9003074048749571244070) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 85764591550488) (lf 303139) (lf 303139)) (node (lf 647185) (lf 1008926171352268890) (lf 647185) (lf 647185)) (node (lf 7584210991) (lf 118753161871372) (lf 7584210991) (lf 7584210991)) (node (lf 3408249) (lf 1062964968028782652) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 10939121704) (lf 10000343173) (lf 10000343173)) (node (lf 134702322573461) (lf 1134992876326518812) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526963769429) (lf 1098987168514957382) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727732084797) (lf 7969885233938512265236) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10134659219) (lf 1008923977362178134) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 109958679560238) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 1098953083654012936) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 1044946171204288548) (lf 3293453) (lf 3293453))) (node (node (lf 33537051025429) (lf 8053440528) (lf 33537051025429) (lf 33537051025429)) (node (lf 1044953874296258696) (lf 981894677983346760) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257831) (lf 9003074032256896827400) (lf 15638257831) (lf 15638257831)) (node (lf 3293523) (lf 9002920932959310135346) (lf 3293523) (lf 3293523))) (node (node (lf 100066766635142) (lf 7516569624) (lf 100066766635142) (lf 100066766635142)) (node (lf 7584096273) (lf 1062924286098661384) (lf 7584096273) (lf 7584096273)) (node (lf 16443662547) (lf 990902974870536204) (lf 16443662547) (lf 16443662547)) (node (lf 3441023) (lf 8117477227315245695044) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13356032135) (lf 10939433006) (lf 13356032135) (lf 13356032135)) (node (lf 1107986675685277862) (lf 900818886352863272) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1794139) (lf 1098997064119607384) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 9003001981259928535060) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980840616371454885892) (lf 138551552344176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1630279) (lf 900818887158333492) (lf 1630279) (lf 1630279)) (node (lf 1153045214564941984) (lf 7231925392399170682888) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522845) (lf 8560054953404329705510) (lf 3522845) (lf 3522845))) (node (node (lf 120957017759898) (lf 927851479636181008) (lf 120957017759898) (lf 120957017759898)) (node (lf 893003) (lf 9298122896727891165262) (lf 893003) (lf 893003)) (node (lf 108807751456828358694338600) (lf 101158828146700) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391835) (lf 7453367412465659838520) (lf 3391835) (lf 3391835))) (node (node (lf 10994736881380117200906) (lf 109958679560216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327403610195) (lf 129749620613132) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434528969722038816768052) (lf 747678904554389524) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 102265520603152) (lf 8707908145663846449220) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 109960357789828) (lf 1008913531129298998) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416630964) (lf 102260219002920) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956933029675162) (lf 945830694041518088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 828760191729549348) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 85764994203664) (lf 14429642887) (lf 14429642887)) (node (lf 1646665) (lf 8043681236124437119030) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 1098953083654209544) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 7748515307749944885286) (lf 3359023) (lf 3359023))) (node (node (lf 1269911) (lf 8053751824) (lf 1269911) (lf 1269911)) (node (lf 7315431437) (lf 123153356161108) (lf 7315431437) (lf 7315431437)) (node (lf 16846266603) (lf 1062940778772611084) (lf 16846266603) (lf 16846266603)) (node (lf 3211625) (lf 8707908139066776682552) (lf 3211625) (lf 3211625))) (node (node (lf 102816485367955) (lf 123152819290136) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327672045589) (lf 115455096930340) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 7969741118750436147220) (lf 16577880247) (lf 16577880247)) (node (lf 138549404860432) (lf 9002983996548232970314) (lf 138549404860432) (lf 138549404860432)))))))
set_option maxRecDepth 524288 in
private def p26134 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x412a3d6c4b10f590e5e267839688f7132c23d42d5858e0b521a9c2cb06a517ce0d585f28723133c1c8438f899e0e3a1cac4cf07290f5616683d48383069c0e041c7834e071a7b6c1a92069081e0d58206841706ac10543d7859a0f5a0dfc1a7037d0bee16482fa884b13342124423899a108a210c4cd0841083e0d5820e841306ac104420d835608320f2c1a903c90bf616482fc85f30b2417c42f785920bda1abc2cb06ad0d66165835887b70b341ed441d899a107220fc4cd083d137626484dc8907132c241447f899611fa23ec4cb08f9120626584808a0f0b2c7b644db8992136a26cc4c909b1137e26484de838b141c0e25063899a418a847c1ab211d413e0d3904ea227010c81f5111822e443e3b586d38f461b4a883ce8f08023a620e1c54903851b8e37181769e2f441c7028f1707ee3c1a886c4f90bd51c3e3d1870ea21704b40ad4f11857e1c9c3cc4dfd9bfa3c42884c15b025e12d27e3c52905b904d609a80e885a306ac3168627041d0afe15f82d0803f13ec00f909c9c9b39341ef83f907ea38ca726ce4d07da0fa471a4e4d9c9a10047e343d9859a0f62883d1071e0210046ff510787f20fd46fd4dfda20e37f42008efea20f0fb41f48dfaa20b0fb47e4510388020fb47e551018d3a131487f83c50eba1d7c3dd87b10ece1d2c859816508191b7e38f86dea1ff049c31283c508c93b1e31682989d5b3b1c7548de707ce3ab216dc04105b543f66ff8ef7028e35ea87dc447087e10b44fa50f98ed61e863d187a099f313040c7849d09a5053667c90f90296053463650f9993e051c64150f78a7e159267ccc9318ee052467c50f580a643ce01f807aa1e30d941bf8dc4a1df1c1439050ed9c7a3f5c1f08fcea01f397c7ee83eb201d0f662e583d8a1d704ac0ad4f119c0a3c441f58f06a1d338bc7d083eb1f210f6606783d8a1cf27840358968a1cb0b2c2c68508838b13ec00f81c4a1c7014c03d50e1818a0f6a86fc017003e01ea86ec03f01ce436e00d807aa1b313342648458a1af151c2a1869283eb06940fa50d5859a03141ec50d38c5a0a6a763cec71bd60f8c6f74ec787fa0fac76350d18d460aea867c2cd07b143363c186b98eca1ae2865c03f00fd43260d3853f0381431e05181eca18b18b414e50c3825a057a860c1a3010a077a182c3051fa60c3c7d9430586360c147f350bf889e2cd285ec43b086a10e45a24fbf86ee0dcc1b08fbe8e4f1d9439350bb817600e411c83ed20ca42e682e80dc8d971d9436546cd8e3a1b3269cc37b06fa321a693cd2707fe0f9c6954d279a4e0fb469c50b789de13c431c50b581b6054a859c43f09a542c635290af83360aea856c6a509bd42ae351866883d7167c15a80a303d5138635284e0a153043c1fc80dc8e0b1ea438244e18992066c27050a7a14e07540e78e6ea14f3bac0e58e8ea14b429428e85191fc5429675885151d65093e159824e8387069c02f81c282eb094c0ba4355825e04ac1aa46ff8f761bfa36dc7b10db5428e2fc9092a14318a43138508a13f16142d2509d834e070a0bac1a702e9426e2918564a13318ac2588668a12f167c0dc81eca12b12c4335476f8ee21dba849c2b30372167c0f6817104a1424626586370d250b6602182d8a11f172c067820a82c716ec2f7416182c205e40b1508d8a2606ca845c537009a0b9a844c1cb210f06c4842c07321071bb435bc7ab0d6d420609d845f20ff18ec25d507d8e921eec367507b83b201ca83cc1d903613dde1bc8f76a0d313cc27890689ec70dcc7b146438c860ffc2f041af833e06ba0dac19f006a06d283bc19f20eb08d40da47878f361e1a839c23520e319142f0506f8b561572357c6af0f2e1782836c60502020982835c19f036941a623483daa0cf0fb405d80dea0cb147411c81b4a0c718140808420a0c3063c0bb84d30dc21eec3b3505f81be417637886c98f121b2282dc0f50bee416608d90578c32415636a87710f49414e19a808081df0acc07985f904a2186438687bb0f3903a6315847e810703bc00980e88103020c0078080a0a3132427046b185961ac2827c53f04b2016c0e2504d817e0392358c58d012a0d5a355c50f0d6e1ae435586b10f2a1e0c2ef84e70abd412e163832f05b5412631a8298a08b14242d285bd0d251bde272855c817f030405f81868cdb411437b42d7858e0b5a335c66b0d0a19b21c9c4cf07251cc63b287308e6b1ea439a472b858e0b72354c6a90e55411e06180eaa08b1ea43be503f858e40fa37dc7a90df51cf6357873ca08714c4172477f8d561dfa396c6ab0e59410616382daa07f14ac16e503d8d36185281dcd630a4a35ba383c7a90ded1bf6383879b0df91b0e3c786c2a07303ec07f8026a06f03f407c80268f5b18ac097847e82eb017c0e2416b82ea05ac311828d0c9e1c543dd87aca06b02340f245f38476030c10545ed8be613c42f64429888210fc21489f8a06705ec0bf815e9edb04ac09783589ebf40cc7b6837f1ebd40ce1b683671ed140c61bf8f86a05f05f40c0815e86070c0c18d83171a2506c60cf81b0a05b40bc81690311d4a0854799502fa05e08ac10982271d1540c610c822f1d0140b6816902fa05e087c11a8e7ea05f3a6410d8f2aa05b3a3479482231eb940ae5a183b512cd40a6814902b005600bc6a0502ba052322c01a8c6ca05300b4019803918dd) (q (ReplayFast.packedGroup 6 0x47ae29386610bd147a623483d4a33300e408681d52331479e27f85eaa3cb003c00d80eaa3c7452c0d951e18036071a8efc76300e60eac2ae51dd8b1a02540f251dba25a15728ecc0130e55474e287822523a5475e39e872ea25f144c89781dea3ab10ec2268984932b262447c84351329420e84181b0a3a716dc8de40998dd61bcc35386cb0132037a8e8c73f0de5473e00c81c6a39b0c9c16d51cb8a4a44528e4d14b20d5471e29882e0a38b10448e1c05505f5470629591bf80821caa8dec60b07f2177a8ddc5bf0bd146e619782d4a36f0cbc8dac52505a940d606785cb041d1bf62c085988347010c81a40058f0e164a001c003000a068c37e81f6a36717e48be869b0f7946c6141857521811af635e86eea35f19842f651ad861e14c402482e6a0bb00e406e905d036546ae20890d4a3531044194853d05f5469e19882daa34b1e2437851a38666149416d51a18b7e43828cfc053037d464e21d9192a33b0ac4311877695b3287c57382a515b1449e89381b0a2631724898519b82fe120a8ccc075210606ca8cbc1370c6e11fa3b8c19b0ee146560cc84dca32703d42fb840ca32307bc8c7c5cf048d463628f82bea3171c4c3b94b9b889a10d45cd5189a06e009c0fd826083ff07fc14d517d84e603cc2fc8250a17f42fc7bf860f204d42fe30586111f0542f621d844716dd11262248a0113ba10dc4fa4449a17a42fc5c9443da2fa27c421e89e0886311242258430a30f040421251858326046a224c449166e11344ec4449886610d44f04431889210c44fc51838bee18528c0c12902b5032606680c9030d3ff67fe8dd106ce3f528bfc44b08822cba8bec449087e275a8bdc03f01cd45e624f84a1093228fa8bbc12d030d4516096829c96d301b48a2497392e62e8c4cc83a916d125ce4b983bf07562d924b9c995074e25ca8b2c0f722c945d602180eaa2e345c44ca83b3133145ce09690d2a2e30ed41db8ba28adb048c24890b48ad715ac276856ca2df03dc2fd81770e22093a8b6c6e10da6044a8b5c047037945a60c2826484bb01b408d40f981f209728b3c10108451ef638987bca2cb17ec1275163a2ba046a8b0c6850d1212048afc1810725457636986e095f301ac57c47238302120231ac77f0e45078e31a81e30539423601f908d004d3e2e7d38e2708023e2a8adc03f22b3423403d515780820b5a89ec2ed07211b46368815095f3063c22080d5227a33e24a8c951076e2be28aac0bf01d5454e09784af02bd454627784ff0bdd080e0f08202a29f148c2f7514d81aa05428a5d127057d42a635090a8a293004407542038406009a146c1210519451e094812b004d0a36152828ca28b03cc08d5143825e057a8a0c1b704c544fe09690c4a27b443c08e513b8a5617ba89cc6870d1619a289bc1e503d144d6350862d0cd144ce2fe8692a2631714349512f8abe44b63bf86eca257162c0f251298c5612b43344155854a0552146c6230519449e37a8728a24b18941a18466a24740dc13151218c6e120a88fc0d5022d447625e84808f6f03dc20741558242128c0c787690db6026c0aa46d98eba1b62371c6db0dc51b7e36f87b6a23714fc88cc0532139445e29f909ca20314a416a50ff81ea046a876c6d10229431e2a482fa892f048c24b862108cd42ee174839521671a3c21150ad895e137a854c4b321511b4636d86d0a153066426f47258e7a1c92851c62108c942360278051030d42262908564a0ef05dc3bd50738a4243da832c2e90845418634c905b8946134a821c0cf0b9608323e2c00f003603b23e1c4c120c11f062fb91008f7f09c485147bb805e42223d8c43b20b51ebe72690ec8f5700b485447a98d3a42ca077c27301dd190e28a86428f471474839479b898643fa16ec2cb05b91e3e15a90c68ee313248564765833e42ea3b1c2c120851c7e01c90648697147483b41df833e42320d6c19f0359068e0d181de85870b0c1a542e185820b82173c2c105cd09461598250837b06840de41ed856a07b20d9c19f036507de0d281f6879b0b141e642e385820b8a172c2c105c90f2616283c887a30b141e843cb858a0f2a231c4c308c5119e26184668dcb1c7c37247138e3e1c4a37cc71f0df11b5e38f86d682ef1dc40bb471d8ee21d8a362c7710d891b563b886d4801b1c7400646f58e3a1bd235dc71d0d751c2e38e870a8eb31d943ac47378eca1cda35fc7650d7d1cfe3b2873e8e031e3c38047478f461d1a3a6c7a30e991e5e3d887ae8ebf1ec43af47458f621d123bbc7bb0eed1ace3dd86b28ebb1eec3ae47498f761d2238ac7bb0e291c363dd870c8f131e243cb47578f121d5a38dc7890e351c663cd87188d7b1e6c35e47558f561d523bac7a90ee91a9e3d486a68e731ea439c46838f821a0a3dec7c50d051ee63de86828ef71f0c34147798f7e1a0a3bbc7b90d0513ae3bb84ea8eeb1dd427546e98ef613aa373c77909d505de37381768dcb1ba40bb46e18dca05da359c6e102ed0036359800c8d5b1ab400646a78d4e003283ac19f0a2a41d288ac0430e550a2e158828a851b0ac4146446589861192206c4c50819103e262840e879f0b141e744d38982134a7e3c2c71f8d04d6265813485b70b1c16d40e9899603a2872c1a921c9438616690e082eb15240ba435585960d52845c5190369412e160908a85b30b1c16c50358a4a) (ReplayFast.packedGroup 6 0x34dc31e86c98dd61bcc37887390d961e241e790672102178231ec19f0e3d052611c819f0292119e83386c90de21c7a0a1c58d06b104f628e823907da16d405d908b1d6a225c37986f1079a0f3c365878901ea419c8de86430bc2177c0a1813d0c7a183408d86cf0eba0db423342d38082019e1bc8d3e80971434901912d0361003602080430052004400782cf0a5614a41698525001a012c1f680671a7e0de4644416ba13a3352033c00f002200a402583ed00ce05ac6ee83ed0a1635cc0ec84ef03621bb43bf84ed0e7e139c837473f83b206c437586a90de61ae4376877f23be36e417d84090e7202ec1e8845f06b20d7c6e2416b801e0044014804b07da05ac1bc8eda82d7003c008802900960fb4033850b03b206c437986b90d7e0c84056807900e6001c06a80650139019e27784ed204e3b646ed8d3d00ce422c378871b0dd6067c05d8029058a05ac78e80470d4e0214793801103ca0a047d68147055105ae007909c80971d940258ca306f231b2025c4ef0a1613b4025836106f205aa384c4b5025e12f21a3c4b5097a0d16097848282d739946f98e490b6a076483c835906ae1bac379845f07061aa439c86b9020a390417d840907a20c84056800900e5012e277850b09da35646a08d5b03b20f7c1a383e51aa61bac37986ed1aaa1aa435c877f0096477c6a6404b978e0be417d841906be353c1ac84710712061c26b845c801b13bc27680290022003c006804b02d60d146ac8d411ab616d41a386eb0d521ce4384835f1a9d1c261ac835708be0e0c1e4810508120bec6a6434783b2142c0d8434589de142c27682c506f239946f985b5033e07641a38e41068a1bac0d843458a621aa43ba8105068a0e0c1ab8e48868f07642da82fb081206c41b086eb1c921ce41ac845f079105ae6518c8b194a31b42da816b21161bc43c487a3192505ae11a8c92809713bc28584ed005200440078347009605ac637846186f232f20b5c5b501760b140cf823902d6321c44b83cd079e102422f82fb06b231ec63e85310ae611842758c830f121b242f090670c1318ec09d84ba82d7067c68f816b0b6a02ec1e7845f06b20d84690416b847216d405d90b921161bac37986f10e721b2c3c483cf20ce17848de864308be04ec31d8069897634b2025c5b5017613bc28584ed207601a4025823903b206cc37586f30de21ce43658789079a0f3c3d590670bc2102422f813b029218ec22d83590976405c1b68ffa809713bc28584ed06f2012a082c531061e0124172404b8b6a02ec1628c07180a3a24112870903ea07dc39f87990bc246f42ef86950c46182475d87410d9a419c06e8147028604f40a481050c9e1ecc3da870f02ee05ac025860d04a11cfe2da80bb0e621cfc1e683cf0812117c17d83591d6e3b04298830f24011c2605d87090d961cfc3d58eba80d3142c2768069202a076c0e983791d2e487c73c4ebb8b6a02ec1e683cf0812117c1ac845b1d9e0db475d406981760b140cf823903b201a290fc253038d48763168664a2d714cc8b5503ba02a074c0ec909d1ab90d1e1a3903b1911486e298830f0abd41be190906ea07735cc0ec901586422a121a3c0bb0a1600a416283791db634fc0ec834704663eba1a3cedb033e34fc034c06903650c36108822d0416094c679409985c2475c1e5408784a6082a034c6f30d96037404c80691509003627884ef09da00a40098011001e1d94186800d204e0de46ed406784663eb2006c0bb0a1600a42da800d20363b340cf8239112e1c7c1e786f30de2117c365878920ce1784321813b0c7612ec80a400d89de13b40148011001e019c76b8d3b1bb2067c68f85b5017600a4008800f079a0f3c204845f05f60d647f690030092021c00640678b6a02ec277850b09da0de481d8c850472019c0068897079e117c1ac83471b81225e0cf8d1e80cf02ec0248db505f610241e687410d9a1bd406e8067036500360cf85b501760b140068741112d42e62da80bb033e1c7c3758739112f0f34204845a8ecb39841bc8d56861b109c1e1830d05f6102483190b9112e34ec3b29026a173376c6428765821e1d9244bc0bb112e043c90d489781761d9476c88971d6b42e48454897842208841058f488ecb02ec2da83cd0e821b3406e8211044a08e41058e86861b0c3475a8fef1a2a043c3b2430d8176102c44b830d243734f465d85b5033e391e1e68d1fa3a21c7a44bc40b084e0f0c44b8b2713ae043c69d8d3d197632141b68d1f0de61c7a68fc40b083a107c347818524360d5c4eb8e47021e347a90dc73f0e620e0c1cb82e305c20d6400484e708be0f4290cc5e70cc9461e3029186855b41ac15687190ddd485e01a802f18f1483e05e821b03ee483c835521588d24382909c51f007a41aa908c51d0b6e06cc0fa920f8e0a1baa385c0bd0b720f3a374c10f00e902260fb870b0dd1012e0d0808900960032906c4ef09fe17a2905c41105f5482627c84f10ad1481e17f8080a0e30fb42da9070a40b1bac37986ed0d521ae43bf91df864214c402491dea403012490052038a6216ac184855ca4030e1417251ff82220372001c283000547f6298855ca3f716fc86751f989fe0792373c7310dcd1abe357872ea3ef1c3c37051f589ee16623c2c785035f1bd40d751f38a4e17a427f8598a3e3030c10751ef81ea460c8f6d055022d))) (q (q (ReplayFast.packedGroup 6 0x433602490cd23f949a605f8102a4cf17e413986188d8f00bc363526585d21692931c5f901e641627afd055023536367af8d951b160d946c65261826e04c41ed525f805e3224187804921094976226869d24b7046c82a8614a4b3040413152578d3603ba92ac01b00f9001600286eea4a705ec211525182f64142927c70d04a149368018dd906ce3f7a925d01b1b9e0dfc7e95219807206c20b2c68d0d12486208ec61b0f4a1b5408cc11d02ca0462924c16902a5491e3878fe4a48b0e9c4934437886e110c4f55243a086099291ec9b5153211045545211a4223ac41b98d70a0af48f45028b8308822e8a5b4c5f920ae2da2336c66d0ab949064b8839b132548fe2eb80d9088e396a91ed23d13fe10fc4f7523d889a111c5be4cdd8baa337291dc5f906190c0e69783031a0d48e6132827e8897112c2268b46887b45fc21e52379c723ed473152358d2a175430a407f8022006403f52338bf248c60799076a45f014c0288264a45b10ec87f522b805a32c2914c0c3041543368668072a44f183480f52258bf21862042c32d00aa02124cac9950c31488e3d0878ca443366c1b28d98a42f3a9c1b68d62a4230dc4907c3791ac5480e1b38da2a4033f8c80383671bb947fe02a82f883ef16dc05c81f683eb02e40fa51ef8036083a044c2c50111478e2dc920ea3ab10ec8f7516f898a45ba178c5fd05e146f601a804aa0e308dc838519984464842186c695061943ee116919896d306445b447c188661f0218cc3f5063110a687d84289a9b144c6a65195806a06c2744c0391d1105260198148a2ff11348bf5125824e44923d4c4c10f51425e15a9096a2d7074c8b55167807a485a856c1992159454e0cc91528f5b132c3d643198a360c6415f515d88d20d62178c5050a0640e401382f10845449e02a832b219543e63029166a18f14e429d8692a17b170411e85ee861b10fc1864fe58bf2093a688c12f08fd0ee60cc84da874b0e9419083091a210e967f2830b1a510e8e1d1831506163eca1d1cd130602341a1d0c3a107460e941de8b6287470e844b783a313250e861dd83b9074225c285cc059030d420e1d683b1075e264a706d0831c1a086c6f65083846608747424fb587f6100472e4d159f6a420c68a83091a15420e8418fb5862a3ed2841cd151a013ed6190830b1f69345618983011a294206898820c902f069c16485492141205640a88170a112e4e26084c5172526964d280d9147933de65b8ce1043633da214c429140210a42178b92a0ff163404a84b106b141e62d08508a0df137c0bc817d09021a341c9505f8336136a81dc5c10bd1405e049847106b140560cb82ba83eb16dc0fa4f27847a082a75dc5c1010d3ade89382be9d6b1d243ce4e89845a06ca724cb5316fa0ea44be4a91873a2a42723c7310de532260178c889b7315642ef4d5581760f848ff4d4d83b206ca06ec03901b934c684180749a5b00f48f14d278d761cca691d0f50675347e3be855a811302f42dc808899bb175c5c247bb808e1eea64fc2110105326611a81b4992f0e143d54c8f807e436c0754c898a2641e2602c51303612f1e367811a822b457408a4bc3818608320dac51303692ebe2e080c3047e08324cac7a10ef11eae026853705c91e660c9869d09a643e430c4765889a42f239fc13b01051c7e13d87b08d9b14a488a46c98b820832363d08300f1190e06283d68adf16041a944678d4212cc8ca44618c6e04dc14e440b80be431a186c4c10936174c3d490f90c290b4e30881d10abd05368ea8994810b14f417c40698e721b1a033c0410086019c652806906f2328a034c0410086003416a8069010a079c6474085808601041ef8c9d0646325c1978ca10a6216d4645851d033e00a416280850eea1bac1a58c92810b0104021802905fe322c1ef8c9d065e32841918c970a620f9464f8baf001a0044007856f0af632641ab835908de0e0c0428c9306961bac35482e5009a323486b909c810b197c2cc40698b6a00340208043191614740148c93046a0d2c37887890bc218ec2cc858106c23262033c041005200440338069010a05341b08cb282d7182c228414d87da16d405d858106b2117c1e787410d9a32bc0a4c237028e419a09ec62b08f50216014819f0472119c042804100860532042c19f00521c7c28e823907da16d405d86c880d3019c05d800d05aa0bfc02080290026004400782c5078632fc0cf80691a7a04f41f08d271a660c8c0a486eb010a079c66e40859a3205ac354853117860214353804d19aa0d84691835706b20e0c23782e10812427422c84d521ad05ae2c083611a4504f602080691a7a32fc014813c8293144c83581b1044208b40e68ce519e63354129830d09f2071a09ec513017633fc119814720be41aa04cc58106ad01a602080670176003416a82ff0022003c19783251a6634641f0840b06c2348c2c0835706b20e0c22f80990a5e14dc0b54067801a0b540208029027a0cbc1928067017616d41f68461033e01a46988d170816391a034c51d04720fb42da80bb21163ad437586f30de21ce43658789079a0f3c83386430bc2177c22f813b0c7610ec034413d808200a4169813d0082118209ec3ed0b6a02ec11c851d027a34ec84586eb0de61bc439c86cb0f120f3c83386430bc2117c09d907f1a6904f628e823907da16d405d813d0292) (ReplayFast.packedGroup 6 0x472601e91c8a66b0fa42009335039a394299ccdfd1d5239d40e691031fc14cde99a9313a62637d299ac3e9080237aa994cef51d3607347c64f199fc207347834e759bce37ec0e68e389b0336046b981cd1bb52a466bc8d63039a36ba09ad32907662a42099c133013200848678134944b28941ce8a2a9503048c0908a80999f333c73a81d903963c62999c54303814cc621489ad1536113454b532f8a260c3c024908499a74cbc69d81d119a54cbe0ed81cf1e354cb69978e97265a32f2997d32f265a0724669532f99e2072c778532d83aa073c73c532b9a5e33340e68cb6a6532a4c1cd8aa8a64f0d7c1bc83711b4d485e90b8f1b1dae072c69d5217a42e32f40e68cd2a42f076490b53258ab2155c5c1532387f23252984c01526114c8614191e2999f333c65c81cd1a694c7e6b781cb1af94c760ea81cb1de54c6e0e78e7a98e331c40e68c84a62f35bc0e98d5c9ceb3b4c0e98e74a61b37f40e5930ca297484c28f803d22953afe28d8ed89ce33afc0e98e70a42f39e40e98ed69c33385c70f83e91c3139de98b92171d6139ae1249223048933be1248253048d32b62899026994f39ac6628cbb194e07446564cc5998a075c0e48cd0998b33146774e6b9cd6076c0e781d51ced39ae7778e6b03a63a52777c1d903963bba98cc35b06e2348228bc5170a223b5a98bc35b06e23b0298ac5130a32147c7ef4f0f86b63c3a7b8c543213933160e68cc49a5734ac20083eb1ee134ae7b583ed1ec1326e6958c9519360fa46524d2ba62a10041f58d2aa62b343c1f68d04a6270fac764530183964c02988c5b50bc14c3e9878cfb195e0734663530fa61e3a840e98e6ca61f072c0ec8ef8a61b37f40e98ed9220637c2754cea91bce0fb4759530b8a42159a984c02303564c1e0738246a60b33ac74881cb1dd90eb61d683af119d39f671c83151941399e73e81d303b2399a73ece7d03963b7a981d30319f60c4c67a530386420c547c65301808e421601790850365427e1c3909ea5c7172c97152ff8072325297ec51903654bee28b90a497472d1c5d189de886f179c296442b885610da0b2c68d0d1219940b285e520f14ae61d783991465393e139825e8d231a4421cc0c907ad10de21b8439165e10bc59b4a019c9e0fa471b49dd8d1a1a3c95c443d887a2d144ee89ed0886280297cc42308614bde22c928f096d488e06180e696e7062c8a649f1a44616b221acb73086a27c24f5c9eb13d94bd616482c706714bce311812102a5193e278820c82a7054c32752f1841e091a932c54124c94b56348858703ca4b540468186a307374c1b68ffe860710ac18141bd809a06f27afc0f51ebe460a82dc695089a416a251c279089a128a977c2e908493d467a68f5b06ca3d425bdc4ab092a129c5bd52ed873e2d8a975c42508b54ba62be85989e53385479482211d194b9e2cb8508a5cb1e5c325440581b21764202529f8b420ba494f52e3819e0f6a331c4ad0cc545fe0fc917f0535494e9299050a5c317542eb8980a5bf05e426f52dd85ea018296dc68d0d1219925a2c43d168a113c2238b2aa5b305ec13152d781c2056a947c68d0d1e4a3a96ac091259949760c9925ca5a7031407352d188220cea967c5c10415421e02489d9805e421a222c02f210a06b221cc44708762c9a21bc9d713b210b44f0442b885610e4227844516e510ae21b89f1085627e2966c58703c94b2e87c8430a593148c95552c789da4b1a795c21d1e5511267ae8e15044a3ca2218c431089119c694e86709e1314cc78452c789de1692962c00f002202aa4f5c43313d545fe0bf8260968b45fc5bf844516894a6e080929b04c94b0e01080e6a57f09cc95f5247a48e1b3a957c3c5255d4a8607a85f7088e09e495051eda3da186295fc695257d4b0622392a0a57f062c22380d50ba6097a95ec0d514c54aee2f6901ea57317942e652b783723342924c461096d491e09186b2a24b13e427f85a48f73131c89286250f71097e07985f9250d03f6130825f01fa4272251c69901a6128c92446e1a48e1b820d2c76b09a502260d28088a16b048415090b4a56b443c26952b3825a07e414d52b1834e06ac12f52498316134c3b587690da61b6c9248116a55f111c8c984050e8a1d2a3dcc75f0f714ab629c8564a55714e42b152a9805e421464450798b4641e2953c20105354a9634a85d30c29480e7cc92031f1d4a8e25685eca54303642eb9286a53f4a6c8c3529d859a0b2420e529b83560b342e58508a53308dc76851118882064c06a911119f14a5606c9294a52f03642aa869b088e4a562eb811c8ce340e4211461b8b7e17ba30bc61b0ce2185a949c12f07b54a462eb85d5153949ce211927308392cc65a58b310bae2b9a947c48302fe109236fc0d91421054e36f8152a51b17644a8528b8baa174c53147bd8c7e1ef2944d26d0c294a1e8f68614a50b0404132528381ee1032940d28325022882941c0d301aa2bba940c0d9147549fe34e8aaea4fb01248d68d279a4e01ca93dc0550721269606989a4a4f30f14206527797462d1c2228b829747113c2238b2c8897112c5a1844f174549d683e811aa44b03cc1398f5f244949ce07d83daa4e307e4869526f81e63f92099c48108f604cc867440f8bee103a936c7970f3d49ae0798116a49f493c3674305895a1202181c3050605495e2a9844f24ad)) (q (ReplayFast.packedGroup 6 0x1ae43758739098613142da83d1001201cc0568bce88a71bac35491ad18461bb43bf8bf903b20f2c287860b0abe14cc0e18c0c82eb143c1fc8039047205ac3a9875b0eaa1aa437a8795235a3a240d991d31846305c0e6817480ef002c1e582ff06260c24190831d05aa308c5da8c2917f2114c613807707da2f82229c055238a104427c90cf002601f203bc3c90e721e4c3a086f50b6a143c2298be08017002c03b85250dc21cdc62c831f177a0bfc8ab4bb98d42136239bc6e105fe1494278873718a2003416b473785fe0b5c8ab8013177a433c185841118751b8618e832106120bfc27686e105ae455c0078bb71776482c5dc42f785ee47fc5dd841117711b8600682ff05ad114e01c8bc080ef002c1e5807708a5176e00d80e6878313141988323177e30f401781d924f905ae26284c102d501de1e085ab0bb60f042d5852917be301c03b8c3d235a1ccc37a8bf680ef14a41e085ab17be301c26284c1064e0c8c5df8c5b015a0764305837706c2318c6248bf70de61ae43ac807708a2043c1ef8bf518a6031483443c18a52142c37083c106f22f242b0823517990f0626384c1180e2f7c5fb86eb0de61aa439b91ad078230f40568327177d2fde64c8c208dc3176c277837906ea0d7c5ed8bd305ae0044006915d17a9176e2948bdf06ee0d846318c490bb60b5a2b0c6e1175600bc0ec92fd0dd61bb4354877f235a15845e8860b06462f5a370c32706622f445eb8531235a182c3548d1e8bb714a42778011001a4574629414980820522229c00b0a4a2f74292852906f2319a0a4c32705ad002e1e58bf718d21b8422984f10a4230b45fc8bcf06c2309460c8c990dd61bcc35486cb0eb246b48d58c23185230c4613814917ce002c05691271769002e26285b517f214846168c1919321bac39c84c307a202f460986f30d9605245f380b300160f2437887890d7e1bec11a8453006a13c428585db0c76174c04e813b054a079c25d8c1108c2430410684e5047644bc0eb8c168bb7130c26285b507a205242ed800b017a2f9c306809d1826305c09d91c78476020a8d5c4c50982182c22883f907be2f9c90a8c269c8f004403d4db986ea30ba634cbf718560ddc5e74c559c8e46b25fbcbf718a931961b88c6298bf0dbc6314c5586e60dbc5ed4c3f847235325fbc37317ed30c6234841107a92fde5e48bf70796114c278850b007a1c941b9835b186208e461f4c318a1600f439284f12426472437583f508021aa48d68c30989711542704c3f97aa2f1490a8bd298632f545e28bd123562f5a604c46906b6311a5a7c4c7098613142608b29169e2db45bb82e908aa0cda5fbc37117ed1c961f4872497ef0dcc5fb4725857e1c941e44bf797be14845ee43c9898613142da83c888a7114c5fb831306e62f725fbc45305fe30b4190808117692f868938be6978308e46dc81de88a7148422986e1985e164e1bc8bce82eb304c0ba8c0c88a714842294515830e0564969445386e60dc45ef43cb87960bfc2c9851518610f2e1e5859318610f2e3708bf708a614948d18bc117c2312c62a91b90796317a229c4530a2b471c16a4453a6fa2f0463486e117ee319462a83cb18be30fc28a8c0887971314260810f07c2114c1e58c6b8e721d4a632d1c717c2312e1bc836106ee31ac6258c650b024574008872aa6ff16048ae537d80821cac8e3c52918d60de45f051ad898e13148e34e8983ae3a221e5c4c3098a02ec1e54c3f898a0cc41918bc1235a30fa9bdc6a923591b865f0859318620de43668c6a8b270dcc5f045158e661bd464440b78c8a14542c940b5816e02d405c86e0a6f312b43b84b69889e2da238fc19100d61c7a0a1c09502854dd69ba82390446382a9bbc60108454dd66f382251d052cc6598928d15be1754597528d8ba64a329b9c5c70b861a4a9b8c5fd0d26171c212536f8a7e071a9b6c5bd0b761a4a9b5c621091e192a83ec0d5085e045c83e840ca5cf165497353698bee10ec30c536785d241940c28394881f03d421d840e84bb064412e53658f1a1e8430b807984ce42c203bc079000201da573c5d70ba62b9a9afd35f150915162a286928ac7431c2b15291a522254454d85d915654d8e2a98a68a6c33f641f38fcaa6774cec7f0535f9536154c54c535d80860b5a9adc58906a54d6608090f920c6070c9215357a1520ecc4c653558a7a0cb42b353538a4213dc2b2534d85924d320ffc09523ba07fc01350718802452a3e0c51520e1121e24387c08a2f147c28b52fb8b1e4bea182c62b060949be139926e863300c418c4d4d805e353292cc60524b14d462f385689ddb3dd474881cd1dd94d3e9a781d703a239ca9a7cecd03923c4a9a6c5410a113fee7fd837124ab0de46c54ffb9ed20dcc6ca4ef38d3a134a4f5cfd11b9a0d9c7fd47659de6073474c443580264952214c4290eca10d45bf47658eca27aa9a5d2cd03d14c9e0d481e89b874c9c6e14fc39186232c1e288b49b87370c1b083731f85370e6d8835b1b854a6e94d90628a7314e42d2534985d243e29a3c7af1c9a0fdc1ee8e52a68b3e8c77b81cd1d39495e0dc9256a6274c4c6fe5343875e2df27e3c0411f8d4d060298f70a67f1a34347842502fe11fa95cc49509422dda512d2b914494ce654881471ce94cd61f68da8a6274ce499a933b039a4c4a99ec35b1acd4cee80883eb1cc5) (ReplayFast.packedGroup 6 0x13142608b59095a2d345ae85d316bd00061e5800905ba1d5c234800b000211bc07784bf0aca431c26a845880031d6417f84c7098a30ec6288453066230b428d83e90e4a0f2400082e288a731443ac8c3b05fe131c262833b177a114c02483c905c7475c171475985fe0c8c1958329177a30b462880310a361c923abc0ef0e63130c2628b8b076e260a16ec0ef098613143aa873105b91d5626284c10ac7158c59a473181de0f2c25684c50b261cbc1d88b390ba62cda397c98b0ba626222c9cb27076225da2b1c3af1721114626184c505bb2ccc1d78b8a81df002400584c3097e130416e80ef0b261cc41a983590022023c3979041185a158c1ca845109ae1d4a2b1c4bf0d121a342b1475382d62cea397c4c309821154397473181de0b743a0459381de0b7439885930e83024c1ac47378cfe059c0b9867520b11cd6347838708491cc607784c30982135c397cb9d096a12dc1db93568b27164c20a82dd097e061c047915c8d57099c139906d1615164e07782dd0796130c25f84c106a6164c1f48b7708aa0dcc594830117a2114620c8389030d03be1e580ef08d211441f4859386e62f52228c3cb001203bc234845118a20f243a086f51806307c11a921288a30b74077837306e211bc5ef800b097e166432f90c7211103be23784690012002c1e584bf01de114c616845108aa13542b14561802a008c073455b80224b0a228c3c10796002c004846901de114c23782dd059611442ad43ad875a22822adc009185a002c25f8bcf06f230bc2cc865f0ac5114e88a91b918a20fb45f9445185d20bfc004800b0796131c26184c5185a309c61183350b6a2ed402482e30e5e1cf41e880bd182606ac0dd8425030a4ab41ca43c1898e13045b183b712dd03be23483c101dd06ee29d85fd0a1103be26384c116a2109c004800b0796059c0b9867516fe117417f82e913da461c5838ac701de499c13981b903761e943ce86d50e1a045c08d8fe5044a11448dc8c0317ba1474056908488a313146138c230792475c82543c188de002400584bf08aa135416a856318590b762c082dd0016002463391b9069730bc1b98bde85bb0024005807523720de45ee407586e2164a004c00906e201d42c9416b8762263203bc41108d2457427f83d480eb01dc03a800b06460b52045c37506f22f6a03bc07500120dc4005807706120c8461191a7176d01de004807507960dc40058379179e44548d3845280eb0f2c00483710b56143c2a6800b00ea022c1af816b0a6246b439887830ab6182c03b416b984630cc16e82d500820cfa045c309063a30da03ac3cb00120dc40458075098a13046148c27063a182c1ef873508a101d6045800b02d60c8418e807482d7002400583cb02d6313488a8bef07da0f2439c87930f82306a0b5c00b079605ac1fc83df222a2fb20b5c3cb0c1600242d5850f001605ac3a987570eaa1ce43c087950792156c27391150bbe2fb411c8bfe811700241b88379179e00241bc83750b56022c18e835f0796143c0058bdb17a611a416a92e317922f2c11185608117002403bc37917ad01d68e68bba80e7130c2628b6c80130f2c287800b00ee01cc045834b07821cac366802900822f245eb8bc5175608e40ec860b07f2043c3558075001241721e0c0730782002c8df43c180e6022c36683c08e6b31ac1e443c180ee01cc045834b0782002c1e5872b220200441b087350e6e02b45dd8bad176205ac31e86f50eb51cde262873705d225da39bc4c7013231043058b548e6b0d8400886e1015a1cd404c8c4107f22faa39ac4c509820ba427089848dc32eec1fc8bac8af72fc41fc8c568a2b0fc41ff8bee8817160428443c186961534005833f05a90d2e00583cb06961cac88086cd234e00a4191845308160fb41ff83c088a72f145d58bd11792315461f43c1a2020c8c005872b00221b341e083ca881713145d68be317d20764056927c8783102c2298361235a1ccc37a863d17e22fb49bf8bea8697002c1e583c10e560044014804300824404191834b0792102c8d687330d761bd4229863d178a2eb4056804920f5114e5e48bff18020d849bf8bfc881730e45e88c3506c24dfc619434b8e821cec37a872d235a0d2c5f48c3f17f50f06005872b0796010c02083c106ee2f245d58c3f0dd644043548323235a2f421e0c37717890d2e16a8323176d0b0e1bb8bde811701cc03b800b07961314260911517ea022c62d860b07f211443a9875b0d521bd48d68c3d0e560b541938029180e2efc0ec823903bd022e16a91a7180e0f045ef80ad177d01ce039837300ee01cc5ef83cb06e60dbc1ad808b0b02143c5ed82c317aa1c9401e8bc885871534234915d00220084047809305862f5c1fa8b4e858712fc5a783d70802105428a8bc481170dcc5e9407380ee30bc0398bcf0796022c61191ad0e661bd45fc8c1902eb00d41a5408b979e0f2c2a6808b06822f3c5da802b015a130c2628bf919120764370836106ee309c6128c2b082211a44c1408b865630a40f38bf9183230440ba8c9917ce1bac37987350eb2022c0b58c2507e20f7c2c08c2b184e031423483d705d20d4a045c4c70986022c2bd82c280e701dc5fc8081176a32245fc81d9005e0f2c28786eb0de61bb435486b90efe46b4611845318521b8461384110816303429980470aba0edc03946e18de6)))) (q (q (ReplayFast.packedGroup 6 0x1364183833716860f4c62f8c2e87a70dc42d58c2c86a300041d085bf0d1e4a742d085a306a21422188c313062231621e5c0010a4e14ac00443c998920d6c61743a18d1e2ccc59443518d1e0054395835109b24144256817b25d2108c1c38dc286a3168c00084c1075a0ba484d833680171fa43f3800b06661a3c83c83d308410cce3178693072617f41a6850885ef0c9416a42e1876e25b216dc35f06e23092042cb1d075e2d4a039c6890d0e4d9a005c4f909fa0bcc59c40099306262c6124001960e021426284c105b6000417489f51726021416d800105d2002c00484470e6d000604283cb000201cc170800b05ee0b6c1c783910d1e061483286328017021416d84c509820ccc00580850002131426083c88017021403980010016131426082cd0742021416d84c509820cca170c08505b601cc000800b098a13041a882e106660b1c26284c107432dbc1e988af16710b8626284c10002021416d800906a20f2c17083a1064a0f265948b6e87431314260833f06670ba45b742e185fe131c2628327066630ec62883c90e761cb4170904b0a5e4464607435186a20f2c005800100e602141d082c705b6002488a8515064a0e3c1c8868f08ae061483284c509821e0a28acc5907f22fca22bc4c509821fc44c282e907a62ce21a8c3cb0016000488a835087431cac02185150af611a41a8c35107f20fb4626435197de0f7c5f64085898e13045a883cb00160d4404284c7098200044f3896f16ca445422386e1015a2f5a1a8c4c1098e01cc00083cb16a227b417bc2f707ea0fc41ef8c2b08d2309a17bcc2907d20fec626846918ad02161e5800b0012000403991bf098e130445388a5098a2d6425f8b5108ae02142b482f7083e10741d0817f02f603ec0dd848306a2423222bc45718b10bde1e5800b098e13045a88009000246fc2628b5921f22c144f382f70eb62d9413987568ad3131c260862b13f10bde0058073237e11a44f642db8002002c26384c10ad22c8c3aa84c1098e15a459182f700020024005853d18b2228418f82da85ef130426385691646000400583cb05f2003c17b8b650982131c5918b512082110c62683e918510bde17c800f23fe000400583c320822cd417b8315185115a62608569169f25941db8b42967341e41c78395069a06149bb85088ad3000400585690eab0b54183c30718520c0461b4307860e0c44611456980160b5445085690ea90b6e16d8bbc966f2cd4614831517752cd618f831117692cce3468387233610822b4c2f3001615a2595c1810712120a594c41f083a06143478394964f09cc5b44b1f876223ca4c8c3b113212c1e00084e08eaf111c3ab498f81aa026c5e2496385d6168c1ca48a180020024450407380021384039475992c61d6459e496387620ebc4c748a198b20c446164759876e258a22bc3f5185901ce26084c308ad000626184c100e6000422bc98d076e2e721d0c3a1184e10045f643a187d2115a1a2c38f07221a3c077c18508490006000800907960e841a280ef0eb20e3c1c8868d0302120a077c3a1000203bc1c783a1059a01cc00584c10c660f4c3cad0790e47233c1db87f08c6713142b1c4c10ac62e42077c34501de00241e58329064630b41fd8c0918c1158e26284c1076e26121a2c3a1000201cc1a28563059a002c2608755075a22822b1c4c509820e3c2088562868b0d141d080730002002c26087550c660b2439183930f2a060446b8a9f8c56120a391c0010012002c16a92ab0e5d115e1f68be6868b01cc22b8001153e002c03983a1098218cc1648345075a1e521a2c073074200043918a9f0d1a0d1431d84bc953f002c000807307421304166845708220f4c1c783ad20f11c8e54f87230822115a391c38f07221a343914a9f88f611f4346915e93f32d9c2e98b648b2704dc89043a180e600041d0859313db260c3c943a1898e13041d08b2281df002c000807301de27b42609343165527b626384c309822d444578b7711620ba43ca928f11430f4c83c40ef80e613142608b6e80e7228421380090796130c26280ef171a01cc4f985d3171e42a43508a4101aa1d5c3c0c267215d114635089ec81df114400080ef0b261e04612836f18891e061ad835d18551cbe623835b1859164e0008009065e1cba077c45111420004004800b079603bc25689830b2646e4397cbdd06c2311a2c9c0010012002c6168c2506520d7c1c792e9185d114e4bb83b716e1114645084c508a6114425685930f020f2c2e9872e8f03131459b83b113111cbe1e584c516720ec439744539142114c000878122c241ba3c0c8a1098e13143c08b1e9143115400582d5114127b625692df0609228600089831141262e1af8c2e93070dcc1ad8bd2914300043c94795871e0e4c20882f3030218bc2414793984a0d845e74633a51e0e3a317c62f0c661422000c79300122f7400080090f260ddc63047938f260dbc1ba83770f291f0628e83e50c8e08d49884795979e2f7c19791008f27002c8dc800118560dcc5ed4737898a130439b827b153d1e0e1db8b908e6f13142608737130a01ac54f4781898a131c1d78b5a8eb710041ff8c2a8eaf19fc0b381730cea47b2392cc3b060230b2171c07105c5114e26284c309821dc45c442e384f61cda16ec16f02ce05cc2628a4713f22a8c06a809b02a201ac87640ef898e) (q (ReplayFast.packedGroup 6 0x42e7867f02ce05cc33a84c509c2109c22b89f70b22319c2aa89ae88af035403c9286883709f485842dd826e164c1ec82dc87a3036c04183a0875b002431943a197ea0de45e242c38586318a1a6c13705bb18dc14d40bd80122e4c00484e1098613142138b8d215a131452384a705ba262203ec53d23850026261800902fa01f405e816b20a20b6e22a856882d7130c2608b9e817b01f426184c1017a05ac22389fc82d71304261807d017a05ac59d82e905b62632183c337237e0cfa16dc0010b9e19fc261816702e619d426089fd060e2c2c13982da860f173c8c392e320da099c16dd25b00d62a920d7c5cf0a56148c19b833b084e018c4fe925b04f62a920b5c07d017a054e26184c102d502f6004817d20a21154183807d801205f400084bf00fa4db405e9051215a115426f84ad084e47ac2f4850b0a460f2c00085ed04220b141c483a106960f4c0d78b46817b002403e80bd05b6104c0a9838f08d2180425f800126da1304182834d0596000422b8b38869b234c2238818860b315c1bb8bd685b701f400480bd02a60e3c1a682cb0c02181425f800126da13045948427060a0b6c2f485090f5a1fc440c88330ac2263a16dc0010b9e19fc0b381730cea13042958523067645c403183ad076e255c16d88f4875b2c3416d89fe860b000426082c5075a142429183a1169d054e345841b165502f60c284bf0d2602f416482f307120ba426083ad079618ba05ec42508ea0e3a03ec68f001206141c68425000216fc166838b030201f418283cb0bd101f626083cb0f2900260a98009017a01f422e840b09820ba41c883950e460b2c00083d10e6a16fc234907908af0674295816e87a30d3c165862b000205fc20a847f0cc2059403a80010cc214ac2f785c121a64d2a0a9c009017a00040a982e907220e548f980750a56444c2f485bf267e1cd423884bd079305ec0ad407580ea0d2a199c4f50a0a17a20b7c57b02dd0bd649383b715510b6e139925a82a70bd4004c0bd00fa109c00084bf215a1154162800902a60b6c1e48395082e115c2bd8332879300042f68211058a0e1c1e892c923e60f242f4850b069606be00085cf0cfe059c0b9867506e20f4c6118c2d17f228ac4ef91ad01aa4a1c399827b035d0f261c380010b9e19fc0b381730cea16fc8c3834b07a628ac4ef8b0101aa09cc94342db87260b6c1e592e90791054e9bc80bc8013000405e807d08aa0b140048153095a137c0bc80e9082214ba0a9c07d017a00240008455058a12fc0a9851507a24db42f485270af70dbc6dc4515894a2d2a0a9c07d017a00240008455058a054c28a852f872a0f445a383b712d1145620b83872121054e03e80bd215a00240008455058a12fc0a98395082e0ccc22bc52726da17a2199c4bf0d2611bc0b7cc651855054e00082c50cf605bc0b3867507a228b44f08b4b162e035415292c9168e0f4c0a9400980021154162845123e6002205ec40b00fa000405e833307260e442d082c905d2145429784568ad3264459f452f8a56410400a850888af109c261845707960ebc464850888af130c22b4515898613043a94333817a01f421380010b9e19fc261816702e619d426082cb060e11541748333118e2e7c4fe839525c641e429585230676018c355925a88af2cf44ed878108ad13ae29185e888af130c59f80010b9e19fc33d816702e619d4943861501aa1e7c5148797033242a426f85e91682121429183d30c95102e2d182f307290f46000838725920e8639283130612308a18ec15701cd0bd622e807c817b01f400085cf0cfe130c33a84c10b7e02f419984c10cea05cc0b384c30cfe000418e82f50986264217ac4c10cea05cc0b384c30cfe000418e85bf0b82109c2e784bf05ea4db41c3918707424a1c58f43a1874209ec1398a7485eb130433a817302ce130c33f8001063a170427f842708ba0bd458f43a184ce41b44e7827113610bd606884c301aa0bd4133827320da405451142f58002173c33f84c302e619d430a87a50daa097417a890c8667109c22a82e913fa2e7c8c38ad1173a2c2c13986150f3a1bfc386909315490c762e084ff084e173c59d89db167e0c7494380d101aa28a417ac1990a0e056a05ec0010b7e1704278807d084e173c33f867b0986059c0b9867507260e4417492ab05ea02f459e85ab13b62cfc18e861525821e7c570879713ba2d04252864a863b099c139906d15fd02f627892ab017a0bd627882d50e5d02f6189879309e20b5203ec0010986130405e831d0d1e01f42df8b2908420ba40bd90510ea501f6347929d0b42000493982e905ea0e1c03e852b208200549a6407d80fa0f2c83c431d817a0e54174830686230c44614831d18590c1e261875880fb130c00a889d00fa2cda162c52b05a906761658527081502f600084bf09820c1c1c9839505960d3417482f307420b5405e835126da14241d691eb09b102f61838393072a0ba41d0800106e20e4c1ca82e905aa0bcc16584bf26da0ccc87281a7033a06ac6088c0d17f2304c2ba8519017a309c20d84750d2502f625f936d0986131416285b9017a0f4439e84eb0a6617bc2f4935118590e86000852b0a4e148c1a883a1185230b418e85ab17450e86000852b0a4e0dc41a8cc2f18b60f741f78c5308d2318a183c00109820e841a8852b0a4e148c1e58469070e) (ReplayFast.packedGroup 6 0x272a4c7c9ad089a2a6a3dbc5fb01ea49d43db4517a62a145c758850d1d5d263601e8eb693172bdc1da894e93133b343068ed0930b489c80d4983955e09e4534497b9f1625ec71083f51c5d25ee1fb83f91f2125e6302827e92db1a8c90e49279c7a0fc471b490d921a39641fa8e64921b0fdc200901e92171dfc0b948c786f235e2240c4811bb212041b88dae8bc33c442f048bb9c720fe47f048af85063b92452ce950c163a62450c35b1141145628a8da091430dcc6de489d8a3e34b23f3c3a913d11e5621d80f524ea103a006c2d7001a0b523c9c60525091e0e23492e285a714cc16947818b1211bc1ac475ba6e60f6a3acc46f26b51d5e22f81428eab1aa4082475388d20f6a3a2c223046a08e4704473d8e7a08841198f328e7b38bc10d8e128e770844948473781e647dc937473189de479a397c1d924bd1bee8d8821b0df61bac845472d899a44ca392d131041d1c8e25390b48dc313c42cc45f1a2e60a6c31885f08db30acc07986e4880f134c20387450ed11af631892a68d57109c2704681890a1dc233fc62d215519ee47783b713dd19d609784b102bd18ce13e92588b7b11ac1ea45bb9a5638622bdd28b14d512462488ddd06e236ca2b6d2e3230d15a619891568ac70b1c16d8dc28a5f0ddc1ba8db08a2b0d847cb44db86c20dcc75344bfa58e4ba2248c37306f23f8a240c37306f23f7a23ac68f2682098a22bc58106b1114e934818682df0dc40b743d386fe3a5a1e8d3751e76088471e43cf8a223afa1e5c53d26150f0601a906b0d7a02721d6c521062216621d0c37906e236aa1a8c14303d10c4627b84ef0ac90c1627d84f30ac90b8e27e84f50ac90b6e28084f30b310b0e0a18dc2835f43e40e19258833b149417b41738a6615720b7c37306de375a0b5c0191c8d059e05d83ed0b6a0f3a099c5290df9022e28981d9191244b490d4085825e0664257815c80eb12442b686d90f3501a63af874a8013491c08b4001898e000400484c302d6022c2628b5708aa2c842138b6113ca0b8c54740018116454c03a808b02d6002400081670d4218ac22884df02f211fc2df8173033a05bc0998455010a01a451284a717e2051c5ed419d8b7e14ac39582c50026115486741738ab60264334416780ea022c0b580090002173c33f84c702ce05cc33a84c5033a0b148f9816e80eb022c25784ad00e9021600484c7010901d6045816b00020ccc262867502e6059c263867f0b9e00240ce82c509aa12fc03a85e909f213fc28185bb208906762138455145e2d344f1845716b901d6000852700e905ae270808a82a71a8425684d881bf03542239286811700241e04069983a30641fe8be4801718bc0ce84808013002c004808b00e601a42609083169d022e26280690ac5002e000800900d2037c00586890d0e022c32e85e9079611a422e845905d203ba045c0df001200048b0808b02de149c32d86fc8117002400580010a56022c2f4865b0585037e06f800b0012000433f84c302ce05cc33a84c5098201a45c4815316760ba40d786a30bd1054e034815281bf037c26184c51719037e0b5800b0012000426186a101be01cc59f83110bd1037e26182da8017002435284c10016130c00486870d1200042df84c5171203bc1748752801700042df80090d0a1a1c26284c1001611fc688817f01be0d44210830516de290c2538c4f07c20f745f8911318550d4600486850d1200042df800b08fe06041ca84ff005205bc32d834a81bf00243428689000216fc06f800b08fe05e40c0839509e21a8426d86fd02de00a619182c480170024000865d0d0a002c03484590051037e1c78b2b072500a626284c117222e545b785bf09e213fc38485990b2200a424140698d4a0022014c35118b6314c88983e117e9002e00480010b7e141428186890d0a1a1c07782e916560e4c1a7800b084240e43528001058a197425e813b005216fc2e085af098a17b421e821101c630546268c2917de02e41f583cd00d2037a005c4d5001503be077839480170ba422e40098982002c0048b7d076e25ea188c0010a56148c188434b8a4e16620b2c5550b59002e0058009098a114a005c00b0762138422a800b00120edc596400b8ee2002400084c3097e0594828817b02fa25e4005852b0a460f2c188846912c20ba4594416588aa00240b2896085c715641714165801202f61d7897c8013130c2628009075a0d2c85480bd26f2290205ec3ad0ee202f41d6834b2152002400084c3098a12b433088bb117205941e88af0817b0eb403c834b075a00041d0852b0a4e02f4256816e817b0d2c00085230a56149c21b80bd001219fc261816702e619d42628af1258227ca1d0c34b075a002400084c3097e13143b8937926da19842f790b1048227cc06a83a0869713141a58009075a130c5c790ad149202f400085cf0cfe059c0b9867513f6111c22b434b875a002426283d3215a0d2c52283b712150d2e000834b0bd216ec2de84bf0d260eb42708427075a0d2c97480bd001200042e786810cfe059c0b98675098a115c23a89f70a9a16449b285ac87a70024398434b875a002400084c3098a14ac29383d3215a2e3c5c5859106950f4e00085270a4602f400484c507a62924522859118ce155450943d3875a000429385230a5602f400484c50a2a2e641e9834a8a2b0004291852708eb))) (q (q (ReplayFast.packedGroup 6 0xd7c7e643438d5e0c14243801711260b341658593119612341b582db11a20624096850309e60d0c2f490d3049f42f440441898bee0b341658593119613742e985d711be21dc3169173256607bc44180f70f8e1d443a487130ece093c3d48267031243421a1c2cb059a0d6c7fc42db86d60b341658017090e224c2c983050d5e140c27982c706863f0c85485e911be0b6c2e9901306e23f3a1a1c487068613ec454434386d6121c16682cb002e224c2c988cb060a137428184f30686118c7e1856308ce28a42f48ffe88c70dac1828487059a0b2c00b88930b26232c24686af0a0613cc1638ff51f7612cc2f488df05b60dc42e9900686d70c1424382cd0596005c44985931196123435784dd1072048c26388d10a2a22a41a1836b0ac63f0c46184630ec21d348c9881e8ac711541cc88a28a2b121c16682cb002e224c2c98839058e0b2c16687f9013613ec7e18da906b636ea27dc2c905960b341a244c7890e0ed43fc439b873622a2243c563002e0b1c1658dc303ce0e741db82c90596121c862818107221f92243c3b70fc111ee3458666860b13ec45a41c5a40243c409ecfc506da36ca073c1911c9d009623d8179003f1a1426f40178ac6007c16687ad0e8a005c41a83b50f99005e00f874510d2131c01282cd003e1eb400b80e7060a04f4242889f030205e4315874509960a0435784dd0a060b2416586a30576099c13e820f21be071497b83970d26121c2fa8cf90ed61e848c78614898f0094166801f0f5a005c0738305027a121444f8181023e1d1414086af09ba140c27982c9059617bc51192f708b20e5c8c3848709821a740c78cf90ed21dcc36d87230db21f62243c7f30136131a182c01f027a121444f811f0e8a0ac435784dd11621fa4430869d0f8621ec40941658d36154c593401f890e1dc40b28487215220e40b282c705961fe442a8305003e026c3718a91267a437c638416582ca13ee1db87e882cb1abc34d8485090e42a43ea862509860ac416482cb059a059439084fb0ef61ee438e882d0f360d1441844fb85920b2c2cd859d071e20b20b2c4870faa189426186a105621abc16382cb0336370c2c782bb060a145415083b70d3613743b187d102ca1f642aa878d0f1609f43d0877709f6499c3ee451585960edc3e885550a29059634d876302ca1f423eac8cb076e1fba3e3c3c525051d8e2cf87d4890f1abc16482cb059a1f1c3b187e3116a23444658487068a230a3f1c3b3076e1fca3e3c39d073623423b1c8a7076622a2357c8db076e1ff2287d10f1de5140628786af0ec513ee28184f30a0213ec16482cd0bee17e440a9187101909d613a827b12a11c8616482cd0bee17e441546a7a5ca1da226ec4dd0f8e204426ec42705920b343f1841f02f61a9c94e868709ba206c39088d48fc71f8c41e48118882208a353c6a70fc7211c4084721888e21b2353c83d0e421f8c21382c9059a107c0bf82cb253a1a2c24186a68e43109c390883c8d4f12d4353881b104710fc411486d916e1134458483d915a140c279850109f620f44624847887610b4409483d888e2052408c8b7085e208a3f1c8b10f8f27cc4094721a53a1a1c16482cd24a2107a353c2c9084e0b3420f818505964a74347839702fe1a2c2418025002e111c22088cd1156235423380e7107a1ff406a809b0686353a0c1c1830d250e8e096829686d70b1c16588a11f7a0d846d54349846a08cc72d42159ffa08541a48fbc857b27ac15e8fbd06d636aa1b2c1cd1cad0d8e27084b8842b0d9410a434986da36aa15ec36306fa36f210ac37f1b79071616382c9074608540e292f5057a0d222b3cf1303963b321e3c1d903a639ca1a4d2f5108e0d249954215842a28921a4d2f509e613ec2b34215842a09f497a8349108e007c9824349908e13cc27d81d503b6159c7664215a5ea0b1c10a82bd1a0d085697a8215057b211c3f1806b1021085697a886d0a06009410a820b19ed085665b821519d6147c51692f510da33dc97a82c9059a461c44d82cb1a3a349468987c70a06009415e8253041a3334140804d10fe0f1c1e282bf0e421aa435383490f5508561668d2525ea21b4281802505920854670820b041a461c140889b10fe0f1444c4a2d806200f465b4a29858e0b2c1668fbd07d23fca512c2c70596341c68e8367190106f629b81bc94470b1c1668e4d1fae27f672d83eb201122fe3458664913f0b2c1668a9e911f109c9a34745895a04f239ec7450e79221e12d81c690ff0b2c16688870b26227a371d31703b24c7a263c18d114e223c40d88b1098e0294158812110fe1b8c8a6487f85920b3407980f510fe461c45f45638596158a437c179057521a643488d50d3e236a434c69b0d3a2342404c19721a11b66434886f1012029436c482b9056461c41849f98d3627de2aa871e827b0b2c166813c93eb402c1f58e5c90c3028c43049f3889a22da43dc2c9059a03cc07a887b230e22b24f6c2351d0927a62e383d484bf174c223825e93cb064c82d918b24dd278e4f182350e79278e4f18df5043e37824f1c21d046e3a2a4eec65f0cb21a4a244c4890942126451b449f893e126454e457d8afa15fc34949db86de0ddc6d549cf889a03cc139918489470a9c251498d8a3e263248fc3b7073a247a4d8c2ef0c0a4a6a4d1c22f044e3e9a4c7c43f131d264694089a301b6) (ReplayFast.packedGroup 6 0x13f400a83b70f9e1fb431282850fb607c60f881b91cd208d4773909b1dca076403d8cc2850b008c0d281970cea1fb426181130b3e202413382b50356069c3c987eb0ff61f2421d85f70d3615544ca40ed81da1f5a011c023106e0edc3e54023850e06ac0d481a51d8e044c0d380230fbe1fd417186af0f9e1c8415087d708361f6c3fd81b90aaa22bc76f4023804613f499385050d5e4224390424d8d4244a2011c24d00460a84076c84110ea007400a807b100e0b8c4a880e580d60a12011c1a5035606a4763824d050e42c4133818d0046069c00a886b112203b443c8793111603944078895087617dc07a89e301a61a6c2e7928681db06940d581a91d8e211443581130046069c00a81b9111203b406d8ddf043637da126c2872162099c0c68113014606ac0d481a51d8e0ad400e81a7002a106c03d824d10f2211444a880f0bf206e403580f304a22ecc38886c502ee0504058424d803a0054143807b0836063408981ab034e0484126888510ae20840dc806b0b720a0c661424d803a0054143807b08360934405884300d6220417182858aaa1852126c01d002a01ec08980a3056a130414282830ac216e4428859f03d61a6c000824c8b73044c0d381a9037201ac6604561803a005403d8113034e06a440185b903723302260c1130356069c260880303720b8c40e85551dc9130608980a3056a000439b4287835606a40d28ec702260ad40d3863f0bd61584260888d106621343f88287050606340dc80a31816234c39b881889830ecc32884c10ac217ac31f81ab035206947638113056a22443fa82870506028c46c87371039158634185eb035606a40d28ec7111a20cc43e82a10ac221ca341c5eb035606a40d28ec70d060ecc4488881054221d42b0c27d0ac11a0e0d581a7105220dc3c9869f104a200441d87cb13ee20ba126c7030e0205dc12686828ca306540c787ca8bd7007400a807b05c61c842f54561834a06ac2b082428c7f18fc2f5c5eb109918fe0d4801d002a18fc467807b0b72234c171855519b518fe0d581a9034a3b1c31f8891077e1f7a31fc01d002a01ec27a81a709fa06a42dc8cc11952335c0e685650c2916e627a81a709fa06a42b28e668917131426188b8866719446b0429f86d23422001c5b90006478a0d2c3330e8a06943ff83bf11b9069631f86af06661d143b087f5032a122c464829f11220b8c39081a5054a121436c88368917065427a84fd091615940d2c6990356069c0d48721194e069443a82a3054e22441d18836834b099c13e88d9103a220422684f303491d8619983b30e891b660cb91428c7f0ccc3a285eb8f9e0efc42845638b1e07a2199c3330ffe0edc46e43338ac617ec19985638f9e14161db88508667158c171850508360ccc08982b5034e17ac3fa87c90ff61f6c2cf86970aaa06e42fc917d1e3a303c3de45eb82260ad40d380a300d62074410880b0b3e1a5c2aa81b90bf2425c78e8c0f0e0218fc34145058ac6141427a85eb0ec201ac40381ab0046005436c4761835606a43eb82a3054e1f7c1d187ca8ac7007400a807b022606ac0d382e30ec2158c3fa87fb0aaa32ec6688ce30372086c3ed841b0fad1d8608981ab034e207441085551976334467181b90436202c20d88068ac70b8c00e801500f642c428281ab004613d40d3856304fe17ac3c986d910ea254434b85550e3e21c22b1c41b0ac60ccc9844563822606ac0d381a90ac61d841db88810372330c1418cc08c2b06ac0d486148ec3044c0d38891112a21e42aa92b68e8b1fc4426881900d6235c469884d0fe2007400a88cf0d2e01ec40c819105c6069c6538267022606ac2aa87b119a222f40dc879310f91c8e9a78eec8e43069c98747139de23dfc0e68e968e1f1b8c6388c6e8db303ac4f146af803a005403d466f83221a6c919465380d21e6a328c1cd1b41158e0d581a90745044e3e988050ac6044c00e81a709fa005441f807b00d64c3c84d8cfe8ac720fc40288650ac621740d5801d035200543e9807b10c60b8c03585550c2b336c1418ce28ac320242b041138356173c089902d048a2162089c2670c2a173c0d5865110b2091c13e80d110b620140798865107e158c42e801d09ea13f40d480150fa601ec03581130d9e1c34937917d050632a40e6856519b5044e0c8806b0225194630a8235043e1f4c41f81ab003a0054402807b00d632aa30ac83f0bf7007427a81a709fa005403d8565261d158e0d581a90746209c14b8299100a069c0bf868b04ca216c2b1886710ca4afc42f45939df63a940e58cfe853f04dc14f4563835606a476345158ca619bc328450384fa405227dc68b0d0e21bc14d44f38bf203cc369870f0f42045c937861501a2464226ed3691d6a103a263c3fd07d63dba243caed077e251a241ce4d0f5e223c4fe429f835606a431b829e88cf120c23e862b0979118e29085988737146c15f436b80e232821a2d30d19350d0e2fd87c6860b05ec15d42db8d1a199a166c69909a5002626180d500110b2e1e282c9881a05a485142c786e60fa46e241899f7e36fc1ad8dac802f005c16582cd090e224c2c982db11a206247e182c905960b341634189890e0b6c46882cd05960b240c488c3058f0d141cd41898d5e0c14243801711260b341658593119612341b582db11a2062416383431f923eec7e784b50cc2)) (q (ReplayFast.packedGroup 6 0x21e61ec848290ef0a4c065820e82630a7409887eb0531132e6cc8da51b3a132c6b048758206061a433c20f0485136e26d88671ac521ce123910b041d21c66768f7b03b23a4a1aec37706ba0dbc6d346e38dc631f2250c4a1093228423e6c7cd26ee1422437c03b1a811806300854a90531804414486d9dd63a3c0e68f6690d707440eb8e6e90d3072478e486789b64cf2432c36f06e636422dcc5b91abd19b6299866d22d5218e1af8dc090c339c46594333866635da42fc4ed09f217a242ec85d1fda0c8468b485d86120c2c69d485b9e1e3c123ccc44d0f312166011802690af35c41b08ec0909b21349104855803206fa428c6e318e121361b69030909712dc2a284bc90933b340ed8cb68d07018434148478f8e1ed412344a389462592422c44d15d9210e26682648c331ee484d451f8d36186228dc51b0a3e4bec76d4841890619ea41fc5ff1cbd20f629e9376907715f431c41038032040a41cc7c9219d20de1c48186906b016c0df4833a3c2082a418c4cd0d2520be21392ca838f1e6c0e340fba11e03ea416c3fd07c920ae1f28401201d1cb639686010a11128e251894290530bbc2a544a3920a25ac47584a312d1209e85f8984904b0fac2008dca9047032486748219a96356c1f48d50903f10041ff8fd08bff0fdc1fc83f31fb9133630185ff0a1105360a684cc903b0ecc40e45898b121a4a40ec3b52481206e22392a4903324347ea41038042040a40ac44701b20462409d2e1128d204694089910cf5203e40788111f5a183c7d148118c1a18447d3480f9eba3d643058f5487371ac46e141f59a9236646d28d8503ea1004877839a901b151c443480b901632c41908eae90170c4c18a8cba8d771aec0164487890e2bba403c30f21992016116905c90073d7411c8e149003196c3e347ff84623a923fec0c3004d1fee027927a8ff31fe43fd88e701b623823fdc0d501b224023fcc8ef128e034c48447f58fea35c42868d6e8feb144c28c8dd88fe7031c08147f18a32147473247efa32e47722dec5bd083d1fb611c8fa68fd71ed4105447988f2060a14ac29503c91fa631581388dd3118497145a1815a33fa182c73d0dd2379208ac2b301e604520fcc1f90609016e02d8057030d0d560c083550a0e16841ca47e5874e23d23f1c0cf0b96021a1e6c5b507991f8692c83d88fbf008407543e58fbe0f9472983fb1c650f961f183e51c791f7e5008e5e8fbb18b433347db888e447a3ecc44d0d3a499c82a89ce8faf02440c347d5832e442a264c23920e10176264805c8fa713248ac434389920d0a2bec4c90af91d6e264875a8fa313244ee44538992114a3e7c4c922a91c9626487248873132421c47cd89924dc23e5c4c921011f2626493728f8f13249b647bd899241323dcc4c9218d1ed626491308f6313248bb40c98992032230ac4c90c291ebe264915a8f37132486b40bf899202fa349c4c90d25061e26481868bc303542238e4e8b8713e42e1911904c90f060a383c0899f14dc3ba44cb8b6a1782264d0d909922f6426584cf06f20d8462e856f18851d8e376877f23f91d8619c853d0ac91d1627885648e6f00bc8974113815a044a390d0890ad61c7629e833889f713e42f744cd91ea23c421988f880070a0c00144c98992133421442f985ae0b5400784ed05f10b2e3da871d0f661d34165430584fa13ec8bf82610d0a0c12381c703131e2a6c22089b68e0726cc5558447152d17f60e190f8879b02ec1f583cc8bc3147c01e83e90bc10a6e230820e81f717f407d841e80bb017485c4137826e18dc8cb83d905351ba675282251d011b9e05480268db316fc93090d28ca70eac92242f78a520bda2fec41d21f217f410542e58dce0b922a2c62b0cc900b601686e8868715042a241ff8ca60d0a00bc01703fd1abe00b92e68017005c005462f802e18ba0ddc01703751a0e00b91468cdf005c8914203802e080a328c01720f118fe00b91888c2b005c84645fb802e42822f5c017206d16f600b9038804f005c0134509802e14222dccd75039a364a261c44709850a161428cc48ac3171c2de43cf8a3e0f3a282c5131d1113f615292f2898709e494a44c18b464a7a245c1d925510b8e13d9296850f0acc8b7428583aa3bba0d2c4a72571044e0ec932e81db062c82d40e582524b5a011c02310a203942fd402382260a140518023034a065c33a80ed01ca0ad40d5801d034e00542cf82870f26122c171807b0e42212c42b88491006049c312869b01ea17dc0c89076850f039414385fb10850a1e089859f050a028c07680e5056a0a1c26181270c4a17ec42b866f10050a1e01181a5032e19d407285fb10950a1607285fb0f9d07c603580b081cb0394076c1ab0352069476387df076e2242072c1a500461a8c0cb8675003a0054076850300f60b8c0f882850fb6202c42180e511090a16089859f056a0a143e788571096200c051869b0bf200040938625032248c2142c1130b3e0ad40dc83b70fda1f243fd84c30c4a46ca0f8c01d002a01ec08982b50fea2144464881d1102236405184c3024e064439b82830b7103b60d280231012099c0cb867502260ad40d581a701da0a143fa88511192028c261812703e222043c988c111b2207421d80f5032201ac8b141f1822606ac00e81a709fa00540f84285834a008c0cb867501da044c0d5801d034e) (ReplayFast.packedGroup 6 0x357a0aac155031d2e3e23c818696db2db470b83f91ed52e3629290f6950f24741da8a8697172e2c69783131a0d2e2e19083151fa52c0e5c589aa910b09bc13d8b0290932214136c84903ae09b25c5ca6f04e62a2a4f0d0d102f243124e6c9cd04e227825c4c6930686181a5bbc0190272016a2edc00f0bb52dbe0bd90d08e3b1c748444b6d87ea0fdc70f4b6b83860cfa3f0c7e120692da6063820e96cf0d0421e45e3974e10ec5ca45dd83963ba2271c5e309c617724d4d349085109b60ea8d2e84d709ac4db826d135109ae13c826a96cb4c7474c4b6380b6445a52fca5f04ea278413b89c496c306bc0df81c3038203fc9bb4a5f94be2a2a4d1c9a31d3a08ac768480390063a325afce911eaa08d47bc4b5d818e0832134c27504ee09a22c2c38f07221a3c8b444778b0a0d5c23b838b030d25361db83b312992d6e0f392e90c9f11843274b598faa056c53a818106aa0e425abd33926512d56328838e96a71c9410784f125d12d468848160969f35c40a38df2969b35740a38dde96833e941bc8d9e967f0dcc7c74b3b905a11622b3c1010ace20b259cc2211e592cde1198e30966b3d0c72a82211d950d761ae85fe960b0fbc1f88b0496673c0475581cd1fa514be7d285ab1f450d2e27f85e5069505be0b7852e96570edc976452f8a5e3f6c1bc8dac96534cdc75442e1873a0b82593c3df07f237aa591cb2320220f847314b2387be0fe47284b218d6207a24bac35b06e620946a744638afa118a1d4c3a912ea265c1d58b6692eb0e9c1df8974963f437451cc03f02b2055c3e941a5834a28e24d7c447135d2c767628ded07da3b4258bc51d204d2c4e35487aa961735241b08e24960f07347824b059e0e3f840e68eb2860b278c1824ad1916e2b4426d4aff9076056a578cf8706c23662576c90520d52ba632d865510612b864508fbd06c22a4256fc4db229622dc568ca91039a0d847e043c982fe0f22552c7531b852a7e04c81888fcf1f941df87e68c5f18bc23f4a8f8466484a52ec4ed2219270e4a889c312a2297413989a694f715b422c4a75841a44943e543a993362e941d48b6a905b418c1959186905709bc5894829905217ea1f2c82b07ca0ffc4164a6786fe35ea4e1c27b1385297e52f8279135529862c2835294a3457427f875288f311e40644a498fa227f2513d2cf018f032c063818693e725444f98a5f0aaa2b924f9c55926c5274e2c2835884d309a44e9426b84ea09ac53d44fda46e27cc27e49d793ae2b7c0698a26948f0ed45be4a4580a6203488c934113fa224635188908b1344943e345858b0a1622521ca3b12120efc51c4a41922e29a41df8a6694672a5c54c83bf124104660698118945f11a41eb4a2d94d20e745304945945a0edc1ce8944945b253c1cf8ae894530bd4512c3b5076624a2511c11903264ad2398c73106951f9647b87e511d928061c8838f02fa061496a49c384e2270a4fec4ed23e927de1bc835f1b7d1f3685987cc920b00f448243cd9c563a847d68f9d1f1a18f48e883cc93e748dc7da83fd204527ae939842893bb070c19b49db92420edc54c49b18f021a4a258c4b102c1263e1478985a3f2083a4c1c459124f41b43c1918689d71d14275486f9fa6395c200901c806f00dc4374905806a00e46a548df825a228a46ec143069a477246dc5f901e649723a2c4f90e8923660d480cf206a078401348d7946624441d48a4e91ab19441ca44fd9fc20ffc7ec44a98316035425484fc91a7418c97185fc8dc313fc37048d18026436a467c8bd0851233646682330436383a466cf31044238aa1eec3f707ba35441b38e449187452c7e945e1831617821e0c23307811cde0ec87368597123c165425f8d2a097a40fc18b118520561fc881e8c6309e440a45c38b96170a100c6310401063e0c790609197170479347dd8d461f7243bc03d231917262e4887680fb0cb403e48c988d213bc1ac802109e20f6a462c0230a1100260c5800881bf062c06f42c786b60b1a12fc27304bd17c609685f0816b0acc05a48c381ea41f2460c275130522f64d890f880eb0a8403a48b98c0a4d62101c1ab040518fe958863e916f3bf41b08d78895712ac2528a50916b45e42558a38907f08cc11a8e1e87430e847ea83731ba10d761f7835c8bff20fc2ff8926907f3f447eb83ff1c690d761fa883e83130d740c4482d87ce20b47e748afa306407a337d2b10cdd219643288af06ee362a210c7c9084122c621392f88403080414c48af90ca3d92255c4a709562e02456ce0d1c4e3a741108f2e9157276c6e683731fa122a63358545096d229e5338aad054e285a451c09103c920ae807882b220a0f92064c0c90eb51cb63968692913f016c84e489b8b7e091a44cc35f1a0520ee097883a912b070c19d48938386329a448c62b0d251f6e0c587da8acf4b8c2e183da81c303840718026878f4cac1e3856686130c2468c483b830604b441d41cf912207540e78e6c912332bc0e48cc6911f223c4488ea103aa33ea448c1d703b632ba447cf591d1a076467345eb8bd63a3473681d11d4117ae2f581d703923be2446c40107da3e22445cc931bf2072c6f2488986e20de46cc4887a14e33a2442ce911eea07646754883800a41aa440c79b038121fe3c9887d8386461a2fec5fd0f2521ee0ec81cb1e1917ae77481cd1eb1025e0bf80970bd5))))) (q (q (q (ReplayFast.packedGroup 6 0x32422e82ff042206d40118a330606165c333868d0bf618ac177818908ae2eac9ad4303875a22849878ccf0c8e0f748a58f188193070c0e088352666151c0bf818108f21092062c0c914820ae415b81b5004609fc06284870606165c2ca86670fba133431588b9085227a4241808302be04ac280430384fe25441d68a0d0386096412d833d21f20c0c45889f315ce4072062c27f0192254452082b9056e06d401181e704ce116422e81010c0a1c842cb86670d1a17ec31582ef14f610945c78793018a40bc839848709fa15544e58af7129e288434e8af88e4309fc22c845d056e1b841d684870e4222543c9472192ea283c04183e481930ae415b81b503ce09fc39080c9114e0eb44ee87ca914f199c3ee8627117210a42318bc30f8d1f2e37083ad141a1c0c39d87c71f4e40645078499114d032613f845908ba181406487930afa25d41f291870106030c93290c30f9525d64ba92e2941f05848618bc28e4309fc0da8a33141e1c844ee8a1396ce0f1a507ca3304fe0ae415b81b50046116422e81010c0a03241328a0f0b2e199c2fd862b05de29ea507c3ad1142333c987864707ba36041be8f18941b0f1c5828cce93db233c4eec1c304a60cf441787c6919f0f1c467843c9317070c839833a92eb118482140c98386094c8c38305018b031404180eb02be04bc817800f1ee20322450cb8113020efc5c245c9838220d42e4879a87bb32fc76c81d31cf50d2e65f821f195506d60da834b056e0ae426f91eb0cc21b820ffca0d142628540ff8a0e87af37c411b8ed8836b0d2c270834b0ee206d488c934100a6203452441b58696020422a83350656228420d8c8f0496234417f82b9056e018c133897512a20f744c584db07ae20944108dfd262606d448b89a714ca1bac0c88707037a1e521ebc3d907ae20e42c29379097d262e56f8a6287bb1dc42c08a2f202e056c1ee88212626245c04d8a0a92eb0d2c0408455066a228420d8c8f02d6234415c830504ae0f644c589dd1042136c4ba8361166e2bc24eec9db15a20d6c1b98d4f1b0208dc6cd498b8ee2115c237937916b61a4a450c34b09c20ae4040834b084e0cac19a877104fe2c7c1088771233e05ac46882ff00c6079c12384cb114218ec9bc845709b622f441288211bfa4c4c28981b50a661bac37886ed0d521c6c3bf855d123e20841c183910f56027c000898b21d22bc41f48f9293170aac15781210136051c0a28919022a238a45ecadf13b522865a987d508c212ea44dd125108d21e638d82ae8f8f1f1c43c821f13d921e67a2821b1da11f1e7d38f2f04463a723a0c8d7121e0eac518464f8d161a3c39645678b021d021b2c0c704150d2e9038081069609f41b24501857a199c31589d286cb0d2c0f388d10ace21e40f3834b11a2159c15c8365235e149c2f787450f8e162419b838703110d961a5894d03ce23442b38c8f02d60ae415b830504ae15f4514864f0b2e22f421484630cf60d945ac815b0a0e4d54570436594521404521889101a643f495683651bd9193e0f38b510b32193c280456788b2159c41681010c0a2914230924290f3446c4ee434b86960202374d14b1ad60df476544cb8dd240d2231c87906090f7657783b7128d0d2e1a582b700460f743d790f302d643740c0815700aa0cdc290874511aa2a7a1eec34b233e0ae415b827f11a205ac1ee852121121d14956853b08c605848f5887288c71404448846287bb09fc19b83dd0046079c23b8461206a091c29385bf237647ec17786ae87bb0cdc26582e9026a226c04c82e107ba2b4244dc1351666026445044cb885228a459983731af635ac0e68dce88ef4b8c44d83da869705ac468827f08b20cd4195919f05720adc4c584cb0a4e11dc1a5816102b619848f586fd03022f061c8858888ef149c01184130b7e10548dd857d23d60f6c32a872d08ee06221a5c0230a02149c1a591eb0bd21abc99f8600969b15547e5498b82d6234419582b70046185486e815706aa06222d7c19104bd132e0b588d104fe467c15c82b703ce091c51484cb10e60a6c280c457096e0622265c247042213e42d784ff09e2171442385cb0b3210942d293130c7605fc1c1815b14862d5c1b9914b1aca35cc2658b4d1ade0134280494d929a262a170c2e11c912efe63781db1add2e3e0808605171e461a3f4c1c10f3618b40e081bf106a1e6c00c801b0fd12ef669c8d0d070231e25ddc1d503b63b4a412d33b220639441f48e388af71cec2bd89509043208441293351b652ede2b7818884332edc11882191c112ede71782171e652ed681a863725c52ece2fd8664975b17545d647d7811a1f5a5d8c0c30f952eb66cb83731ed52eae04783948d4f1a6435382cc8c730a4431c4b99869a12d207fc0ff17312e9e1bf8d08973f32742008d32973b17e43cc4b9981524b72501c08f06b127ee26692d8812f061404b49c3811e061a41ed14508c24d6a3ced25908b1184e10f82371c0d152e345854a84d71e74309426984d609a44e1443393f6280c2198a0888433d9c67481d91d1d06ee41e8509037610824d6ca95135a10ec54d43d58f920f525cac24523e20922135c26b13852e4e00782fa972302b44ec49c992a210fc22389c8800b00140d8416592422a6c54c816514e118e62c58638913f1e6c44f4b5f931a3d324d1c9a316bd063e63a8d9303b2) (q (ReplayFast.packedGroup 6 0x37f217ec0bf08b90b1e32c87d10686169205fc0bf10750a7645c80ef20c50a2611982351c7907d62d081f483d700443ef40bf8126008c05f852126a6422495684cd149102fe0f381b506760b7c163867b017e2a6452b8921153628cc34d82b50b3e028c0c88455152a131407a840f0bee1d3c3a8874d0e021b943bc81eb023e1874144829d14fd02fe0b282c70cf606d404984db06760b7c15b8267261e1c3c2378455017e0bf41b98647046e39d217ec95115de2bac2aa869b09b902fe04184af02ae42a402e89fd07aa0bf41c48457017e4522237c45905d20b82163c1b503ce024c0b284db06760b7c15b82ff04ce0b1c23784550ac215bc18289750c8515be4a889a714aa245c5328191056a028c26280f5081e1d4436b86e50fb6047c0ad8a0a8ac3121413380d1010612bc85485610e7615bc2e6c92b076e2aba2b7c56f076e26d455392af154115be4718925255e248a2b0c95114d2269c48b8a6514d61a6c0c8928d23a911be22c82e902690b1e0da81e70126059426d833b05720adc2b08455058e0d144ba8305128a0f548f483870f910b1e0418157215201744fe82fd058e09540c3838907a90b1e387930f07460dcc32382c708de4a3410f8adc8ac3079c0b284db036a0cec22c87930c0a104417482ef0afa4c4c2d28083176220f41ea454788b21e4c4ba918689b706d44c541ad8f3616920b2c093036a0adc15c81ad02ca09f40c4856b09c210f41e38b8b150d11be16382831cce3362163ccdf1dc6072c741418983824ccc0c485470fa105960d6827d0b1e099c21382c70cf611bc0b28a8488df02f4237448d99920734685446f9576136c59642c7835a116c15b827d05720324049845d036a079c163846f08e70ebc1d8892888df15ac2378472858f0ae40d6845b091a105c2be841908220adc13e80c9012611740da856b262615ac1ea9017106e0b1a246c1ad084e15ac13e81b50b1e099c68a848d15762cb454284db965e2bf42cf85550bf2147a246c093035a11740da82b704fa0ae422d80c90812079c2b58d15042211bc370847307aa140437e850b091a4c4c11d870f06e6191c41485d321ce32c2163c56f058e0262246c4cb242a091a239c6e901a21232237c56b096612b422983d508ae00842ad84770689114e48e83b715110f56568837306b61b8a0d6c1b5035a1c721b3c429078d0b1e8a9855a835b024c0d6852121124ab429d8a48835b0d9c22a81b50676070c17f827d05720adc108809300460f544fe86e10c0e15f40d682c701ca21cc0ab80e300ba114c01380a705f90b1e25d88bd202e11bc02e8b89070e0bf20d6c6e1036a0cec0e182ff056e0b1c25f8387071a0bb441181ac858f0ae44fe827d0dc2181c2be8599056e024c0f38693058e12bc57f90b704760e8a163c0930ac2070c15b81b5097611cc237805d035b0b1c0e1827d056e024c0da81e70dd208ec0d643d586ce11540da833b03860bfc13e82b9056e084404980230b2a196485483430d5e1d6417683d5117a405c1c3838908a6211a1eac2b9036a0cec049865906ce42a43ac802306861abc2568455038609f415b81e707aa1a3c1c686910b9a08ec3e543d5804606d419d82b9012619641a186af06ce42a425681c307aa211c2ad84db08ae0b1a28fc69b13e2147a3acc3430b2a169442a4367836a0cec0e182ff0572116420b841105d20bbc2be85a50d26084404981b50eb20d9c56f8a3286cf04d4163cad1058e0d9a42ac5950b2e008c1a1872d0d5e0bf42ed889a817b0ec405e4851965a0edc4b047cba62621521b3c7cb114e0d9c42848a79a36072c78547cb8f960d9c6b448a19fae0dcc6e94829a2ce41ac41486eb0d52412c79a8fb11f0a4c847904855848e1ba42658c9b0642209241dc1b50e3b1c741a041ad83ce27f417e81ad0b02405c1c48452835b08440d646e9848e132c321cc9b10422ca46fe8047079e2e4226dc0930cb20bfc10881b50046079c11d855b06761ba422c84ad0c86115c0d6c1ad09b51f2e75c83e91d8506b61e787cb035920a67718ef51dfe4c8476e41ada2ce06b4376877f15e222dc41485330aba0edc9808cdf1a0a4c8466c48299f820d846d747cb86b60dcc1638dba8dd3105c20882ef0b9a1aba346c7b92111171e01185970bf6199a149c18705262d721eac41107a916be51d83bd12110f3e1e7851d0a263f82280c96b076e2d2227ec68d105112365468a6f13562a2c2d7891c88f3086c11a8ce503b23d22181ca9d14220a9c53140938ee2024a15ec7c921a90a6625284a7091a29320d2c48903490a5e831842881df11849718299052e171c93040c5891a129c5254093836a008c0f382b70572031413e80ef09fa0c0c12384790b2e199c34586270bf618ac049843d08520bbc4f540938cce1a2c15e85010126057c2ad4479831211e2323ceb31a1e072c78344fd8422008c33d8a3309fa165c333868b0c4e17ec31586470ad6432429e82ff13d61ba4390cd071e02072c75546478cce1a2c1a08b45078e215428044fd875a284c0c4c1c1106a06fc99985470b9213e441d800f00364c1a077c0c504fa0ae415b81b50046079c22c845d01920624181824708f2165c2ca86670c9e1a3431385fb0c560bbc87080ef176d11e61d68a29199e129424c83e5932e0edc5d243038476132c1f24189856e0ae4062827d08b2) (ReplayFast.packedGroup 6 0x6b4103420196c20802053c0bf014e024c057827d057214a44fe86e10b3215f4303840f05d21bf2053c1e7017e008c124824501860bf437083ad081e28a42248529008604cc0534449849211241a48249007e0914061802302d601ec19587fb00a21ba422b847508c22e52224c895194d10ae449833c85fb092405f86a30b2e28a40a286cd0cb21a3486e82fd194d0d2619b834100aa43ca16dc76106810b46746914b1e990a6e5af8e8c827308b4113822f1c5d02fe2c7813913fa1a94858826701261cd484485290b3215f414d827f0eb2096c302830509c2109c19880be85371a9485880930a5216642be86e113fa09f46258606843308642244139827213820d6c475106104e62cb85950b1e008c2138455027242c420d826701261cd4198872b065e00443b89379035a115c05f82d10ff20a6a168c3b710220a6e585829b046a37a41b08d408537392c1b08d5a817f02fc143c951129e16bc2aa8916817f0edc51080bf14d104e609c90b084031f3427e92650e5902be0578735012614a44a6830504020c8c395800f0026021c0f3854684031cd4057894d081e071c4d4827e83ff4cc452081c78e9e0d2494c8dec827309fc057c6a30b2a1cd4049852904ce09f4057819b03ce1fa43958247001e0044009804103de132c16886670d1a1214256835909c2109c19184550fe604e43878361038d019e02080671a5232d40e68cca838f010443088a710f6019a09cc02313b6071c09c820116aa1f6a09cc13903fe2a040c3818d076e027c550828714f1071e47e8925123224ac4718923078a17e440f41b5836a2a8c21789b6836b10b44d740af8e6a02bc35185c709f21f7413e80930a521dec1234145836a1a8c16d840e815f09f439a80af048e079c26540af8d461964346848504fa165401180930a52163c133829b084e3f1c19184590e56193c396800f084a166c0e380f122e228a4387930f09a6155421580af028a1622269d1710ea2290c04d897c88571a6c2aa85ad0f1a1e443b784d308551d463a88a4f0136264a3a8c69d07660ed4488911111ed0a6e04985290e561cd4123865904fa1a8c2ca8093001e004c02081c7096e079c346875105361c942e2841d0fcb10a41e38a28883b499420e416582ca4c3a3efd10101251f6e48f839f15251f465938ec907c237d23e5c75904111dee8ec820e826315fc82481310eb3095c2be4751a28a49223a7ce270fda3a7239ac6cd0125136e0e184da814f029c32883928e3b0f841fc8fa08ac3420c2b047018936101a37ec0230dc21bf45aa840e810f021c27c921e87330ebc1cc83b112e10f961f283b3076a266a374c0a707291b9e71082391f211b8e2fc80f324b51b5e5968555165d1a460be905081d703ac0b046439f72412c783461d82fa137a300c42d11e116be4a8894f129224bc2cf85f70a3d16262c488e08a8f151c13f443f887e111c22945a5a3ba280202cc0590155168632a86188b13244c4878b9d120515be42289508ac340ac1db83b312c9150e11d834c89bb057c86188a2891313544d841ad838642a435084d70cb21fa444f84cd0302405c1c881ac81d703ac060815e806300c401d8c8a858f195432d85e5058d069632d85890bdd031624480c50349136e1c8838f01523dc226cc9bd00d62962207c81d081d13160c0817d02b50a4e12a82570526060c0c344a3894608d425fcd3d03963c72251c23508f307640e68cd482cb059423c821f069639a40e98e8688f73a8474e860b1d49118e0e68c8c88a71f944f383ab13fd10ae21583b713fe13cc586442b91ea13cc4ab440f965625bc1ce924087ab167c3bd43cf870e0cea072c0e510e506b60d68692814f029c37343a7a34a138a175cef5039633d216dc2db0b8e2244175838f072a029c22b42fda1ee225216dc68905b506d6343847a8127024c8f981b505fa1c7404986610cb6136421e88aa85fb024c17e91f2868b0e9c48342fd8126196c32a86610c320bf4181c77108b90bf6049865b0caa19840da802306760d0c357858905d21dc422c42f385e61802163c79b0d5d0a762938793230e16fc8dd86af0b2a150c5744165a61e11e41ee40ef8106011205fc09b0e1d024e049816504fd024e07780bf02ca06d40f3829d0ad610ac5c580ef09c2079c0b280ef053a02fc215856b05720adc04981b50606228459885970b2a196417e8157113e0b1c4678a8b0bae2a12181c0bf03ce0594077829d085606d404182fd1662128c69980ad1ba50bf605f856b03ce0594077829d036a165c2ca82c708c627b451942c795ca250c1df8ae283eb05640ab818681df02fc22d80bf0ad6092c0b28093036a079c080860505fa135c26a82c701de12bc370830303d6438422b84250386137437081f486071b84302857d02b6442c8c08aff0302141c10684bf0722070c3c941f5895e07ac8708457084a070c1ea845281df15ac041902901de4c0c68a880b038610441e781f503621bac383840f060507d6981870f068a16bc33d8b57028e01c41898ca081df2cc407784250386136a077d02901de25d4182894315b207d2163c60501260bf426a857d09ae040405f856b02ca06d40f38659096612b43e88083098a10940e182c70e6a136c26ec3d508e5136e229834510a1131607789750f26227c7b880cd16ed11be57283b71285103e64d882522d6))) (q (q (ReplayFast.packedGroup 6 0x14ac0118161098a1cac0f4801120fe0e4c3414131826211621c9c52b0726194496685c122e5196e88984ef8cbe445427781e90cb64b6c33581e920fe0e4c341d0a9081d197e0f4861d25b61a8c0cb809102b518e612389508c3b1a1c45f45218c3a148429190950c72148432cc2c303d1187632c85650a7a4ab440481e9062218e430e909502860e6c1cb865b92da3db232cc0670ad5193e32e86570f72159231cc8090ad6019c0f48525255a42a40f3861d0cd6472c83f84c50726103a30ec5270482058432e86570c31171e31491368adf326c59481cb1bf90a26144856e8b8b011c0e58224800b146400245bb85aa0b5c2768b928b4310540c340af804602ba111cefb1cda088c7704365914a18443078ed8808b038c022429385260d92039c5a100e516be0bf819702b605fc0cb87ae80e7115417480730d220e520b6c5f70c420f148c9874b0e9a1d7c3bc816d2145168617486890d1e115492945958b2a1a7c93f459595521a6c555450f889a064c28781168b1748442488235075116264638f048b0702540f44037920a00da2c0ca671e2908960178d3083ef08940fb45478a8e3c247f3457f80ce1f7a12dc25b038115f614a81d91ced124e2498b7b146d15be3738e9a8adb13b42788832812714a404945418a82427a184c56d06420c222b6cfef061634f22b3c45925a2117220ac4151045157e3da86390d25152e0a38db08a8f14c429b8f1287cf4b6c1f345278e8a453a28dd1731731142676685ab1d9d0bbe31686a10cc90a5698c82ee8307075c0ea8d0a812302440c1858b0529141e334858b0c5a228a27ec5bb1bfa072459444fba6be4c9436b44f38ada41b2269c4b32139069e28d90a480bf069c02f8026899b328c0ec8df285b314ac16c44c19eca131c70d40fd81fa21c2259c4ed09f5031e063828f0e4912c629590bc826304c4212429fa6320a7a1a5c34b043608d467244ab96723a6a1c0c1c91e050df61be81c5046a39da1bec84d24050dee1be8daf1bb20dec6ea437d87023f7c1be902087030e041bf8fd888eb14744ec40038aea000a0d9c1b325fa2c5a20ed09104ae0d320b8c17101610ea644483a887cf19942a58bb287532cfc6d143079cc20dfc6ab42f39c060dfc6a1429f9a1a0a7c68142ef9132343207dd0f901f50b1e1f38f6084030ea42e982e0836b06d44d641a58d2a192a046c1e51146023443a40e9916a45e425540c5992638ac0ec8de480cf019c0d282b90126025c889852900461cac8f9800f008219842ca86550b42058482f80c50bca080435740c5a3e6198485e85ef02c613e42df8801213a107416380c501d205fc91c42c7999e29049988b34853b3e9c7cd83ed1c4d0696033809306460cbc04b82b7057247cc33084df012614a485e802308b20a7413f80c90bca1abc179840e80cf019c04b83ad0caa196c3464067812e149c03381e700460694366872b0486004c2e0903b0b2a0b1c4f090d113f6083a0d2c09700ce079c8f98595058e42c429391f30bca008c284865b0caa069422c820186860c1a0d2c0230a120bbc92c833b13c2202446890dd10cd03f65dd8d3503ae32e2033c1a500ce149c01191af0e62165432a865b21a22024858868d02f205ec10085ef02c610a427c85bf0b8203f40748269018a3dca0d2c06721621cc4868817b0a4e17bc0b181a508b216fc977408f811e2352230c1df0a26476a179c2f311aa187422c44578a261e142af435d808639aa18ec42706b90b1e0d382c68183030418e44498122263a21fc37513ed02a6054913c86cf015c0df42f38b460bca0d5c1ab0ff90b9613984f283530b0417240178352005a1a2c43b1ebd000e10d80028017149c00542fd84ce209a176c973087e0b82143c1ad245240b2131c2ed0dd1081e34e8a2283ff235c3a083bf11ae0d143a040c9857203220c4d06d08b105165558a7704e626ca072c8251652076464d40bf8ace270c22b40a7939215bc4e34097812e1cd405383c900ce05843ea8197012609f4011824701ca40d437087450b8a12cc3518fc71136062405f92ef0fc9025e8588096815f40bc819868302bd025e0538809015e019c05386cd01c6008c37090150d0e1a140f39145075a2e540a2809704c6070c6914145832e1604283815f0fa60d0422c8983038618ca057c24900cf029c0578145012614a42cc85830afe4514974819702661cd413386e10b1e07fc352857d0d1a1f2c13f872b04b6181418284c52302010486784e10726109c51682870e1e02b403341ff814e02bc0a281970e6a2d420a2c145216225320a2c0af0dc205148168bc3014e079c8a28685202905168588144835b06b409c81ff0ffe37920ffc22b045237d20d6c803107e3a6411b8de2828b029c057819716a102be0538597015e024c39a872b001e1a8c0b086590d1a024c7e384b3032e46041e481e7227e165c2ca802304fe13344188f7104ca29d405f84c106ce07fa098c6870c9d02fe2cb859502c212c41e4865f08b24b8c32792ee815f2024053c0bf03ce029c8b8894d015e1b841d6814501261cd415c8529060a166497481310f950516514840f028a14a409986fd09b605246534145945209dc5d683e4815f029c05f894d1452103c0f386a30b2a165c05790d1028a40b40bc817b0cb2431434681ad194e070c26d888113060cfa0d6c02311a2) (ReplayFast.packedGroup 6 0x2dd415383cc8183020419580c1057205ac0c08391072a11c434789d28d8b2e1c51e89a5054e031235cc7f91026047235bd28119ba00aa331c95115d62bbc4fc8946860748bc13f411981a604640c586d08183020403381e901020cc4033839a80ff00fc15b80230cc610d403f861501820c0a331c03f0662117c03380c102dd17ce068824684bb0ff412e4599a24a1f2229cc22d1c7111d63eb81e487f7479405587ce843f087410f802a8797062c93541e78476030c17b82b7079609540f382b90e8a0c445e18291051e1a4c0c392ad0a7214941c58dc287971d142f94093812616621d6c5cf12d90cfe1fa83f700550ab61198039055903160628e2d06f2352212ec3fb0055031612e8e2b1bca0cfc6498c890dda1dfc37986b90dd61aa406285131a9200d48ef80471c46070c6fc433f864a3f1c710432586e6352212ecd4904ba0dcc710425da34609748808de519260c946a48e23015a0cfc024802b08ea41cc445433f86ee0cfc1d6425da3460bfc64983cb0616388a109c227042608a46f0417180da1b54362817104b918264c0859112f90f5615a83d486cb0d944c48e908b8b44ec19d456386de3f7a299c67b133e036c4d344f58c1a00aa267c6570cba1e6a232cde71cea37ec82981cb1929117e15b87d288930acc2fc899480ef104403b444188d2050a03bca2f004201da211c42308510fb644690e887c3065c0ad43858bfe205418e83fd203106c673e832103610b0616084ce87030e142b981a886eb096441a42218dfe1c343df41378f121e8a099c253119504361bc80039ade0dbc1ba8dd50006371c04ac8c90e5600440098a50800702546ab851906de02ec09b8ddb0a560b1481f82ff0026010464280031b9e0f8408783811b2617146be810d0422088475d8d86821b321401c810d02cd000e81f8041190a14ac1e180390a3200a46da80490266364c6d090bd1b0e1adc001828123ba360a0b3c51920d5043605d86eb0de61ce436580dd021a364c85e8da11b0e000c38587571b0504de04a8d5700720dd46ea85190472059c1f6845f0c7a1bcc37886cb0f12419c3049310812b0dd46ea836f0086444c9ae91151192371c04a8d871b42000c46e8d8280071464001409589ea376c1b7858f018636843228b210ac602540a18027003a4b6c96683e500e604dc9114381845a075482e4167912e059a1b7c37910c5098e2c38538803b0074131431f8d420c7a166c49b05990bde34782f680af015c84e435b84ce202201bc2cf006d032e065844884c7003c1314353876e0e7c592406988ca01a48c941ed8ece1bfc3b982b50dca07b40789140867f1984714431f8c56198a09bc4af026d0b360c984410599023e1ac808f06a50c4e1b8836f06b6400216fc69b0d2e2d2a0d8cca106263252045c3811d5d00ae299808b00ce06c401586fd194a022c1928e4300920cbc72d8df50fe20c7c6ad41b180561bf46528df503961c94702419d805e06c43dd86eb07562c4a045d1b50057356c0158ca500820b5c731802b194a3f1c7328df5064e0cc472182df1cb500ae73183211cc637d46ad808b04ce06b412489510c22396c64486ed0efe1bcc35c86eb0d52144c0ed802b23be390c1918a5e811737d40ce85130386390c187808a85bf0b7c213854d0d160cfc70282258082438a045c1d9009200bc11281b113b2022c37081910dd61a6c8ea937a8e4b14fc8448b8d1cca0dc471e46fda34614ce71e83731ab5011e1908513005e074c023848b0a6630120cec3211c0a011c0ce8d5a8a671bb41db890a863f02b418f89d888c314cc23046e7a15217b236fc6df137229f41398ab28dbf1b7c4158a088dbf09ec13889d48d77437435d80810d9b019c0f446bb83ce28e4889816e8d6f35bc6c38da123c6371a35ac0fb07b11abe1c683368d3f3f347f183ed1c7512e6435886c86c712e422a83628a97152c71d42938f6a0a4a345c1cd237914a60d6895087071b240d64315a422075c240430186021b7c505430181a64af2081c1030fad096e34586870f36096a17bc68704ae1faa016ce8b0d5e3b9c0168f490d3e339419080471b120676056848a82a714a48d3402d82a63cec29291151c2600b40ce8ce523463cec1fb90531e8906760168e13033a3cfc0a98f3b0a4a46d4395832f0022004c7a283f307c23d1c5288f40833b06741ad8f3a833b1abc77380471d16072c70991b5033a0bfc1978f3d192e3d1435d8732805b00b43578ee71d160c0467281cb008e0c5479d8d89015a0bdc7a5851913b20c7c36643158d5e3b9c74581cb062a0c1444e4301a3463cec0a9c3731b1104ce18590fa805b3cf41808f3b0dce3cf48d18ce506161abc773804d1c263a2c8db8f45005a1ad435b86a90dda325c3d586fd1e7e0e0c28c83111e9604cc1a9815302691bf674592191c251b9e3578ee71d16072c8d18ce486030c04745830522951b368db8f448d5f1abc7a486e70d9a339434886fc8d9b1b9c3578f491d161b3464486eb0d521cbc1d581048dfb16ac7a546e78d5e3d2474581c31e7a1b84672869f8d221a7c7a546e18a260764644830f0ec51b5e28981d9061e012411246cd83863cf2357cd890a7e0de48448f4a8d3f0de46c4469180ce0202346c05b26dd184e3098f2b1c3d1a0e0f590ea8cbf42a432dc0670ac10e4e1c984ef80ce44021c9c65b09de)) (q (ReplayFast.packedGroup 6 0x1c2a160c17f06e908ae0d082c0818f0ec41a940ab8456184a01bc181018d00ce01b8032807b197c055402f807a00ba20ac52b0c3505ee0c2817a803b006c00e42658482020c2f6865f215211644bc80ab04fe040413286a32132468443e430b8c3a4b6c33582bd08b2109419486650a5a205a0cec30b03390f9e01183e682db123c0b640c9856e0322063c179018d0a1e108828686430c84280417b82f6105224fc15103a2100404541518dca05440eb86e083a31c7424f81d703a2377a24fcdf1039238021f1c49f1cba38e41f18e50893f4d841fe89f48927075c8ed8504890f42c422c416996d2091a0a8c8691db1045e3b587690da61b6c08b816902a101b64da892900da2a2223dc07111ed0a6614c8493147d11864c6845f874a0fdc38e44578e3a08cc7ad4325845a089c192422f846208bc6f942bf8a220afa05fc0bf06a10ee65b683a4860720644868e3b07f23f8a178c665097900ce4828d630066379a14ec59907b5083e27c84f1213a210a0a6c69525121932053c27d0c0d025e1dc9157066213840a68097014e455c19383310082058c00c801b00a2117c214841f05e203342ed903f048d058e020807a829b455c19891a3008228a48719344812f029c11d80c5047a09f41089157064e0cc48d180410046025c21488d102d6117c17885bd24c2083a04bc2ff1f463a7401c807b00a64d1477b8461012e14ba053d157064e0cc402084e1014e411c07d86b5085212c414e81c7090d029e6478041014e14ac0b1830300f5029e06280412346455c198832709c20534182847b014e00e47d38f2f017201ec13f805304964d148cc414d92a20c140e380fb0d6a053414e83b516fd0ee68ab832706620bfc8d1804100f6014c2f5849f042240fc40782491cd6115c58f83b90e05127e8d1915700820cc4647903f101e14a222bc5471f46115c74e41ff83fe03541c34217818a3ca411682171d010e5e02a839689130444402431788220ca48d4801b2412433a169c4cf10bd073e0e785dd19cd0afe18b82d30c6a0afa23ec1e50d99114e36889d6882f17b4946802a845708ac114802a874b363c7b18d8f09de3dda1c3c7e708a50b1e26084c7058d0dae4f18638806300f40184309807600e491542d7a5020b5604180c4802715a48db800d05fe0b1416b83a505aa4404184801309e221741ed9083063e0c841b585d307620ebc4cc436b87621822190c3b1075e266a17dc55906d50096012847c85f31a2426f429386de4082066c0cd252502de1088293035900a624f8aad094a2a5a006c323016e00a419082d7001e004416a800d05f2440427682fb082e142c6e483611fee0e1c244450b86461172272c233046a00aa190c323220202dc014832109ca0ddc6e444e586460032190c0b700520c8c006900c816f0c8c20885ba80530c8c01482d505ae00349ae91b70ad213b4285800f05f6104419084e50e5a02da272c3791ad102de39a87250b560de46e58d51187e1bbc37687870efe157427280b71b391cd61bc8dc68e5b04340ec872486430c8c00691b70ad20b5c00782d509da0bec208810d06421c961bc8c7e8e3b351c392871d09de385a392c3791c391c761b98d468e2708442f6873b010600aa36cc651178d09460dc878f0cfa0942368c6d10db22682385c0f524f1049609281768dfb09ec2fc89cf01e606e492746e58eca3e02370c1d11cf51b6606a80db13891b4606a80d9143d0f565b08ca6872f013c1cb438d9bda1004768402f805e4bfa14bd2e30db1093e20b8b8882bb1e6c84e4129884e0a5a055c24f0bce14ac1ea85c104120834094801b0042004c82187ad175e42a40cb86a3057605745ae825708be195c34980ab071a29ec19c85608d8b0d6410a46b9884e4d2421e43d5901244fc127852b0bce170415b8a0f20fe370a000c00107a907b600081ec88930004224416d800205b208ac001022902d600080b48d6f00048b646b3800246720bbc00102ed194600086b28bff0004372458980021dda1c2c5e50bce194218ec5ed2152117212ec31d0bfe0e1412e8e5485270a4c18242bf862e144415f446d88da168215ec7c9057a4384209846b0d2512e625c85888cc70a540ed85c386de49322dcccf106f231d2220cd5f06f23a5a14ec0c50e3a0a721d2cd15001a0e920adc8df02b50c5618a808a87232b244dd83911596110449b85b9158201cc56289f914ad16e61d5893688832aec1d8893687230ecc56341df95de33745c14105820a012469341b383be06ca0a9c07f0882054c0458373072216e2045c08b10d912e61b983711afd110603f84410b8615a4045c4b90115170e220807f0ad221b2220c07f06290e4622081c903ae35f218ac391062a11041bf8ed703a239e2220cd6f03a235721c8c71306fe16e218ac1c903ae35f41bf8f1a81830c547fd407f81020cc403380c103d209f48cf905305fe01fc1c843cd8c0e1a4a1c8c21102de12046e19211088223740e6823d0b124c4c8a540c181020cc403380c102dd0d561aa83e081830204829833100ce01fc0f4827f01820e4422c8dc311ba11040a1825325464c4a1c8c8d1079a0202060d053056e02041988067018201fc0ad827f03d223440318391079b20b408085c315490e4633d8459072212b416143918cc6099c21385ed0d8a0c1435b83d90aaa1a6c35c89f9146a) (ReplayFast.packedGroup 6 0x1d520c7c5130e6e139c2ef416983aa063a0aac02f20d5053698d8b64826b11ec0044127824e04d40158235191504d61198237197d049e0628593047232ba058c0830161049630088f881af035c09a4119867215aa08bc02311a9041e2a58f8e811f034c27080230a461d142b292ad062214ec29e808f09d503de28c8882803f06040be801f08fd03c6163871c81db0c246f340d7870e09ec4b940d38ad6019c102832f02dd02960c880f0811f103c1c78891011d028613e8168811302840448aef0012034c4be8b8304ee27bc0838811022e01ac315857f215609342428b7d20ae081a050c08915de00245c1827701421a8c0698a3b16f2048c4be818d13de2044041811700d615fc13f82d705422c64316896d22a2149c14b8391056a028c35b80f516e225e48c390630d2601fc93282fb165902860698a3b01122bbc5c282a705ae27ba044c0a501da2dc407b8b83001209c42fc82b301ae2e1434a821112fa034c51d818d116627bc035843b0f6e1c7c050922d0a62154458c86cf0e1a1d243ae9165081a07bc044834d0c3e2de42c48577092d03b64f7811901da138208cc00912fa01ac05280d7170a2e0c0698a3b16fa04642e7837481db00244be806b1706029413880d7170a1a540698a3b031a109c22a84fb24c5029606b8b85170600240698a3b12fa22cc58489ef04fa07e458c82a50242188c0508b7120da07bc14587170ede03b48588b7c81430484158827b00d61a540c685f701ea10ec916871f0f2a0d1436c86cf0ab2153c2a885d10142029438a86b3035215e414640d7970600244be89ef00d609ec06b8b09024a2df437e8390824b2c2407982b3001225f403580d3147606349bc84e116f2109c09186d901460e4206bc27d01ad041e06981df0bda020c408802a81a725f408380d3170a25f41c8812516fa138462589ef084e2dc45c1819101ea002434a827b216201ac87f83450d9e077c37f870d04fa094458440d3a152034a092c3b512f904664f78b8312fa2df482b815501da2c643b581f90da62c244f28273079607bc2f941178106204438e410b84f60022083c3b1165903c605181f081af42c4069ca4712f902d6598802a816315ec180802a8127094c2e4406d8c76105a032c6631b1900a6040833509c2468c2b0911b00ca00a403384b9145207249084065856e05ac46882b92346158403380231b8605bc1888781202e186430a83e105e100a60338ffa8013034c4da8a99005229e40048a691252064406c825f0b9900a600489b5153229a406c80d30bb218ec2f6802b191e24a40c885cd0d2a4a84550844700ca00a47d3806d19fd019601480d31532002453485d9136a036431d892903220a9c1518a1915060664341812d21621a942e685ed03c6024c34a8447254200ac550897922a6274c0e288af08aa4d72014c24b01a62a640048a690bb226d406c892903222aa491e82cd09361a643b587010da61d1c3d082cf080a0f0c2e688c1246a4a84318850f0c2e0eec18685f5154203c4288866d0b1e10940e184b88013034c4da8a990012286403280b114f217342e984470bf202d41398aa7005218840a640b183f202c4541406581a624a44da819115321734223806515060ac406b80b114f203cc13985f9254a1e9429781768163035c0698623056226d454c80091432173422385d30d2a24a40c8850304fa106c3438aa914b60b3424d86a701461dac3b3876d03da1e8432886c30cfa4a94083810b080e0dfc05840d7801228642e68127154e02d453c841b145102d60698929136a064454c825f04e648ec0688085155101964da8a99001228642e6844701a6174c34a821112520644429884f050207e41548a5b14f21c6415a80a304be03cc13985f9247602d425f80d101ae4a945548065010a1e943568125154d00260048a2880db115403640d3936a2a6455880d314320354494819100122aa491e849d023205e429985cd0b2a1ea408b876b0da6086453c927115060ac40908a5b01461f0c07a8aa10c0a06bc319906d03da070c2cd889114f514ce55880d3010626d454c8a1901aa173446081170e39046655886a30576173408bc2671562034c50c8a9900122aa424e923d136a035449481910f52026c08b40d3a1522aa41da8928801324a452d80a3056a42c413385cd01a629a420d8a79136a03cc54c8447257e00245588aa70afe0932069c2110b9a24a452d80a3056a42c413389b501a600a404d8a990afe111c1268aa7073e048c0048a93023203d403680731541034e53480d302761c4a297c0a314b50816291864f09d505ce27f820503c9009e040852f204e3b6c0138f1f039a14a417f8ddd006a301437586ed0d521dfc1b981731fc60cc40a484e11fe2194c3d540278046009c248452fa3461242294c519195908265ca820885332dec14c450b88520e920eacbbf03ae0754642400380063762282c0c322e912fe13986e2843309cc1e540ab81560862250c4bf07b9124e298851309250c0618085328053128401490a9145100a634080288a0309e42e644a1894214042538681152d14062508681142d009e468816b0082014c01344f18bee0b2a263c7ef028512c65de84b08983111c1c844b199062e9c69b448f8c8a0aba217ce7504664ca2186d28d09360c3433b86a685fb42fc17e83a486eb09cc46d4353885e)))) (q (q (q (ReplayFast.packedGroup 6 0x4c162800d09de444c056829303b2027428989d90e5e001c1e08e4080930de429591a70026005400691b709de444c0918d3b1cc23b5c7f680ad028e0a641198049120211141bb83610bca07a490b902120060b4c872429389de02b4149801509de444c09b8b4f053207a41bb81431daa12b448783b312210a661c980148527215c1bc835f1acd09ce13982931d2608a474f4293846608b47ab42739c6e37bc192871c8363034c0d840ed84fa06fa018c3b7124100be018802f01d9031e063839d12bd09a610d8e0a84b70ec41d7894e84970dbc80d4023804618ba107c023041d077e011838481c3008c07041c980461ba20ddc0230375002e011800a82c3008c338414d804617ea098c10b0246076409b41138b56043207ec4270bfa10c2042c4bd01f900960e184f2803f329c047801f19e6072465f401fa63a053200ac52b207e47cc008801f002a12ec906903b069a44da00ac52b002a007c26a903f00224834889808506b217a400684c51781005681f8015001a444c1e48024803f444c0b0801f0bda084429591bb23e6034c8d3800d0226131c0f4411383be0a4c21f8feb1bae044c69b40258a5646ec9068130803f40fc00a8011001a14ac0748299004a46ec906885f06ae007c317839502f20be201dc3f700760afa085c10b19ea0dcc63b410b821613bc67e418f8afe043e0f4809184b609f415b82b906ce4ccc048409d86f213bc17f80350a26025c67e81d9015a092c363848b0e5e1bcc37880071f2a1afc3c4809d06460ddc1b0813b16823ea47cc810f012a03147cf8083222608447d7860b07be063a125c5131912465463b410b86f231da06dd1ef037d024e5a389df0216024c4ef9277074a026e858845c812715fc06d8b490126093404d4093968e277c5a1809304fa259c0048b0100d61bf455f40db93be49dc4ef8093011209f45a3896700122c0434a85d3032201ac25f4093812628ac06d845d22a6026a06dc0db01122b944ef8093145615fc13491e5219609cc5a485d912ce49dc1258d3284e742a49ae844b074109a6044923f168d036e4ef808112ce022457280d901b649dc1258c9c81b7024c51589df032e1a0c2bf82d922a217b4854867508961b12049c0db0126117206dcae50012259c04480db027609a48e389df010201ac93b8c9c84d32b94134873f17463832134c08915ca036c09d82d484bb45442f690d303c9092e0358008845709cc643402183ca00842ad92f08417485c1bc870e829f0d741244141960622144e641379ac213bc1bc8ea28247048c7d584ef1f1a0dcc6d0412386f2368208fc383042501f683a807d0de213a409b4115899e4462052c24b0492082a049c09b023e024a04dc967167a2a240918b49215228ac08a849501362afc4ef90a91456029436086db16e60222091cb471512259c31d90b113be2afc133857f02462c0413e8ae50baa02242f680d900564d74248412380d6064407981b922fa1c4436a92770235047e04d896681230b040488186822b066c352811f0242048c58a8b3d0c6e024c0a0889f0ad62a24040930e8127066c3528093022a047c0908b150c6e227c544856b066504565448abf12ce028c0448093031a045457280db029e1b7436180a513bd04564b3818d08362d1c4ef8b01088e035403581148127066c35290b10afe2a241268b49054a2c54040834d0ad6024c387421d83d60fea10bc4590a1500968dd80248427085c109871d0466087473f41f78a3a14a20d0c7d11639059e1f680c4827b1a1c2098838823304f402681ed1e2e059c0ec80f9038604620b3c2b11a1e32541fc8d06827b013403f825d09063c5c9a08053101a0ae4349846b11a21d6a07cc86f067e22ea026c1b704d2072c16380f903420acc0268f19005600e47eb857f0606120c04082ff065a07dc09e897b06d6059c21686eb0d52190a09ec4830afe0c0c12e8783027901360db81cb03420acc2bf81a7039a01340148e3883ef084435a83d080fb191407b404d8afe0c0c24183f9007221bc02683d900fa3cdc7d985b705ae1bac382822b03ee15d42b982811e4647747de404d8afe0c0c241825d009a3ecc19684351b560db41668fbc809b14dc026840905ae1bac354920705cd0b5e2bf830320ea25ea159cd072646191a0d0c57f034e07340e581a1036e01fc232856f005e342c3238d0d062e0ffc6808d090a6e01342b5874505fe0acc20482d685670f648f48cdf0566340a16bd04b19ea1ccc37a9074859b48243a942c784d203e42bf82c706e20c0a163c57f039601fc163840106e2328a163c3711a7d03e60db80f885630cfc5cf426984d20ac42bf920f1d610ace2db8380856315fc15883711db50ac62bf840106e237ca134d1070e3907b60f6838d1d5507260e48cd481f3127c27e856b0e8a03e41588269093e0ee419a8886856313f407c82690e3a100415840f9a4b20f6407c90ce84d3092413442b1893e0ee45b2833519e5010602087d2854f14ac041915103d617c40f242a384aa289a14bc597086d0a361f983f100550a2e2af824684e735c40ec8dd884bf1334730425188662e6c2f1423988da0f6a103c5530aae1732102c57d0b8500f601e823f0bd9001628686f7000907c612982b7057217220f6c33f1bce0fe475941df9d7a3b541b68d6c83ab03f41bb8168835347f4403877d073e) (ReplayFast.packedGroup 6 0x4c0038003001a46dc0118075012611540344075810640a41ce83b702261fe46518e411cc2097c0824069a152020c17780ab102200ac03a895115e62b6c5108af51396048431283c5094e01a203ac5d7172e2e8458d8a0514a6062c03a40b384d6253a055c083076e044c3fc8ca31be6390412f81f7210d001e00980052152020c052822b01560c7c003849108aa024c169846e815708ac07780aa815b0edc00440ab845605ba011c0050d4212b418f84df096614ac20a81790045004e0528047000a42a404182cd00260a4c0d8802a814b02f4044822b000a42a41db894712c225fc48484550d36020c3fc88ef12ee03140c58279054247541d6895c800f05bc6e184d7014a001c21c84ff14050296410837306f21a7a04cc1850545011e04080c109c1001611580048023106c005c02103d1001600281e921520bbc35086650c52189c20d8020800b001400583031b86000c270400580161a845dc84df02fa44d433586692272179c069814d013203044b18a61000a40fc00882b2800b0c4c19d829f0ac6205c73b8047000902662f38669029a116c20580c68017093435084ad09be05f40bc845100ce002c1a780c6801718ac33386690bca002c04c85a306860e5204ac5ed251a4092016c1070182019c01680ab03da0254117824f014902ae19380c1005a041c0338095042202ac11780fb014a16ac04483d9034102966f882311db10256060802d06ca05d2016c1070182019c0fd82fd015a0bfc07c802d020e030417f806705fa0c9c086860d0b56124c7f4402d820e03040fd82ff00ce0bf407c802d06be0252016c10703f6184417f80c100ce0bf407c83270c1e3fbc056803903ee04e40a88489036602cc05d80b90dd6404401687070b96089478e80a50379054608381fb0c1e030417f806705fa03e4112815081f304e4100860f0c2203e48a58fe08403080430683711fad080609c80f9118507ee083813902eb09244a840958c1e1844591828d200a02548114107840205d4033810708ae080c100410784de018c0fd820105fe041c43b87290dea05d438e8a8f059e0b44091808f035909be083824f8b560222100cd5f00c607ec03383d282eb018c100817484070bfc0838063229607ea0bac6bb05fe041c03181fb00ce3a5c43b87290dea3e0c7ad81751b2908061b881fa820f018c0fd80c1074a0b641fa83ef020e2c7c7be410780c6030435d82d881e32c3c1378a04815b1c7401580ad0c1e395a06fcead07c6075c07840c1820e037c3488331066a0302083c0df01eb42c451440df8d220cac198833504ce01fc51484550ee2173458f80090d36370c24083b706aa16ac49088e3124623f42fb80f5020e037c1f4881e83ff1a8c40490b10561077e01483488097012c1704115840225ca077c01d1b85035e10380088097035c0ff871c803b0c242b0830303be11c415d90d30b8217bc29586610cba195c1848469058a023c2c181e922a20d5c00e811500960cdc59d88d1259d012e2e085ef0a5645441ab854105d20cac5c4841d00960e8200ec5c10bde14ac1e783410b8a007412780ef04050aee33081df0b0607a48a881e483bf17942f386570cba19840f486b121ca077c1a1839502fa237411e82ba861312b4181c66106a10c0610d802c84db20bc22e826c803300640f242fb85f6485a117c139045e3b6a17dc64505f30f7423c84a085bb0b7425d42f196c210c2176c34b021503a6074837a85cf084452e42d988be07ea01bc24704fa00da050c84701410b5e08581d90245087e2eb821f0059062611f818883f707540fd808100ce49547b441fb83aa15a41d2808102c6014402784e103b710a485d82ec83ab075467484ef0b7107561b98c7482c3158413e863302c2076c20782e909b6249c0ea41db84fa41b40fc86330cb604043028225105a4d04971816f11220b5a0b0c6330a7e426c677805f03b612f435182ac80bf09f483681fb0c660404302819701c6015c0c3812b025e017c53d816083b718cc5c6865b02dd03a625881db10c90216074808485af12f43848197030e015c27b84750d990b560ec8f0285a70edc2eb8968859b096c1d783b104d7175c4cc416d8d2a17dc1a9816d05964dac3a485a704d504661338118826b01bc09a42c789b224ea09ec68f02790b1632f90988583197c84a4027804e34fa15fc65b06150ace32a85c6849f093c3494171832205c20cec1cb03390ac632d88a8855b196c42542a58cb60e6a107c4ff041d0a6635c8428820b0c3c082416d8d2a05b2115c22b0cb50a4e4c883bd0ff1031e1cc80c7012508ae2bf90b083c71a6c2d64137826e3a6a0d4c6bd03c6231207bc0830ff201b2056c4f50e39028e15a80a30bfd02766f68d531cb238fc72b868b1bfd012e18a933080930e246e140079b8647a40b7400590b60dc41af8efc800713bc8db80070006444c27791b7001a14ac8d38007009240fc0079029002a18ec00985ab000a042c63d8c6d18de012c119816901ee42f42ba857318e6237463e40058fea001404e81690e1e07a404884d2813b35942d581a8800b16ac31d81d9191244b400240498fea40a46b88d591b6e37646438da3045608cc9028d4c800f40fc00880150c7614ac8d3800d09de444c1bc8049000e042c6518cbd028e144c156828106c207a42d28d210b1a0d5a003c04906f2)) (q (ReplayFast.packedGroup 6 0x149c07d9229035e268c858842880bf149488a808f017a023c8da832f00ce14948e582b7057213840f492ad0aca0c4429d808d030a3db40dd842912da42440e3805e811b028405b896d2122017e1458012803b02e4024808d04ce42c402f835b03fe434435184b70ab608fc00e8179069a119c23e82bd0b0e1b3202fc0b9011a099c858806700222c7c25e870902b2116402f86df106a02a42c883b319a60512054c00901e209ec13889d0811b023407f80f480bf42c40088b1f009206240ff84bd01c6017c06e84ed0271023607f8a29009208ec05c8067000a135c26a845503d2237413e8103011a0b7407080a901ad03fe05c806700222c7c02480ff0203063c10540ff80222c7c02480ff047e329c858804903fe12f43848159042e058441a40ff8172004458f8ca701f6070c889833a81cf11f44c284f7213a4962046c57f03d2115404692cd225613dc27f83cc81bb49648c3854900bd004600881590622012405c832900ce068c06e808d03d21694152408d88aa07a420d808c81bb004406e8049047602e403381a30a860b0c1d1401181ba0c443a280b900ce023c02480e7000a12ec2a1801081d7191415540e781ba023c15c82ac81bb42c406e80e70bb6445a073c53f00ae05640ab81f508b2040434640dd81ba023c07d87450f3a082206ec08f0172019c02480dd01c625b425e40dd811e03ec06180b9163e1b340f0885901ba03fc22c40dd83460a92064c115003d02e622e90b108b6001c002809305be0c842b58b1f0092109c068857f0482106c05c80c900f102e654285cd123a26ac53785d301cd01e617d930e80b3155487340498092037404184af017208ac32c404981ba01e4041804903ea106422c404983d602e403c80590cb6012206ec22b02de02e600680788137001c48e4079810601e403381e9032e02e404d80430a0a0874075851b0b49026e04d827f017207ac15c807900ce07a48f284590202461c06e8793041e057487086372255037604d807900ce07a406080dc8173065c8a980b881bb079c19d40b980f2019c04d81e9028609fc13280b90086141410e84db0b0902e60f4814306fa004a04dd0b1017201e404d80830182004c0cb85ed205a0cec3a28bc3050e04b45b1879c817301e4033850503d20a9c07d409b81362024041409b800a01e4132808307260b0413f8459057229ec08082bf0f2501e6041935d063a026c03c80c305ee02e415c845d215a4b8c97540b984aa09fa03cc01301f615fc2c540398cb600143984007a1060bfc2b58151000e04d403782070b9a04d434d806f000a42c4091841b04ce00e404a892d1232245422785f90b3e1124320851e80730ef409a4007a10642c417f8081007215ac2bf8d3b02a2420c0038079000a02e42c8899c81730bfc04080390ad605448418007077a01e62e690b108362b5458781b9031e334201cc175000f001c17f856b010201e40ea857f1a7600e469e81512106001413e810b0c8a046c05c80dd0322266c49692571281046e04a83bd140d0376003844f017203cc912811b0ce61a6c3678ad713361bfc3c781b9001102e658883bd12b501e603c90828073420c03c85cf000e054410882ff0102420c002856b03aa15fc120823d1a7632ec0858ca119c6146401c80b920d61bcc37886cb0e36483406e8d2f02b634d4324814b055d0376221844f01b9056e17f856b010205440859083084e135c0ad83b10129056e00386170f4a0bfc0408ca102da075465d8ca1007208442bf8d3b0a3241ac378871b0dd6067c13e82a9055e188c141869519b60244668815b06f205c20adc15b089207cc2b885a90a6a1fdc3ba415b82b6240a0b6c6d505fe02040ea811301aa051c08d817101e609f44aa415185fe020484180050ad6004c0a8816d000e059c0858235197505b60a89083000a05b45d483bd133905b617f8081021605b40bac207076226620b6c2ff000a08ac040856b1a7619140b3c5ed1a790546037847280e313941eb406f80de01c404a4135826a00220a6c183084104e63958566824b00a419c4119823202f2089c18d03160252082c69512424afc254891903f2246a07dc245205a004a07cc22d018903de12182130025028605e82b9056e02dc0508012803b007425e40ef802609d428040d7923e0022069cb2909ca059a063c5d3097d02f60d680bb8492004a055c1f90025025605d80ab11f6025407b88ee8157001405540bb815602f400280950bda23bc00988fb11f2175405d88f70d2e019c2c884a50c96409425788f3073a23b403988f1024a13c205ec8f7075e23aa05dc00511f618848a988f2812b23dc04a88f7000a23ec2c888f7083623e447488e311ca15542cf82210f16078a058c797034902ae47b8095876623d2023c3b5076623da011c0050129004e4a68005008e2bec044928d0ee21214270842712a21a9412d8945012601cc57980130bee42b457a8621078a0b2c0d2802306e21d0c20140a580e60c8204ac5ed016101d606080808027020c009406d820e0752034c1d5020e0202023c951076e011c4a4894d000a254c115859100d2251c946842d257501a600289530b22109c4a388e7094a4a3404a816d09aa252c85680f6808f25341db825b128a01cc4a140238e921d741644013902201b457d40078ab2035a002c4e1008e08ac00290a9014a) (ReplayFast.packedGroup 6 0x844014916720d61bc438d804d21921d145ca8281001200a4996801f01d6073a026c039006600a40048285037e003c9114039806607e411581e923ba00e42b583110ab611f201cc22b001200a40324033817a1704047802b006600a405e808f00560844115851702aa1bc438d90b10422023c0148009050a223c06e8281055618ec042402b8052004c01581d50e3a08cc7a681230636223c05e829b08c203641f583fd00721b5c7a982731ea201dc7a74033817a023c01490b1001200cc0d78849008f10ac218403380120584243403180520532015c22701f100a6004808100ea019c014805f044a058c027805109c2076c01581cd021a406a015c0671af60de478a40298052020403a81de8053011c0408033049201bc026802b005200c2015c0750102019c0238211009a00cc02e8029034e2bb4378871b1fc22d5c247802a80bb04642a68f1926522ccc73a802b0c1619141d3863c8067013402382110102019c0b5808f00664ca45ab8a910056422c378871b055e0aa431d8281241a11f2019c08100ea019c0478517009a00cc023821100c62bb437986f10d961c6c02e81231c723f7c7e98daf028e0abc3248fd900da01a407b8d551f961e0c2b1406d811e08f40488f390df63c9202ec0470102018c039404d808e0844040807500ce0bfc031805d011e01b4026807383ae01a4037c0910d9901b68a5804d039a0bcc1fb858080bb011c108808100ea0bfc08c914a809b452c18383f72495011e0098047009a0174647828880bb323c026801309ca025a026c013010201d403388d1011e01340b18327044a45d4028804f09c2025c11981db01390136647808f008e004c031804d00d2075c29c404d811e011c00988d1085e04cc02682330955013613480c4808f004c04088d100c60b3c02382270466086c03482b9056e323c272808f009a017417b80990d921b34035c07501020a441478693030e1abc96287d280bb02dc466404d8102019c46881331a8a0dfc7084047859e020403383a88063025c994402b960e3f7a012c02509a245c2012c04709a2002413d80250056002403481d90cb61102015c3b507660024012855901261534015807f0062070c0f8833b0262063c04480130092000c10f4031801200942a683b30ab2024c1da802b00fe134432d820a805711341d9801509a2196c004802b00c61bf44ac827d002600c419383a080631a7405490f9130e4a84044402b96d60f1a012c3b50766009424c8088804b1134004827b076602a42688ef30f321dac2fc85f70f4225644c3861702c202cc0444009944a002417a402384fa0092004c0090062009c011841b00de0174026806b005602b485882670012173434d88fd1232454c2fc8925103649b49b5402b80560022035c0090b9a01b44ed405d80de008c3b8805d009a009c0898073012a2a7403585cc812b173c20d85cd0ba6111c06a8a7d04321b3c386926f03de138400e824680e704ec20d90b10afe099c24280090b9a1a6c039809b088e12a42f080d5012a29b422a83630a86396204dc5cd020a42c420d8267001229c427085f901e61a6c21382e51c9e40f400a87b30f4e145409f80a2812b002434d85e101aa4754539407380121a6c53e85e1153901be004804d00561644004406d8ba600ae1db892c8047013401186e70af601b4037802b00921382037c013009a009c00480d90b222a72036c02322a642c413f804d0af61dc437380130afe009c004806d003a00ac06c803080db407c46981b480d700241db85910209017600483b7013501360028a28804b00943194027815a025200ac0a1004e00541db8ad4804f24fc00ac015004e0edc0354027802a01ac34d855500de0254499827b07660b1c00289410b22009c2d6878d0f424da46258938804f00144a0869b0cf2167449a80730ee224e4242936907221e7c2e980b0802b0054013800701c5009e026869b0aaa005401389bd04f601b402e827d00260b8c1c8405d937a130407a4027809a0efc026869b0aaa025413d87d900da009c498404d802a24f41da8ad2804f09f400984c307210056002804d002a004c13b805d0baa009c49e89bf03220d145668c4b000e024a013c015002601742ea80050aaa009c040856b02cd009e00a801300ba175413b800500da15fc2f68591004d0176002805c802b001400a805d95ae25044e089f907562b3c0528ac2802b02fc858827d002a01741338005009a0e442e98447023a035407f405d800a15544df8ad7143a017455b4015a16209f4002804d002a155449e89bf15ae2adc1c88191088e031a00ac005009a1aac00a80bf937e0edc04a404d8d361a5456b4015a16209f40028015128203c455c4015a16209ec1c885d3023a185c06887a70df207740db801500be023c0264015a2a615fc0cd801502a616bc05f824a802b001417c8d2f002a120207fca1b01e223fa07ac93b156a03c60c8922481c724cc04983bf157903868618a39221503760df80db0bb603da06bc0131346012405e40b99be238040e58ca0816f07346fb406b927a01ac4df40a9832a064c04a40a1815a245202ed2bf0721005e3668311002e445c46f819700b5005e04686cd0a420c44050852301f602a407188df216240540cb868509ba0174070801703c21f841a340a980be0492050c05f00520b6a046c0130e8a))) (q (q (ReplayFast.packedGroup 6 0x6400b80108033084402483e102561f540f88305002f454423e4015868200340058211056e1a0c00a91510a5642f42f8847c802b084415b868316d600448f28043035605940044011801e0022006c00d04160022007c001261e01c409382f903a608dc6ef400d80160844006800f009207c418281f1056e17b4259800500ae09fc22c909d10fe006c2df8238801f002c64f800b042207c4456830504fe003c20a85ed000a04a2006c00b001a07c415c82b7042209fc12c8049060a07a43eb85ed0a0e0972006d05f0016327c005821104fe094c4568305001a003e0e1833c801b1054094400b8026002c03a81010011002e0048013001609f40068081056e0ae40078015052e004412090f300aa0f9a008c0130016003415b82b9002609f4040800f002207a200ac01300160adc468816b057200542d781e901c247740f292cd225613dc27f8693014e005c87987af00aa0e5c097829d083d005e009816b03ca4b341f0920d006d0056009800b001a0adc46882b903d245ec009827d0102003c008c011047a000446e8e768023004c13e8081001e23440b582470a5a261401c829106860cda007c001002a01040bf818109c2076c739850903720094586400d80a603b2005c10100250006115800d0016000404780fa801b0024006800f0016444c008801d0052002c006911301d100460148849194e42c421582f0801f002c00080f6801b002c00080fa8017003c00580090032004c000800d00be023c123801102dd00360f48013000200a490b870f005e422c00686f10f12000c1238079002e00740218393015e06641f240178052485c00b80130002091c17c801d00864b4c66784c706d21f0445340198016043c009400f801e002c004801303d20244017808f0052459c0d3906b0de61c9c378871b0002237401081c5042a0c6414a400f8012002c0f48013012200a402f820a801700240008029042200ac0f48033011e0c4400582ed0396088c88b853f209e015c0078019056e1ec43de4033805607a40008029002e002c88988dd040900be02d8029242e0dfc387402b80021cf4015808f03b22332010c0910012011c019802900b6023c32386450e8a0c44108827d005e0aac09d8281004100ae0008029021608cc10d8c908017000411a8300800300042e0800b0055000600580010a0a000402f800b0026139400b8008805744ec000400b8422000402f8029045600ac11d823d031e40a40fb800920d6005c00580790e1e1bc40a388788057000401585c10a5600d41c985e8806b08fc014800100be002465381c3000214ac2e090b1207643440be8117009500ae000805f005200240b48035194e070c00b90b1045607a410880bd03ee030c83586f10e36053c09d82a9050200ac01190f9006310a4424402b972a261427c91ce802f00a416b400b80520112000c017000200c4005857f0056023c02e80130052139414480c50802164c004402b802e013401e8017000200c40058013005200ac11980450011013600b80010062002c0098029009a000400b8031001600aa018c0170afe00c4027805d83ce07a2027c001002e00c40f880130056013c01ec03d238d016e02d81cb05a9016e014848c809f00a4026c4a3001100c600b81f10002004c0148031011e13941448007018a263426485928063005c0f88001002600a4003802b046600c44c68045817207642314031885e0022015c029261e0022005c0130fc6094c2b690bd01a6030c823800f010d000600b857f047a069c11d82110052001c13e81f102aa0024378871b0002002c09d8045005e452c015856e805f00a43238033091e011a000c0170afe084411e823b000e09f40f8800900621d1401481a702aa1bc438d8789056e00bc00a82b50232452c39086470066011c3d1807d0c8a16cc2d885b505560abc27182810226048434d903516d200044208e33013e04240bb40478052011a005c0170afe084411e823b000e09f40f8800900621d142b582b9056e00a4005856f019e11dc26583d9206a2ed4930813d0b4215148488c4b04c60e2c88e400b802e15fc108823d0476001c13e81f1001200c42b583290e8a0c4401481a702aa1bc438d914b0112191c019800b05020aac3228fb71a1a0674782400b84fa08f42bf800a808f34340e58f04806700a417540318052069c0aa86f10e361e24017930f242e01e417c82ab050240d4072914b00fa138c9888b4c8057132c2e583d902f6104446c84c500c1005e00b8029005642c40248009006600c4424403380920232018c02907aa011a015c0bd011e00aa00bc0330456065c0048031009a0924061805b002e00a4142804f02ae20d202dd0150d1200a400490b1101208ac022801d08ba013c19490c903920322027c02901d1013601485cf0b82007c41a812d01b500c601990150d0e42c484180290012065c0fe8031004606bc2148849002f005c2b54023832e42c400e845902be04bc0114031805200244048045042202f4875808f0c7e19bc018805b229604bc06684b501bd00e606581a9130900ce0148033216200e4024804f011e00240268848809f00cc01c8049216208ac01480d7009e1d149148bc3035e25b43e2800904a2445c996801f0c8a073a027c0d72162013602480290f8a0024142842b038620bc0df4039807208ac019823f034e) (ReplayFast.packedGroup 4 0x19fc00d400f801a002465381c30676003c00680030a5603dc2e08022801f003405e4003801a000c01681070182002400781d10e46044433d83f72382022a007c00f0156467a001c00d0012329c0e1833b002e0034858800300122d840184017801a02ea007c16b223213dc23e400d80ce0032005c00f018a048c005803b002d008e10885ee8027008c00940218422012200ec21101dd006e108811e8033053c009400180023a5200bc0011cd9005611f8012801f000474e400b800204da002c00d0102001c00680930016001422e843d002d002e00680150642006400582110012006c02485ed001d006e005821104fe002400685ed00f207c407e87c6801f003c0f883048033000400683210126002c10886e71662164476d4015801a005422e8001002a003400582110106114c21e8dec802f00042844015801a002c1088005002e012400a401785720adc828401588a617b405a401180024842006c2b9056e002c108800d191e00540f480170022084464780c1115a09fc2f680050532103a00bc8d102d60ae415b8211060a0bdc13f825500d605cc1064015856e002c108800d191e03040a484e1008205fc0c08015082a14ac20f90bd085222b200ac1db038d00464688099259e095c03586c8801b002c1088015009200343ea83e10256)) (q (ReplayFast.packedGroup 3 0x15ac0038ca70002050485881c304d90006049856b001201a402c8000800b000c2bf856b0009000e001805f00ce0042001c0030016003c060803f001a041c8589015001243d403d8687269e014402a8422801f000c0098021001d004e00581970006019c006800f002600246538835038207a427b88de801f003400490b110920f54214400b800643740018c9f0006003400585cf002a002400f85db213a06fc301885f16de0982005c00d0012329c004800d2162000c03380fb0186176c2ad8019037e07a421580ab01ce1162001c00d001e00b408380c10006019c00e802711a2005c0e882290015005e88c82e7099e) (ReplayFast.packedGroup 0 0x240018081000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26134 : (runProg 6 (evenMask 217) (s26134,get4 s26134 0) p26134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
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
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h76 h82 h84 h86 h88 h94 h96 h104 h106 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26134 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4050 u76 76),Z7813,(R u1 Z3 1)⟩,⟨Z1268,(R (R Z5052 u76 76) u124 124),Z1268,Z1268⟩,⟨Z2156,(R Z6219 u82 82),Z2156,Z2156⟩,⟨(R u127 Z3061 127),Z7065,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4458 u120 120),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1447,(R Z5253 u84 84),Z1447,Z1447⟩,⟨Z2345,(R Z6726 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3244 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4754 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u40 Z1819 40),(R Z5614 u120 120),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2535 113),Z6839,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3540,Z7357,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4888 u72 72) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1944 38),(R Z5849 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2732 113),(R Z6931 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3797,Z7686,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4114 u76 76) u124 124),Z7849,(R u65 Z28 65)⟩,⟨Z1296,(R Z5112 u120 120),Z1296,Z1296⟩,⟨Z2238,(R Z6527 u94 94),Z2238,Z2238⟩,⟨(R u63 Z3127 63),(R Z7118 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4574,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1506,(R (R Z5300 u84 84) u120 120),Z1506,Z1506⟩,⟨(R u38 Z2363 38),Z6745,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3293 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 Z1837 40),Z5763,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2568 113),Z6861,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3632,Z7444,Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4911 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z2035 40),(R (R Z5866 u120 120) u124 124),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 Z2846 127),(R (R Z6989 u70 70) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3860,(R Z7722 u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4198 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1330,Z5178,Z1330,Z1330⟩,⟨Z2255,Z6611,Z2255,Z2255⟩,⟨Z3186,Z7143,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z437 65),(R Z4682 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5481 u87 87) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6764,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3393,(R Z7270 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z679,(R (R Z4812 u72 72) u87 87),Z679,Z679⟩,⟨(R Z1870 u104 104),Z5782,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2632 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3706,Z7622,Z3706,Z3706⟩⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R (R Z4965 u76 76) u87 87),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R u40 Z2055 40),Z6027,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u113 Z2947 113),(R Z7013 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3884,Z7745,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4344 u87 87) u106 106),Z139,Z139⟩,⟨(R Z1390 u95 95),(R Z5227 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2300,Z6691,Z2300,Z2300⟩,⟨Z3220,Z7170,Z3220,Z3220⟩⟩,⟨⟨Z491,(R (R Z4733 u72 72) u76 76),Z491,Z491⟩,⟨Z1786,Z5546,Z1786,Z1786⟩,⟨(R Z2505 u104 104),Z6813,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3460,(R Z7321 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4861 u72 72) u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5830 u124 124),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2673,(R (R (R Z6906 u70 70) u82 82) u94 94),Z2673,Z2673⟩,⟨Z3737,Z7646,Z3737,Z3737⟩⟩,⟨⟨(R u86 Z1057 86),(R (R Z5019 u76 76) u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2140,(R Z6099 u70 70),Z2140,Z2140⟩,⟨Z2990,(R Z7040 u82 82),Z2990,Z2990⟩,⟨(R Z4004 u72 72),Z7767,(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4068 u76 76),Z7836,(R u1 Z9 1)⟩,⟨Z1283,(R (R Z5056 u76 76) u124 124),Z1283,Z1283⟩,⟨Z2189,(R Z6231 u82 82),Z2189,Z2189⟩,⟨Z3073,(R Z7096 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z206 1),(R Z4486 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1467,(R (R Z5274 u84 84) u120 120),Z1467,Z1467⟩,⟨(R u38 Z2350 38),(R Z6730 u70 70),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3250 127),(R Z7225 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z569,(R (R Z4761 u72 72) u106 106),Z569,Z569⟩,⟨(R u40 Z1824 40),(R (R Z5635 u106 106) u120 120),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2540 113),Z6844,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3560,Z7365,Z3560,Z3560⟩⟩,⟨⟨Z758,(R (R Z4892 u72 72) u124 124),Z758,Z758⟩,⟨Z2016,Z5853,Z2016,Z2016⟩,⟨(R u113 Z2743 113),(R Z6970 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3823,(R Z7691 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,⟨Z1300,Z5152,Z1300,Z1300⟩,⟨Z2243,Z6551,Z2243,Z2243⟩,⟨(R u127 Z3152 127),(R Z7124 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4640 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z5307 u84 84) u120 120),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2367,(R Z6749 u82 82),Z2367,Z2367⟩,⟨Z3318,(R Z7251 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4781 u72 72) u84 84) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1852,(R Z5769 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2573 113),Z6871,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3641,(R Z7567 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4924 u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2039 40),(R (R Z5872 u120 120) u124 124),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2862 40),(R Z6995 u70 70),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3866,(R Z7728 u94 94),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4230 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5182,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2259,Z6623,Z2259,Z2259⟩,⟨Z3197,Z7150,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z447 65),(R Z4698 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5491 u87 87) u106 106) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6769,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R Z7282 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z689,(R Z4820 u72 72),Z689,Z689⟩,⟨Z1886,(R Z5787 u120 120),Z1886,Z1886⟩,⟨(R u113 Z2636 113),(R (R Z6890 u70 70) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3716,Z7631,Z3716,Z3716⟩⟩,⟨⟨Z972,(R Z4975 u76 76),Z972,Z972⟩,⟨Z2104,(R (R Z6035 u70 70) u82 82),Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R Z7025 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R (R Z3974 u72 72) u76 76),Z7755,(R (R Z3974 u72 72) u76 76),(R (R Z3974 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨Z150,Z4372,Z150,Z150⟩,⟨Z1396,(R (R Z5232 u84 84) u120 120),Z1396,Z1396⟩,⟨Z2326,Z6707,Z2326,Z2326⟩,⟨(R Z3227 u94 94),(R Z7175 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4738 u72 72) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1796,(R Z5563 u120 120),Z1796,Z1796⟩,⟨(R u49 Z2518 49),Z6819,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,(R Z7332 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4866 u72 72) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1932 38),(R (R Z5835 u120 120) u124 124),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z6911 u70 70) u82 82),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3759,Z7650,Z3759,Z3759⟩⟩,⟨⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R Z5033 u76 76) u120 120),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94)⟩,⟨Z2144,Z6135,Z2144,Z2144⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7045 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨(R (R Z4024 u72 72) u106 106),Z7790,(R (R Z4024 u72 72) u106 106),(R (R Z4024 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u76 76),Z7841,(R u65 Z20 65)⟩,⟨Z1288,(R (R Z5066 u84 84) u106 106),Z1288,Z1288⟩,⟨Z2217,Z6311,Z2217,Z2217⟩,⟨Z3091,Z7105,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z237 65),(R Z4502 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1491,(R Z5288 u84 84),Z1491,Z1491⟩,⟨Z2355,Z6735,Z2355,Z2355⟩,⟨(R u127 Z3260 127),(R Z7233 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z581,(R (R Z4765 u72 72) u120 120),Z581,Z581⟩,⟨(R u40 Z1829 40),(R Z5651 u120 120),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2544 49),Z6850,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3578,Z7387,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4896 u72 72) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2025 u104 104),(R Z5857 u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u38 Z2767 38),(R Z6978 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3831,(R Z7696 u94 94),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4168,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1304,Z5168,Z1304,Z1304⟩,⟨Z2247,Z6567,Z2247,Z2247⟩,⟨(R u127 Z3163 127),Z7129,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4660 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5311 u84 84) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2384,(R Z6754 u82 82),Z2384,Z2384⟩,⟨Z3326,(R Z7255 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4800 u72 72) u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1859,(R Z5773 u106 106),Z1859,Z1859⟩,⟨(R u49 Z2597 49),Z6876,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3649,(R Z7585 u94 94),Z3649,Z3649⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4932 u76 76) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5963 u82 82),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u49 Z2914 49),(R Z6999 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3875,Z7735,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4242 u84 84) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1366,Z5189,Z1366,Z1366⟩,⟨Z2263,Z6663,Z2263,Z2263⟩,⟨Z3202,Z7160,Z3202,Z3202⟩⟩,⟨⟨Z459,(R Z4712 u120 120),Z459,Z459⟩,⟨Z1736,(R Z5499 u87 87),Z1736,Z1736⟩,⟨Z2454,Z6776,Z2454,Z2454⟩,⟨Z3433,(R Z7286 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z693,(R (R Z4824 u72 72) u124 124),Z693,Z693⟩,⟨Z1917,(R Z5819 u106 106),Z1917,Z1917⟩,⟨Z2662,(R Z6895 u70 70),Z2662,Z2662⟩,⟨Z3724,(R Z7635 u94 94),Z3724,Z3724⟩⟩,⟨⟨Z979,(R (R Z4988 u76 76) u120 120),Z979,Z979⟩,⟨Z2109,(R Z6067 u70 70),Z2109,Z2109⟩,⟨Z2966,(R Z7029 u70 70),Z2966,Z2966⟩,⟨(R (R Z3984 u72 72) u84 84),Z7759,(R (R Z3984 u72 72) u84 84),(R (R Z3984 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨Z161,Z4398,Z161,Z161⟩,⟨Z1403,(R (R Z5240 u84 84) u106 106),Z1403,Z1403⟩,⟨Z2330,(R Z6715 u70 70),Z2330,Z2330⟩,⟨(R u63 Z3233 63),(R Z7180 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,(R (R Z4745 u72 72) u76 76),Z512,Z512⟩,⟨Z1800,Z5572,Z1800,Z1800⟩,⟨(R u113 Z2527 113),Z6827,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,Z7341,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4880 u72 72) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R (R Z5840 u106 106) u120 120),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u49 Z2701 49),(R (R Z6915 u70 70) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3763,Z7677,Z3763,Z3763⟩⟩,⟨⟨Z1236,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1236,Z1236⟩,⟨Z2148,Z6155,Z2148,Z2148⟩,⟨(R Z3016 u106 106),(R Z7050 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨(R Z4034 u72 72),Z7796,(R Z4034 u72 72),(R Z4034 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4106 u76 76),Z7845,(R u65 Z24 65)⟩,⟨Z1292,(R (R Z5070 u84 84) u120 120),Z1292,Z1292⟩,⟨Z2224,(R Z6495 u94 94),Z2224,Z2224⟩,⟨Z3096,Z7112,Z3096,Z3096⟩⟩,⟨⟨(R u38 Z256 38),(R Z4564 u106 106),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R (R Z5295 u84 84) u106 106) u120 120),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u38 Z2359 38),Z6740,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3267 63),(R Z7237 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z589,(R (R Z4771 u72 72) u84 84),Z589,Z589⟩,⟨Z1833,(R (R Z5690 u106 106) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2548 49),Z6855,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3601,Z7392,Z3601,Z3601⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4901 u72 72) u120 120) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5861 u120 120),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6982 u70 70) u94 94),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3848,(R Z7710 u94 94),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4180 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1308,(R Z5174 u106 106),Z1308,Z1308⟩,⟨Z2251,Z6587,Z2251,Z2251⟩,⟨Z3175,Z7134,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z414 1),Z4674,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5442 u87 87),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R Z2397 u106 106),(R Z6760 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3357,(R Z7266 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z669,(R (R Z4807 u72 72) u87 87),Z669,Z669⟩,⟨(R Z1866 u104 104),Z5778,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2621 113),Z6880,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3697,Z7594,Z3697,Z3697⟩⟩,⟨⟨Z922,(R (R Z4936 u76 76) u84 84),Z922,Z922⟩,⟨(R u40 Z2047 40),Z6007,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u49 Z2932 49),(R Z7008 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3880,Z7740,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4314 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1375,(R (R Z5218 u84 84) u87 87),Z1375,Z1375⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6679,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3211,Z7165,Z3211,Z3211⟩⟩,⟨⟨Z475,(R (R Z4722 u120 120) u124 124),Z475,Z475⟩,⟨(R Z1761 u102 102),Z5522,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2501 u104 104),Z6783,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3451,(R Z7291 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z710,(R (R Z4835 u72 72) u120 120),Z710,Z710⟩,⟨(R Z1922 u102 102),Z5824,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2667,(R Z6899 u70 70),Z2667,Z2667⟩,⟨Z3730,(R Z7640 u94 94),Z3730,Z3730⟩⟩,⟨⟨Z986,(R Z5015 u76 76),Z986,Z986⟩,⟨(R Z2133 u106 106),(R Z6084 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2984,(R Z7034 u70 70),Z2984,Z2984⟩,⟨(R Z3996 u72 72),Z7763,(R Z3996 u72 72),(R Z3996 u72 72)⟩⟩⟩,⟨⟨⟨Z167,Z4422,Z167,Z167⟩,⟨Z1410,(R (R Z5244 u84 84) u120 120),Z1410,Z1410⟩,⟨Z2340,(R Z6721 u70 70),Z2340,Z2340⟩,⟨(R u63 Z3238 63),(R Z7186 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4749 u72 72) u76 76) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1814,(R (R Z5584 u120 120) u124 124),Z1814,Z1814⟩,⟨(R u113 Z2531 113),(R Z6835 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3515,(R Z7350 u94 94),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4884 u72 72) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R (R Z5844 u106 106) u120 120),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u49 Z2713 49),(R Z6922 u70 70),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3773,Z7681,Z3773,Z3773⟩⟩,⟨⟨Z1262,(R (R Z5045 u76 76) u124 124),Z1262,Z1262⟩,⟨Z2152,(R Z6195 u82 82),Z2152,Z2152⟩,⟨(R u63 Z3025 63),(R Z7057 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R (R Z4040 u72 72) u120 120),Z7807,(R (R Z4040 u72 72) u120 120),(R (R Z4040 u72 72) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4054 u76 76) u84 84),Z7815,(R u1 Z4 1)⟩,⟨Z1273,(R Z5053 u76 76),Z1273,Z1273⟩,⟨Z2157,(R Z6223 u82 82),Z2157,Z2157⟩,⟨(R u127 Z3062 127),Z7066,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4460 u120 120),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1452,(R (R Z5255 u84 84) u120 120),Z1452,Z1452⟩,⟨Z2347,(R Z6727 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z7217 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4755 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1821,(R Z5615 u124 124),Z1821,Z1821⟩,⟨(R u113 Z2537 113),Z6840,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3542,Z7359,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z750 79),(R Z4889 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,(R (R (R Z5850 u106 106) u120 120) u124 124),Z1977,Z1977⟩,⟨(R u113 Z2733 113),(R Z6943 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3799,Z7687,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4116 u76 76) u124 124),Z7850,(R u65 Z31 65)⟩,⟨Z1297,Z5122,Z1297,Z1297⟩,⟨Z2240,Z6535,Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R Z7119 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4580 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1507,(R (R Z5301 u84 84) u124 124),Z1507,Z1507⟩,⟨Z2364,Z6746,Z2364,Z2364⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7246 u82 82) u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4778 u72 72) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1846,Z5764,Z1846,Z1846⟩,⟨(R u113 Z2569 113),Z6862,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3633,Z7448,Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4918 u76 76) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z2036 40),(R (R Z5869 u120 120) u124 124),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z2849 127),(R (R Z6990 u70 70) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3861,(R Z7724 u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4202 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5179,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2256,Z6612,Z2256,Z2256⟩,⟨Z3194,Z7144,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z440 65),(R Z4684 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5487 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6766,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R Z7271 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z682,(R Z4816 u72 72),Z682,Z682⟩,⟨(R u38 Z1873 38),(R Z5783 u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2633 113),(R Z6885 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3707,Z7623,Z3707,Z3707⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z4966 u76 76),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z7014 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3885,Z7746,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4358 u87 87) u120 120),Z141,Z141⟩,⟨(R Z1392 u95 95),(R (R Z5228 u84 84) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2317,Z6695,Z2317,Z2317⟩,⟨Z3224,Z7171,Z3224,Z3224⟩⟩,⟨⟨Z502,(R (R (R Z4734 u72 72) u76 76) u84 84),Z502,Z502⟩,⟨Z1787,Z5547,Z1787,Z1787⟩,⟨(R u49 Z2511 49),Z6815,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,Z7322,Z3462,Z3462⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4863 u72 72),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u38 Z1929 38),(R Z5832 u120 120),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2694 u120 120) u124 124),(R (R Z6907 u70 70) u82 82),(R (R Z2694 u120 120) u124 124),(R (R Z2694 u120 120) u124 124)⟩,⟨Z3739,Z7647,Z3739,Z3739⟩⟩,⟨⟨(R u86 Z1058 86),(R Z5030 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2141,(R Z6103 u82 82),Z2141,Z2141⟩,⟨Z2991,(R Z7041 u82 82),Z2991,Z2991⟩,⟨(R Z4012 u72 72),Z7768,(R Z4012 u72 72),(R Z4012 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4070 u76 76),Z7837,(R u1 Z12 1)⟩,⟨Z1285,(R Z5059 u84 84),Z1285,Z1285⟩,⟨Z2191,Z6243,Z2191,Z2191⟩,⟨Z3085,Z7097,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z213 1),Z4490,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1470,(R (R Z5275 u84 84) u124 124),Z1470,Z1470⟩,⟨Z2351,(R Z6731 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R Z7226 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z573,(R Z4762 u72 72),Z573,Z573⟩,⟨(R u40 Z1825 40),Z5643,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2541,Z6845,Z2541,Z2541⟩,⟨Z3561,Z7371,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z759 15),(R Z4893 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2019,(R Z5854 u120 120),Z2019,Z2019⟩,⟨(R u113 Z2744 113),(R Z6972 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3826,(R Z7692 u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4140,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1301,(R Z5154 u120 120),Z1301,Z1301⟩,⟨Z2244,Z6555,Z2244,Z2244⟩,⟨(R u127 Z3153 127),(R Z7125 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4644 u124 124),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R Z5308 u84 84) u124 124),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u38 Z2368 38),(R Z6751 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3320,(R Z7252 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4782 u72 72) u84 84) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1853,(R Z5770 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2575 113),Z6873,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3642,Z7577,Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4927 u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2040 40),(R Z5955 u70 70),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u40 Z2871 40),(R Z6996 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3868,(R Z7730 u94 94),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4234 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1341,Z5183,Z1341,Z1341⟩,⟨Z2260,Z6627,Z2260,Z2260⟩,⟨Z3198,Z7151,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z449 65),(R Z4700 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5492 u87 87) u106 106) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6773,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R Z7283 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z690,(R Z4821 u72 72),Z690,Z690⟩,⟨Z1897,(R Z5788 u124 124),Z1897,Z1897⟩,⟨Z2645,(R Z6891 u70 70),Z2645,Z2645⟩,⟨Z3718,Z7632,Z3718,Z3718⟩⟩,⟨⟨Z973,(R (R Z4976 u76 76) u120 120),Z973,Z973⟩,⟨Z2105,(R Z6051 u70 70),Z2105,Z2105⟩,⟨(R u113 Z2958 113),(R Z7026 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z3978 u72 72),Z7756,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨Z158,Z4374,Z158,Z158⟩,⟨Z1397,(R Z5234 u84 84),Z1397,Z1397⟩,⟨Z2327,Z6711,Z2327,Z2327⟩,⟨(R Z3228 u94 94),(R Z7176 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4741 u72 72) u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1797,(R Z5566 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2524 49),Z6824,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,Z7333,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z732 15),(R Z4867 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1933 38),(R Z5836 u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R (R Z2698 u84 84) u120 120) u124 124),(R (R Z6912 u70 70) u82 82),(R (R (R Z2698 u84 84) u120 120) u124 124),(R (R (R Z2698 u84 84) u120 120) u124 124)⟩,⟨Z3760,Z7651,Z3760,Z3760⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z5036 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2145,Z6139,Z2145,Z2145⟩,⟨(R Z3013 u124 124),(R Z7047 u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨(R Z4026 u72 72),Z7792,(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4096 u76 76) u106 106),Z7842,(R u65 Z21 65)⟩,⟨Z1289,(R Z5067 u84 84),Z1289,Z1289⟩,⟨Z2218,Z6411,Z2218,Z2218⟩,⟨Z3092,Z7106,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z238 65),(R Z4504 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1492,(R (R Z5289 u84 84) u120 120),Z1492,Z1492⟩,⟨(R u38 Z2356 38),(R Z6737 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7234 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z586,(R (R Z4766 u72 72) u124 124),Z586,Z586⟩,⟨(R u40 Z1830 40),(R Z5652 u124 124),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2545 49),Z6851,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3579,Z7389,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4898 u72 72) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2027 u104 104),(R Z5858 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2775 u22 22),(R Z6979 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3842,(R Z7699 u94 94),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4174,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1305,(R Z5169 u120 120),Z1305,Z1305⟩,⟨Z2248,Z6571,Z2248,Z2248⟩,⟨(R u127 Z3164 127),Z7131,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,(R (R Z4661 u106 106) u120 120),Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5312 u84 84) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2390,(R Z6756 u82 82),Z2390,Z2390⟩,⟨Z3327,(R Z7256 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4803 u72 72) u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1860,Z5774,Z1860,Z1860⟩,⟨(R u49 Z2598 49),Z6877,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3651,(R Z7587 u94 94),Z3651,Z3651⟩⟩,⟨⟨Z888,(R (R Z4933 u76 76) u84 84),Z888,Z888⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5967,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u49 Z2917 49),(R Z7000 u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3876,Z7736,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4243 u84 84) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,(R (R Z5190 u120 120) u124 124),Z1369,Z1369⟩,⟨Z2264,Z6667,Z2264,Z2264⟩,⟨Z3203,Z7162,Z3203,Z3203⟩⟩,⟨⟨Z471,(R Z4714 u124 124),Z471,Z471⟩,⟨Z1754,(R (R Z5503 u87 87) u120 120),Z1754,Z1754⟩,⟨Z2477,Z6777,Z2477,Z2477⟩,⟨Z3434,(R Z7287 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z694,(R Z4825 u72 72),Z694,Z694⟩,⟨(R Z1918 u102 102),(R (R Z5820 u106 106) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2664,(R Z6896 u70 70),Z2664,Z2664⟩,⟨Z3725,(R Z7637 u94 94),Z3725,Z3725⟩⟩,⟨⟨Z980,(R (R Z4989 u76 76) u124 124),Z980,Z980⟩,⟨Z2121,(R Z6071 u70 70),Z2121,Z2121⟩,⟨Z2977,(R Z7030 u70 70),Z2977,Z2977⟩,⟨(R (R Z3990 u72 72) u87 87),Z7760,(R (R Z3990 u72 72) u87 87),(R (R Z3990 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨Z164,Z4406,Z164,Z164⟩,⟨Z1404,(R Z5241 u84 84),Z1404,Z1404⟩,⟨Z2331,(R Z6716 u70 70),Z2331,Z2331⟩,⟨(R u63 Z3234 63),(R Z7183 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4746 u72 72) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1808,(R Z5574 u120 120),Z1808,Z1808⟩,⟨(R u113 Z2528 113),Z6828,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,Z7342,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4881 u72 72) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R (R Z5841 u106 106) u124 124),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u49 Z2706 49),(R (R Z6916 u70 70) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3764,Z7678,Z3764,Z3764⟩⟩,⟨⟨Z1248,(R Z5042 u76 76),Z1248,Z1248⟩,⟨Z2149,Z6159,Z2149,Z2149⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7051 u82 82),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨(R Z4036 u72 72),Z7803,(R Z4036 u72 72),(R Z4036 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4108 u76 76),Z7846,(R u65 Z25 65)⟩,⟨Z1293,(R Z5089 u87 87),Z1293,Z1293⟩,⟨Z2229,(R Z6515 u94 94),Z2229,Z2229⟩,⟨Z3097,Z7114,Z3097,Z3097⟩⟩,⟨⟨(R u38 Z262 38),Z4568,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R (R Z5296 u84 84) u106 106) u124 124),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2360,Z6742,Z2360,Z2360⟩,⟨(R u63 Z3269 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z590,(R (R Z4772 u72 72) u84 84),Z590,Z590⟩,⟨Z1834,(R (R Z5705 u120 120) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2549 49),Z6857,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3602,Z7395,Z3602,Z3602⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4902 u72 72) u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5862 u124 124),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2806,(R (R Z6984 u70 70) u94 94),Z2806,Z2806⟩,⟨Z3854,(R Z7718 u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4182 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1317,(R (R Z5175 u106 106) u120 120),Z1317,Z1317⟩,⟨Z2252,Z6591,Z2252,Z2252⟩,⟨Z3177,Z7135,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z415 1),Z4676,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5466 u87 87) u106 106),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6761 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3359,(R Z7267 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z671,(R (R Z4809 u72 72) u87 87),Z671,Z671⟩,⟨(R Z1867 u104 104),Z5779,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2622 113),Z6881,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3699,Z7596,Z3699,Z3699⟩⟩,⟨⟨Z934,(R (R (R Z4959 u76 76) u87 87) u106 106),Z934,Z934⟩,⟨(R u40 Z2048 40),Z6011,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2940 113),(R Z7010 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3881,Z7742,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4318 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1376,(R (R (R Z5219 u84 84) u87 87) u120 120),Z1376,Z1376⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6683,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3214,Z7166,Z3214,Z3214⟩⟩,⟨⟨Z478,(R (R Z4724 u120 120) u124 124),Z478,Z478⟩,⟨(R Z1762 u106 106),(R Z5529 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2502 u104 104),Z6790,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3452,(R Z7292 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4837 u72 72),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5825 u120 120),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2668,(R Z6900 u70 70),Z2668,Z2668⟩,⟨Z3732,(R Z7641 u94 94),Z3732,Z3732⟩⟩,⟨⟨Z990,(R Z5016 u76 76),Z990,Z990⟩,⟨(R Z2134 u106 106),(R Z6087 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2987,(R Z7035 u70 70),Z2987,Z2987⟩,⟨(R Z3998 u72 72),Z7764,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4444 u106 106),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1414,(R (R Z5245 u84 84) u124 124),Z1414,Z1414⟩,⟨Z2342,(R Z6722 u70 70),Z2342,Z2342⟩,⟨(R u63 Z3239 63),(R Z7187 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4750 u72 72) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1815,(R Z5585 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2532 113),(R Z6836 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3517,(R Z7352 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4885 u72 72) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1941 38),(R Z5846 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2719 49),(R Z6927 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3774,Z7682,Z3774,Z3774⟩⟩,⟨⟨Z1264,(R Z5046 u76 76),Z1264,Z1264⟩,⟨Z2153,(R Z6199 u82 82),Z2153,Z2153⟩,⟨(R u63 Z3037 63),Z7058,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R (R Z4042 u72 72) u124 124),Z7808,(R (R Z4042 u72 72) u124 124),(R (R Z4042 u72 72) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4062 u76 76) u87 87),Z7816,(R u1 Z5 1)⟩,⟨Z1274,(R (R (R Z5054 u76 76) u120 120) u124 124),Z1274,Z1274⟩,⟨Z2159,(R Z6225 u82 82),Z2159,Z2159⟩,⟨(R u127 Z3063 127),Z7067,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4462 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1454,(R (R Z5270 u84 84) u106 106),Z1454,Z1454⟩,⟨Z2348,(R Z6728 u70 70),Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z7222 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z567,(R Z4758 u72 72),Z567,Z567⟩,⟨Z1822,Z5628,Z1822,Z1822⟩,⟨(R u113 Z2538 113),Z6842,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3553,Z7360,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z751 79),(R Z4890 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1978 40),(R (R Z5851 u106 106) u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2738 113),(R (R Z6960 u70 70) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3800,(R Z7688 u94 94),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4122 u84 84),Z7851,(R u65 Z32 65)⟩,⟨Z1298,Z5149,Z1298,Z1298⟩,⟨Z2241,Z6539,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z7120 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4634,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1510,(R Z5303 u84 84),Z1510,Z1510⟩,⟨(R u38 Z2365 38),Z6747,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7247 u82 82) u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4779 u72 72) u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1847,(R Z5765 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2570 113),Z6869,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3637,Z7450,Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4919 u76 76) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z2037 40),(R Z5870 u120 120),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6991 u70 70) u94 94),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3863,(R Z7725 u94 94),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4206 u84 84),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5180 u120 120),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2257,Z6615,Z2257,Z2257⟩,⟨Z3195,Z7146,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z441 65),(R Z4688 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5488 u87 87) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6767,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z7278 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z685,(R Z4818 u72 72),Z685,Z685⟩,⟨(R u38 Z1874 38),(R Z5784 u124 124),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2634 113),(R Z6888 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3708,Z7626,Z3708,Z3708⟩⟩,⟨⟨(R Z967 u84 84),(R Z4969 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2084,(R Z6031 u70 70),Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R Z7015 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3886,Z7747,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4362 u87 87) u124 124),Z146,Z146⟩,⟨(R Z1393 u95 95),(R Z5229 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2318,Z6699,Z2318,Z2318⟩,⟨(R Z3225 u94 94),Z7172,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4736 u72 72) u76 76) u87 87),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1788,(R Z5548 u120 120),Z1788,Z1788⟩,⟨(R u49 Z2514 49),Z6817,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,Z7329,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z727 15),(R Z4864 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1930 38),(R Z5833 u124 124),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R Z6908 u70 70) u82 82),(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R (R Z2695 u84 84) u120 120) u124 124)⟩,⟨Z3756,Z7648,Z3756,Z3756⟩⟩,⟨⟨(R Z1075 u87 87),(R Z5031 u76 76),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2142,(R Z6127 u94 94),Z2142,Z2142⟩,⟨Z2998,(R (R Z7042 u82 82) u94 94),Z2998,Z2998⟩,⟨(R Z4020 u72 72),Z7784,(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4072 u76 76),Z7838,(R u1 Z18 1)⟩,⟨Z1286,(R Z5060 u84 84),Z1286,Z1286⟩,⟨Z2212,Z6255,Z2212,Z2212⟩,⟨Z3086,Z7102,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z232 65),Z4498,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1471,(R Z5276 u84 84),Z1471,Z1471⟩,⟨(R u38 Z2353 38),Z6732,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3254 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,(R Z4763 u72 72),Z579,Z579⟩,⟨Z1827,(R Z5647 u120 120),Z1827,Z1827⟩,⟨(R u49 Z2542 49),Z6846,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3572,Z7374,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z760 15),(R Z4894 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2022,(R Z5855 u124 124),Z2022,Z2022⟩,⟨(R u113 Z2745 113),(R Z6974 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3828,(R Z7694 u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1302,(R Z5155 u124 124),Z1302,Z1302⟩,⟨Z2245,Z6559,Z2245,Z2245⟩,⟨(R u127 Z3154 127),(R Z7126 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4652 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1525 u22 22),(R Z5309 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2377,(R Z6752 u82 82),Z2377,Z2377⟩,⟨Z3321,(R Z7253 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4783 u72 72) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1854,(R (R Z5771 u106 106) u120 120),Z1854,Z1854⟩,⟨(R Z2593 u82 82),Z6874,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3644,(R Z7578 u94 94),Z3644,Z3644⟩⟩,⟨⟨(R Z885 u22 22),(R (R (R Z4930 u76 76) u84 84) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5959,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R Z2881 u24 24),(R Z6997 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3873,(R Z7731 u94 94),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4238 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1357,Z5186,Z1357,Z1357⟩,⟨Z2261,Z6655,Z2261,Z2261⟩,⟨Z3200,Z7158,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z450 65),(R Z4704 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5496 u87 87) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6774,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R Z7284 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z691,(R Z4822 u72 72),Z691,Z691⟩,⟨Z1911,(R Z5817 u106 106),Z1911,Z1911⟩,⟨Z2647,(R Z6892 u70 70),Z2647,Z2647⟩,⟨Z3719,(R Z7633 u94 94),Z3719,Z3719⟩⟩,⟨⟨Z974,(R Z4981 u76 76),Z974,Z974⟩,⟨Z2107,(R (R Z6059 u70 70) u94 94),Z2107,Z2107⟩,⟨Z2961,(R Z7027 u70 70),Z2961,Z2961⟩,⟨(R Z3980 u72 72),Z7757,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨Z159,Z4384,Z159,Z159⟩,⟨Z1398,(R Z5235 u84 84),Z1398,Z1398⟩,⟨Z2328,(R Z6713 u70 70),Z2328,Z2328⟩,⟨(R Z3229 u94 94),(R (R Z7177 u82 82) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4743 u72 72) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1798,(R Z5568 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2525 113),Z6825,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,Z7338,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4876 u72 72) u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u38 Z1934 38),(R Z5838 u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R (R Z2699 u84 84) u120 120) u124 124),(R (R Z6913 u70 70) u82 82),(R (R (R Z2699 u84 84) u120 120) u124 124),(R (R (R Z2699 u84 84) u120 120) u124 124)⟩,⟨Z3761,Z7665,Z3761,Z3761⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z5038 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2146,Z6147,Z2146,Z2146⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7048 u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨(R Z4030 u72 72),Z7794,(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4098 u76 76),Z7843,(R u65 Z22 65)⟩,⟨Z1290,(R Z5068 u84 84),Z1290,Z1290⟩,⟨Z2219,Z6431,Z2219,Z2219⟩,⟨Z3094,(R Z7107 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z239 65),(R Z4506 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1493,(R (R Z5292 u84 84) u106 106),Z1493,Z1493⟩,⟨(R u38 Z2357 38),Z6738,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3265 63),(R Z7235 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z587,(R (R (R Z4769 u72 72) u84 84) u87 87),Z587,Z587⟩,⟨(R u40 Z1831 40),(R Z5669 u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2546 49),Z6853,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3589,Z7390,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4899 u72 72) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2028 u104 104),Z5859,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u86 Z2788 86),(R Z6980 u70 70),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3843,(R Z7703 u94 94),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4176,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1306,(R Z5172 u106 106),Z1306,Z1306⟩,⟨Z2249,Z6579,Z2249,Z2249⟩,⟨(R u127 Z3165 127),Z7132,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4664 u106 106) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5439 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6758 u82 82),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3351,(R Z7262 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4805 u72 72) u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1864,Z5775,Z1864,Z1864⟩,⟨(R u49 Z2607 49),Z6878,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3661,Z7588,Z3661,Z3661⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z4934 u76 76) u84 84) u120 120),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5991,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u49 Z2920 49),(R Z7006 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3878,Z7738,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4244 u84 84) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,(R (R Z5208 u84 84) u87 87),Z1370,Z1370⟩,⟨Z2273,Z6671,Z2273,Z2273⟩,⟨Z3208,Z7163,Z3208,Z3208⟩⟩,⟨⟨Z472,(R Z4716 u124 124),Z472,Z472⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5506 u87 87) u120 120) u124 124),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2492,Z6778,Z2492,Z2492⟩,⟨Z3437,(R Z7288 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z695,(R (R Z4831 u72 72) u106 106),Z695,Z695⟩,⟨(R Z1919 u102 102),(R (R Z5821 u106 106) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2665,(R Z6897 u70 70),Z2665,Z2665⟩,⟨Z3726,(R Z7638 u94 94),Z3726,Z3726⟩⟩,⟨⟨Z984,(R Z4990 u76 76),Z984,Z984⟩,⟨(R Z2130 u106 106),(R Z6079 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2978,(R Z7031 u70 70),Z2978,Z2978⟩,⟨(R (R Z3992 u72 72) u87 87),Z7761,(R (R Z3992 u72 72) u87 87),(R (R Z3992 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨Z165,(R Z4410 u120 120),Z165,Z165⟩,⟨Z1408,(R Z5242 u84 84),Z1408,Z1408⟩,⟨Z2338,(R Z6719 u70 70),Z2338,Z2338⟩,⟨(R u63 Z3235 63),(R Z7184 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4747 u72 72) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1809,(R Z5578 u120 120),Z1809,Z1809⟩,⟨(R u113 Z2529 113),(R Z6829 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,(R Z7343 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z738 15),(R Z4882 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5842 u106 106),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u49 Z2707 49),(R Z6920 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3765,Z7679,Z3765,Z3765⟩⟩,⟨⟨Z1259,(R Z5043 u76 76),Z1259,Z1259⟩,⟨Z2150,Z6163,Z2150,Z2150⟩,⟨Z3018,(R Z7052 u82 82),Z3018,Z3018⟩,⟨(R (R Z4038 u72 72) u120 120),Z7804,(R (R Z4038 u72 72) u120 120),(R (R Z4038 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4110 u76 76) u120 120),Z7847,(R u65 Z26 65)⟩,⟨Z1294,(R (R Z5099 u87 87) u120 120),Z1294,Z1294⟩,⟨Z2236,(R Z6519 u94 94),Z2236,Z2236⟩,⟨Z3124,Z7116,Z3124,Z3124⟩⟩,⟨⟨(R Z268 u22 22),Z4570,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5297 u84 84) u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2361,Z6743,Z2361,Z2361⟩,⟨(R u63 Z3270 63),(R (R Z7243 u82 82) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z591,(R (R Z4774 u72 72) u84 84),Z591,Z591⟩,⟨(R u40 Z1835 40),(R Z5761 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2550 49),Z6858,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3613,Z7396,Z3613,Z3613⟩⟩,⟨⟨Z811,(R (R Z4903 u72 72) u124 124),Z811,Z811⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5863 u120 120),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u63 Z2814 63),(R (R Z6986 u70 70) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3858,(R Z7720 u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4184 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1318,(R (R Z5176 u106 106) u124 124),Z1318,Z1318⟩,⟨Z2253,Z6595,Z2253,Z2253⟩,⟨Z3182,Z7136,Z3182,Z3182⟩⟩,⟨⟨(R u1 Z426 1),Z4678,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1659,(R Z5469 u87 87),Z1659,Z1659⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6762 u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3375,(R Z7268 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z676,(R (R (R Z4810 u72 72) u87 87) u120 120),Z676,Z676⟩,⟨Z1868,(R Z5780 u120 120),Z1868,Z1868⟩,⟨(R u113 Z2623 113),Z6882,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3703,Z7604,Z3703,Z3703⟩⟩,⟨⟨Z941,(R (R Z4962 u76 76) u87 87),Z941,Z941⟩,⟨(R u40 Z2049 40),Z6019,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2943 113),(R Z7011 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3882,Z7743,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4322 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1388 u95 95),(R Z5222 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6684,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3215,Z7167,Z3215,Z3215⟩⟩,⟨⟨Z483,(R Z4726 u120 120),Z483,Z483⟩,⟨(R (R Z1763 u102 102) u106 106),Z5531,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2503,Z6792,Z2503,Z2503⟩,⟨Z3455,Z7297,Z3455,Z3455⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4842 u72 72) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5826 u124 124),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2670,(R (R Z6901 u70 70) u82 82),Z2670,Z2670⟩,⟨Z3733,(R Z7642 u94 94),Z3733,Z3733⟩⟩,⟨⟨(R Z995 u24 24),(R Z5017 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2138,(R Z6091 u70 70),Z2138,Z2138⟩,⟨Z2988,(R Z7036 u70 70),Z2988,Z2988⟩,⟨(R Z4000 u72 72),Z7765,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4454,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u96 Z1421 96),(R Z5246 u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2343,(R Z6723 u70 70),Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R Z7199 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4751 u72 72) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1817,(R Z5610 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2533 113),(R Z6837 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3521,Z7354,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1942 38),(R (R Z5847 u106 106) u120 120),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2727 113),(R Z6929 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3793,Z7684,Z3793,Z3793⟩⟩,⟨⟨Z1265,(R Z5047 u76 76),Z1265,Z1265⟩,⟨Z2154,(R Z6203 u82 82),Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z7062,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R (R Z4044 u72 72) u124 124),Z7810,(R (R Z4044 u72 72) u124 124),(R (R Z4044 u72 72) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4066 u76 76),Z7817,(R u1 Z8 1)⟩,⟨Z1282,(R (R Z5055 u76 76) u120 120),Z1282,Z1282⟩,⟨Z2162,(R Z6227 u82 82),Z2162,Z2162⟩,⟨(R Z3068 u124 124),Z7095,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4476,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1455,(R Z5273 u84 84),Z1455,Z1455⟩,⟨Z2349,(R Z6729 u70 70),Z2349,Z2349⟩,⟨(R u127 Z3249 127),(R Z7224 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z568,(R Z4760 u72 72),Z568,Z568⟩,⟨(R u40 Z1823 40),(R Z5634 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2539 113),Z6843,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3557,Z7361,Z3557,Z3557⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4891 u72 72) u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2015,(R (R Z5852 u106 106) u124 124),Z2015,Z2015⟩,⟨(R u113 Z2739 113),(R Z6968 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3813,(R Z7689 u94 94),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u87 87),Z7852,(R u65 Z34 65)⟩,⟨Z1299,(R Z5150 u106 106),Z1299,Z1299⟩,⟨Z2242,Z6547,Z2242,Z2242⟩,⟨(R u127 Z3151 127),(R Z7123 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4636,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1519,(R (R Z5304 u84 84) u120 120),Z1519,Z1519⟩,⟨(R u38 Z2366 38),(R Z6748 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3317,(R Z7249 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4780 u72 72) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1848,(R Z5768 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2572 113),Z6870,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3639,Z7487,Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4923 u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2038 40),(R Z5871 u124 124),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2860,(R Z6993 u70 70),Z2860,Z2860⟩,⟨Z3864,(R Z7726 u94 94),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4216 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5181 u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2258,Z6619,Z2258,Z2258⟩,⟨Z3196,Z7149,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z446 65),Z4694,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5490 u87 87) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6768 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R Z7279 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z688,(R (R Z4819 u72 72) u106 106),Z688,Z688⟩,⟨(R u38 Z1880 38),(R (R Z5786 u120 120) u124 124),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2635 113),(R Z6889 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3710,Z7629,Z3710,Z3710⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z4972 u76 76) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2096,(R Z6032 u70 70),Z2096,Z2096⟩,⟨(R u113 Z2955 113),(R Z7024 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3934,Z7754,Z3934,Z3934⟩⟩⟩,⟨⟨⟨Z149,(R Z4366 u87 87),Z149,Z149⟩,⟨Z1394,(R Z5231 u84 84),Z1394,Z1394⟩,⟨Z2319,Z6703,Z2319,Z2319⟩,⟨(R Z3226 u94 94),(R Z7173 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4737 u72 72) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1789,Z5550,Z1789,Z1789⟩,⟨(R u49 Z2515 49),(R Z6818 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3465,Z7331,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4865 u72 72) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1931 38),Z5834,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2696 u84 84) u120 120),(R (R Z6909 u70 70) u82 82),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,⟨Z3758,Z7649,Z3758,Z3758⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5032 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2143,Z6131,Z2143,Z2143⟩,⟨Z3009,(R Z7043 u82 82),Z3009,Z3009⟩,⟨(R (R Z4022 u72 72) u106 106),Z7788,(R (R Z4022 u72 72) u106 106),(R (R Z4022 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4074 u76 76),Z7839,(R u65 Z19 65)⟩,⟨Z1287,(R Z5061 u84 84),Z1287,Z1287⟩,⟨Z2214,Z6283,Z2214,Z2214⟩,⟨Z3087,Z7104,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z233 65),Z4500,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1490,(R Z5287 u84 84),Z1490,Z1490⟩,⟨Z2354,Z6733,Z2354,Z2354⟩,⟨(R u127 Z3257 127),(R Z7228 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z580,(R Z4764 u72 72),Z580,Z580⟩,⟨Z1828,(R (R Z5650 u120 120) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2543 49),Z6847,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3575,Z7375,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4895 u72 72) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2024 u104 104),Z5856,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2753,(R Z6977 u70 70),Z2753,Z2753⟩,⟨Z3830,(R Z7695 u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4166,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1303,Z5166,Z1303,Z1303⟩,⟨Z2246,Z6563,Z2246,Z2246⟩,⟨(R u127 Z3162 127),(R Z7127 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4658 u106 106),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R (R Z5310 u84 84) u120 120) u124 124),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2378,(R (R Z6753 u82 82) u94 94),Z2378,Z2378⟩,⟨Z3324,(R Z7254 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4799 u72 72) u87 87),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1858,(R (R Z5772 u106 106) u124 124),Z1858,Z1858⟩,⟨Z2594,Z6875,Z2594,Z2594⟩,⟨Z3647,(R Z7583 u94 94),Z3647,Z3647⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z4931 u76 76) u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5960,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z2912,(R Z6998 u70 70),Z2912,Z2912⟩,⟨Z3874,(R Z7732 u94 94),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4241 u84 84) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1364,(R Z5187 u120 120),Z1364,Z1364⟩,⟨Z2262,Z6659,Z2262,Z2262⟩,⟨Z3201,Z7159,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z452 65),(R Z4710 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1712,(R Z5498 u87 87),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6775,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R Z7285 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z692,(R (R Z4823 u72 72) u120 120),Z692,Z692⟩,⟨Z1912,(R Z5818 u106 106),Z1912,Z1912⟩,⟨Z2656,(R Z6893 u70 70),Z2656,Z2656⟩,⟨Z3721,(R Z7634 u94 94),Z3721,Z3721⟩⟩,⟨⟨Z978,(R Z4986 u76 76),Z978,Z978⟩,⟨Z2108,(R Z6063 u70 70),Z2108,Z2108⟩,⟨Z2965,(R Z7028 u70 70),Z2965,Z2965⟩,⟨(R (R Z3982 u72 72) u84 84),Z7758,(R (R Z3982 u72 72) u84 84),(R (R Z3982 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4392,Z160,Z160⟩,⟨Z1402,(R Z5237 u84 84),Z1402,Z1402⟩,⟨Z2329,(R (R Z6714 u70 70) u82 82),Z2329,Z2329⟩,⟨(R u63 Z3232 63),(R Z7178 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4744 u72 72) u76 76) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1799,(R (R Z5569 u106 106) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2526 113),Z6826,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,Z7340,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z734 15),(R Z4879 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5839 u106 106),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2700,(R (R Z6914 u70 70) u82 82),Z2700,Z2700⟩,⟨Z3762,Z7674,Z3762,Z3762⟩⟩,⟨⟨Z1235,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1235,Z1235⟩,⟨Z2147,Z6151,Z2147,Z2147⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7049 u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨(R Z4032 u72 72),Z7795,(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4100 u76 76),Z7844,(R u65 Z23 65)⟩,⟨Z1291,(R Z5069 u84 84),Z1291,Z1291⟩,⟨Z2223,Z6455,Z2223,Z2223⟩,⟨Z3095,Z7108,Z3095,Z3095⟩⟩,⟨⟨(R Z244 u70 70),(R Z4561 u106 106),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5294 u84 84) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2358,Z6739,Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R Z7236 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z588,(R (R Z4770 u72 72) u84 84),Z588,Z588⟩,⟨Z1832,(R Z5670 u124 124),Z1832,Z1832⟩,⟨(R u49 Z2547 49),Z6854,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3595,Z7391,Z3595,Z3595⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4900 u72 72),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2029,(R (R Z5860 u120 120) u124 124),Z2029,Z2029⟩,⟨(R u86 Z2797 86),(R Z6981 u70 70),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3847,(R Z7709 u94 94),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4178 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,(R Z5173 u106 106),Z1307,Z1307⟩,⟨Z2250,Z6583,Z2250,Z2250⟩,⟨(R u127 Z3166 127),Z7133,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4668 u106 106) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5440 u87 87) u120 120),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6759 u82 82),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3352,(R Z7263 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4806 u72 72) u87 87) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1865 u104 104),(R Z5777 u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2610 49),Z6879,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3694,Z7592,Z3694,Z3694⟩⟩,⟨⟨Z917,(R (R (R Z4935 u76 76) u84 84) u124 124),Z917,Z917⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5995,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u49 Z2921 49),(R Z7007 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3879,Z7739,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4246 u84 84) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1371,(R (R (R Z5215 u84 84) u87 87) u106 106),Z1371,Z1371⟩,⟨(R (R Z2290 u76 76) u106 106),Z6675,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3209,Z7164,Z3209,Z3209⟩⟩,⟨⟨Z474,Z4718,Z474,Z474⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5507 u87 87) u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2493,(R Z6782 u94 94),Z2493,Z2493⟩,⟨Z3439,(R Z7290 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z704,(R Z4834 u72 72),Z704,Z704⟩,⟨(R Z1920 u102 102),Z5823,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2666,(R Z6898 u70 70),Z2666,Z2666⟩,⟨Z3729,(R Z7639 u94 94),Z3729,Z3729⟩⟩,⟨⟨Z985,(R (R Z5014 u76 76) u106 106),Z985,Z985⟩,⟨(R Z2131 u106 106),(R Z6083 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2981,(R Z7032 u70 70),Z2981,Z2981⟩,⟨(R Z3994 u72 72),Z7762,(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩,⟨⟨⟨Z166,(R Z4412 u120 120),Z166,Z166⟩,⟨Z1409,(R Z5243 u84 84),Z1409,Z1409⟩,⟨Z2339,(R (R Z6720 u70 70) u94 94),Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R Z7185 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1812,(R Z5581 u120 120),Z1812,Z1812⟩,⟨(R u113 Z2530 113),(R Z6834 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,(R Z7348 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4883 u72 72) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5843 u106 106),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u49 Z2712 49),(R (R Z6921 u70 70) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3771,Z7680,Z3771,Z3771⟩⟩,⟨⟨Z1260,(R (R Z5044 u76 76) u120 120),Z1260,Z1260⟩,⟨Z2151,Z6167,Z2151,Z2151⟩,⟨(R u63 Z3024 63),Z7055,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R (R Z4039 u72 72) u120 120),Z7806,(R (R Z4039 u72 72) u120 120),(R (R Z4039 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4112 u76 76) u120 120),Z7848,(R u65 Z27 65)⟩,⟨Z1295,Z5105,Z1295,Z1295⟩,⟨Z2237,(R Z6523 u94 94),Z2237,Z2237⟩,⟨(R u63 Z3126 63),Z7117,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z300,Z4572,Z300,Z300⟩,⟨(R Z1499 u95 95),(R Z5299 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u38 Z2362 38),Z6744,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3272 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z618,(R (R Z4776 u72 72) u84 84),Z618,Z618⟩,⟨(R u40 Z1836 40),Z5762,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2551 49),Z6860,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3620,Z7397,Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4904 u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5864 u124 124),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u63 Z2815 63),(R (R Z6987 u70 70) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3859,(R Z7721 u94 94),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4194 u84 84) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1324,(R Z5177 u106 106),Z1324,Z1324⟩,⟨Z2254,Z6599,Z2254,Z2254⟩,⟨Z3184,Z7140,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z434 65),Z4680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5470 u87 87) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2401,(R Z6763 u82 82),Z2401,Z2401⟩,⟨Z3378,(R Z7269 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z677,(R (R (R Z4811 u72 72) u87 87) u124 124),Z677,Z677⟩,⟨(R Z1869 u104 104),(R Z5781 u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2624 113),Z6883,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3704,Z7611,Z3704,Z3704⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z4963 u76 76) u87 87) u120 120),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u40 Z2050 40),Z6023,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2946 113),(R Z7012 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3883,Z7744,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4342 u87 87) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1389 u95 95),(R Z5225 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2295,Z6687,Z2295,Z2295⟩,⟨Z3217,Z7169,Z3217,Z3217⟩⟩,⟨⟨Z484,(R Z4728 u120 120),Z484,Z484⟩,⟨Z1765,(R Z5544 u106 106),Z1765,Z1765⟩,⟨(R Z2504 u104 104),Z6808,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3458,Z7304,Z3458,Z3458⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4860 u72 72),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5827,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2671,(R (R Z6905 u70 70) u82 82),Z2671,Z2671⟩,⟨Z3735,Z7644,Z3735,Z3735⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z5018 u76 76) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2139,(R Z6095 u70 70),Z2139,Z2139⟩,⟨Z2989,(R Z7037 u82 82),Z2989,Z2989⟩,⟨(R Z4002 u72 72),Z7766,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4456,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5251 u84 84) u106 106),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2344,(R Z6725 u70 70),Z2344,Z2344⟩,⟨(R u63 Z3242 63),(R Z7215 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4753 u72 72) u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1818,Z5612,Z1818,Z1818⟩,⟨(R u113 Z2534 113),(R Z6838 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,Z7356,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4887 u72 72) u106 106) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1943 38),(R (R Z5848 u106 106) u124 124),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2731 113),(R Z6930 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3794,Z7685,Z3794,Z3794⟩⟩,⟨⟨Z1267,(R (R Z5051 u76 76) u120 120),Z1267,Z1267⟩,⟨Z2155,(R Z6211 u82 82),Z2155,Z2155⟩,⟨(R u127 Z3057 127),Z7063,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4046 u72 72),Z7811,(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26134 ok26134)
