import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s15670 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080983764853276716) (lf 57349) (lf 57349)) (node (lf 102816619602099) (lf 909834882237677636) (lf 102816619602099) (lf 102816619602099)) (lf 2097312) (lf 3424599)) (node (node (lf 13624254603) (lf 7248535572) (lf 13624254603) (lf 13624254603)) (lf 94905178124558541550600218) (lf 1126030764498567338) (lf 119860190797914)) (node (node (lf 12282159251) (lf 76971182817292) (lf 12282159251) (lf 12282159251)) (lf 1026930679425286276) (lf 1112522164304265398) (lf 819738699360550936)) (node (node (lf 1564823) (lf 11409227818) (lf 1564823) (lf 1564823)) (lf 12470404365078690807826) (lf 8658067521) (lf 9298122869240100470812))) (node (node (node (lf 1597579) (lf 109963377573942) (lf 1597579) (lf 1597579)) (node (lf 64325524299797) (lf 120953527566416) (lf 64325524299797) (lf 64325524299797)) (lf 7315726437) (lf 3260777)) (node (node (lf 85771571798154) (lf 990899676537126980) (lf 85771571798154) (lf 85771571798154)) (lf 35738222026797) (lf 16040943823) (lf 79172890591248)) (node (node (lf 101165338640520) (lf 7231970430594467725324) (lf 101165338640520) (lf 101165338640520)) (lf 8486466157489704943750) (lf 16980599003) (lf 1135017067461705752)) (node (node (lf 417827) (lf 127555966140476) (lf 417827) (lf 417827)) (lf 16376283332) (lf 3490065) (lf 109963377033256))) (node (node (node (lf 10134560903) (lf 1135020364117164096) (lf 10134560903) (lf 10134560903)) (lf 135801968418967) (lf 16577798375) (lf 3506553)) (node (node (lf 1187857) (lf 1098999263142862940) (lf 1187857) (lf 1187857)) (lf 68723570810925) (lf 1990771) (lf 702645107706527768)) (node (node (lf 8043618171440365453450) (lf 1044912086343876620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1053962173196812426) (lf 139105067245789) (lf 810733698323677212)) (node (node (lf 1400875) (lf 16375513196) (lf 1400875) (lf 1400875)) (lf 104576584825608357357961242) (lf 3326251) (lf 138551887888424))) (node (node (node (lf 84122371432581) (lf 1135039060915486832) (lf 84122371432581) (lf 84122371432581)) (lf 66524816023605) (lf 132506789388489) (lf 927831143100301328)) (node (node (lf 14161240211) (lf 103363220307976) (lf 14161240211) (lf 14161240211)) (lf 1564847) (lf 13724936103172250681396) (lf 1080947480969150488)) (node (node (lf 990879889489084556) (lf 103361341259796) (lf 990879889489084556) (lf 990879889489084556)) (lf 6241689613) (lf 974943) (lf 837755300651417628)) (node (node (lf 61026049777679) (lf 7453367414664683094076) (lf 61026049777679) (lf 61026049777679)) (lf 16980353243) (lf 3522881) (lf 1080966172666970156)))) (node (node (node (node (lf 155655) (lf 9297996781644673400884) (lf 155655) (lf 155655)) (node (lf 6863008549520194945170) (lf 990899676335702084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1925349) (lf 3293529)) (node (node (lf 13624500363) (lf 13556768842) (lf 13624500363) (lf 13624500363)) (lf 103916399583387) (lf 8389500973) (lf 138551888207996)) (node (node (lf 14429905047) (lf 93467883945996) (lf 14429905047) (lf 14429905047)) (lf 12027736546106338197510) (lf 66527500640313) (lf 837753097870065688)) (node (node (lf 4362346525) (lf 11946033202) (lf 4362346525) (lf 4362346525)) (lf 16309215443) (lf 17249050865) (lf 98959536521256))) (node (node (node (lf 4630585349) (lf 102262634971194) (lf 4630585349) (lf 4630585349)) (node (lf 134702859493557) (lf 1044956067077619804) (lf 134702859493557) (lf 134702859493557)) (lf 7315693637) (lf 3375473)) (node (node (lf 5301723147) (lf 1098987168514957382) (lf 5301723147) (lf 5301723147)) (lf 33539064504349) (lf 16040714415) (lf 810727105817378832)) (node (node (lf 3959660571) (lf 8560136003903971360780) (lf 3959660571) (lf 3959660571)) (lf 128106595131529) (lf 16846250171) (lf 963853891194765336)) (node (node (lf 1368103) (lf 13154222148) (lf 1368103) (lf 1368103)) (lf 103367511432038939215151126) (lf 3424537) (lf 102262634922024))) (node (node (node (lf 11208417415) (lf 131949449314368) (lf 11208417415) (lf 11208417415)) (lf 9076653869361651925142) (lf 16040911015) (lf 3375485)) (node (node (lf 9731956873) (lf 630578715964833800) (lf 9731956873) (lf 9731956873)) (lf 139100906021045) (lf 16577896691) (lf 8855139800492854706200)) (node (node (lf 51131384569877) (lf 1044912086612508684) (lf 51131384569877) (lf 51131384569877)) (lf 5436432397) (lf 141304224719037) (lf 927827290380140572)) (node (node (lf 129205167055019) (lf 846777890384609336) (lf 129205167055019) (lf 129205167055019)) (lf 138003542139083) (lf 3326259) (lf 119854821228584))) (node (node (node (lf 684626317392527492) (lf 8855419053356566134862) (lf 684626317392527492) (lf 684626317392527492)) (lf 35737953443865) (lf 128108541542600) (lf 109964250284060)) (node (node (lf 10182728842672787832836) (lf 127552476479496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11806492703664705568800) (lf 16443662517) (lf 83567179038744)) (node (node (lf 270363) (lf 7248478228) (lf 270363) (lf 270363)) (lf 100949364644900102929465358) (lf 2105591) (lf 1080949679992602652)) (node (node (lf 11745419407) (lf 8560199080687033729084) (lf 11745419407) (lf 11745419407)) (lf 139103053766813) (lf 3260741) (lf 113254932676652)))) (node (node (node (node (lf 1204357) (lf 1080973873812209716) (lf 1204357) (lf 1204357)) (node (lf 1482805) (lf 990899677409542212) (lf 1482805) (lf 1482805)) (lf 1925351) (lf 3318163)) (node (node (lf 3020038157) (lf 14764728412) (lf 3020038157) (lf 3020038157)) (lf 138001260109979) (lf 7584210991) (lf 1135039058432458864)) (node (node (lf 48932092846101) (lf 9395896332) (lf 48932092846101) (lf 48932092846101)) (lf 127008023060679) (lf 2056315) (lf 963853888912883736)) (node (node (lf 10805813401) (lf 12348686392) (lf 10805813401) (lf 10805813401)) (lf 8929206034056095482002) (lf 3187075) (lf 117653515894824))) (node (node (node (lf 13221568645) (lf 9298239979323086733370) (lf 13221568645) (lf 13221568645)) (lf 1499191) (lf 16443547845) (lf 3482023)) (node (node (lf 9731956871) (lf 127550328922192) (lf 9731956871) (lf 9731956871)) (lf 68723570860061) (lf 13577380161132323242088) (lf 981894679593959440)) (node (node (lf 10537361547) (lf 882782498684698636) (lf 10537361547) (lf 10537361547)) (lf 127556839309448) (lf 68727732084845) (lf 1134990677303558168)) (node (node (lf 1035923583015338118) (lf 720976) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 118211594469526) (lf 3522845) (lf 119852807749672))) (node (node (node (lf 1122313) (lf 1135020369217814606) (lf 1122313) (lf 1122313)) (lf 35737953558569) (lf 9076870068535266164902) (lf 3539325)) (node (node (lf 720655664502898824) (lf 630578719991365640) (lf 720655664502898824) (lf 720655664502898824)) (lf 1135011022429913244) (lf 16577880275) (lf 810731499300388888)) (node (node (lf 85837127663781805736230924) (lf 12616957972) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7315480589) (lf 1153060609606975676) (lf 85769960390684)) (node (node (lf 8633913991695749628042) (lf 9002857885863061717048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1126020867820175514) (lf 3440955) (lf 837768490630152236))) (node (node (node (lf 900803498022609028) (lf 9298140915524447191126) (lf 900803498022609028) (lf 900803498022609028)) (lf 101717107974297) (lf 7449976939) (lf 98964099989539)) (node (node (lf 10182836931263069331460) (lf 828737105475076104) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1614019) (lf 2023543) (lf 1134990677302935576)) (node (node (lf 86441664369572614215221262) (lf 103365233573926) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 130855776862350) (lf 2056431) (lf 963880281889751068)) (node (node (lf 1425552) (lf 103361341423676) (lf 1425552) (lf 1425552)) (lf 16980353181) (lf 3260743) (lf 113263120072748)))) (node (node (node (node (lf 1204359) (lf 1135006070466347060) (lf 1204359) (lf 1204359)) (node (lf 64324987412501) (lf 990902975944425546) (lf 64324987412501) (lf 64324987412501)) (lf 1990891) (lf 3260771)) (node (node (lf 86321394720901) (lf 103360469073980) (lf 86321394720901) (lf 86321394720901)) (lf 9224227824150619963546) (lf 16175194347) (lf 702640709391581200)) (node (node (lf 101715094462601) (lf 7453313345080875483148) (lf 101715094462601) (lf 101715094462601)) (lf 8486466157489772093634) (lf 8389615675) (lf 1134990677303099416)) (node (node (lf 1319065) (lf 12348915768) (lf 1319065) (lf 1319065)) (lf 16443482309) (lf 3293443) (lf 98960341893160))) (node (node (node (lf 2617319431) (lf 13422755904) (lf 2617319431) (lf 2617319431)) (lf 135802102669491) (lf 7047274567) (lf 3309941)) (node (node (lf 13892706443) (lf 1098993765584724050) (lf 13892706443) (lf 13892706443)) (lf 35738221912093) (lf 13577380161132188991568) (lf 8043744265628499492880)) (node (node (lf 14698111123) (lf 909804095912099852) (lf 14698111123) (lf 14698111123)) (lf 120410416439435) (lf 68727329235005) (lf 1080949679992406044)) (node (node (lf 57727112241161) (lf 16375513168) (lf 57727112241161) (lf 57727112241161)) (lf 189124053770326) (lf 3424553) (lf 113263120072744))) (node (node (node (lf 9740061023700435124228) (lf 1080983770759037018) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 66524279136297) (lf 13282196226605860044900) (lf 3506559)) (node (node (lf 5570453523) (lf 74774038609928) (lf 5570453523) (lf 5570453523)) (lf 516155) (lf 16309182643) (lf 109961363652632)) (node (node (lf 103914654638221) (lf 846777889042399252) (lf 103914654638221) (lf 103914654638221)) (lf 7315628113) (lf 1056863) (lf 810733702887145500)) (node (node (lf 59927477723149) (lf 101160975990840) (lf 59927477723149) (lf 59927477723149)) (lf 6241869853) (lf 3408193) (lf 1080962874132037676))) (node (node (node (lf 5033517067) (lf 76972190007308) (lf 5033517067) (lf 5033517067)) (lf 1531963) (lf 16040943787) (lf 119859854393408)) (node (node (lf 10268893331) (lf 74774039101448) (lf 10268893331) (lf 10268893331)) (lf 1613893) (lf 16577880247) (lf 900818891721572376)) (node (node (lf 1564833) (lf 101166478721066) (lf 1564833) (lf 1564833)) (lf 7583965201) (lf 1153058960071049406) (lf 1135017067730141212)) (node (node (lf 1966224) (lf 1098981670956761148) (lf 1966224) (lf 1966224)) (lf 2097372) (lf 3162451) (lf 13422755884))))) (node (node (node (node (node (lf 90117) (lf 131949449314348) (lf 90117) (lf 90117)) (node (lf 100617462112403) (lf 909834882774548548) (lf 100617462112403) (lf 100617462112403)) (lf 942181) (lf 3490135)) (node (node (lf 11476787339) (lf 134148203995156) (lf 11476787339) (lf 11476787339)) (lf 103916399648939) (lf 8389533805) (lf 131954818023459)) (node (node (lf 14429642899) (lf 76971719688204) (lf 14429642899) (lf 14429642899)) (lf 1630279) (lf 66528306077785) (lf 900819991233216536)) (node (node (lf 855771900466610318) (lf 127554758180906) (lf 855771900466610318) (lf 855771900466610318)) (lf 12470512451469747699730) (lf 8658034801) (lf 8855419025868775440412))) (node (node (node (lf 7158066364012550996100) (lf 8043708257722201391158) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447603) (lf 127550597431376) (lf 103916265447603) (lf 103916265447603)) (lf 7852597349) (lf 3309929)) (node (node (lf 85771370446980) (lf 1044942872669577284) (lf 85771370446980) (lf 85771370446980)) (lf 35738222026781) (lf 16040943791) (lf 810727101253910544)) (node (node (lf 828750302635278472) (lf 846753701128798220) (lf 828750302635278472) (lf 828750302635278472)) (lf 128106595147973) (lf 16980598971) (lf 8043708241229526974488)) (node (node (lf 1368227) (lf 12617351228) (lf 1368227) (lf 1368227)) (lf 16376365252) (lf 3178773) (lf 100063611633704))) (node (node (node (lf 11208302727) (lf 981902372551442496) (lf 11208302727) (lf 11208302727)) (lf 135801968320663) (lf 15638257863) (lf 3539321)) (node (node (lf 10035389081661512728588) (lf 127550597431391) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 68723570810909) (lf 7852679251) (lf 702645109048705048)) (node (node (lf 1286173) (lf 76973062357004) (lf 1286173) (lf 1286173)) (lf 8634058124478159274122) (lf 139105067245757) (lf 837755296490553372)) (node (node (lf 90068884532267570048622626) (lf 1044928579018293290) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 104576584825608357357895706) (lf 3391789) (lf 113257751363624))) (node (node (node (lf 110510650499205) (lf 138551887888504) (lf 110510650499205) (lf 110510650499205)) (lf 31339638497305) (lf 1080992019110461640) (lf 1080953530431176720)) (node (node (lf 14161436819) (lf 107761266884616) (lf 14161436819) (lf 14161436819)) (lf 11806492703664705601592) (lf 13724918087124272316468) (lf 83570937102360)) (node (node (lf 990895282853224602) (lf 120952453726228) (lf 990895282853224602) (lf 990895282853224602)) (lf 7315431437) (lf 909407) (lf 9297996768450533867548)) (node (node (lf 11745452199) (lf 882808886426894396) (lf 11745452199) (lf 11745452199)) (lf 14832853149) (lf 3547567) (lf 102262634922028)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109963242897460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929043885775664726162) (lf 1044942872669454404) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1990885) (lf 3342681)) (node (node (lf 7453250302387237781643) (lf 1564752) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 138001394393259) (lf 1957999) (lf 138551888470140)) (node (node (lf 1253401) (lf 101164465455116) (lf 1253401) (lf 1253401)) (lf 12027736550504384708614) (lf 113643749955258445950943288) (lf 837753101628162072)) (node (node (lf 2214797329) (lf 11946262578) (lf 2214797329) (lf 2214797329)) (lf 14430134419) (lf 2105597) (lf 4295327784))) (node (node (node (lf 4630618117) (lf 1135009369000771642) (lf 4630618117) (lf 4630618117)) (lf 134152768102578) (lf 7852564549) (lf 3408241)) (node (node (lf 5301723143) (lf 111057050468426) (lf 5301723143) (lf 5301723143)) (lf 68723570860085) (lf 1974385) (lf 819734301314039824)) (node (node (lf 6107144219) (lf 846753703007846412) (lf 6107144219) (lf 6107144219)) (lf 127556839325892) (lf 16846119099) (lf 981868289704280088)) (node (node (lf 88859811120685952352403462) (lf 13288210502) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 103367511432038939215052822) (lf 3490073) (lf 13422297128))) (node (node (node (lf 13355901063) (lf 1135039055815114816) (lf 13355901063) (lf 13355901063)) (lf 9076653869361651826838) (lf 16577781959) (lf 3391869)) (node (node (lf 9731940489) (lf 76974940848136) (lf 9731940489) (lf 9731940489)) (lf 139100905971869) (lf 16846332147) (lf 702645112806801432)) (node (node (lf 51131384569869) (lf 11408850964) (lf 51131384569869) (lf 51131384569869)) (lf 7315480645) (lf 141304224522429) (lf 963856087935975452)) (node (node (lf 129204361715851) (lf 846777890921480248) (lf 129204361715851) (lf 129204361715851)) (lf 120410684874907) (lf 3424567) (lf 131949449314344))) (node (node (node (lf 900799099506311300) (lf 981897976518230094) (lf 900799099506311300) (lf 900799099506311300)) (lf 66524816023593) (lf 131957033582792) (lf 13086752812)) (node (node (lf 10182836931263069331474) (lf 9127690248) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 565315) (lf 16980549813) (lf 109961363685400)) (node (node (lf 778273) (lf 120953527566356) (lf 778273) (lf 778273)) (lf 130855776895174) (lf 2105583) (lf 85769960554524)) (node (node (lf 16040452263) (lf 909830486070214716) (lf 16040452263) (lf 16040452263)) (lf 2072797) (lf 3293509) (lf 131948912050220)))) (node (node (node (node (lf 1335429) (lf 8855401024664405458996) (lf 1335429) (lf 1335429)) (node (lf 31339638579221) (lf 1044942872938086468) (lf 31339638579221) (lf 31339638579221)) (lf 1990887) (lf 3514795)) (node (node (lf 3020136461) (lf 1564780) (lf 3020136461) (lf 3020136461)) (lf 7010609527555859234970) (lf 7449960527) (lf 6715299469142098378768)) (node (node (lf 48932092846089) (lf 9395961868) (lf 48932092846089) (lf 48932092846089)) (lf 118210990497927) (lf 8389615731) (lf 981868287690801176)) (node (node (lf 10805813393) (lf 12348751928) (lf 10805813393) (lf 10805813393)) (lf 14832787653) (lf 3219847) (lf 131948911886376))) (node (node (node (lf 13221601413) (lf 113263120072768) (lf 13221601413) (lf 13221601413)) (lf 93696104730989123407757334) (lf 134155989721284) (lf 3539313)) (node (node (lf 11745239183) (lf 115455096979538) (lf 11745239183) (lf 11745239183)) (lf 35738221977645) (lf 13577312605488510992464) (lf 1080973871396290576)) (node (node (lf 12550643867) (lf 8117450174931155845132) (lf 12550643867) (lf 12550643867)) (lf 1663051) (lf 70926889558125) (lf 85764860084252)) (node (node (lf 1035927981061849222) (lf 14764703824) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 135254360342678) (lf 3490079) (lf 131948912050216))) (node (node (node (lf 22541129293831) (lf 981902379933450326) (lf 22541129293831) (lf 22541129293831)) (lf 35737953558553) (lf 1908841) (lf 3359103)) (node (node (lf 1204243) (lf 630578720528236552) (lf 1204243) (lf 1204243)) (lf 138551150198940) (lf 16577880243) (lf 819738698689347608)) (node (node (lf 103914386186381) (lf 655380) (lf 103914386186381) (lf 103914386186381)) (lf 6241787973) (lf 1139548161054572732) (lf 1134992876326191132)) (node (node (lf 33538124898317) (lf 882806687403638840) (lf 33538124898317) (lf 33538124898317)) (lf 1126020317460381850) (lf 3506491) (lf 98960341893164))) (node (node (node (lf 1138699) (lf 1098953083654496264) (lf 1138699) (lf 1138699)) (lf 12416630964) (lf 7315742763) (lf 98964100112436)) (node (node (lf 1237015) (lf 846751503984590856) (lf 1237015) (lf 1237015)) (lf 1630403) (lf 8121147479) (lf 783709902341521432)) (node (node (lf 1319067) (lf 11140726822) (lf 1319067) (lf 1319067)) (lf 1071970524325265550) (lf 2023663) (lf 981894680399265820)) (node (node (lf 1966254) (lf 990895278289256508) (lf 1966254) (lf 1966254)) (lf 778331) (lf 3342663) (lf 117661166649388)))) (node (node (node (node (lf 1335431) (lf 109963377115190) (lf 1335431) (lf 1335431)) (node (lf 33538930286613) (lf 127550328864848) (lf 33538930286613) (lf 33538930286613)) (lf 1925283) (lf 3342691)) (node (node (lf 702640716170477700) (lf 909834883244310596) (lf 702640716170477700) (lf 702640716170477700)) (lf 9224227823600260169882) (lf 16175194343) (lf 702640709660016656)) (node (node (lf 101715631349897) (lf 828739302619283468) (lf 101715631349897) (lf 101715631349897)) (lf 7896134315035445444742) (lf 8255135803) (lf 927851484602286104)) (node (node (lf 1319057) (lf 134152767569976) (lf 1319057) (lf 1319057)) (lf 134155184259268) (lf 3350935) (lf 109963242799144))) (node (node (node (lf 4764803079) (lf 138551887888448) (lf 4764803079) (lf 4764803079)) (lf 101717107859607) (lf 7047274535) (lf 3252619)) (node (node (lf 11745222791) (lf 120952655151192) (lf 11745222791) (lf 11745222791)) (lf 68723839311917) (lf 16175194345) (lf 8855401004873196158992)) (node (node (lf 12550627467) (lf 909804097791148044) (lf 12550627467) (lf 12550627467)) (lf 1053962173398212802) (lf 114852675792889672658419772) (lf 85769960357916)) (node (node (lf 57728185999369) (lf 15570108504) (lf 57728185999369) (lf 57728185999369)) (lf 189121973370904) (lf 3244331) (lf 119860189937704))) (node (node (node (lf 84122371432583) (lf 119860190183514) (lf 84122371432583) (lf 84122371432583)) (lf 66524279136281) (lf 13282160193960349040680) (lf 3539327)) (node (node (lf 12013723795) (lf 91268592222216) (lf 12013723795) (lf 12013723795)) (lf 516151) (lf 2007157) (lf 927825091356852248)) (node (node (lf 121508719763613) (lf 101162317971476) (lf 121508719763613) (lf 121508719763613)) (lf 6241787917) (lf 1007727) (lf 9297969746852769595420)) (node (node (lf 11068532865973856059404) (lf 1044936275599687736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 68725718605853) (lf 3440961) (lf 98964099989548))) (node (node (node (lf 9597722763) (lf 76973062479884) (lf 9597722763) (lf 9597722763)) (lf 33539064487979) (lf 16846250187) (lf 131952334995520)) (node (node (lf 10268893319) (lf 74774039166984) (lf 10268893319) (lf 10268893319)) (lf 1459221259480481796) (lf 16577781975) (lf 8855247886883911794712)) (node (node (lf 1269911) (lf 103365502009386) (lf 1269911) (lf 1269911)) (lf 1513271052884099088) (lf 2105473) (lf 8043708243428550230044)) (node (node (lf 1466419) (lf 990895279363031100) (lf 1466419) (lf 1466419)) (lf 1802400) (lf 3195219) (lf 138551887888428))))) (node (node (node (node (node (lf 155653) (lf 1135039055815114796) (lf 155653) (lf 155653)) (node (lf 133602945179827) (lf 909834884116725828) (lf 133602945179827) (lf 133602945179827)) (lf 106994141370981130044981282) (lf 3178841)) (node (node (lf 11476885643) (lf 13154902084) (lf 11476885643) (lf 11476885643)) (lf 103916399648923) (lf 68727060930605) (lf 131954818023491)) (node (node (lf 12282159239) (lf 76973061865484) (lf 12282159239) (lf 12282159239)) (lf 12027736550504854511682) (lf 66528306077753) (lf 7600878297068635340824)) (node (node (lf 2214830105) (lf 11409391658) (lf 2214830105) (lf 2214830105)) (lf 12470512453668770955282) (lf 8658034753) (lf 9298239962830412316700))) (node (node (node (lf 872488965) (lf 927841586850152502) (lf 872488965) (lf 872488965)) (node (lf 134702591025331) (lf 1099005860212703312) (lf 134702591025331) (lf 134702591025331)) (lf 7047258181) (lf 3211631)) (node (node (lf 85771571798148) (lf 107759388057668) (lf 85771571798148) (lf 85771571798148)) (lf 68723839311931) (lf 16040911055) (lf 109960826814480)) (node (node (lf 101165808427144) (lf 846753701665669132) (lf 101165808427144) (lf 101165808427144)) (lf 110514274869385) (lf 16846315739) (lf 927825094175735832)) (node (node (lf 1400995) (lf 134153036005436) (lf 1400995) (lf 1400995)) (lf 1761367) (lf 3293461) (lf 102258876825640))) (node (node (node (lf 13355786375) (lf 1080983764853276736) (lf 13355786375) (lf 13355786375)) (lf 7010591510958326464662) (lf 15638257831) (lf 3187075)) (node (node (lf 10035389081661512728584) (lf 1099005860212703327) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 68723570745373) (lf 7852679219) (lf 900805697581842456)) (node (node (lf 33537050976269) (lf 990868890010189836) (lf 33537050976269) (lf 33537050976269)) (lf 5436432453) (lf 139105067049149) (lf 85766202294300)) (node (node (lf 90068884478223274941366282) (lf 1044932977064804402) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 121510733439179) (lf 3162419) (lf 117655797940264))) (node (node (node (lf 110511187370117) (lf 8043744299713359953998) (lf 110511187370117) (lf 110511187370117)) (lf 66524279119913) (lf 131957033582820) (lf 89620667007004)) (node (node (lf 945853788618670227) (lf 9127460872) (lf 945853788618670227) (lf 945853788618670227)) (lf 96718788228421268288241696) (lf 13724936101522781798452) (lf 1134990677302902808)) (node (node (lf 990895282651873420) (lf 7248412692) (lf 990895282651873420) (lf 990895282651873420)) (lf 7315628045) (lf 115457138689183988937637950) (lf 109961632284700)) (node (node (lf 11745452175) (lf 882808888305942588) (lf 11745452175) (lf 11745452175)) (lf 16980353243) (lf 3178821) (lf 1135009369000722476)))) (node (node (node (node (lf 1106053) (lf 98964100087860) (lf 1106053) (lf 1106053)) (node (lf 8929061900174174208146) (lf 107759387934788) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1876163) (lf 3391835)) (node (node (lf 1155085) (lf 778320) (lf 1155085) (lf 1155085)) (lf 102816351084699) (lf 7584211047) (lf 1080977171206242382)) (node (node (lf 31337759285257) (lf 103363488743436) (lf 31337759285257) (lf 31337759285257)) (lf 118211393167559) (lf 113643749955258445950812216) (lf 109961363849240)) (node (node (lf 4362346521) (lf 134152364916786) (lf 4362346521) (lf 4362346521)) (lf 16309248211) (lf 2105585) (lf 13422133288))) (node (node (node (lf 4630683653) (lf 1080973874214862906) (lf 4630683653) (lf 4630683653)) (lf 134153036538034) (lf 16443580645) (lf 3441009)) (node (node (lf 5301985295) (lf 111057922941002) (lf 5301985295) (lf 5301985295)) (lf 33539064438813) (lf 62129856946281) (lf 819734305072136208)) (node (node (lf 6107389979) (lf 7453367388276404027404) (lf 6107389979) (lf 6107389979)) (lf 110514207752328) (lf 9298289549712696230074) (lf 1080947481506611224)) (node (node (lf 127005875364007) (lf 13556645962) (lf 127005875364007) (lf 127005875364007)) (lf 135804116164807) (lf 3391773) (lf 113254932676648))) (node (node (node (lf 13356032135) (lf 138546787582016) (lf 13356032135) (lf 13356032135)) (lf 9076653868811560468630) (lf 16577781927) (lf 3416479)) (node (node (lf 10805715085) (lf 6789032397843495747592) (lf 10805715085) (lf 10805715085)) (lf 103916332548252) (lf 16443662547) (lf 9297861658262689251352)) (node (node (lf 85837127663781805736280076) (lf 11945787412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5033730061) (lf 139104664395965) (lf 981870486713892892)) (node (node (lf 1053937981793255562) (lf 8560136028093227171896) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 990912328639266970) (lf 3359035) (lf 1135039055815114792))) (node (node (node (lf 900803497552822404) (lf 9298140911126400680014) (lf 900803497552822404) (lf 900803497552822404)) (lf 66524816023577) (lf 131957033566408) (lf 131952334995500)) (node (node (lf 10182836929063844724740) (lf 6936804508817045258248) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 581699) (lf 16443547829) (lf 1080947480969183256)) (node (node (lf 221199) (lf 93469628776486) (lf 221199) (lf 221199)) (lf 113813011087502) (lf 2105535) (lf 1134992876326354972)) (node (node (lf 8781505959233624260750) (lf 103359999246396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1810589) (lf 3342661) (lf 8053588012)))) (node (node (node (node (lf 1597573) (lf 981883682867068980) (lf 1597573) (lf 1597573)) (node (lf 33538661834773) (lf 990900776921169990) (lf 33538661834773) (lf 33538661834773)) (lf 1892547) (lf 3162467)) (node (node (lf 80999653353768227677749252) (lf 884831) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 9224227824150620029098) (lf 7449731119) (lf 684626312492679184)) (node (node (lf 84628054252200188107210772) (lf 9396125708) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 127008023109831) (lf 8389615723) (lf 1080947480969347096)) (node (node (lf 1319069) (lf 120958627840056) (lf 1319069) (lf 1319069)) (lf 16443482323) (lf 3227907) (lf 8053424168))) (node (node (node (lf 107761535877253) (lf 119860189937728) (lf 107761535877253) (lf 107761535877253)) (lf 101717107957927) (lf 7449944167) (lf 3178869)) (node (node (lf 13892722831) (lf 990907373118521426) (lf 13892722831) (lf 13892722831)) (lf 35738221977629) (lf 13577380161132323242064) (lf 7896134284241535614992)) (node (node (lf 14698127515) (lf 8560172032700990390284) (lf 14698127515) (lf 14698127515)) (lf 6107553867) (lf 68727329366109) (lf 85766202261532)) (node (node (lf 31338833174537) (lf 15570108496) (lf 31338833174537) (lf 31338833174537)) (lf 135254360244374) (lf 3522847) (lf 8053588008))) (node (node (node (lf 22541666164743) (lf 1080981571735781462) (lf 22541666164743) (lf 22541666164743)) (lf 66524816023607) (lf 62129454243881) (lf 3383707)) (node (node (lf 3422724115) (lf 630578721870413832) (lf 3422724115) (lf 3422724115)) (lf 138551150149788) (lf 16846315731) (lf 837753097467265048)) (node (node (lf 121506572230797) (lf 884756) (lf 121506572230797) (lf 121506572230797)) (lf 7315529797) (lf 1153060609204125884) (lf 6862999529118679597084)) (node (node (lf 59927477723179) (lf 882806689282687032) (lf 59927477723179) (lf 59927477723179)) (lf 1810525) (lf 3350935) (lf 109963242799148))) (node (node (node (lf 2885787659) (lf 9396019212) (lf 2885787659) (lf 2885787659)) (lf 12416630936) (lf 7181262891) (lf 107214866481210)) (node (node (lf 3691192343) (lf 882780299124572168) (lf 3691192343) (lf 3691192343)) (lf 1663171) (lf 8121147447) (lf 783709906099617816)) (node (node (lf 1319063) (lf 127554489745446) (lf 1319063) (lf 1319063)) (lf 7583965263) (lf 2023615) (lf 1080973872201596956)) (node (node (lf 16107552912) (lf 1044938474623008828) (lf 16107552912) (lf 16107552912)) (lf 778327) (lf 3490127) (lf 119860189937708)))) (node (node (node (node (lf 1204363) (lf 927841584031465526) (lf 1204363) (lf 1204363)) (node (lf 64325524332597) (lf 7248478288) (lf 64325524332597) (lf 64325524332597)) (lf 8929278100447367282850) (lf 3178857)) (node (node (lf 702640716170477700) (lf 945863680263340100) (lf 702640716170477700) (lf 702640716170477700)) (lf 1548349) (lf 16175194319) (lf 7895909104260166680592)) (node (node (lf 87971199107208) (lf 828739303156154380) (lf 87971199107208) (lf 87971199107208)) (lf 8486430125394151096454) (lf 16980599027) (lf 1080973871933161496)) (node (node (lf 319523) (lf 12617121852) (lf 319523) (lf 319523)) (lf 14765670596) (lf 3293449) (lf 98964099989544))) (node (node (node (lf 4765048839) (lf 981897974504865856) (lf 4765048839) (lf 4765048839)) (lf 135802102669479) (lf 6912794663) (lf 3424633)) (node (node (lf 13892706439) (lf 134148203995224) (lf 13892706439) (lf 13892706439)) (lf 68723839311901) (lf 17248952553) (lf 9298122862643030704144)) (node (node (lf 14698111115) (lf 76971720179724) (lf 14698111115) (lf 14698111115)) (lf 981897982089117834) (lf 114852675792889672121417788) (lf 1134992876326158364)) (node (node (lf 1333122668064743462) (lf 884824) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 1549304248486510616) (lf 3260715) (lf 131954818023464))) (node (node (node (lf 110510650499207) (lf 1135026966287581274) (lf 110510650499207) (lf 110510650499207)) (lf 35737953542185) (lf 13282196222757368004648) (lf 89619861700624)) (node (node (lf 14161207443) (lf 93467615510536) (lf 14161207443) (lf 14161207443)) (lf 1564859) (lf 68727597867123) (lf 963853888912687128)) (node (node (lf 121508719730829) (lf 103359462211604) (lf 121508719730829) (lf 121508719730829)) (lf 7315529741) (lf 1007711) (lf 837755296893321244)) (node (node (lf 1351139265865949196) (lf 101162318168120) (lf 1351139265865949196) (lf 1351139265865949196)) (lf 8389369885) (lf 3473729) (lf 1135006070465789996))) (node (node (node (lf 10403029131) (lf 1098955282677751820) (lf 10403029131) (lf 10403029131)) (lf 67623924949035) (lf 16846250155) (lf 131954482479168)) (node (node (lf 12282175639) (lf 9395404812) (lf 12282175639) (lf 12282175639)) (lf 15369576645) (lf 16577781943) (lf 810731503863889944)) (node (node (lf 1269903) (lf 107763548586026) (lf 1269903) (lf 1269903)) (lf 1728595) (lf 8658067577) (lf 9298086840443081441308)) (node (node (lf 92487031301390908245950482) (lf 1044938474891575356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 17181671584) (lf 3277139) (lf 1135020364117164076))))) (node (node (node (node (node (lf 286725) (lf 837768491032854580) (lf 286725) (lf 286725)) (node (lf 133603213615283) (lf 107758045757508) (lf 133603213615283) (lf 133603213615283)) (lf 1892581) (lf 3277145)) (node (node (lf 13624369291) (lf 13154115652) (lf 13624369291) (lf 13624369291)) (lf 138001394393267) (lf 7584194605) (lf 131954818703472)) (node (node (lf 14429642887) (lf 91268860657676) (lf 14429642887) (lf 14429642887)) (lf 12027664488512300269574) (lf 66528305946681) (lf 819738703118647320)) (node (node (lf 2214830097) (lf 103366038880306) (lf 2214830097) (lf 2214830097)) (lf 14698602707) (lf 8657969217) (lf 1134992876326813724))) (node (node (node (lf 1409359877) (lf 1080966172667019322) (lf 1409359877) (lf 1409359877)) (node (lf 134702859460787) (lf 134148204101712) (lf 134702859460787) (lf 134702859460787)) (lf 7852630117) (lf 3285391)) (node (node (lf 5301739535) (lf 1098986069003329604) (lf 5301739535) (lf 5301739535)) (lf 33539064504365) (lf 16040911023) (lf 1080943082922672144)) (node (node (lf 1269787) (lf 8117414146134136815628) (lf 1269787) (lf 1269787)) (lf 128106595147913) (lf 16846315707) (lf 9298086838244058185752)) (node (node (lf 1466531) (lf 13153992772) (lf 1466531) (lf 1466531)) (lf 48934106587207) (lf 3326229) (lf 109963645501480))) (node (node (node (lf 13355835527) (lf 119854821228608) (lf 13355835527) (lf 13355835527)) (lf 9076653869361651925158) (lf 16040911047) (lf 3219847)) (node (node (lf 9731956877) (lf 134148204101727) (lf 9731956877) (lf 9731956877)) (lf 103916399665309) (lf 7718199347) (lf 7600761203478323494936)) (node (node (lf 51129237020685) (lf 990868891083964428) (lf 51129237020685) (lf 51129237020685)) (lf 7315529803) (lf 141304224719069) (lf 109961632120860)) (node (node (lf 102816082649227) (lf 7231970454783723536440) (lf 102816082649227) (lf 102816082649227)) (lf 138003542139091) (lf 3309875) (lf 1080983764853276712))) (node (node (node (lf 110511187435657) (lf 8855401038958056620110) (lf 110511187435657) (lf 110511187435657)) (lf 66524279119897) (lf 1080992019110461640) (lf 107212853215260)) (node (node (lf 29139004497941) (lf 9127526408) (lf 29139004497941) (lf 29139004497941)) (lf 11806492703664705601568) (lf 13724936103172250566708) (lf 810731499300421656)) (node (node (lf 990895282853224588) (lf 120952453791764) (lf 990895282853224588) (lf 990895282853224588)) (lf 44535523139655) (lf 2105595) (lf 927827290380304412)) (node (node (lf 16040452267) (lf 909830484191166524) (lf 16040452267) (lf 16040452267)) (lf 14832853149) (lf 3195205) (lf 13422297132)))) (node (node (node (node (lf 1138821) (lf 1135006070465888308) (lf 1138821) (lf 1138821)) (node (lf 8929061901273685835922) (lf 1098986069003206724) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1876131) (lf 3490139)) (node (node (lf 1946296333) (lf 14093639762) (lf 1946296333) (lf 1946296333)) (lf 138001260109995) (lf 7584211023) (lf 1080981569252753494)) (node (node (lf 48929945329673) (lf 107761535320076) (lf 48929945329673) (lf 48929945329673)) (lf 127007486189767) (lf 113643749955258445145505848) (lf 927825091357048856)) (node (node (lf 4362346513) (lf 103366441533496) (lf 4362346513) (lf 4362346513)) (lf 14698569875) (lf 3162371) (lf 113254932512808))) (node (node (node (lf 9463472261) (lf 9298140900131284402234) (lf 9463472261) (lf 9463472261)) (lf 134153036562613) (lf 15638241477) (lf 3457393)) (node (node (lf 9731956875) (lf 1098989367538212938) (lf 9731956875) (lf 9731956875)) (lf 68723570860077) (lf 62129722695761) (lf 79172890787856)) (node (node (lf 10537361555) (lf 882782498147827724) (lf 10537361555) (lf 10537361555)) (lf 127556839325832) (lf 2072701) (lf 9298239960631389061144)) (node (node (lf 819750800901554310) (lf 14093533264) (lf 819750800901554310) (lf 819750800901554310)) (lf 135254360342726) (lf 3490077) (lf 117653516058664))) (node (node (node (lf 7305658333200028598407) (lf 981897981886939214) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1515577) (lf 15503777959) (lf 3506557)) (node (node (lf 10805715081) (lf 7231754255613330292744) (lf 10805715081) (lf 10805715081)) (lf 138551150198964) (lf 16443662515) (lf 83565836828696)) (node (node (lf 85837127663780156267462668) (lf 12348489748) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 7315628107) (lf 1153060609606975708) (lf 1080949679992438812)) (node (node (lf 1053944578863022218) (lf 846777892263657528) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1126020867820241050) (lf 3391803) (lf 138546787581992))) (node (node (node (lf 900803498022609030) (lf 8855419057754612645974) (lf 900803498022609030) (lf 900803498022609030)) (lf 66524279021593) (lf 1925227) (lf 138549404860460)) (node (node (lf 10182836931262867980292) (lf 828737103596027912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 680003) (lf 1135041812513980596) (lf 83570937135128)) (node (node (lf 778267) (lf 101166210285606) (lf 778267) (lf 778267)) (lf 130855776895118) (lf 2056439) (lf 927851484870721564)) (node (node (lf 16174669969) (lf 990895278289190972) (lf 16174669969) (lf 16174669969)) (lf 16980353181) (lf 3162439) (lf 138546787123244)))) (node (node (node (node (lf 1138823) (lf 1080962874669400116) (lf 1138823) (lf 1138823)) (node (lf 64325524299827) (lf 111057922818122) (lf 64325524299827) (lf 64325524299827)) (lf 1892515) (lf 3195235)) (node (node (lf 86321394720907) (lf 101162318291000) (lf 86321394720907) (lf 86321394720907)) (lf 9224227824150620029082) (lf 110620845065368920025317422) (lf 684626316250775568)) (node (node (lf 84628054252200188107210760) (lf 7231952416195958210572) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 118211393151111) (lf 8389615707) (lf 83570937298968)) (node (node (lf 10805780625) (lf 127555697705016) (lf 10805780625) (lf 10805780625)) (lf 16443400389) (lf 3285391) (lf 138546786959400))) (node (node (node (lf 1006706695) (lf 131954818023488) (lf 1006706695) (lf 1006706695)) (lf 101717107957911) (lf 7986815079) (lf 3277173)) (node (node (lf 11745222795) (lf 115455969452114) (lf 11745222795) (lf 11745222795)) (lf 68723839311925) (lf 13577380161132323209296) (lf 8043708236831480463376)) (node (node (lf 12550627475) (lf 882782500026875916) (lf 12550627475) (lf 12550627475)) (lf 129207314800843) (lf 68727329366077) (lf 109961632088092)) (node (node (lf 57728185999399) (lf 884816) (lf 57728185999399) (lf 57728185999399)) (lf 66526426882073) (lf 3326247) (lf 138546787123240))) (node (node (node (lf 22541666230281) (lf 1135024767264325718) (lf 22541666230281) (lf 22541666230281)) (lf 31339772715033) (lf 66528037642281) (lf 3408255)) (node (node (lf 5570207763) (lf 9126969352) (lf 5570207763) (lf 5570207763)) (lf 532543) (lf 16846315699) (lf 83567179005976)) (node (node (lf 121508719730843) (lf 16375513108) (lf 121508719730843) (lf 121508719730843)) (lf 5436383245) (lf 1056879) (lf 810733699129049116)) (node (node (lf 59926403964941) (lf 909828287046959160) (lf 59926403964941) (lf 59926403964941)) (lf 8389369947) (lf 3375425) (lf 963869282075574316))) (node (node (node (lf 2885804043) (lf 882782499154460684) (lf 2885804043) (lf 2885804043)) (lf 12416614552) (lf 16040943819) (lf 113262784528448)) (node (node (lf 5838675991) (lf 882780301003620360) (lf 5838675991) (lf 5838675991)) (lf 1728707) (lf 16577880279) (lf 810731500105793560)) (node (node (lf 1319055) (lf 11140956198) (lf 1319055) (lf 1319055)) (lf 5436465169) (lf 1958079) (lf 109961632743452)) (node (node (lf 16107552912) (lf 103361341489212) (lf 16107552912) (lf 16107552912)) (lf 778319) (lf 3211601) (lf 131954818023468)))) (node (node (node (node (lf 1335435) (lf 100063611715638) (lf 1335435) (lf 1335435)) (node (lf 64325255864341) (lf 134148203937872) (lf 64325255864341) (lf 64325255864341)) (lf 1876069) (lf 3211625)) (node (node (lf 79174300680324) (lf 107758515585092) (lf 79174300680324) (lf 79174300680324)) (lf 35738222026805) (lf 16175194287) (lf 79167790317584)) (node (node (lf 101165808427158) (lf 828739304498331660) (lf 101165808427158) (lf 101165808427158)) (lf 8486466154191170060422) (lf 16980599019) (lf 109961364307992)) (node (node (lf 352291) (lf 12617187388) (lf 352291) (lf 352291)) (lf 16376365266) (lf 3293453) (lf 100059853537320))) (node (node (node (lf 9597689991) (lf 113257751363648) (lf 9597689991) (lf 9597689991)) (lf 100617327796375) (lf 16040927463) (lf 3449251)) (node (node (lf 13892968591) (lf 120953527591004) (lf 13892968591) (lf 13892968591)) (lf 33538661785629) (lf 140753663541480) (lf 702645107438092312)) (node (node (lf 14698373275) (lf 990868890010124300) (lf 14698373275) (lf 14698373275)) (lf 1053955576127045770) (lf 114852675792886373586534460) (lf 783712100156801052)) (node (node (lf 1333122667058085896) (lf 15570141288) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 189124053770264) (lf 3309867) (lf 13422755880))) (node (node (node (lf 110511187370119) (lf 131954818089072) (lf 110511187370119) (lf 110511187370119)) (lf 35737953542169) (lf 132506789404873) (lf 107212047908880)) (node (node (lf 12013756563) (lf 101164197019656) (lf 12013756563) (lf 12013756563)) (lf 1564855) (lf 68727597867061) (lf 981868287690604568)) (node (node (lf 846764701413228684) (lf 103359999082516) (lf 846764701413228684) (lf 846764701413228684)) (lf 7315628101) (lf 974959) (lf 8855274910680699322396)) (node (node (lf 1433647) (lf 1098979471933440056) (lf 1433647) (lf 1433647)) (lf 1810651) (lf 3506497) (lf 102258876825644))) (node (node (node (lf 11476770955) (lf 6376062996) (lf 11476770955) (lf 11476770955)) (lf 94905178124558541550665754) (lf 15772246187) (lf 138551552344128)) (node (node (lf 14429659287) (lf 828739301008375820) (lf 14429659287) (lf 14429659287)) (lf 13490495621) (lf 16577650871) (lf 9297969744653746339864)) (node (node (lf 1237135) (lf 11409162282) (lf 1237135) (lf 1237135)) (lf 12470512453668972421186) (lf 8658067569) (lf 8043744272225569259548)) (node (node (lf 92487031319405306755432466) (lf 9003056046445689634876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 17181671584) (lf 3293523) (lf 1080981565829988396))))))
set_option maxRecDepth 524288 in
private def p15670 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x265629083d08cb306641ff83eb0cb118ce2f086328dfb1bf41ea83f8925f066c1ff46fd8dfa19643ce880d04ee09a41f5899491f306541ff45ab8b56177a383c48f096d1c0e2fe85e88783145c1e0412382fe048a369c1990801196e07e811e8cb3299c16a403f807e01040c1461982e2186232bc49d06e1195600b806888ab10ac53b44058846138c22a86250809194e0c8811c8c9b127425f464b861a0ed2323c0e309b20832322c1a714d918fe0d08a5280e30edc0384637804e283a1afc35f141118c628f87028c271b4c383447585ae295203cc47500f118461f9892e86130bb4184460f868e23e2292c2f50a49178e0168a4285d30b5c17441c3833e070a0e2c19f03890c16176830486170bb4185423385b608ca0d5c19d035507fe0d081fe85cb0b5c17242e385ae0b8a1c1c2ef07050c1e176830686ff0bbc1bf438185de0e021e1c3f307850da61fb83688b33178c2cc45e18bc617820b8c61302e116be30985ae8beb184c2fa45d58c26183a2d0c6130b4116ae30985aa8b9317542e4400b8c22002a304c6110c11167e308859e8bff18442ff462f8c6218ba300c63f0c01189e326864a8c1b193430645cf8c9a173a2e1c64d0b85185e32a86168b9b19542e646258c4e18da303c6270c0d125e32384968bef191c2fb45b58c8a16d22c7c6450b1d17e632285f88acb196c2b2461b8cae159230cc6590ac9185e3298564892f189424b44058c32101230ac617080916d630a84048b67186c20241718b6605c22ccc5b502e1002e2cc800a8b2b1654005458f8b1e002a13fc2d904fd0a0616c828087830fcc1e043a987ea0ea21d5c3f507550e16177838494d7068c535481f834a207a523c2dd148d281e2278a068b5b0bd42d64a2f85ea28ba528c4d914a123d617a88f494cf06545224a4b85b2292a520c2ed14811906178864083db0b840f641cd834a0732180c2f106010d0e17a8342867b0bd419e433b85ea0cea123c2df048d092e16f824a849b0b7c126429b85ba0a6a14ac2dd05290a4e16e82928367068c0d941cf834a073a104c1a70411082e0d3820a87230bdc1c841af834606ba18fc2f3063d091616f824484930b7c124420f834e083a106c1a7041907460d281d086430bcc190431d85e60c7218cc2f306310c6e179831a867f0bd419f434185ea0d02515c2f51455188e1798622947306945334167834e059a513c2df147118ee0d1863a81df03540fe8a2701dd16a631f85a894fb00b417d4a7b885a119453cc41309dd16e631f85b88c07184c30145cb8c7e172a2f7c5ef03f929de27182fb0bd618e253ac0d50f4529ce2d286388c4701342278320817702ec05b802285f70bac17d43fd87d60ff212bc2570c461b6412987a08c4709a431142578e1a206c12b87aa8f3f03fc5384701827a02bc0c145b18bc616c224dc44508d1126624d8499083918f631f863c8da71c043cf86d704aa1b4a3cfc26d04b61e7a380c26f04b209ac38047e3888a11923d1c2eb005a03b452d82fa8e0f1e8c38347618fc61dac3b082a10ea129c627d8311076929a627d83b4903f0bd423f841c8fc729a43f682a30fc50a5e16e82968b8317542e047a3903e09a412987a2903f1ed412b881e8e0f1c1c37182510e2d29be00c806894db083c01181c702760a62535c043036507f60d081fc94d30ab415c8828948f148c14b47038b12291a311c70304a21c322cec6230c22167214cc2dd0531299e23f8089039d29960ce80390355129e25384a30839298e1d383bc923b163420048ff923a044c08788fe923b2474086890294c303fc1d94a5f82e605ec08e45eb8c2217aa2d2c6110b49297625e84bb0af1296e2f685a78baa169a500c44f1401296605a836e94af15fc28b848307ae14f425a864b0c9a18aa52ac58105c9294e26280d501da07f4513c5c50b45283e08780ec80f301e40e245c58c8a1712506c0b501a104960928a0d0856289a092c4270852283a090c12102ea0492528c0e30721281e11a8a00927b281c1b1893c945f020419e45ad826a04c419e4107820e008c09781828a3b19342d640a58a3e147420e40a18142003c05241b1834606c2500c1a3145d0d361a68a0d11f228021a6ca51069a0d2c4a14a51942e0d8c49c452588f60cfc19d801f0a4a1072527c42d08c924be09583c291f30d441a5892e8aab02fc2aa48f581020d021c6c525071a0f3a468c8f511f20d8c468435f86be28341b0894286bf0d7c1b2892e941324fc5108363141129360cb811c9497146c096827e94930b742948a47893215e2522c3ed07f9059e26c80e3041505960b2817302cd290e10c80d501dd290621e803d061507d606081f4947f05740514a3d8196026a51dc53709c9165e2cb863709c928e627f8109049128de06b80ee946b13fc08483b28c8300cc180407181ee13cc08b850f0b56184c320406f80e2003403745b785ea16da31dc445047601240d945b788fe022419f4007800e00142db45ef8b8a191431a455589520dba2a9c5530ace15522dbc4c503f9000e0ea80028b37166c2db45918b2217ba001c007000611cc0e2461f81fe060a2fec5970bf90c2621c83088b27164c30f45bb8c7616ea083c103020e008a519c1050202008a518c0fb01f2008a517c04d036528b62e686550c910b9e16b82e6945704c409a83408adb15b42b38133052d) (ReplayFast.packedGroup 6 0x9325abc9b912a608644c44b5582e60f3a523c201148d0eae27983aa87a30f841e84a8d88ea2a345574b5389ea096c2874b5185fa13b62768432969f037c0c14b4d8212092a5a5c1750769183630685d88b6304ac2d88aae82a30a0c115414f829e05a40a84b4982ba0b525a3c26f0e29012602481b2951706345454b458c8e09325a1c9a906ae24525a0c13f05352cfe02681b09677012459d4b2f8ae215ac5974b3d801e005c036461989ea03d430c4041808601041264b3b847606ca1b4c35106d129fe1db8a7e967301f40a980a2966f0a240e74b3589061f72599c4830fdd2cc60ae80a0965f0fac2a74b2d81ba0e42595c4f50a1d2ca626f826113a11f9659482b7053e1f92594c7df05561fba593c35506ba243a592c9a706c62442591c07f013d2c863c984890f992c7e022831c83ff131406a81fe963b1edc1628734960f03545834b1b802e07321e1c58107852bfe1778afe88b7088422d465b84e2196a31fc2190c7d17be10c85ee892b02b424a41c583ae071255ec2b1157919660c4865880f3067c03c46fd80661bf20e2c07508e6071258cc42b05f52c5e1e28340952b13fc54a4af3887e11042bc4445888a2bca568c42f15a12c56217864096270f8c3544b11888e0c72587c04703052c36269820c961702d40c14115831a0452584c4850afe12d2327c07f039d145e0cb870110322afa1e1c3d70a2e2abc55c864f02d20f0a54cc18915312c1e26281fc899b13341c84b05899e13ba581c22904ed17be06a84c50bde17f257bc23504e511be2e281a10b6a07fc2378af68b6708d410580190b652c060188a6e8f4700b417d85e50b8a03540fe82330f452b760cf842115b916ae08a85ab05c92bfe06c84c70b912bf626184e294df010c0364a51802229ba51bc4c314a228da038c26f00e1165e2cb85e895f710641c840ab899e0832054c0a90156163a57cca8d0a752a8e0768a5194e6139231cc63905d128262c382e28c7328242ee46218c4a18822f5c2f714a1061e022831a82db0f741bc808f030e15fc15e816d1545001e21586350c7217142f5800705f52a462c08517152129b60268a6c948f0b245234af784f2073a57ac4450b652bce0f181b08bff10640e745c78bfe171a578c573097d2bbe28183b895db11fc1a045b3846a06ca2cdc59b0b652bae11a820a95d30624551438581b2131c1c24ae7854a1f4a572c5e10c8517260ff85c90b652b8e2c2850d0c86178417448938b0a0ba2445c59b0bd92216442889306aa222a51dc017013d1676008801d0145116e2618a3a80b301642ce845a95c310e422d4adf883213ba56ec4730b692b5e00683008d2b29cc31b45fd8846086456b4383870617c62fe85f08d271a4c12a869495af131456b430588720c1256dc3c511e92b66022831e95af140c2714ad585ba0b7c569c0e309b2083a568c329159f00c4180475b8eae1d54152875a959b140c2024181898e03641c14179830205e408e43a9876e0ea2565c2d90a32185a269c4d709a514f628c853c9593023c0c3814c958f10c43204ac581fe0472561c13f0a560f3a560c0af0162008a097c131025e2afe030805b004523e647c82e8957b04a428c827e875303dc27983a892b728cc01182030491240e478810f12b508ce12d80f509ea08ca383c1490296240a070c4570e0d037607080dd03052aee37884830dd91cbe243872e9573160428b83d7152104ce16e81330305249e0e684a1124d2ade25480bf06e12ad61408a9b8b9e1762543c51b150d11b630b8a9a88d711ac203846c813700bc04d4ab3870e0eca558c47d039d2abe28b853c952b04241da43cd85ee0bd41e648198272060a40ac5670ad60f440be836e8b6316c40a646118a2e184429f853c901b0e1c51a4759801616fa354c19515291016354881708091aa61f684058d522a941f583d50eb220340c48819057a1604202808d102a2a8a493c47f06dd10163ac880d057a10123edc19b1239101620287db09122aa2354c6a9124e2aae2c583f8924f0fac354c6a9101a1d642028819057a2aac04783dd0142249a556c58d07f12aae3ac880d031219642ef85af057a0f54047814d102b04ac1ef88149553024c4954aa783360ff2552c19b07f529160ca858d14890f0e2ea83c295470b9c0a68aa18b5e177a4aec14712b9041e04c8106953f04bc0988022953b03d408b4a9b8c5212d2544c58105762a2224ac335092a0da2269c4d30af10ff62c583fc953304a4151814c8cb30af432c4a978ae607b254ac58d07fd2a4e2c08a9185ce2a3e29e8a8d8c4e1762544c18f01222a221f7c58b07dd05b60b68a8895170b942d5811687a714ac1e94a8985ce23e406146518c6612d22d8c5b10ca104b6096851b05012a1e09683c2941f283c08e4a8582ee05fc08e4a83861e1072540c49f097d29fe07b81168cb316041734405880a163432c4a77826a0f42536c44f063d205e0ca83fa8f3b04ac1ed8517078519ce1ea83fa880b1e7440b86590af6162c2028671832a0fb41fd453f8baa193a202c80d1032120c14e86730ce21d641ee8a550bb21774313862f0a7e14f42ad85150a26101425845578322058225cc30d06e215cc1da44b38972155c2594a558312294e2c382e69487066c20048f98b42177a1f7c3ef11f1283e07e8272941318bc25b46fd8102028a32cc6590df9)) (q (ReplayFast.packedGroup 6 0x21e61f9816f0ab220d442e87730d620af40478ae890eb21d442c45fb82ee10042c683f707e617ec42780b510eb0de435845fb87e621621e9c13f07a50f462c583e1170a0f421c0c381114117e605a83708bef0d5c43d43b9888213dc20e437b83c6183a183c305112a0d5443a837b060e0d64444437b87ea227c44e850311060ee2183c875112a12bc18283f7068e21f445988ab10fe0c1c2fd85f90bee18d41bd845b06ba030444c887902ba00cc040809c90fb0c1443e86050bf20c1c4474875912a0d54443889506b20c14448887510f9224644a8355113e0d641c988ba911322ec45a887d1107230418348758c0a17e4183888f072622421f3c2bd15250dfe1bf840910ea22541a38883111223d41f383470dfa2222453c15d0df9220e1ac889091030114192806c90eb22541ae887486ff0dfc443487d87ea2bba439c35911491c0e040809e86ff0dfc1a9838186aa22fa1bfc357060a107c1bf8381005a0d54440437f87aa10241aa834506fd0e0617d8703060d0dfe45f887b115a2b6c45b430789860fcc1fa837e860b0c145cd88a6860b220c1828ad110e60c1c43e88af07010c1e5688873085e0fdc1fa8641117a0c8c08788a9077600ec3028591060d0c1618288731106231c1c0c8b9117a0fd408783bb070223062fc8604915f0d6c1c988c0860b231444188af159e0c1445c88c787262e72457c0310812231c1ae8359068e21f446088af010223d41f38a3c860b0c9445483050be20e021b7c07b01020dba182c3f707ea0c121c0c3f307ea035c1c04b9f8b1a19325cec8c106b2231a5cdc355118d07f626381fc80e3062c02b807095db02245764b4d809a2d325ccc19907f5004e009801f013d2d36227831c95630a2c5584b45882210242344b3f87ba0f5c3bf44d189aa13442bc4a2d945a0a02265c4cb099215e2291c52305352b9e47a852908fe0a6250fc2bb05cd23e627983b70a1d192e1f583f88abf0c34325817f06e103160c7805711f203121d5c0f7076e0eaa25bc55f096d281600f834093a711a425f497d889615e2266c1a303d90c6e1d184cd0739011e023831a923f063c173491b85ee0e72078c48f01e124660e781ec8fa31f4457387dc904311ec19d43f187e2154a328c5710ace12fa052c45f08c20292171c109152a28d43078b4481e3161c32882e281d7065c08f400581e20014075481b854a1e1222dc42708b50e2627b838887a314841e843e98a420fa23d0c4ff1699183e2278b3e8b9306842e4425184a2245a12cc4a9093a07ca128c7a104a20964135881a84a320841288838869b0d741a3891886930d341a483550c1d245e48f891b06aa0d7448b491b92360d8c4e9401180220064036497b9212268a496ca1f136d183e307835d1259243648781d712f92426484890c927711dc19d434992760d241ab8a04927724dc1a2893a921307640ea8908921b25ec4864b6b96d628d25cbc013003601b2588c0451621283608c8182800f10ac00344e5808606c21e5c17b079d06ae1e58140807b00f40d54007800e13924c0c981137927564ea89988edf1dbc1ba87748f7f066c50647a18f561efc12a87a0972b1eac3df826d0db125d64ba8b4a972708941264b9186ba23325c7c78b0d9e09b43ca4a53816627760cd80d093ab287c1ae890a923f247c4ee835713a925de4cc88eb036a25da4bdc1d703b225ea4dfc9bf119526064c081d71225287e48881d712fd26fe0eb88dc92df25bc475499794a625d63198a1e8fc31f843f548db91b609d24b7c977037226fa474c22f11b708d41164449889223a446d81b711bd112622481bb036a25d2224c96f0372265a0d8c44903612e3622481eb03612e2e47089a1037225c25c4c99111ca06d44b94b7b894223d45bd4983903a23924b6c983037225b240ec9b5037225ca382c2550e091156016845484b7096c40e49d7923e0d244eb4b87831a09b45a54b778ad6290a3f0c7e10e9e0a843af4b71831a06243624b4b8b0e0ba250fc5870969286e2c384b092b3043c4ac49df8b0e12c43198a528fc30ae415187e093b705d40bf80d08aef038c1d04479831a062436541d18aee11e40e88b770106060a49cc3351271039e1db80e685570aa4155876c93b3276c28189de8d5f276450f85051435153e1f0854e8d5b2a845c046ab84022dc414b469796961002349c6970d2609b412d86aa8d2f1abc34b82530d592e160b983fe969f0af42d840db81b62d3a5c1c58705c92dde0428b76970316141724b7f888e0c825bec4cf04152dee05a836c96f320dc42f826d0e392dde23c81d08633111c18c48278162041402742b190961da41588826853f0a7c15a82b70ec5039e07b80e696db133c5b64b29856e2ca25bac07d00f6060a5b9c08503052dc60bd824887370bdc178839a96df003400b80a296db2d841d04b6b82122d841264b6982fa0a6a301c6030bbd285e1ba8335142d125624a85f50bbd1d0e12f84048e831d0c3a082a30fa11d0e15a829f0e852d9e5b3824c87130e241d94aff83422bfa5b3c17b05352cbe2758b2e96cb068c0d3824696c710fc23245ab8e9e0af440242c385861d12073c18d01ce0ad42d54b61834e0bdc26c841c96bf05540514b2b84aa2caa5aec38914692d6e0cc891c951703dc5454a7794ee09b413086e694ef1ba413387d287d30fa453b4b598212) (ReplayFast.packedGroup 6 0xf3404683d50d0e1a2c179848306e604d21e6c3f3079902761f6809c879b0f7c34043738312161c5a74367857a136a17bc56908010bd60bd811e85e70fb433442f185e20bd41a441f795362af20f7c3a10a9a0e720cac18d04d22d2a09ac1950cfe2a9c09a81f70cbe065433f82f70cee0ddc1e8419583de199c1f681ef0cce0f8c33c83d7032a0bcc17a83ff0d5215ac33e836b0906285433b8a2106ce28620f7c14303dd0bde17982f5079904d609a81ef80420bc400a82f501460d2209ac6bd03de19ac1f4867f0cfa0dcc33b82f505ee04d41e98679090a0bd450b41358cd619fc33e857f091e19d415783751612295c31586790c4e04d41ea853c87d31af417a83e90cf219ac1b9867703de19f42438a168e5b08f40d9453d890a14f2391c2f112351af601082f1002a0bd404f834887a3197c010801505ea0fbc1e88667013a19e4047893887c70f8c09a46bb81fe0ec21f9c2f105e60fcc195437389520bcc17a80bf06e5058e0bd817502c50f3624e836a826b04d41e6415182a208ba35ccb290f111ade137826b0e311ad65938b24842f1ad44ab821712991ad610a822113191ac610082768d5b112c27f8ad88d3b0a9429e426784ce1e62347c4ff16d50ac6158868f0ebe0af4418468f8546206a2fdc40915bd17de19e8348899b0e2c1d0433f899a25242668941099a0d5449a431185e60c445ae841c815f02d4057833e8b6328040f64599893a2dfa2b1c0fd009115863c686a500ae1baa23fc4ff16b10736044847f0399005e00b833c87930f24410455f854629522aec3db0b610aae1298a9c853f1d6c14f82ab0eb9156616e82d28a6b104c20584688a3b024c574450f87462c5c1d0450b81022ddc52c44b78b06176c2ee863d0c5e12dc28744fb85b603d42cc44db8b0204ac1ed8ae886b713e4125824d040a09da1acc2a314aa04a455a41dd812612240ee408381062dca0fec35b06b224da06cc0d903f91336266835706c6288a266ca1306ba282a0b7c35502dd12e61ab8363136d118e49e835d06aa24c220bc26b168d1056396826910911036134873087ef1044204846487e71054206846487cf105c207846487370694266438185c2163424f857886a7080c1224337885e110c1918468860b2a7c0af4199921a26a20b7c2f906be0d5c1a9894682d704d40ca83e302c504f60b7813d02d606641fd8173072e0e6a0ccc3df02d705bc09e839902d504f61c08199066e28bc09e416b87ee06641f9883d02de136c2ae816b0ab22e6440b83f90e461dec2c6858b10d621a4182886c879f0f8c40b438187be0e021cdc3cf0ace0fe209ec39b0bee229209cc13d02710e6e1ae835510ed0c1613682bd07362be45c0419983320c142b3816f07be0fec0b983e7079d066623183050b160662231c3050b1a0fcc231838d10b10e6e0b784db0ac205ac2ac84af0735118e182858b07e60e3442e848311290f9e1cb8380860b0fe418283df0c960662182c30501820fe41ea840114ce05d40bb84b907be192c43c430587f205bc1f9839507be0c14521830d0d6104fe09f852b052d0e6e1748ae50a150e061c0835310e50c56252831506e10cde23188ad068a22920b7c16f07ce0cdc0b785690735118e1a3835511350e6e1ef8ab302ea0fea1c6c56b0ad2157a1bfc19b07be0fea19bc16f07ee0fd419b83df07f20fec2c6819b10ce0de435a433788c605bc1bf83df0c960e6c1fc881707f620542c6817302ee066c19b838d06e20fd427d837910aa1a3c54144fb87ea1af435d869d09060f7445f446382de15ac1f3c3df07f10c1e1e283a2827304e4011430587620ebc0bf857306e105be325816f03330fd41f9887107ce210c3388b3f0a3905be32583050aba0fdc1f9816b0ab205bc1d98a6102ea0fec20083d50b1a0fb40cc883d0ef61c8c435886d10d209b415e848305cb2a3c172419982de0c141d98175080216341d7830706fe0fcc186831510ea118c46181990c822b3c3df4199860e0d54451416f860a15a42008175076206641fc83d514ce290c27d85730c960dfc1f9816f061a274c43a416f87ee0fcc0b7816b0ab220f43bd86b70e4621ac436826d057a2b2455082e4876b281420e430587e60fd41da83050c9621c2182c3f507e60ed44218307060a158c0b583e70b1a21bc338877f057a17ec29a89de8bf70fd41da83f307ce210c28ec3f507e619c43bf82bd0b1a21bc2ae816b09062a4a1f3c3f507e6210c1fc8a4314ce0f5435c877f057a0f9c28e85d90cb10f9e0b78ac8876b17ec1bf879f076a0c341fb83f307ce21b4325c58b0c950f9e1fb85fb06fe1e7c1da830d07e619c43bd883d057a0f9c0cd86b702de156404783dd15d10f9e1fb830d07e619c43bd883d0aba05ac1fd891d07fa0f54434886d09060f9a1dac3b507f624741c9846506550ed633883f707e605bc0b5817502ee066c0cc83b50ad215cc1fc864b06e20f54436883d10d61c8c3bd86b7057a09b43568ac88f3f214c200856b123a0fdc1f983fd10ca29c4188879f02fe04241b88823107a21b4391886904a609d4241889690cb104c20883f707e60fd44328391061e00741a0836a90a70fdc1f983f502ea05dc5388865061e12941b845fb8bf60c1c1bf83f707e60fd443d856b0b1a162c429884f10b221741b88483062a118c461487b87f2290c533864b07aa))) (q (q (ReplayFast.packedGroup 6 0x32c48b48c78c1e0cba459c8b30fda09a437748b384d609bc37448b18cea22c2454c197019201844598a0c8feb1fec3f3874706ce1fd2081c10308fd118e23189bc8e3f22a4386826b0e3d00e62118038903713e4358475782f6022c3354755855a1d5a190c26d05761b92148c36f0641037e14880df041d1bde15082b90ea9099616f866b0046060c06f824c84bb04e440d409d813a1bdc12e82650e2d1bde37b8404910300c444046f784de09ac37b420384062052462c6bf0dca1b5c1b386de9187032c09048c1823a012c07f8320917f15a457848bd81ba0e8245dc411064122e616982d504020a6a358c24b0d62093226ac34706aa27820dcc66b09aa09d201cc1b9007122de1138b04916b22d40e9c97b122a074c4c248b59606088c4aa89c10bde262a451ca6f114522ce02d812f1163208416946b58d6a26a448a8357136d0d0e0438139068522be13782690ed522b601980a2915703f452648a984de09a441c48a585aa0b4c111852a91472cf4335887a91431d8c4bd489589aa047a3bfc77f12551d8e44a87630eba0abc3b64639832e18e244fc4c513711a1e16f84ff0d0e11f42bc434d93220d344eb489d921607644c7489b810a008a368c47f169a2a52130c6d10dae09843714899937606ec473429f912a0a7a44bc10909fe080412643c7878e0e823b1c2a105761d8a44ac2b9058a0ab4415487585660afc160876c89fb21d427e4891810a2cda447c4190c9d220e16a888305a5149e0c2855c82230a6c2938110911b080416943c1890a0f02444c44314d1221e16e85790a532924294488384460a6a083c097020d14ae2958b4090ff2dd4051472f8a8a1cba43ec09910c921ee125824d044609da436c01302a6026443648798476066c0c14877847a15e2004c167001114a6293841c822314a420e410d821a236408888fa90eb23fc464811111a51cbe2a5857889fb23fc46643b589121cba18ec3b5063913e627e84f9083921ce019809e90e311ec2bc486f8a0215e2436c2e109aa14fa435c2c50e3115462a8886b13fe141c4fa486b8a0a14244fc455193a2273428189ca88df16dc1a4407380e611ba052c0a50aa11cb6226872c821b044c086896890d323b44ac89ca90cf01f45af4865836619d4335818280b3219402c876490cb0aec15c8778904b20944a9473d91b609da21dcb1d05720aec39e435b86b609d202cc2c5107500e601c843b00b1087e10f89a490a719d40c14849819a031c0c1484382fa05fc0724825843e26e2129c83f04a62092418c46904ee09d42208b9289a7134c105416182c20b4a1c1c3a701ae130c1c1868e904726cc0a38910904304ec09b80229037021c1a04815820203923cfc66f01a1048e0bb81228f330b7c07e81828a7f065c059818289ef13dc4a843c1825615fc16283db155e14fc1e045ad817607b2250c17d0b5a28ac25083708eff0d5c4f244d981c61364575475f885629f23adc219160d178e2f18a5b1631195e05f86568e471bfc3fb84830ff51bfe243848910c1112e2b9844b14b20c7237dc6fb0226043c4a746fb91be044446b46bd89a22cb2271c555124d117621184e30c421172354c32d0886119234ec40b08c917c621585f08d231f8c12645f1843229d2131c443064106061d3868f0be2060212fc25f04c60974386425f8db2097c3d5468f874e2902346c00d14750f861f0892e873709ac22b839a81e30dd4078468b82362832343c68f0207183c54a40098012040c1d84557876e2a2a17ac19105ea155a340c48312e919fe0bb84008cfb135408e467b80962c3a33cc67502c11536247854c89ef269410c898682bf06440bd815f012e026426a40ed8b02122415d8a8c80130ebc54a84f704150006000800901d919de2bf8483155d111e1ef83ff02ea2aca1dac44712f9005600a83b4877300541dc4139802a04e2182c0150609041e00a81068ceb005454f40a5802a029228bc0150a2d19ce00a8abe825f0054097466f802a2b02336c01512b5129e00a84a68933005424c4645802a1912335c0151465135600a8a3080470054011441d802a10721e3c4d5078e0e42334c65907b60d9c54885df0baa0d443ce4667959e0e8a332c96d11b9198e1ed8a908ca7276c329465f8816197a2a7c18f05d11486290854e81cf1614073435382020d4a09ec13d1161198609e888c8177005400980ba8c330b6c30c465f88262db22fccb7b0bf1039e13680e68cbb1614595463993b60472315c487136d0dce28c85810d3a0dcc549461583122a4a2a6c487132d14f60ea897e8a47148c166451d8b1212fa109c9891322084c4a9439b943618cc5044379831a09a41e940138a2a068c0d2853d0736147400981a50ce2192c30a854d06f224b44a1865d011e19921bcc37506f2198230ac6630d1a19ec3368691014e0ddc544454d890e120c337439b81662ddc1cd453d893e07b40bb891c818b09a4062451d817e12a41cd451583e61f6c0f845138a322a4a286c57f090a14ea26dc19b0ce5128e25181ec87e7078c0f943e98df6121437f43e3806201aa1ecc92312ba27ba1e9c5870c710f4628a85130c29095627a82550a190f3609583d9057214721b9c16914590bce0c68b4a85e3162c4974135937e23aa04ec26304de1012010c45711f1005639182f1026a1f6c0108015013904d61f983eb05e2) (ReplayFast.packedGroup 6 0x1aac243876313ee27f447981bb0225100e21d840300b21bfc4e7440388060cba21dc43b0356273a1f4c67107d11bc606d820a87d306d428a80b303361f6c23580d1148615ac377832d07d2110c04e8465085a08ba377c0330a1e028c1c4c07f07110fa60da87db08d6290c2c5832d088611944c9842d0fb608bc4cc86fb131e21d41f441b5836a1ab652281f8836b06d41f584fc8227142408986e28d330e0428a44fd955a07e20dac1b503f216341fc83df0142139c27e88c4836b02840da847b03a50d06405844c81ff03fc54a8a69036506d60da83408ca3072c0f64623956e14522fbcaf30839143e21787e289cf024c0488698817f12a405f44e19132264a05fc0bf03d9137e30989d4895f0e5c117447b83c61452231c4f9048d111622281e3163506d64bb88df03b2232c0da8906889b14540fc80b303d9100e22488db13320dec0ea897887671aa423543898a2a07e406381ec868322744cc432b81b6083a18ac07f01450c1e273840309c10b964128622821b043448142e18dce1bbc3e88a7b0de2137c4cd426581661452024ca3514020ebc1d8844d0091083615a898e83e7036c10641ab890e2c820c3c7410fb1050618383a080e316140384041808204fe1708514808301040378b97167a00443ed80cb0192033c0f9846b04ea09dc118813f09fe042454a83b303060e24440826505ca155418a84ed103e10740f6847b04c2281c0a08b030746152c231806f0fb611ac0658723067e22d4252414191d20a541ca8817035504fe13a8041027e2c0c03780cb00222cf4287806f019e004459e8b970062008c01f85f7065504fe13b8275008201bc3ed81f301922cf40a0826515b2061c53681ed082228e4100813f0681050603787db03e6033c0658011167a2e5c2578031004629bc335803f0fce2a9452183df0ad21ac40a044af956e12bc55245f788122b3a195ca6f00de1f6c0f980c9172e228c4488a9685cb0994356806f0fb607cc0648b3d163e2d3420886b11231099612c8b1083fb20e422b883683e30af4172404183fa0cac3ed827504ee0894020826506561f6c0f88ab70caa00bc27bcaad095f0f7c2fb4417937a1d0c489402f8fb600ba020cad1006222fc0208068865707f413281f90656105c1cc8aa4882f07cc065886c865707e406481f306562ddc0f6432b84ca07f40fc81f304ea06b45278aa507320caa1afc9f713ea12bc4f641fd84ca105c54a827482df0d7c0b781fc882f105c01784f70652105c52886550a1d128e10088870ade13e40e48b69094513de20b84f703e107f60fe8a1106ba24ca27bc4f70703194445f838089ef07e420bc2770ce209d427b82230192018c02e80cf0fb607cc5538013082e0b4c45881c70372060a27bc4f704ed1d0e0ec899e8e5f26dc48881d91339191644f898889ef033c06484f700c6017400982750ff208b20e9c90903a513de13b82750fb607cc06780c9080215ac47481ec882f004c16988b10536060c2b8823b03d90c3e3a181f8802b098400a830f08ed0e7611b82850305099e06d8644842f085c27b4265808a09d43f781f303f203240678063148615a42b588810026032c1338265113607b2133c04504ea1fbc0f981f90192033c0318671154a290c2b485670ad6162c3978881064e004c065827700a208d41f98879052a04e45a8839d1142105c19f8267095e2d0a1cec30d073a0c42397c0130e5e0b4c4418183038e19aa397c72f1161226e044834890e32bb42aa481194720d22405c25916fd1fe611b80db1136060a3f9c7db0e851fbe2c687db064e1d0e54081f082b715f42ae415782b6055c0c1450f878a0d22017c02f0caa027a0acc1a70ce9054e0ac8153030512e62038a78894b1e343fc84570fed11de130833a878b0e841d1850f078a2bea1c2c4050f36115c4084267934e12e4488426188ee21c212fc7ef04be0e144054187830e2b642528a58813b0274130826704da1d0a133c2670f6907461b6836b156e05dc0bf81d08dd71fcc37583b70ff1073647d81cc91ff0e4c1d847e787da059215bc2b70fcd22ce4f7893f028a258a436cab708dd1f864a2814512cd105e3f088b2882b1054370886d0f65105620b8414881b103442648fb956e16da446c22f111a08aa476c571165e220a459c7eb10061bb41eb87fe8d3b104c34e486d84da1f2a38fc71f17290f5e2c283d68aaf0e8c1d083df072115361ba854c87af09b42ab40ed87ae03b23a0c48716691bde37b8740856b21d415a46f785661bda33bc09710d9178e01685e28cbf0f5c33b42558b0a09520afc01302bd077616281dc8a7f106432f44d785c214fa1f0c58b07c1037e26b80de81c3160c0704373854a0dca171c4ff05c519b65b2866c904b15543074655801e195237cc8b3171d171e4128990870b09a437c40d9870a171c06c48eb84d609a439247ef84be1e6a240c4d107650e76475848085cb06242c082e486370e7406e831a878f0f1c1d147d194ee1bbc3a187ec85871f943e842b5856a0b0c3f748eb810e0cf2473c0970132008a3fdc6e90de20af436042b78ff60af43a342b5856e0ad43a948df91c206d44b848dd9392271c1aa89ce86c727c4491836313c5236e4c789a103762382433c03310cd23661aa835d1241235e09b86728a47148c16a48d3921626441ae8998919b1e6404386729193)) (q (ReplayFast.packedGroup 6 0x102c2b1820f050a0a62133c217052e087a103c20704ce065c06f811d14be0bf41a088ed0fb61904203856308990d0606f863885fb065c0d28639006601fc33e426781be0bf417f8267063b065c08e87db07ce1f8c5b189db071219f2133c197023a03ec5428a5f0f322b1413383138fb60cbc500834084cf0bfc0cb8a85034a19f403f80d0840f065c50780df863a019c08c8311040e09c41168acf0816018402d81970192145409f84d701be099a103c19707fa0c443ed806715a20d0c18e801300c2016c0cb8273019603243cc8449040e2b3c204840b04ba07cc10b838506250c760338b990726018402d8119032e120453086bb0ad215bc2ba831d16162b3c204840f04ba112a240c48104e2019c5cc84990a962cbc2a28acf080e102c09f886e8933004c2ac88a88903065c139801309020ff41684481832e0324224879888ff2b541c7438b91620b8e26b8514857f019c0308197071619bc339861f057e04ec32382e30aaa1b421c7c1a70bd6065c1c787010ce508564c482151339112609d88d6862727a44fe835112510c461cc8b98850b15c42264015802a2d6c13b41cb91820cb2088c481133900d625e8260802b2d6c338801504460a1413a82df00820cb4230845f0026028401a844909fe040c1898311099a18c401182d31162072c0884449802a088c142846108be004c224814115da192c48e82d302e60442224c22300820cb413a846108be004c17284490c96163423f82d2802b0a1413a804108c2117c1d088e9045a14fc2bb823916c20b7c009846109320cb422f80a1006a155c4068313123a008c2c6817302ee02dc00a868701150a161428330890314f44db433d85be11dc19e833b047a02da23fc515110e08f4251447d91b21dfa232c35511a907564b7866503aa2e2a004ca950011082610484d2889315cc23f824d020a166221dc3a107ca14fc2bb839088071c1438743b187020ec4202426384c60cb20dbc1b7136906ee4c888e5037626d212dc1ed108616b2129c25b04a50ace15987e487f7160450f40b7816e19421f4c1a310c90c862168830858309ac19042bf832e233212dc26d04b50a9e15f86f7054e1d72159c2b3054e0b0441541b1836222ca1f1c0b304910f661f28390877321c405f421f8dee201c3aa87d2843b0ee410e821f12a1087610e821b12ad0ee64c7899b0442253a1d8c991137208744ce430794e60c1a1c0c6af13b2141c2848a2486db1aa41984285850a09d2098c13101150dae02183e2817b155430780bc836306c41ec434385be09ca0bec17d06e20d0a16ec239050e15e2104c2dd041106c60a4814b120102f61b6836b017a06c21a5c83710c20af43ba4215842a254a170c4b705e50ade30183aa856b13e4348429185222d2a14fc20b01f20472148c63309650a2e55b8a01017d0a161388040850726744dc822112a501c6475883f04de01c20bfc28302fe1b0a141c2b910d50836142824480b3016415b4205840a118a103c29f058505fe15d86cc8227278c4f3834b13e104362b5836e816705fc3ab40a3911210741dc848080e323ac38740498226028c3c6812100e2043427084490166028c08986eb00920e4c55240b38a2a01c420140a38226004c09f810d00e21a6428a81f9065e294c5538aa50166066c52180330732219c2b581830cf6061c226844900fe1e2c3ca87970146057411786b8830f28040d68109052219aa086c10d030e07e428a811303360ff45298aa5011a0f7c1f687f4830f01c4198410d80e21a62052c79309061e5a038c071022611ac3ed858d16b6158453386f911e223bc0508b9080e3043428a842f00e207e45b18a530ce21bba038c10d00260c8c2c684bb08be24745568a6702ea061c038864b085e0b54169888d0456221c10388ff0a0101c60c3858d002602940868aad030e08bc3ed858d14ce24740ba811302420c8c22986f9072608341d886e7080a1e243e986a300e21f5a0c3c10d02670e64556410d8226048437c89170226004c09086f9065a110c28a813f07d2048c0fc84651326066c5218aa7154a02cc216856b026607b4026810d012e21f2086c22f11ba1fec15a8187021904ce089801302420fa40fc85670886119421685150166066c37c89930d3a0fdc09f807f0c9e0a0c04c81550ada04cc335867b04cd0a0e08986f9045e0b840868869056a061a091c7db0b1a299c050411387f6044c0918b5b13ba07e20e4c47d0a59044e1fd851502260e040e441138a2a0fec08981c994a607e2089c1c907f6044c38f89d4822707245a2858d080205d428a801307f6044c0f1828b0c2621ec12284f9050610bc408428b8392163453383fb027e044c32582d305162bcc234842f122d0726325845f08c21634200817314ce12ec00983fb02260b4c443856f087611842c684bb0a2a004c22f8a6702260b4c44382d5039210742648150887722e426f43fb8242044c1f483fb0a2a0e040fc8aa70e3e1bfc4cc43fb8a2a0fec201c38103f10fee28a8a43018e2a9c5528331065e15ac5a4815d00660e64051807f111a16c21f4c3fb08d61f6c1f443fb8a2a0fa43ed8a43018e2a9c552856b1692057416986ef065a110c232842d111a05442d843e9966213f2089c121022506d65298514822706d40cd83fb07da06d40cd84010ace15a455383e90fb6100c04e8613082a) (ReplayFast.packedGroup 6 0x3c05b81a50f9e09043d4400f801e1452120c05b0dc61ed40c6824f0c261e843e283f50fb610542bf809d0422146415282e70bae176431386f9090a14340cb81c713be122c247844d04821f0a0e3c57f08ba123421b8aca832f13140cb86710e750696031824f00b6184c04e835300ba004c01180b7034a1edc127805b0c261e843d784f307ea02743ed84150a2a1be42428247001e1e941578204801f003c0e382010ae615c45b342478fb6122c247844d0f5a09060448a58840b14642c18acb0c52192425885050a7506963ed805b082a160c031824f0c2602741a9805d0026008c05b87a104da1b9436e84f30a2a1be41608485034a113400781c10daa0dcc28c83d506b2205c35f41a58f421b741fa82d70ae6122c12381fb04021b5428c8acb0c36175c2e783fb02d209fa05bc05b013a1f6c59780b7034a113205bc05b013a184c12780b70832102c10240b780b6027459787db089a145402d809d165e018c127861306a6017401181d5016e09045a884628483016c0658063049e184c04e835300ba008c0448b2f14b2033c0e5808303aa09042378b511102114411bc41d094e02da10fc47d06c5087602d87db082a0dd403887c2842f016c35642098ad208e4104415b907620d40ad8764801f007400781c70b59083e0a280208417016c11a8274840f052400241f788860c8c233406d83aa07e2035c06b00b601b20fac5470a82132c2fb411f8816101c2d9411782ca047c01040f7802612f421783230886134420e8261075a2b5c18f40c583ee081a00ac7db0029030e02d81f880430084360805b03f200845ad86c0814f06341db84f304da2b8a010c0210d361ccc02b874504d20634053874b01ee030c08b85a90bb60ba42c0864b0ea5030e053874b076e1d42010c745014e1d2c3ed874f0b0e1ccc13482f30bb618f40108750814f1d44061874f0b1a029a061c0c30e89029e521869b0e8e1d142c281f5040e1d240538377018a1cca061c1f50e8e081c0618748840f0c341c6867f06e1030e136818d091e081c0618753154e1a6a103c48f06ea1a020ffc26d05c107d60fa856b0da5030e053818b06ea030a0fac1ff0e9e1d4436081f50e9215ac2458a430d360ddc0c580a70e8a030e1368b8712ea177c2d085f506d2030a0ffc7510d8207d43a487db093e1a6c39f864b155a1d4c1ef874506ee15f43a6826d092a153a0fac56b03ea290c34d41f5893a12a40fa41f7861a15ac2b9869683e718d42fe41ef84c60cc20eac0cb15a21ad20e5c2df0c2506ae02d8040832f07dc32c417d89d614820afc3df070e111c1ff856f16a9054610c81fe82830f6c54940f9891203e2052c1ab014904be2418730823f047c38387e0823f257c492814713e504763bb883910b60d9c43140fd906e1dd442c836710c103e6243884a80c308dc030818281e3016c3ed83b481d71ddc3b883b70d8903962d587ea815f02c405a88bb015d037e37b80e503aa087a01cc027007102160a08aec80fb07ac43b4061810a0a342ff81f280b70184065805a80c301840af863880c3016c065806080cf0dd442540619156016c065804900b6031c0cb80df00c204fc19887db065a110c52788bd158a072c28a82590aaa0dbc1e2406181be065c56280610fb609cc0a8872300b2268a030c05b0196012402d80c700b6032c02d806100fe01f400e80df032e2b14442806704520e8c1e3811f0741019e02d806100fa037c0cb807f01fa148a030c24f053a016c06f8197158a221408e8a5f01f209cc11483a307420f1c08f83c500c2065c3ed83f309c6019c198832d0886072a033c7db08d61c8c4b787ab0f7a03c43dc40618592223c0f783d9025d016e31c806700c2016c06f819701921e64128406180b605ec075405b8c72019c3ed846b02fa081c0cb863907fa09c42fd801300c2016c06f80c90f3209741a4420782fa09c416f820700261f6c31c80670232037c1d082bf071e085c1c2833e82fb04fc1398639040e082c274822501be065c276801300ce018402d81190192145428b81831732100425383950ad229841078a6b14da10440be8348841f096c1dc846e840f065c31c83fd00c2016c08c82068417004c030811901be065c11683a10a7e15dc107847f15aa19bc224861e840f004c1c541d58fbe0aa43a2417994da07b405f831882b310ac2cb415189d608b421d83a281fb047407e853f053d04be4ca831a823f220c476854b07ca1af2072c2a7043d037e06f88c301be03941f682f481cb0394033812f01be0c441158acf0816101c3ed81970cb6047c53580f9041e05445bb844c825f03940338acf081e102c568806101be0c440cb8895003a0ff420082d50ace087408f840502f603f42a8820b04cd039602480df82f2032c0bc806100b6046406f80e502b20b8a072c17900c2065c06f805b00ce0464567840f025e19e41c980e50cde04fc0c1417981be05e40afc197023a057c33b851482a704fc0a941798ca6037a07dc13f10fd034613280d081bf037c1a0803301f610bc18e40fb840e0c440cb80df14be2a143cc811d0682004c019867d00fe0a1407d8ac50626065c00980330cfa01fc08e8a8514be1e640bc8301080e102c2b186f1042e1f540ea879a850b065c00980330cfa01fc08e8a8514be2b1411680fb032e1e6414283130c810a1607c87db080e)))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c5a980a9086a12b423881e1092d04c60878027026105160a38149028a251a0a3c92b028e27ea0c1c4fb0c862d4a034c00f00d105fe0d581f882f3010408d840082b3056458c41618726154a0a0c33700290116022832500d504f64a9802711c904ee31084588157089c055413780fe28fa098c0d5098a2a8a097c0d704421a5422d40f181e2016c3ed8aba803f007c11b412d8b161482083c573041104160ea806e81e7068c0c340e18326041a064c17f0ff502f6367805b0d3d02de2738021011e1a7a01ac03507ed011e53680bf008e05e2059c105048902b60fc8515093e07b204ec1910026019402f811902ae19e2045c2b30116203c3ee82a11011022e29782c3055e0aec403408983ca1452043c05b04ed01c6024800f8356003a031c1b10041003e007805d8196234a028c1b308260caa007c05b0df2021c098805104de016c009805d00c6033c06481cb013a060c09c88470196003c05b82790ce21d8404480710fb6105419a808a813b0144098867100b6018c02e80c9019e032c00780b704f209bc3b087db07e6004c20a861301660ccc045c64b154a0f7c0d2408982620144031805d0192033c065800f016e02f4338805b0df20ccc1378279013a1f6c20a8613049e1d845218aa70ad2022c0d24051810e016c031805d0192033c065800f016e02743ed84150c26093c04486c30a2a1be415680510aaa0ccc02d8a43154e15a4123808b867219b2028c00f00b61f6c0988415010e1c5c0d4805100e20dd422b80e10c5a16e40df408980b6032c007805d019204c43ed8415010e1c5c22b8b8d03aa1be4044837111020cfa044c05b00c6017406480cf0196003c05b808703aa1f6c20a801302621c5c30981cb0cea060c335823f08f6022c084871109e60224389851b08ae04f42c182d900e2123c30b862907de12c424286b68113115c09e858305b20ce40388375090e123c4e289c304fa11b2043c05b026209ac13480870ce21b2a043c05b00c60174067824f0c26027404382f70cd9021e3ed805b082a018c02e80c9019e032c00780b70abe177431785df0baa175c1518189025204c41358269049e072c309809d002604dc39483f50b0e09e416c80870e561c040798171025a078c1bd808903a21bd40568070825b04e413487db00b610542c3826b01160ce4038821d091e12d41f0812e810f17341fa82d90c26146c525812d03f6070404380b306661e743258730810f184c0e5824f0306092404384f1017a185c2478070826f016c27f8a27021219b40fd81830e02049c33a872b02761b2a098c05b00c6017406480cf0196003c05b8013013a1f6c20a86130396093c09b86d702621b7427f8a27021219b40fd81830e02049c33a86df0d7e04ee28d82a30abe2a6c13f41318fb6016c20a81370dc6160c36b806300ba032406780cb001e02dc009861303960fd4279851503c606b437c8131004619ac1f4881902821afa098c6d705421b8c09d86bf02620ccc1f786e5090a081424786db06720f0c36f413b8dc6160c36b818902761b6c2aa833902830f3436f413b8dae0a842a6413780b61be409b806300ba032406780cb001e02dc009813b053a0ab41828734827704dc09d818502c104ee09b87b500b6184c09d81090f5e13cc1fa800f0fb60fcc0098063019602cc335805d0192033c05b8415090e05043d883390f5a123c1f082050f6d050624387b50b0605040b0c6710e690506049855d07fa1eda09dc05b0fb6105409b87b50b06018c02e80c9019e004c0e58183027219d43d88735090e024c2ae8aa70f6d04de02d806300ba004c3ed841504da161c09b81390cea1f2439d83cd0df104de02d87db082a04dc24386f8826f016c031805d001e1be402d8613019e03240e58183047e090c009818d0fb610542c3826d019602dc12782a107e60b9c1f185df0666175409b87cf027609b454383e10f9104ee1ea82f0826f1f6c02d84150b0e063415082e70bb2189c2eb826d0c26033c06481cb030604243e283f504f2027410880cb03aa14bc28c8a930a1a0f540cb81c702c227f205bc05b026e02dc3d487a504da1b5205bc05b002602743ed84150c26072c12782011042060c52382430df20fcc29583e305360a4c1998511053a0b1c09d81410f6a1edc3d880b70e69050613684790f9e1f2439d8485028104ee36b86e50dbe1afc24283db0c2904de02d8013013a184c0e58241040204ec01180dd026e205209dc05b013a184c10087db082a04ec37c83f3148e022c149852b06660a7416381a5048e09ac23c87310d961cac2428662848f1c5c38c86c30e2602de2c180b6834b09a413788af109a211c2bf80b7890a0f6c308400f80b6004c04e8613049e017403183530046003c0d280b704830904134826f10510906385826b0e1102de0d28063049e016c309809d06a601740098023016e1e843ed841503aa0b64120858308ae09bc13586b7027a1c4428c84f3048e185c31484b1090a1be2123c26b04de123c24880710de6155419c83b88483069405b805b081a069402d8613013a018c127835300ba004c011800f016e1f6c20a80cb0df21214157824104d219c41698aa90d950906127805b0c26032c37c82af0fb61054242809d00c60d4c02e80130046003c05b867105a62aa43b541a580b6184c04e8063049e0d4c02e80130046) (ReplayFast.packedGroup 6 0x260c0f1801b022224b401981eb167206c459d804b080e041200dc7db1306078c4bf89b7136a108447281df011e115c09980d1010226b403c85bf0c12260c08289b105ca043c00d408181020412068c05b033e23944db891101a2071403a81930b7a16ec010815f0c4a208c4ce8393135e0bbc06b8afd0b2a26e402a82290dcd04ce4db84071676294c0d8886713660d3c4d686fd01021282039c0d5098a01cc2c7413183f2021c03d8a5280ff12ec25e807e825f0e4c4d94121841206ea086c10d1361045e4a989af025e26c2086c95302622622082c32f0c8102e64dc8283159902761cb822c811310141cb85031371020e4d382310bde0e5c4dc407180ea1d640e2406d811a24b439788e502fe010408d811901121f6c09f808305122244204806d061e2b440158015019901b608c858905a60b3c04e81570452199a01bc0b9148604344ee402f80da00bc03886b4805f00ac0248037005d01c6015820880db00ac036807103f101b601b802b020900de5ad802b00da0482015c02b006e030a075c6570a2900de5ad802b81d609dc01584e9006e058c21687db08be207c0508133069100ae01b801302c603ac3ed845f04ea00ac25e8117047a071c0a980a10691054e09980ea822f03ac3ed891d02ee02b2075c1f9041a10b43f18041006e004c0b1827516c605b408b844d008203aa08bc2ff06d903ae0ba831501a100de0a9842d08d2110c2208b0302c605bc1cb8ac7073213ac1d7811701d61bac55686ff006d05be0d9842d08d211040b1846b0fb602840cb8349079205ba0d9c42d08d2110c3114153968a004c2168469087e12e40a98aaa82c709dc1f681b3085a126c1148163064106ce1128229085a2914036836d0732004c0b1816d04e906be2fc8a2e8227087c47a8112835b16a4300863d014f056453f803b0b020b5c47c83ab014e13cc2118ae10872137430e85930b2216d41e88309092607f20d4c22903520b420d3c1d102cd06860d0898882cb206c13a406382ca018a015c4bd005500b60fc87b3154a19c439c802d031a0fac1ef87cd0f8e0af43344159831a0adc449411580b61f6c38a83750e1d03d642f826d106d0396467846511a1023e32580f502860454353808f014203943ff80c30dda200c1db880507ba25141ef880106ce1faa08ac80501ea1fdc55287eb07be20041b3808d030503d6338802081cb03940d3403984da03d432e825502b208cc01c811481cb19c401081850c9620143f580e50cd203ec40041a781861bb20d2c9b712220d944d94113822613544f5834513c905ae14e816a8347294432a80310086008a0c7c6590c1a1e7209bc867026e220a0c1c00f036905b61fb82b482bf0764107414b8ace052a09bc033026d03ce32588b68097012c079415d92760cf20a9c42d03e901a60a986710c9601a20a9c1530e760fbc3e787b50fb61a840c7879509120aec55c8b130f91054e3ca87b502a6192c3e741538fb61a840c783fb0bb2170c0ee409183ce073c28f819080d31f2c3e7873b0f6a01a40b686a080d31ed415e86590bb2189c552865f07be1f2201fc03f003100ae25d8182804b00ac4718025121d009e10c802680bf16142c187ea80a308d402f811b035e07a409f806500a1006e1d283bc803301a4035400d801a006c00c8b6f0f3d019602f80651041023e0478090820b041402440fb87be057a066c1a508d102be0eb8954812f081c29c830680ff064414381ac80f72c5403f807b018e03341948323012e004c116822f0416036c4738827013f016c13a409780fe01ec04b80c70066054c0ae82c7073e027c11580130371027e0d3866b15a501fe58a803300f6033407d83150fb60ca421780490c762d8c226407b962a00cc591807f065221cc346804900f608b457a80ac80ff028404f8013162a0ca401985150176054c0fc845f00922cec0dc807f0159027e00e8872805700ac01488ca809b113c02681b2810300cc040804d089e068c37e809f01c2033405781b282ab055404c80970cd606c201ec43d0079037606e8390837f16341ef81be841b016c1128276822f105c08b420995a20122070c0c701c1081600984a6804f198401341fd8cc215920d4c5490a860642077c4c701dd060e21681a90839057e0af85690ace060a048c091004107ee085804083ef016c12b41d791fa075c4a5408381062ac20dbc991036e25ca09fc13f0d15014609f8050813b04fc04e4035827e00d207bc13f01ed020e09f808283eb04fc0fa4061827e01820f0c13f073901f609f807c83a304fc16e40a3827e028a0e5c13f1179036e09f80da82af04fc0ab40e1827e03820e3c13f04c106fe09f8476836704fc1f441b1827e21220d6c13f161906a609f84ca834b04fc5794197827e297206ec13f01b900fe09f803e832304fc2bc418783d613920c1cab3070e0f2a0b8c4730b3505660c682aa82a307f43d5414b8ade14a20a3c13f0322214a022c031008905160198702825310bc0fb40a982f6083203bc25308061c9201bc14512c224140a5896a805b1f6c02d86e0804f109c262802702b21d7c22a85330a6217942f685e70b4e178c2f881850b8a0544094875b098a03540d0802d05d618dc054828108e616d401b8183086a186201bc03700ee163a054c4f505b603d406a81a1005a0bac2e885d30b9e172c31e81710c36)) (q (ReplayFast.packedGroup 6 0x145437c87db011e00045538b33136d0006000801d03be1f6c0478379032a12342ed85b90002003c47281bd0016222c532403180b61be43ed808f018201a43c580bd0062066c0c681ff07a60edc24784010f1a1e441c6878e806300443ed8aa7014a2872008c7db094a114c00780c106620be40008011017a2a9c08780a512c900a60d78a2f061a003c47a8419083605542ce8027005e155a00cc049001f06ac02e800f00750046000803f11ca003c0d580cb019e00c40ea805b00222c0400c878d00521cbc4c881f7016602a403480ab070100fe01f88e5001e032c021829d001e032c48889a7000e016c3c686d90126121c1b08737058e0b2c3d587a70f820634289403f91ca003c0d5805b04be2642013c8ad0661001e00387db011e016c01684150002016c013899104ee0444114804a804f14540f1802700020be44648b88804f14540f1800105f21f6c0bf83b31305001e3ed808f00b600b420a8001000e00fc397899103aa00bc14e82770446009a003c7db011e00b402d841501961454000840b0812016c02a802f009611143278b89136e09dc04f82110462080402f899d137226243228537000d017e327889700020be444881b10202155a025c05b022226444dc8277013e088c4a9823100961d7a02ac00105f2016c0dd89830866078c581811080a7014c568858d097e061c45f8b9f008a1f6c5ad891d14ce2ab40ba824b014201540df834c80ab01dc1bb869280a71634533805100a62d6c3ed8655013613da029c58d0c9a0c9c07540518fb62d6c037404b8bca17143ad8988804f26dc4dc88e512a6009c4c4404582461ad417c80010fb6244433880b680871cbc3c6403f922224b423d81b7103a01b201ec15705a500ce0198b7880771c7c02d81f900672d6c38f4029806200fa00ec2f9024a10a4212802f1445006e02d80410f7d002e01482fa8013161c02f87ec800b10bc24d4003885e11a2000c5150026269c005804515a200c44a989ab136a0bb421c80030012078c0f4804312fe006402d89b10066000400e801b136e262432289b915ba07ca000c953008a26ac56889b5087200c40218019021626c44c88509000226bc02d83bf12a6182c2d3800502860e4c05088228067010c0228031003226c40858ad1136a26ac21c8953133a00cc4c88509007626bc000c3a714c6181430585910b4e0004185403b895e0e5c1d8403380860114018801901fe016c56889b5135610e4176801d023604fc4db89890272108423980d504f6172457f84c101ba26ba004c9a70a2a002c0018ad1008a26ac0db8973136200cc0048989030226bc04e8ad1136a01144d589b112e626240c08089135d00260fd89b1008a000c56889ab12a600ec02289ab136200244da80b90112101421884cf135e115c10284ef074e1474409403b933a2b444da82251372140c1c18097025e26ba019c9a7008a26ac4a980310082046c0198989044600ea019c9a715a226d402289ab136e108421c8953030226bc041817f095609cc11489b90a0604ec2fe400395a201144d589530062084401981b712e626c40018041023600ec4c48b5703020e5c4d7403b807626bc071864702ce02ec0f0403b870626e421880f2800700cc4a98031008a0a0c10a84310082133c10289ab12e60844085811b000602ec5be80610b59000e4ce89b703be034c07180db135e0794347897f022217cc23985a70b82000c0e182a901d100ce4a980310026010c00c805b0066267410a821b003a2642019c0130062010c00c806b006610c402d801b01e6084a019c5c700a22d5a00ec1a300a20daa00dc041023200c4009818703d2010c1b5813f0e5a051c03281a88017269c0908515134e002c00d89af003a00ec4a9813d0066021c0fc4033893e12f401981a70c8d00ee005801b135e00744db802f1372267429b8283007a00ec08881610fb900f606f83f1011500ee472800b003626bc00e89b7005e26e44ce85370506109c086802f01c60a3c08381970261007600d89af001600bc4a9813d00f60074397839300c50076111898901aa0684017807b122208444db89b9084e23940ef833713560bb401d807112fe11ec4b9843d00e6168c31b89b08037002c01788e5136e254c09e81df06fa0bbc06b801d066e26ac01d803d0036088c03d81a113122444038897f08f625cc0c089b0807b26e447281171339006e00d8033931200bc4dc827304ee08c4085863e803726dc01789b9084e2bdc139801b093e12f40e882cd059e050c2978a36803b002c01789b90986254c17789b7084e077c1088b5705062bdc4b9819d04e608c411c801b093e12f403f81d1003a0cdc1678091135625fc21e81710079006e4b9812913620e0c4d5400b91ca04f40ef898303c6006c0058211136e00cc503811f020900ce5ab8431073226cc0408032801725fc0cf89b712a6244449681c500ea16fc2cf804b135e0bbc06b800b00a600ec04a89ab1046281c1cc8b568097084426c839716ad006e4c181e312fe067c4db8953027a077c00d804b1222071403a85bf00aa26bc1c981a480ab169447282ef01ae002c02a8000809726d44c18953027a26c4025899d00f210c41cc810513660e5c5038a01029226bc4c4823101dd01e64ce88e512a6043c4db89b9022e140c04b812e809726dc5988145136600ce1a789ac8037) (ReplayFast.packedGroup 5 0x234007805b0fb6003404781ef021206c40938ae910961c5407c8527108900a6007803714b2229c01440078fb6001a013c50f118d0086000800f0fb600843df876f03060086046800b0032093c14e87db0f0a016c3648769031a11d42ec85c3011e122407681db0f060704452400b8032003c02d87db0016001c008800900420ac4016827507be009c1cc807b11d22e2a013c00f0fb60cc41fb811280430064008805b04ea080452185690ace0a5c14a817b08f61ac2005c0270036002c01082bd0906268a013c01b0042002c00c800f00121f6c2ce8031018a00dc01388ad00561a742ab4031890600041ba857f0012023408a87e9030a0b142ae83df10790086000802106ea00c43b3402180b6008400083750d8e00c61ef80308043002c000818d06ea0f7c00c824f00621dec076802080170024005876d003b1e1c02d86cd0032093c00083750efa03143c0815906060f7c2fc400b87be0074005803110810076008801d0002016c1ef837500621c9a00ec01d05720f7c000803106ea1ff2018ca430ad615a4007800906de296447a8035004d007600c800f001202340c483d5049e00045c188e10bbe16bc54c814d029e049c095810f07be27dc1af882f068e0d54015807b15ce280a00dc37f00022a9c00d8031003a0064127805b06ea1c6c427818d01da1fc2018c37510a1006e55387db00361c8c018401b954e006400d85f90606023400e8587049e016c344872110ba218c0ac8857062e03843bc83cd0fe900c626d8019003617e4285808d016a0074553819b049e00c40198099009a0ee428a403380b62dc43b98059152100c60a182bd06ce07c408e87bb0ab60e6a00ecaa70032000402d87db0e1a20ec1ba84831066006c04680310eca0f740c2846b1072007402c815a803b1f6c1ef801c80630fb4552401d82a228a2008c0870031002e00087db00cd001e00588370ce21dd4003885907b606241b3818f057a0d445484007800e002e3258860800f030c07d88550016001c0b58010800f030c38e8007106d004642f857d0e3a062c3418685106e00cc48f83d70bb6178402b81ac80171acc41b800b154e2182005c6b300b61c741e780078eea001c1b3852f01fa06342c0834b05ce175c2e685db0c7a172c30085a90bc21a0c34280fb07be215442f80f507ae029c07383a9076e015c1be80391586036455e882c800f1dd4049808e8003001c31580008013003c0da40019362004c28a805b0df21f6c0478009001e004402482750002016c37487db011e003c5298aa5154e002c04683d502aa0324148802102d22ba2005caa701e1000602d800f009209d411880110062))) (q (q (ReplayFast.packedGroup 4 0x48c00e802b0006074c007801700422d1419d4017804a003c0918003003a074c28a84bb097a008c230845f04ea09cc2928217032e2a1452f81ed11061cb40be8016804b003c0918003003a074c28a84bd00560574010cb13025a2292007c1230006007425d8515017e0a2c11d80af097a006c55b804709fe071c1d28023026a260451a800f0042107c012819905f617a4303810f0775000e00e802b0b6e073400d844300060212011c05316b60102010c4bb01ed006e5cf801b003b014c0244015805e005200dc02f0a2a050432b4019803203941ae88f6803303941ab88d08027004c0b240118026052a000c0010159003e00980a2801b00042b0400b800207e2004c0130045001e35280018ce22a9c552800b0036066c00c800d0022016c13a8a43001208a4063856b0af61f6c34e807b0002001c1ba829d07be0e84014837d0396155c08481b1024e003c420883d0fd20f043b3400f80020dd404683d50032093c5048ae90bb200743bd86270cbd002600d8019001a003c00580110fb62d44521800906d9006e00c805b001a002c00882750446003c4ee80b113b6294c3df87db1486040c2b481ef004e0932006c01b000d00262b38136800f0024010800b07aa066c00c805b07be001c521857b0ace15ac13a8029026e006402d8275053a) (ReplayFast.packedGroup 2 0xc0918349097a10040bb8175003a2d6c1fc8535168a10bc00280cd07be192c00981c90001001e13a820304ed000e0038b9f16b6001c022801b00a2000c091800d0a2a2adc19b8018800f000c022800f000e0ddc3f8400f8b1a00742db8b5b0d32118422f8525123a05dc13a84bb032208f400040038d32)) (q (ReplayFast.packedGroup 1 0x192c00e891d02e62d6c55684bd08c209d419b8393000e05dc0ba817908be00ac28a800500fa1cf4008803c800b013c1ad801f0011000e00e80150003) (ReplayFast.packedGroup 0 0xb0b1a1fcc001800105fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15670 : (runProg 6 (evenMask 217) (s15670,get4 s15670 0) p15670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h112 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s15670 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5409 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1262,(R Z7741 u104 104),Z1262,Z1262⟩,(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),Z3719⟩,⟨⟨(R u65 Z227 65),(R (R Z6163 u74 74) u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1471,(R Z2750 u118 118),(R Z4572 u36 36)⟩,⟨⟨(R u79 Z550 79),(R (R Z6894 u74 74) u104 104),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1761 u102 102),(R Z3068 u124 124),(R Z4980 u96 96)⟩,⟨⟨(R u79 Z752 79),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z2105 u42 42),(R u63 Z3268 63),Z5182⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5615 u36 36) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R (R Z7828 u104 104) u118 118),Z1307,Z1307⟩,(R u49 Z2542 49),Z3797⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z6555,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,Z1502,(R u127 Z2846 127),(R (R Z4782 u84 84) u124 124)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6982,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1817,(R u127 Z3153 127),(R Z5020 u36 36)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7245 u18 18) u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R (R u106 (R Z2186 u74 74) 106) u108 108),Z3397,(R (R Z5237 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5731 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1383,(R u113 Z2622 113),Z3863⟩,⟨⟨Z353,Z6699,Z353,Z353⟩,Z1518,Z2912,(R Z4905 u86 86)⟩,⟨⟨Z669,(R Z7019 u104 104),Z669,Z669⟩,(R Z1922 u102 102),Z3209,(R Z5074 u86 86)⟩,⟨⟨Z1023,(R (R (R Z7292 u18 18) u82 82) u118 118),Z1023,Z1023⟩,Z2318,Z3525,(R (R Z5276 u36 36) u84 84)⟩⟩,⟨⟨⟨Z178,(R Z5787 u36 36),Z178,Z178⟩,Z1407,Z2685,Z4018⟩,⟨⟨(R u65 Z450 65),(R (R Z6753 u18 18) u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u127 (R u79 Z1599 79) 127),(R Z2988 u42 42),(R Z4934 u84 84)⟩,⟨⟨(R Z719 u74 74),(R (R Z7126 u74 74) u118 118),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u38 Z1942 38),(R u63 Z3242 63),(R Z5136 u124 124)⟩,⟨⟨Z1148,Z7689,Z1148,Z1148⟩,(R u112 Z2377 112),Z3619,(R Z5360 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5531,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1282,(R Z7750 u104 104),Z1282,Z1282⟩,(R u113 Z2526 113),Z3730⟩,⟨⟨(R u65 Z239 65),(R (R Z6203 u18 18) u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1481,(R u38 Z2773 38),(R Z4586 u36 36)⟩,⟨⟨(R u79 Z557 79),(R (R Z6902 u18 18) u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1788 u36 36),Z3091,(R Z4991 u96 96)⟩,⟨⟨(R u15 Z761 15),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u106 Z2112 106),(R u127 Z3292 127),(R (R Z5194 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5661 u96 96) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1327,(R Z7849 u118 118),Z1327,Z1327⟩,(R u49 Z2547 49),Z3826⟩,⟨⟨(R u15 Z315 15),Z6599,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1506,(R u127 Z2852 127),(R Z4824 u124 124)⟩,⟨⟨(R u15 Z621 15),Z6989,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1860,(R u127 Z3165 127),(R Z5045 u124 124)⟩,⟨⟨Z917,(R (R (R Z7255 u18 18) u82 82) u118 118),Z917,Z917⟩,Z2212,Z3434,(R (R Z5256 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5750 u96 96) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1390,(R u113 Z2633 113),Z3873⟩,⟨⟨(R u88 Z385 88),(R Z6713 u74 74),(R u88 Z385 88),(R u88 Z385 88)⟩,Z1533,(R u113 Z2940 113),Z4918⟩,⟨⟨Z690,(R Z7034 u118 118),Z690,Z690⟩,(R u38 Z1928 38),Z3216,(R Z5080 u86 86)⟩,⟨⟨Z1064,(R Z7636 u104 104),Z1064,Z1064⟩,Z2329,Z3561,(R (R Z5305 u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5829,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1411,(R (R Z2697 u84 84) u124 124),(R Z4152 u36 36)⟩,⟨⟨(R Z481 u42 42),(R (R Z6761 u18 18) u82 82),(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1631 u24 24),(R u106 Z3001 106),(R (R Z4941 u86 86) u96 96)⟩,⟨⟨(R u15 Z726 15),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2001,(R u127 Z3249 127),(R Z5145 u96 96)⟩,⟨⟨(R u88 Z1161 88),Z7709,(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2384,Z3637,(R (R Z5365 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5548 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1288,(R Z7764 u118 118),Z1288,Z1288⟩,(R u113 Z2530 113),Z3756⟩,⟨⟨(R u38 Z263 38),(R (R Z6219 u18 18) u82 82),(R u38 Z263 38),(R u38 Z263 38)⟩,Z1492,(R u63 Z2815 63),Z4726⟩,⟨⟨Z581,(R (R (R Z6910 u18 18) u82 82) u104 104),Z581,Z581⟩,Z1799,Z3124,(R Z5006 u96 96)⟩,⟨⟨(R u79 Z785 79),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2135,Z3318,(R (R Z5202 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5706,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1341,(R u113 Z2575 113),Z3830⟩,⟨⟨(R u79 Z331 79),(R Z6643 u104 104),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1510,(R Z2881 u24 24),(R Z4863 u36 36)⟩,⟨⟨(R u79 Z646 79),(R Z6996 u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z1870 u104 104) u108 108),Z3182,(R Z5056 u124 124)⟩,⟨⟨(R Z966 u84 84),(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R Z2237 u108 108) u111 111),Z3458,(R (R Z5263 u84 84) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5767 u36 36),Z141,Z141⟩,Z1399,Z2645,Z3879⟩,⟨⟨(R Z401 u104 104),(R Z6724 u104 104),(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z1549 u96 96),(R u113 Z2952 113),(R Z4923 u84 84)⟩,⟨⟨Z697,(R (R (R Z7042 u18 18) u74 74) u82 82),Z697,Z697⟩,(R u38 Z1934 38),(R Z3225 u118 118),(R (R Z5086 u86 86) u124 124)⟩,⟨⟨Z1075,Z7642,Z1075,Z1075⟩,(R Z2345 u111 111),Z3593,(R Z5328 u86 86)⟩⟩,⟨⟨⟨(R Z193 u84 84),Z5856,(R Z193 u84 84),(R Z193 u84 84)⟩,Z1423,(R u49 Z2701 49),(R Z4413 u124 124)⟩,⟨⟨(R Z485 u42 42),(R Z6827 u118 118),(R Z485 u42 42),(R Z485 u42 42)⟩,(R u113 (R u65 Z1695 65) 113),Z3018,(R Z4951 u86 86)⟩,⟨⟨(R u15 Z741 15),(R (R Z7177 u18 18) u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R Z2028 u104 104) u111 111),(R u127 Z3254 127),(R Z5151 u36 36)⟩,⟨⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z7716 u104 104) u118 118),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,(R u106 Z2393 106),Z3647,(R (R Z5374 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5586 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1298,(R Z7813 u118 118),Z1298,Z1298⟩,(R u113 Z2534 113),Z3771⟩,⟨⟨Z284,(R Z6515 u108 108),Z284,Z284⟩,Z1497,(R u127 Z2834 127),(R Z4751 u84 84)⟩,⟨⟨Z599,Z6974,Z599,Z599⟩,Z1812,(R u63 Z3128 63),(R Z5011 u96 96)⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,(R u106 Z2179 106),Z3325,(R (R Z5224 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5715 u36 36) u96 96) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1371,(R u49 Z2597 49),Z3848⟩,⟨⟨(R u79 Z341 79),Z6671,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1514,(R Z2885 u24 24),Z4889⟩,⟨⟨(R u79 Z657 79),(R Z7009 u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1912,Z3196,(R Z5070 u84 84)⟩,⟨⟨Z980,(R (R (R Z7277 u18 18) u82 82) u104 104),Z980,Z980⟩,(R (R (R Z2263 u36 36) u42 42) u48 48),Z3510,(R (R Z5269 u36 36) u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5780 u36 36),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1403,(R Z2668 u36 36),Z3885⟩,⟨⟨(R u1 Z426 1),(R (R Z6746 u74 74) u118 118),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u63 (R u15 Z1569 15) 63),(R u113 Z2958 113),(R (R Z4927 u36 36) u84 84)⟩,⟨⟨Z711,(R Z7107 u74 74),Z711,Z711⟩,(R u38 Z1938 38),(R u63 Z3235 63),(R Z5113 u124 124)⟩,⟨⟨Z1096,(R (R Z7668 u104 104) u108 108),Z1096,Z1096⟩,(R u38 Z2357 38),Z3615,(R Z5337 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6083 u108 108),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1447,(R u113 Z2739 113),(R Z4536 u96 96)⟩,⟨⟨(R u79 Z539 79),(R (R Z6867 u104 104) u118 118),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1712,(R u127 Z3057 127),(R Z4969 u36 36)⟩,⟨⟨(R u79 Z745 79),(R (R Z7190 u18 18) u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u38 Z2046 38),(R u127 (R Z3263 u111 111) 127),(R Z5156 u36 36)⟩,⟨⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z7726 u108 108),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),Z3697,(R (R (R Z5380 u36 36) u86 86) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5415 u86 86) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1264,(R Z7743 u108 108),Z1264,Z1264⟩,(R u49 Z2511 49),Z3722⟩,⟨⟨(R u65 Z232 65),(R Z6167 u74 74),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1478,(R u38 Z2767 38),(R Z4577 u36 36)⟩,⟨⟨(R u79 Z551 79),(R (R Z6896 u74 74) u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1765,Z3085,(R Z4981 u36 36)⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z7199 u18 18) u82 82),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,(R Z2107 u42 42),(R u63 Z3269 63),Z5184⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5627,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1315,(R (R Z7830 u104 104) u118 118),Z1315,Z1315⟩,(R u49 Z2543 49),Z3799⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z6559,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,Z1503,(R u127 Z2847 127),(R Z4785 u86 86)⟩,⟨⟨(R Z616 u108 108),(R Z6985 u104 104),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1847,(R u127 Z3154 127),Z5031⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R (R u106 (R Z2188 u74 74) 106) u108 108),Z3412,(R (R Z5245 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5738 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1387,(R u113 Z2623 113),Z3864⟩,⟨⟨(R Z377 u24 24),(R Z6703 u118 118),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1519,(R u49 Z2920 49),(R Z4910 u96 96)⟩,⟨⟨Z671,(R (R Z7020 u104 104) u118 118),Z671,Z671⟩,Z1923,Z3210,(R Z5076 u86 86)⟩,⟨⟨Z1045,(R Z7471 u104 104),Z1045,Z1045⟩,Z2319,Z3528,(R (R Z5290 u84 84) u124 124)⟩⟩,⟨⟨⟨Z180,(R (R Z5788 u36 36) u124 124),Z180,Z180⟩,Z1408,(R Z2694 u124 124),Z4038⟩,⟨⟨(R u65 Z452 65),(R (R Z6754 u18 18) u82 82),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1628 u24 24),(R Z2989 u42 42),(R (R Z4935 u84 84) u124 124)⟩,⟨⟨(R Z720 u74 74),(R (R Z7154 u74 74) u104 104),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u38 Z1943 38),(R u63 Z3244 63),Z5137⟩,⟨⟨(R u88 Z1156 88),(R Z7690 u104 104),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u112 Z2378 112),Z3620,(R (R Z5361 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5532 u36 36) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1285,(R Z7751 u104 104),Z1285,Z1285⟩,(R u113 Z2527 113),Z3732⟩,⟨⟨Z244,(R (R (R Z6206 u18 18) u82 82) u104 104),Z244,Z244⟩,Z1482,Z2806,(R Z4588 u36 36)⟩,⟨⟨Z565,(R (R Z6905 u18 18) u82 82),Z565,Z565⟩,(R Z1789 u36 36),Z3093,(R Z5000 u124 124)⟩,⟨⟨(R u15 Z763 15),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u106 Z2113 106),(R u127 (R u112 Z3293 112) 127),(R (R (R Z5197 u84 84) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5662 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1338 u74 74) u82 82),(R u49 Z2549 49),Z3827⟩,⟨⟨(R u15 Z318 15),(R Z6611 u108 108),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1507,Z2859,(R Z4827 u96 96)⟩,⟨⟨(R u15 Z622 15),(R Z6990 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z1865 u104 104) u108 108),(R u127 Z3166 127),(R Z5049 u124 124)⟩,⟨⟨Z943,(R (R (R Z7258 u18 18) u82 82) u104 104),Z943,Z943⟩,Z2214,Z3437,(R (R (R Z5258 u36 36) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5751 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1392,(R u113 Z2634 113),Z3874⟩,⟨⟨(R u88 Z391 88),(R (R Z6714 u18 18) u82 82),(R u88 Z391 88),(R u88 Z391 88)⟩,Z1545,(R u113 Z2943 113),(R Z4919 u124 124)⟩,⟨⟨Z691,(R (R (R Z7038 u18 18) u74 74) u82 82),Z691,Z691⟩,(R u38 Z1930 38),Z3219,(R Z5082 u86 86)⟩,⟨⟨Z1065,(R Z7638 u108 108),Z1065,Z1065⟩,Z2339,Z3575,(R (R Z5310 u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5830 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1412,(R (R Z2698 u84 84) u124 124),(R (R Z4272 u86 86) u96 96)⟩,⟨⟨(R Z482 u42 42),(R (R (R Z6762 u18 18) u82 82) u118 118),(R Z482 u42 42),(R Z482 u42 42)⟩,(R u49 (R u1 Z1669 1) 49),(R u106 Z3010 106),(R (R Z4942 u36 36) u86 86)⟩,⟨⟨(R u15 Z730 15),(R (R Z7168 u74 74) u118 118),(R u15 Z730 15),(R u15 Z730 15)⟩,(R (R Z2024 u104 104) u111 111),(R u127 Z3250 127),(R (R Z5146 u96 96) u124 124)⟩,⟨⟨(R u88 Z1162 88),(R Z7710 u118 118),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u112 (R u106 Z2386 106) 112),Z3639,(R (R Z5370 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1291,(R Z7766 u118 118),Z1291,Z1291⟩,(R u113 Z2531 113),Z3763⟩,⟨⟨(R u38 Z267 38),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1494,(R u63 Z2820 63),Z4738⟩,⟨⟨Z585,(R (R (R Z6912 u18 18) u82 82) u108 108),Z585,Z585⟩,Z1800,(R u63 Z3125 63),(R Z5007 u96 96)⟩,⟨⟨(R u79 Z786 79),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u106 Z2167 106),Z3320,(R (R Z5205 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5709 u36 36) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1366,(R (R Z2593 u82 82) u118 118),Z3832⟩,⟨⟨(R u79 Z334 79),(R Z6655 u108 108),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1511,(R Z2882 u24 24),(R Z4865 u36 36)⟩,⟨⟨(R u79 Z647 79),Z6997,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1871,Z3188,(R (R Z5057 u84 84) u86 86)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z7274 u18 18) u82 82) u104 104),(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2238 u108 108) u111 111),Z3465,(R (R Z5265 u84 84) u96 96)⟩⟩,⟨⟨⟨Z147,(R Z5774 u36 36),Z147,Z147⟩,Z1400,Z2647,Z3880⟩,⟨⟨Z406,(R Z6726 u108 108),Z406,Z406⟩,(R (R Z1550 u86 86) u96 96),(R u113 Z2953 113),(R Z4924 u84 84)⟩,⟨⟨Z705,(R (R (R (R Z7046 u18 18) u74 74) u82 82) u104 104),Z705,Z705⟩,(R u38 Z1935 38),(R Z3228 u118 118),(R Z5087 u86 86)⟩,⟨⟨Z1084,(R Z7645 u104 104),Z1084,Z1084⟩,(R Z2347 u111 111),Z3595,(R (R Z5329 u86 86) u96 96)⟩⟩,⟨⟨⟨Z194,Z6027,Z194,Z194⟩,(R (R (R Z1442 u84 84) u96 96) u124 124),(R u49 Z2707 49),(R Z4415 u124 124)⟩,⟨⟨Z512,(R Z6837 u118 118),Z512,Z512⟩,(R u113 (R u65 Z1701 65) 113),(R u63 Z3024 63),(R Z4955 u96 96)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2029 u111 111),(R u127 Z3257 127),(R Z5152 u36 36)⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z7723 u108 108),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,(R u63 (R u15 Z2417 15) 63),Z3651,(R (R Z5376 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5598 u36 36) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1300,(R (R Z7824 u104 104) u108 108),Z1300,Z1300⟩,(R u113 Z2536 113),Z3774⟩,⟨⟨(R Z294 u86 86),Z6539,(R Z294 u86 86),(R Z294 u86 86)⟩,Z1499,(R u127 Z2837 127),(R Z4752 u86 86)⟩,⟨⟨Z608,(R Z6975 u104 104),Z608,Z608⟩,Z1813,(R u63 Z3140 63),(R Z5013 u36 36)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z7237 u18 18) u82 82),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,(R (R u106 Z2183 106) u108 108),Z3328,(R (R Z5225 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5716 u36 36) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1375,(R u49 Z2598 49),Z3854⟩,⟨⟨(R u79 Z343 79),(R Z6675 u108 108),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1515,(R u88 Z2892 88),Z4891⟩,⟨⟨(R u79 Z658 79),(R Z7014 u118 118),(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z1918 u102 102),Z3199,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z990,(R (R (R Z7284 u18 18) u82 82) u108 108),Z990,Z990⟩,(R (R (R Z2264 u36 36) u42 42) u48 48),Z3521,(R (R Z5272 u36 36) u84 84)⟩⟩,⟨⟨⟨Z172,(R (R Z5781 u36 36) u124 124),Z172,Z172⟩,Z1404,(R Z2670 u36 36),Z3886⟩,⟨⟨(R u65 Z446 65),(R (R Z6748 u18 18) u82 82),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u63 (R u15 Z1572 15) 63),Z2965,(R Z4929 u84 84)⟩,⟨⟨Z713,(R (R Z7116 u74 74) u118 118),Z713,Z713⟩,(R u38 Z1939 38),(R u63 Z3238 63),Z5114⟩,⟨⟨(R Z1100 u24 24),(R Z7670 u104 104),(R Z1100 u24 24),(R Z1100 u24 24)⟩,Z2358,Z3616,(R (R Z5338 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6095 u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1452,(R u113 Z2743 113),(R Z4542 u96 96)⟩,⟨⟨(R u79 Z543 79),(R (R Z6876 u108 108) u118 118),(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1736 u36 36) u42 42),(R u127 Z3061 127),Z4976⟩,⟨⟨(R u79 Z747 79),(R (R Z7191 u18 18) u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z2055 u36 36) u48 48),Z3264,Z5167⟩,⟨⟨Z1235,(R Z7728 u118 118),Z1235,Z1235⟩,(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),Z3699,(R (R Z5381 u36 36) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5416 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1265,(R Z7746 u118 118),Z1265,Z1265⟩,(R u49 Z2524 49),Z3725⟩,⟨⟨(R u65 Z237 65),(R (R Z6194 u18 18) u82 82),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1479,Z2768,(R Z4579 u36 36)⟩,⟨⟨(R u79 Z555 79),(R (R Z6899 u74 74) u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1786 u36 36),Z3086,Z4983⟩,⟨⟨(R u15 Z759 15),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z2108 u42 42),(R u63 Z3271 63),Z5191⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5630 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1318,(R Z7831 u104 104),Z1318,Z1318⟩,(R u49 Z2544 49),Z3820⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z6563 u118 118),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,Z1504,(R u127 Z2849 127),(R (R Z4789 u36 36) u86 86)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z6987 u108 108),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1848,(R u127 Z3162 127),(R Z5034 u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7247 u18 18) u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2189,Z3418,(R (R Z5247 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5744 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1388,(R u113 Z2624 113),Z3866⟩,⟨⟨(R Z378 u24 24),Z6707,(R Z378 u24 24),(R Z378 u24 24)⟩,Z1520,(R u49 Z2921 49),(R Z4911 u36 36)⟩,⟨⟨Z688,(R Z7027 u108 108),Z688,Z688⟩,(R u38 Z1925 38),Z3213,(R (R Z5077 u86 86) u96 96)⟩,⟨⟨Z1046,(R Z7615 u104 104),Z1046,Z1046⟩,Z2326,Z3553,(R (R Z5301 u84 84) u124 124)⟩⟩,⟨⟨⟨Z182,Z5823,Z182,Z182⟩,Z1409,(R (R Z2695 u84 84) u124 124),(R Z4126 u86 86)⟩,⟨⟨(R Z455 u74 74),(R (R (R Z6757 u18 18) u82 82) u104 104),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1629,(R Z2990 u42 42),(R Z4936 u84 84)⟩,⟨⟨(R Z722 u74 74),(R (R (R Z7156 u74 74) u104 104) u118 118),(R Z722 u74 74),(R Z722 u74 74)⟩,(R u38 Z1944 38),(R u63 Z3247 63),(R (R Z5138 u36 36) u96 96)⟩,⟨⟨(R u88 Z1158 88),(R Z7695 u118 118),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u106 Z2380 106),Z3632,(R Z5362 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5540 u96 96) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1286,(R (R Z7752 u104 104) u118 118),Z1286,Z1286⟩,(R u113 Z2528 113),Z3735⟩,⟨⟨Z247,(R (R (R Z6207 u18 18) u82 82) u104 104),Z247,Z247⟩,Z1490,(R u63 Z2811 63),Z4638⟩,⟨⟨Z579,(R (R Z6906 u18 18) u82 82),Z579,Z579⟩,Z1796,Z3094,(R (R Z5002 u36 36) u96 96)⟩,⟨⟨(R u15 Z764 15),(R (R Z7226 u18 18) u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u106 Z2115 106),(R u127 (R u112 Z3298 112) 127),(R (R (R Z5198 u36 36) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5669 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1339 u74 74) u82 82),(R u113 Z2569 113),Z3828⟩,⟨⟨(R u15 Z320 15),(R Z6623 u118 118),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1508,Z2860,(R Z4836 u124 124)⟩,⟨⟨(R u15 Z634 15),Z6993,(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z1866 u104 104) u108 108),Z3175,(R Z5054 u124 124)⟩,⟨⟨Z961,(R (R (R Z7265 u18 18) u82 82) u104 104),Z961,Z961⟩,Z2229,Z3452,(R (R Z5260 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5752 u96 96) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1393,(R u113 Z2635 113),Z3875⟩,⟨⟨(R u88 Z393 88),Z6719,(R u88 Z393 88),(R u88 Z393 88)⟩,(R (R Z1547 u86 86) u96 96),(R u113 Z2946 113),Z4920⟩,⟨⟨Z695,(R (R (R Z7040 u18 18) u74 74) u82 82),Z695,Z695⟩,(R u38 Z1931 38),Z3222,(R Z5083 u86 86)⟩,⟨⟨(R Z1072 u86 86),Z7640,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R Z2343 u111 111),Z3589,(R Z5311 u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5831,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1413,(R (R Z2699 u84 84) u124 124),(R Z4302 u86 86)⟩,⟨⟨(R Z483 u42 42),Z6818,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u49 (R u1 Z1675 1) 49),(R u106 Z3011 106),(R Z4949 u86 86)⟩,⟨⟨(R u15 Z732 15),(R (R Z7173 u18 18) u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R Z2025 u104 104) u111 111),(R u127 Z3252 127),(R Z5147 u96 96)⟩,⟨⟨Z1181,(R (R Z7713 u104 104) u108 108),Z1181,Z1181⟩,(R u112 (R u106 Z2387 106) 112),Z3641,(R (R (R Z5371 u86 86) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5579 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1294,(R Z7792 u118 118),Z1294,Z1294⟩,(R u113 Z2532 113),Z3765⟩,⟨⟨Z268,(R (R (R Z6227 u18 18) u82 82) u118 118),Z268,Z268⟩,Z1495,(R u63 Z2826 63),(R Z4740 u96 96)⟩,⟨⟨Z588,(R (R (R Z6915 u18 18) u82 82) u118 118),Z588,Z588⟩,Z1808,(R u63 Z3126 63),(R Z5009 u96 96)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z7234 u18 18) u82 82),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,(R u106 Z2168 106),Z3321,(R (R (R Z5206 u84 84) u86 86) u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z5712 u36 36) u96 96),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z1369,(R u49 Z2595 49),Z3842⟩,⟨⟨(R u79 Z335 79),Z6659,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1512,(R Z2883 u24 24),Z4877⟩,⟨⟨(R u79 Z648 79),Z6998,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u38 Z1873 38),Z3194,(R (R Z5062 u84 84) u96 96)⟩,⟨⟨Z978,(R (R (R Z7275 u18 18) u82 82) u104 104),Z978,Z978⟩,(R (R Z2240 u108 108) u111 111),Z3467,(R (R (R Z5266 u84 84) u96 96) u124 124)⟩⟩,⟨⟨⟨Z149,(R Z5776 u36 36),Z149,Z149⟩,Z1401,Z2654,Z3881⟩,⟨⟨(R u1 Z414 1),(R Z6729 u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1552 u86 86) u96 96),(R u113 Z2955 113),(R Z4925 u84 84)⟩,⟨⟨Z706,(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),Z706,Z706⟩,(R u38 Z1936 38),(R Z3229 u118 118),Z5103⟩,⟨⟨Z1085,(R Z7650 u118 118),Z1085,Z1085⟩,Z2348,Z3613,(R (R Z5330 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6035 u18 18) u82 82),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R Z1445 u84 84) u96 96) u124 124),(R u49 Z2719 49),(R Z4472 u96 96)⟩,⟨⟨(R u15 Z518 15),(R Z6841 u104 104),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u113 (R u65 Z1704 65) 113),(R u63 Z3025 63),(R Z4964 u124 124)⟩,⟨⟨(R u79 Z743 79),(R (R Z7185 u18 18) u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u38 Z2033 38),(R u127 Z3259 127),(R Z5154 u36 36)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z7724 u108 108),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3686,(R (R Z5377 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5600 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1301,(R (R (R Z7825 u104 104) u108 108) u118 118),Z1301,Z1301⟩,(R u113 Z2540 113),Z3793⟩,⟨⟨(R Z295 u102 102),Z6547,(R Z295 u102 102),(R Z295 u102 102)⟩,Z1500,(R u127 Z2840 127),Z4762⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z6977 u108 108),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1814,(R u127 Z3151 127),(R Z5018 u36 36)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R u106 (R Z2184 u74 74) 106) u108 108),Z3357,(R (R Z5233 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5727 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1376,(R u49 Z2610 49),Z3860⟩,⟨⟨(R u79 Z344 79),(R Z6687 u108 108),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1516,(R u88 Z2903 88),Z4893⟩,⟨⟨(R u79 Z659 79),(R (R Z7017 u104 104) u108 108),(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z1919 u102 102),Z3201,(R Z5072 u84 84)⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,(R (R Z2266 u36 36) u42 42),Z3522,(R (R Z5274 u36 36) u84 84)⟩⟩,⟨⟨⟨Z174,(R Z5782 u36 36),Z174,Z174⟩,Z1405,(R Z2671 u36 36),(R Z3986 u86 86)⟩,⟨⟨(R u65 Z447 65),(R (R Z6749 u18 18) u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u127 (R u79 Z1595 79) 127),Z2966,(R Z4931 u84 84)⟩,⟨⟨Z717,(R (R Z7121 u74 74) u104 104),Z717,Z717⟩,(R u38 Z1940 38),(R u63 Z3239 63),(R Z5127 u96 96)⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R (R Z7671 u104 104) u118 118),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,(R u38 Z2368 38),Z3617,(R Z5339 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6099,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1465,(R u113 Z2744 113),(R Z4544 u96 96)⟩,⟨⟨(R u79 Z544 79),(R (R (R Z6884 u18 18) u74 74) u82 82),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u106 Z1752 106),(R u127 Z3062 127),(R Z4977 u124 124)⟩,⟨⟨(R u79 Z748 79),(R (R Z7192 u18 18) u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2083,(R u63 Z3265 63),Z5171⟩,⟨⟨Z1259,(R Z7730 u118 118),Z1259,Z1259⟩,(R u112 (R (R Z2503 u108 108) u111 111) 112),Z3703,(R Z5396 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5521 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1268,(R (R Z7749 u104 104) u108 108),Z1268,Z1268⟩,(R u113 Z2525 113),Z3729⟩,⟨⟨(R u65 Z238 65),(R (R Z6195 u18 18) u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1480,(R u38 Z2769 38),(R Z4580 u36 36)⟩,⟨⟨(R u79 Z556 79),(R (R Z6901 u18 18) u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1787 u36 36),Z3087,(R Z4989 u124 124)⟩,⟨⟨(R u15 Z760 15),(R (R Z7216 u18 18) u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u106 Z2110 106),(R u63 Z3273 63),(R Z5192 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5660 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1321,(R (R Z7832 u104 104) u118 118),Z1321,Z1321⟩,(R u49 Z2546 49),Z3823⟩,⟨⟨(R u15 Z309 15),Z6567,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1505,(R u127 Z2850 127),(R Z4796 u86 86)⟩,⟨⟨Z618,Z6988,Z618,Z618⟩,Z1854,(R u127 Z3163 127),Z5035⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2191,Z3420,(R (R Z5248 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5745 u96 96) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1389,(R u113 Z2632 113),Z3868⟩,⟨⟨(R u88 Z382 88),(R Z6711 u118 118),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1532,(R u49 Z2932 49),Z4913⟩,⟨⟨Z689,(R Z7032 u118 118),Z689,Z689⟩,(R u38 Z1927 38),Z3215,(R (R Z5078 u36 36) u86 86)⟩,⟨⟨Z1063,Z7633,Z1063,Z1063⟩,Z2327,Z3560,(R Z5304 u84 84)⟩⟩,⟨⟨⟨Z185,Z5825,Z185,Z185⟩,Z1410,(R Z2696 u84 84),(R Z4148 u96 96)⟩,⟨⟨Z471,(R (R (R Z6759 u18 18) u82 82) u108 108),Z471,Z471⟩,(R Z1630 u24 24),(R Z2991 u42 42),(R Z4938 u86 86)⟩,⟨⟨(R Z723 u74 74),(R (R Z7163 u74 74) u108 108),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1978,(R u127 Z3248 127),(R Z5140 u96 96)⟩,⟨⟨(R u88 Z1159 88),(R Z7705 u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u106 Z2381 106),Z3633,(R (R (R Z5363 u36 36) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5541 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1287,(R Z7753 u104 104),Z1287,Z1287⟩,(R u113 Z2529 113),Z3739⟩,⟨⟨(R u38 Z262 38),(R (R Z6211 u18 18) u82 82),(R u38 Z262 38),(R u38 Z262 38)⟩,Z1491,(R u63 Z2814 63),Z4682⟩,⟨⟨Z580,(R (R Z6907 u18 18) u82 82),Z580,Z580⟩,Z1797,Z3096,(R Z5004 u96 96)⟩,⟨⟨(R u15 Z766 15),(R (R Z7227 u18 18) u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u106 Z2116 106),Z3317,(R (R Z5200 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5701,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1340 u74 74) u82 82),(R u113 Z2570 113),Z3829⟩,⟨⟨(R u79 Z328 79),Z6627,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1509,Z2871,(R (R Z4857 u96 96) u124 124)⟩,⟨⟨(R u79 Z645 79),(R Z6994 u104 104),(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1869 u104 104) u108 108),Z3177,Z5055⟩,⟨⟨(R Z964 u84 84),(R (R (R Z7272 u18 18) u82 82) u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R Z2236 u108 108) u111 111),Z3456,(R (R Z5262 u84 84) u96 96)⟩⟩,⟨⟨⟨Z139,(R Z5763 u36 36),Z139,Z139⟩,Z1394,(R u113 Z2636 113),Z3878⟩,⟨⟨(R u88 Z396 88),Z6721,(R u88 Z396 88),(R u88 Z396 88)⟩,(R (R Z1548 u86 86) u96 96),(R u113 Z2947 113),(R (R Z4921 u84 84) u86 86)⟩,⟨⟨Z696,(R (R (R Z7041 u18 18) u74 74) u82 82),Z696,Z696⟩,(R u38 Z1932 38),(R Z3224 u118 118),(R Z5085 u86 86)⟩,⟨⟨(R Z1074 u86 86),(R Z7641 u118 118),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R Z2344 u111 111),Z3591,(R (R Z5312 u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5854,(R Z192 u84 84),(R Z192 u84 84)⟩,Z1414,Z2700,(R Z4310 u86 86)⟩,⟨⟨(R Z484 u42 42),(R Z6822 u104 104),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u49 (R u1 Z1679 1) 49),(R Z3013 u124 124),(R (R Z4950 u86 86) u124 124)⟩,⟨⟨(R u15 Z734 15),(R (R Z7176 u18 18) u82 82),(R u15 Z734 15),(R u15 Z734 15)⟩,(R (R Z2027 u104 104) u111 111),(R u127 Z3253 127),(R Z5149 u36 36)⟩,⟨⟨(R u88 Z1218 88),(R Z7714 u104 104),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u112 Z2390 112),Z3642,(R (R Z5372 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5584 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1295,(R (R Z7801 u104 104) u118 118),Z1295,Z1295⟩,(R u113 Z2533 113),Z3767⟩,⟨⟨Z275,(R Z6487 u118 118),Z275,Z275⟩,Z1496,Z2829,(R Z4749 u124 124)⟩,⟨⟨Z590,Z6972,Z590,Z590⟩,Z1809,(R u63 Z3127 63),(R (R Z5010 u96 96) u124 124)⟩,⟨⟨(R u79 Z789 79),(R (R Z7235 u18 18) u82 82),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u106 Z2170 106),Z3324,(R (R Z5207 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5714 u36 36) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1370,(R u49 Z2596 49),Z3847⟩,⟨⟨(R u79 Z340 79),(R Z6667 u118 118),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1513,(R Z2884 u24 24),Z4878⟩,⟨⟨(R u79 Z656 79),(R Z6999 u118 118),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1911,Z3195,(R (R Z5063 u36 36) u84 84)⟩,⟨⟨Z979,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z979,Z979⟩,Z2252,Z3506,(R (R Z5267 u84 84) u96 96)⟩⟩,⟨⟨⟨Z158,(R Z5778 u36 36),Z158,Z158⟩,Z1402,Z2665,Z3882⟩,⟨⟨(R u1 Z415 1),(R (R (R Z6731 u18 18) u74 74) u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u63 (R u15 Z1563 15) 63),(R u113 Z2956 113),(R (R Z4926 u84 84) u96 96)⟩,⟨⟨Z707,(R (R (R Z7052 u18 18) u74 74) u82 82),Z707,Z707⟩,(R u38 Z1937 38),(R u63 Z3234 63),(R Z5104 u96 96)⟩,⟨⟨Z1086,(R Z7665 u118 118),Z1086,Z1086⟩,(R u38 Z2356 38),Z3614,(R Z5334 u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6063,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1446 u84 84) u96 96) u124 124),(R u113 Z2738 113),(R Z4524 u96 96)⟩,⟨⟨(R u15 Z519 15),(R Z6846 u118 118),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3056 127),(R Z4968 u96 96)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u38 Z2034 38),(R u127 Z3261 127),(R (R Z5155 u36 36) u124 124)⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z7725 u108 108) u118 118),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,(R u63 (R u15 Z2421 15) 63),Z3690,(R (R Z5379 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5606 u96 96) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1304,(R (R Z7826 u104 104) u108 108),Z1304,Z1304⟩,Z2541,Z3794⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z6551 u108 108),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1501,(R u127 Z2841 127),(R (R Z4768 u84 84) u86 86)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z6980 u118 118),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1815,(R u127 Z3152 127),(R (R Z5019 u36 36) u124 124)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R (R u106 (R Z2185 u74 74) 106) u108 108),Z3378,(R (R Z5236 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5730 u96 96) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1381,(R u113 Z2621 113),Z3861⟩,⟨⟨(R u79 Z346 79),(R Z6695 u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1517,(R (R Z2906 u104 104) u118 118),(R Z4904 u84 84)⟩,⟨⟨(R u79 Z660 79),(R Z7018 u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z1920 u102 102),Z3203,(R Z5073 u86 86)⟩,⟨⟨(R (R Z993 u18 18) u24 24),(R (R (R Z7290 u18 18) u82 82) u118 118),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,(R (R (R Z2268 u36 36) u42 42) u48 48),Z3524,(R (R (R Z5275 u36 36) u84 84) u124 124)⟩⟩,⟨⟨⟨Z176,(R (R Z5786 u36 36) u124 124),Z176,Z176⟩,Z1406,Z2679,(R Z4008 u96 96)⟩,⟨⟨(R u65 Z449 65),(R (R Z6752 u18 18) u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u127 (R u79 Z1598 79) 127),Z2978,(R Z4932 u84 84)⟩,⟨⟨(R Z718 u74 74),(R (R Z7123 u74 74) u108 108),(R Z718 u74 74),(R Z718 u74 74)⟩,(R u38 Z1941 38),(R u63 Z3241 63),Z5135⟩,⟨⟨Z1129,(R Z7672 u104 104),Z1129,Z1129⟩,(R u112 (R u106 Z2375 106) 112),Z3618,(R (R Z5352 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6151 u74 74) u108 108),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1470,(R u113 Z2745 113),(R Z4552 u96 96)⟩,⟨⟨(R u79 Z545 79),(R Z6889 u74 74),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u106 Z1753 106),(R u127 Z3063 127),Z4978⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2104 u42 42),(R u63 Z3266 63),Z5178⟩,⟨⟨Z1260,Z7731,Z1260,Z1260⟩,(R u112 (R (R Z2504 u104 104) u111 111) 112),Z3704,(R Z5405 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15670 ok15670)
