import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s33496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 97860561813540) (lf 57349)) (node (lf 1319067) (lf 6862891436130552741904) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 8265069186607118663734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 105015709139000) (lf 7315742795) (lf 7315742795))) (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 9002893904764476096550) (lf 79791760605864921497911300)) (node (lf 32438747488267) (lf 10469212184) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717255) (lf 9298086864632337252424) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 1099000918718709842) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898509) (lf 109964249595928) (lf 1098979471933440056) (lf 44531361898509)) (node (lf 4094107685) (lf 7600842270470639566876) (lf 4094107685) (lf 4094107685)) (node (lf 12691792317210438467608) (lf 122604673597448) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 68727732019261) (lf 891787497708158984) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759285257) (lf 900825489529700416) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 963875879145439272) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 1099000914557960212) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3187075) (lf 6789149498030877360148) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3211591) (lf 108856349261860) (lf 1204363)) (node (lf 2214830105) (lf 95667175669776) (lf 2214830105) (lf 2214830105)) (node (lf 110514274869385) (lf 1008918479200059450) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930667) (lf 122610042732604) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 80396297311661228071944203) (lf 3309941) (lf 1098971775351881770) (lf 80396297311661228071944203)) (node (lf 1433647) (lf 1080963973643681816) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1080977173957705806) (lf 53331750363153) (lf 53331750363153)) (node (lf 1675407238955417700) (lf 7231754255613330292744) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1204243) (lf 900809546141335580) (lf 972888576092618812) (lf 1204243)) (node (lf 65424633258023) (lf 8855301932278463594524) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 1062954524547579912) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 909801896888844296) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959644179) (lf 1080973874818842696) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 131955086458920) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 122608834625572) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 7231952420594004721684) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 972888576092618788) (lf 9463472261)) (node (lf 1008911880453062800) (lf 7896107262643771342864) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410416455883) (lf 927853686309896256) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980484301) (lf 108858027147334) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731940491) (lf 89619861889040) (lf 7969876243231931924530) (lf 9731940491)) (node (lf 1433745) (lf 13422362648) (lf 1433745) (lf 1433745)) (node (lf 120410953375891) (lf 117661569302606) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023669) (lf 882780298319003656) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 117660831105064) (lf 1098986069003206724) (lf 7748434236364146507923)) (node (lf 1515577) (lf 8855364982673246896156) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 1062926485121916940) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138689183988937637950) (lf 76971182948364) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569877) (lf 1008919572671742019) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 7379562416274619760686) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 129749620613156) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 1062930883168141332) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 7453286337776762372134) (lf 13355835527)) (node (lf 56628540203047) (lf 8855364976076177129488) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 8855419045659984740416) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 1098989367538212938) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 112163273441296) (lf 990893079265771576) (lf 3154255887)) (node (lf 133603213598867) (lf 16107044888) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164807) (lf 138553095848026) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 765686708812726280) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910023) (lf 13087719478) (lf 1677910023) (lf 1677910023)) (node (lf 32439015923739) (lf 11677319208) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232406172) (lf 882810540257738772) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658067569) (lf 882782498147827724) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889489084564) (lf 1135024764781297750) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 47834058006599) (lf 131953073193006) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958119) (lf 1098983323848310826) (lf 1958119) (lf 1958119)) (node (lf 3162411) (lf 8707836061681529323540) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 972875381952888868) (lf 155655)) (node (lf 1826977) (lf 8264843985735028801552) (lf 1826977) (lf 1826977)) (node (lf 40136939708425) (lf 131953610063926) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 1098983324787834936) (lf 7181262891) (lf 7181262891))) (node (node (lf 79174032212100) (lf 3244397) (lf 1062940778772955174) (lf 79174032212100)) (node (lf 10994736881380117200906) (lf 1134992876326060056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998051014) (lf 131954818023496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 1098997064119607384) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 117658683621400) (lf 9002983986652628320312) (lf 10035172900632860393480)) (node (lf 7852204069) (lf 100066027552796) (lf 7852204069) (lf 7852204069)) (node (lf 14564384969) (lf 122604673794056) (lf 14564384969) (lf 14564384969)) (node (lf 68727329235005) (lf 972852292208787464) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846089) (lf 13087801408) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 112163608395816) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764448) (lf 105015306240036) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293443) (lf 9002758786880050085908) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 118753161871396) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 102264245534736) (lf 2214797329) (lf 2214797329)) (node (lf 14564270277) (lf 138550948364346) (lf 14564270277) (lf 14564270277)) (node (lf 1639378441600868458) (lf 129749620613180) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476787339) (lf 3219847) (lf 828760191998033970) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 1135009369000722456) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396644407632502259728) (lf 15034056800) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986896951) (lf 6567707497755597504520) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570256915) (lf 10940022812) (lf 129749620490300) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 7896107269240841109532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1099000913752653832) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606910172) (lf 1098953083654373384) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550643867) (lf 1671363) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 1080977167783411752) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 12818448420) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 7748461254658811691028) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3195219) (lf 134148203872292) (lf 13221601413)) (node (lf 352291) (lf 9298059812248247402512) (lf 352291) (lf 352291)) (node (lf 120410282221707) (lf 1135019269169315904) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211023) (lf 1004423676470984774) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940485) (lf 105564055560256) (lf 1098976173398556722) (lf 9731940485)) (node (lf 1581201) (lf 1135017065582231576) (lf 1581201) (lf 1581201)) (node (lf 981902380672499858) (lf 138552290541646) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105589) (lf 1062924286098178056) (lf 2105589) (lf 2105589))) (node (node (lf 15944596496389) (lf 138549404860456) (lf 1098987168514834502) (lf 15944596496389)) (node (lf 35737953558569) (lf 131951865233436) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766861) (lf 105013292859412) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105567) (lf 8117315066942334484492) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280076) (lf 1135020366734786638) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459205866317692932) (lf 918844286823890990) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1941733) (lf 860285396503117862) (lf 1941733) (lf 1941733)) (node (lf 3440927) (lf 9002893894868871446548) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 7231952430489609371686) (lf 7305658333200028598407)) (node (lf 819750800901554310) (lf 123154966773776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886822541) (lf 9298239982621621616704) (lf 130305886822541) (lf 130305886822541)) (node (lf 70926084186193) (lf 120959097602128) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5301985295) (lf 1008895936393117712) (lf 882806687403638840) (lf 5301985295)) (node (lf 1089973376418857106) (lf 1135030259721961496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191327264458147414166) (lf 8265123247394833252438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599027) (lf 9002812823478508863496) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 1080971125167358006) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 900819985864507432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 81370236452884) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 765693303332306964) (lf 8657969217) (lf 8657969217))) (node (node (lf 270363) (lf 1080987066810892384) (lf 270363) (lf 270363)) (node (lf 98531217821732469624815622) (lf 918839889314185270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 122607492366386) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 828753594659684388) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 882806686598234148) (lf 1138821)) (node (lf 1826971) (lf 900799095143464976) (lf 1826971) (lf 1826971)) (node (lf 48933703852101) (lf 7379562422871689527354) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726059) (lf 107758515421244) (lf 15906726059) (lf 15906726059))) (node (node (lf 109960827576454) (lf 3375473) (lf 9002812842170206535722) (lf 109960827576454)) (node (lf 12550758539) (lf 113254932480024) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 8265123239698251857992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1099000919389798492) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512712200) (lf 123158389325848) (lf 891820483057057852) (lf 10035389081661512712200)) (node (lf 7852236821) (lf 8264979100320919928860) (lf 7852236821) (lf 7852236821)) (node (lf 51133398278219) (lf 909832137216704520) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 7305793433487435923464) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252196339615170568) (lf 1080969474624847936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 532543) (lf 981894675969933352) (lf 532543) (lf 532543)) (node (lf 843877) (lf 12818284580) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 6789203541226405904404) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 891820483057057828) (lf 2483101701)) (node (lf 6509830161) (lf 105562780467216) (lf 6509830161) (lf 6509830161)) (node (lf 972888033719779464) (lf 918844288031850560) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980484331) (lf 107758515519556) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7969822200036403380274) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 12885426200) (lf 11745452175) (lf 11745452175)) (node (lf 63228026216531) (lf 1008923977966157910) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023655) (lf 666607517010395144) (lf 2023655) (lf 2023655))) (node (node (lf 10403094675) (lf 1134996726765027356) (lf 1098997064119550012) (lf 10403094675)) (node (lf 101717107859607) (lf 9298059818845317169180) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 122604942032908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 666609713080860684) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 119860459233370) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 15033172008) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925315) (lf 122609640030244) (lf 1925315) (lf 1925315)) (node (lf 3490067) (lf 9002839851673342902292) (lf 3490067) (lf 3490067)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 1099008059235991588) (lf 2617319431)) (node (lf 1466531) (lf 981896878617214992) (lf 1466531) (lf 1466531)) (node (lf 8043708269824413548682) (lf 9298086860234290741312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194347) (lf 111063492853834) (lf 16175194347) (lf 16175194347))) (node (node (lf 13758505101) (lf 702640711203520528) (lf 9003001997752602951730) (lf 13758505101)) (node (lf 131954281660560) (lf 123158993305624) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 9298167932724164952142) (lf 1761367) (lf 1761367)) (node (lf 16443449529) (lf 747672308961034248) (lf 16443449529) (lf 16443449529))) (node (node (lf 85771907383428) (lf 11677319203) (lf 1062968266563715152) (lf 85771907383428)) (node (lf 4362543129) (lf 8265123215508996046876) (lf 4362543129) (lf 4362543129)) (node (lf 123709890863261) (lf 1004393986301149204) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056415) (lf 7231952416195958210572) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230805) (lf 15033983072) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840344261) (lf 13691633710) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 1004423674323501094) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 9002920916466635718676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541129293829) (lf 3408225) (lf 9002839861568947552294) (lf 22541129293829)) (node (lf 8486322024707295297670) (lf 8265123208911926280208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464460) (lf 981896882375311432) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657395039200723024) (lf 129749620613200) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13892722831) (lf 89620666875928) (lf 891813886658396216) (lf 13892722831)) (node (lf 3825623061) (lf 900805692213231644) (lf 3825623061) (lf 3825623061)) (node (lf 1777753) (lf 107764958093380) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 7453313342881852227592) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 112162669617210) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 864793387331960872) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 972858889748545556) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 882786895388770324) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 702640708586242064) (lf 221207) (lf 221207)) (node (lf 127008023060679) (lf 9298023804341949300790) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 972882534818578482) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 972868784883023908) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 990893079265738788) (lf 1138823)) (node (lf 1564815) (lf 1008885487810969616) (lf 1564815) (lf 1564815)) (node (lf 12101460473106039095304) (lf 8265006138411358617658) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16846250155) (lf 6375997500) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3506545) (lf 882798990016872490) (lf 2885787659)) (node (lf 1941675) (lf 11677319192) (lf 1941675) (lf 1941675)) (node (lf 62128917192783) (lf 13826097230) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 5460866824533992112136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940489) (lf 89620666974236) (lf 1098986069003108412) (lf 9731940489)) (node (lf 11363716799950965997588) (lf 7600923335263932383260) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 121510733439179) (lf 945830694914506760) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 8707745983091911983112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1946378259) (lf 13423370312) (lf 1946378259) (lf 1946378259)) (node (lf 1581247) (lf 113263388508200) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 107758515421220) (lf 942187) (lf 942187)) (node (lf 3440907) (lf 801722102901522452) (lf 3440907) (lf 3440907)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 1098986069003108388) (lf 4630618117)) (node (lf 15100813469) (lf 9298023783451228373008) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 8043681241621995257920) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177933) (lf 1098986069003329604) (lf 16175177933) (lf 16175177933))) (node (node (lf 1206973497100812292) (lf 3408255) (lf 972875381952970802) (lf 1206973497100812292)) (node (lf 16040452239) (lf 1080969471201902616) (lf 16040452239) (lf 16040452239)) (node (lf 12470512451469747699730) (lf 1135026966556016730) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880247) (lf 765686706262540296) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 13691543592) (lf 7969885260326791331908) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1008918477186793500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 105012756348940) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 9002677717688710758412) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 131955087138928) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 1008926169741606952) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 120959097602084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 81369229656084) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 765703201487142950) (lf 10134560903)) (node (lf 1368103) (lf 113259361976336) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 131954281152576) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 1004421477716131914) (lf 16040943823) (lf 16040943823))) (node (node (lf 7526974222789667537028) (lf 837759150552727568) (lf 909828284765143096) (lf 7526974222789667537028)) (node (lf 92487031319406406267060242) (lf 1080977167783411736) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 65426781003799) (lf 131955757547606) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153056760913395896) (lf 8707610875103090622472) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 85771907383428) (lf 837769597188259894) (lf 1099008059235991632) (lf 85771907383428)) (node (lf 12886417590) (lf 864786790262095912) (lf 12886417590) (lf 12886417590)) (node (lf 1008927827197264028) (lf 1004403881905946644) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023615) (lf 9002839847275296391180) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682637) (lf 16912769148) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412634141899923931268) (lf 9298086850338686091310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 860288695306485802) (lf 7986798663) (lf 7986798663)) (node (lf 3162407) (lf 1098959680724140052) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 990883183661121574) (lf 40134926016521)) (node (lf 31338833158153) (lf 85764591550488) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806791) (lf 7896134315027861192776) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974509) (lf 1004421478253002834) (lf 1974509) (lf 1974509))) (node (node (lf 13892706439) (lf 100066497314840) (lf 7969903268128231079992) (lf 13892706439)) (node (lf 7852236851) (lf 1008892084880736284) (lf 7852236851) (lf 7852236851)) (node (lf 53332287234073) (lf 666607518017028104) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846119099) (lf 8117396129536604045320) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 981886984287633466) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998013082) (lf 900825483422728232) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555800609) (lf 1062930883168428052) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105537) (lf 972858889278357524) (lf 2105537) (lf 2105537))) (node (node (lf 516119) (lf 112159849906192) (lf 516119) (lf 516119)) (node (lf 8486466157489772093634) (lf 8265042165009354391606) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876169) (lf 105015708975160) (lf 1876169) (lf 1876169)) (node (lf 3522871) (lf 909820588183601188) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 882803388063301668) (lf 90117)) (node (lf 1319063) (lf 7084252365015470014480) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 8855364996966898057270) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 101161445752888) (lf 7315742763) (lf 7315742763))) (node (node (lf 79791760605869319544422404) (lf 3424615) (lf 891803991053746214) (lf 79791760605869319544422404)) (node (lf 58827831894059) (lf 963856087935844376) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813078204559) (lf 117661166649416) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 1004423677678944344) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361898505) (lf 13691543576) (lf 9002956965054864048184) (lf 44531361898505)) (node (lf 4094107669) (lf 95667980976156) (lf 4094107669) (lf 4094107669)) (node (lf 1549291054346862616) (lf 860288693024784392) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 70926889558125) (lf 909801896486076424) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48929945329673) (lf 112163072270400) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124061) (lf 1008911876090232872) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471083827036192) (lf 105014500835364) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3219847) (lf 747678906030800916) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3227975) (lf 111055640952868) (lf 1335435)) (node (lf 2214830097) (lf 7379517363785671557136) (lf 2214830097) (lf 2214830097)) (node (lf 14564270279) (lf 1135019268766662714) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930661) (lf 120952655151164) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9597722763) (lf 3252619) (lf 7969876238833885413418) (lf 9597722763)) (node (lf 25841409253391) (lf 864793387331960856) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843385361) (lf 1135020369486250062) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549875) (lf 630578719991365640) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 112161126055964) (lf 1098989367538040892) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 9298023790048298139676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139035) (lf 1062924286098661384) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345131228) (lf 7969903241739952013320) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 113263389204558) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 138552156323880) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 111063492804644) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 7305739396888977145876) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3260753) (lf 118753162035236) (lf 10000343173)) (node (lf 1335331) (lf 8043681215233716191248) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 13691781184) (lf 129206509478091) (lf 129206509478091)) (node (lf 9298240007368016167116) (lf 945864779774967878) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112709673787531) (lf 89620667195420) (lf 9002893911361545863218) (lf 112709673787531)) (node (lf 1974447) (lf 981894675969933336) (lf 1974447) (lf 1974447)) (node (lf 133605092909203) (lf 119860592590926) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896633) (lf 891787497707962376) (lf 16577896633) (lf 16577896633))) (node (node (lf 1220629) (lf 119857706909736) (lf 8707836088069808390212) (lf 1220629)) (node (lf 4362543159) (lf 117658213859356) (lf 4362543159) (lf 4362543159)) (node (lf 123709890977997) (lf 1098983321835044876) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105595) (lf 972854491231846412) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569869) (lf 1008919579315667022) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 105564793733166) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 134153237332004) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 1098959680723976212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 801731998506172454) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 9298086833846011674640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 9298140903429819285568) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855513644349823500462) (lf 115455096930384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 927831143100301328) (lf 1062950674377441336) (lf 5301739535)) (node (lf 837769598262853778) (lf 16912449560) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211661586583) (lf 131956428636256) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 6789203534629336137736) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 981884785264377910) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 981880382318559272) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 891794096455729172) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 972854491232206860) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489084556) (lf 1008926174237950042) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768226848834) (lf 138550143057966) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2023655) (lf 860288695843356722) (lf 2023655) (lf 2023655)) (node (lf 3244331) (lf 9002983966861419020308) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 990889780730806308) (lf 155659)) (node (lf 1269911) (lf 8855139796094808195088) (lf 1269911) (lf 1269911)) (node (lf 48933703852103) (lf 138550679928886) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960235) (lf 1098979471933562936) (lf 16040960235) (lf 16040960235))) (node (node (lf 900799099506311300) (lf 3309933) (lf 1098969576328790054) (lf 900799099506311300)) (node (lf 12550791339) (lf 105557411561496) (lf 12550791339) (lf 12550791339)) (node (lf 999912930287337614) (lf 138551887888456) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 1099000919121363032) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389073414974177288) (lf 117660831105048) (lf 8707854095871248138296) (lf 10035389073414974177288)) (node (lf 7852204053) (lf 9297978754052024352796) (lf 7852204053) (lf 7852204053)) (node (lf 15101272265) (lf 882780300131205128) (lf 15101272265) (lf 15101272265)) (node (lf 68726792364093) (lf 990866690986704904) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84626873552489231146975240) (lf 963875884313002048) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389140541) (lf 927851479636181032) (lf 8389140541) (lf 8389140541)) (node (lf 9445746397716005191840) (lf 122607492284452) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3318163) (lf 6789167512429386874900) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3162443) (lf 120952453562404) (lf 1089541)) (node (lf 4362346521) (lf 7379562399781945344016) (lf 4362346521) (lf 4362346521)) (node (lf 119310502109321) (lf 9298122885732774887482) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639378441399517284) (lf 134153237332028) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11476885643) (lf 3375485) (lf 7231952437086679138354) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 900825483422728216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716465226540187664) (lf 16107798640) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986798647) (lf 6789068426640514777096) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570453523) (lf 981874339434151964) (lf 134148203872316) (lf 5570453523)) (node (lf 101717107957927) (lf 8043681221830785957916) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 860268902083624972) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054703836) (lf 8117540244724680163336) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698127515) (lf 117661435715670) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 1135020364117164072) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 6375997476) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 7969822183543728963604) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 990910671452045348) (lf 13221666949)) (node (lf 417827) (lf 927853683088670736) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 113262583201856) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 1062958370959122502) (lf 7584210991) (lf 7584210991))) (node (node (lf 112709673787525) (lf 13691543619) (lf 9002956961756329164850) (lf 112709673787525)) (node (lf 1974465) (lf 113263388508184) (lf 1974465) (lf 1974465)) (node (lf 1089988771729391762) (lf 8265105228598277226574) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248985273) (lf 1098953083654012936) (lf 17248985273) (lf 17248985273))) (node (node (lf 1946361877) (lf 900815587818102830) (lf 8117540278809540624454) (lf 1946361877)) (node (lf 35737953558553) (lf 138548935098396) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733389981) (lf 81370236092436) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105535) (lf 801717703512834060) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663780156267462668) (lf 14362894422) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940559313576148996) (lf 109962840309806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2007269) (lf 801731999512805414) (lf 2007269) (lf 2007269)) (node (lf 3473695) (lf 7969885233938512265236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3293533) (lf 828753596270444582) (lf 1122313)) (node (lf 1035927981531652258) (lf 131951059927056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1062970472097464516) (lf 927853686846767176) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657395039200723052) (lf 120952655151184) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 7969876246530466807864) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 783712100156768284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 8855446079352376918102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 828737102253850632) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175943) (lf 1135007172595253302) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124557991190806554) (lf 112162400288808) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778319) (lf 945837291984273428) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 801722100888141844) (lf 8657838145) (lf 8657838145))) (node (node (lf 270359) (lf 1080987068958376032) (lf 270359) (lf 270359)) (node (lf 118211393167559) (lf 105565330604086) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 882810542271004722) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 91263491948580) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 891813885987192868) (lf 1204357)) (node (lf 1237135) (lf 112159850037264) (lf 1237135) (lf 1237135)) (node (lf 44535120437257) (lf 918839889582620730) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 122608700391484) (lf 16040943819) (lf 16040943819))) (node (node (lf 109960827576452) (lf 3408241) (lf 828755793951522858) (lf 109960827576452)) (node (lf 15772115115) (lf 327704) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412361) (lf 8855446071655795523656) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315731) (lf 1099008064269221996) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 131952334995480) (lf 107757508788284) (lf 9731956877)) (node (lf 7852040213) (lf 8855274910680699322396) (lf 7852040213) (lf 7852040213)) (node (lf 104576584825608357357961290) (lf 909801897895477256) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792886373586534460) (lf 7453367386077380771848) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107210760) (lf 1135012670153392192) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 1008916274136809512) (lf 516155) (lf 516155)) (node (lf 876645) (lf 6375833636) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 801722101559345172) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 107757508788260) (lf 4630585349)) (node (lf 6510092321) (lf 8043645186436697161744) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 7600959383852160712768) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 972885278027612228) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 3539325) (lf 9002839868166017318962) (lf 1155085)) (node (lf 16040452267) (lf 963875879145439256) (lf 16040452267) (lf 16040452267)) (node (lf 50033618214931) (lf 1080981572004216918) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023639) (lf 7969660047360073564168) (lf 2023639) (lf 2023639))) (node (node (lf 12013707411) (lf 102265520603176) (lf 1098999263142838332) (lf 12013707411)) (node (lf 100617327796375) (lf 13691486236) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 122604942229516) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 6789068428839538032652) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 123158993854560) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 16107044904) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 118760074313764) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 882786895388966932) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 6567806593440074252326) (lf 4764803079)) (node (lf 2751766533) (lf 1008918476381487120) (lf 2751766533) (lf 2751766533)) (node (lf 8634004080183119200394) (lf 117660629778496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 111057050402890) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 89619861667856) (lf 9003074055346641010738) (lf 10537246853)) (node (lf 1466419) (lf 131955086458904) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 9298239990318203011150) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105561) (lf 7305658325498614562824) (lf 2105561) (lf 2105561))) (node (node (lf 85771907383428) (lf 11678277678) (lf 1098997064119550032) (lf 85771907383428)) (node (lf 3825541145) (lf 8855446047466539712540) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 860285395295158292) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 828739302619283468) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230797) (lf 16107462768) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713432342661) (lf 1008918478394753070) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 1098983323579875366) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 972858889278717972) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 909818389160493094) (lf 22541666164741)) (node (lf 31338833174565) (lf 8855446040869469945872) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472097415308) (lf 1008918480139583560) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657395039200706640) (lf 134148203995216) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 11745222795) (lf 10939072536) (lf 7969885253729721565240) (lf 11745222795)) (node (lf 7852204083) (lf 112160655343644) (lf 7852204083) (lf 7852204083)) (node (lf 53332287348809) (lf 118760074371160) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315707) (lf 828737103596027912) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 112163273785402) (lf 14429642899) (lf 14429642899)) (node (lf 855786745484361882) (lf 12482723880) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 1004421474092253204) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 891794094777729044) (lf 17249050817) (lf 17249050817))) (node (node (lf 221199) (lf 79167521751056) (lf 221199) (lf 221199)) (node (lf 118210990497927) (lf 918844287360761910) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974503) (lf 1004423675128807474) (lf 1974503) (lf 1974503)) (node (lf 3359031) (lf 1062940778772611108) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1062950674377408548) (lf 1204359)) (node (lf 1826959) (lf 1080943082922639376) (lf 1826959) (lf 1826959)) (node (lf 12101460473106039078920) (lf 8855301948771138011194) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15772246187) (lf 14965932092) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3539313) (lf 909820588183748650) (lf 5033271307)) (node (lf 15906201741) (lf 900819985864507416) (lf 15906201741) (lf 15906201741)) (node (lf 53331750412305) (lf 963883583645859918) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 630578717038575624) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 819744752848519196) (lf 108857020432444) (lf 10805715085)) (node (lf 1499191) (lf 105563585773596) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 972852292678778888) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719085) (lf 9002893888271801679880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946378251) (lf 963880284506996808) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 1671208) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 122608700391460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 7969795161945964691476) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 108857020432420) (lf 2483200005)) (node (lf 12953329809) (lf 918844284810625040) (lf 12953329809) (lf 12953329809)) (node (lf 12175328513094792527882) (lf 8265042170506912530496) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104127590605) (lf 1099000917779185732) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1206980094371930122) (lf 3441023) (lf 990889780730888242) (lf 1206980094371930122)) (node (lf 131403384971431) (lf 1135012667535654936) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512453668770955282) (lf 1080987069562355808) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781975) (lf 801715503818375176) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 113260637044776) (lf 7969903274725300846660) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1135019266753396764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 76972189941772) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 828739301008506892) (lf 974959) (lf 974959))) (node (node (lf 15944730714125) (lf 138552156643452) (lf 15944730714125) (lf 15944730714125)) (node (lf 680003) (lf 1080987063388209192) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 120952655151140) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 945837291111677972) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 6789203551122010554406) (lf 11208302727)) (node (lf 30239724216359) (lf 7896134284241535614992) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871749) (lf 138551351017536) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 1004423676739420234) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 864780748316999696) (lf 101160438956088) (lf 1171471)) (node (lf 102816619585683) (lf 14362001432) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 138552827412566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 9002758780282980319240) (lf 2056315) (lf 2056315))) (node (node (lf 10470203524) (lf 864791194952532022) (lf 10470203524) (lf 10470203524)) (node (lf 1531963) (lf 900815587817930792) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 105013293056020) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 882782497342455820) (lf 1958111) (lf 1958111))) (node (node (lf 121506572181645) (lf 1008923975214694486) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 117659421818926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 105014769614890) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 7969939277134040809492) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 1062940778772791334) (lf 40134926082057)) (node (lf 1333096278779019272) (lf 837755296490422296) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 100949364644900102929465414) (lf 8043708267617806041160) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2105585) (lf 1004423677276291154) (lf 2105585) (lf 2105585))) (node (node (lf 13892968591) (lf 107214597963800) (lf 972878680488017976) (lf 13892968591)) (node (lf 3422855189) (lf 1080949679992406044) (lf 3422855189) (lf 3422855189)) (node (lf 1549291054346977352) (lf 1004384089891045384) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9298289549712696230074) (lf 8707691939896383438856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 963870385950048390) (lf 1008908582051905594) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 112163071459368) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010280529) (lf 1098959680724000788) (lf 70925010280529) (lf 70925010280529)) (node (lf 17248952545) (lf 990873288056274964) (lf 17248952545) (lf 17248952545))) (node (node (lf 778263) (lf 9663873040) (lf 778263) (lf 778263)) (node (lf 7896134315035445444742) (lf 8855337975369133785142) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974473) (lf 122607895019576) (lf 1974473) (lf 1974473)) (node (lf 3359035) (lf 93463857414180) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 891810587452260388) (lf 155653)) (node (lf 1319055) (lf 7379400270195359711248) (lf 1319055) (lf 1319055)) (node (lf 44535120453701) (lf 119858981978166) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960523) (lf 1004423675531460664) (lf 7449960523) (lf 7449960523))) (node (node (lf 110510650499207) (lf 3506535) (lf 972868784883367974) (lf 110510650499207)) (node (lf 10994736881380318601250) (lf 1008892084880637976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532717199) (lf 119860189937736) (lf 131405532717199) (lf 131405532717199)) (node (lf 111830139851395719213236274) (lf 1062968266563772504) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 44531361882121) (lf 113262784528408) (lf 8117540271112959230008) (lf 44531361882121)) (node (lf 7852236857) (lf 7895990175650529263644) (lf 7852236857) (lf 7852236857)) (node (lf 123709622509769) (lf 1004403881100640264) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329366109) (lf 74772159889416) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48932092846101) (lf 927847087293972544) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107771) (lf 1080969471201902632) (lf 8389107771) (lf 8389107771)) (node (lf 141302345474265) (lf 122606686879780) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227907) (lf 7969741118750436147220) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3260743) (lf 5369200676) (lf 1335443)) (node (lf 4362346525) (lf 100065222246416) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125705) (lf 123157785346106) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429788193594314408036) (lf 122610311200828) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3449251) (lf 9002920928561263624234) (lf 10403029131)) (node (lf 61026049810471) (lf 900822184887795736) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 14362968150) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549861) (lf 8117197971152999383048) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570207763) (lf 112163273539612) (lf 118753162035260) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 7600959364060951412764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 1098983321566609416) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975724) (lf 972852292208951304) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537361555) (lf 113263389466702) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 13825065000) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 111057050353700) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 7453313349478921994260) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3293521) (lf 120952453726244) (lf 13221568645)) (node (lf 303139) (lf 8265042144118633463824) (lf 303139) (lf 303139)) (node (lf 113813212455051) (lf 1008918479602712640) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 972886377539240006) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 10939293736) (lf 9002902918560800620594) (lf 10537246859)) (node (lf 12953444497) (lf 1008916274136809496) (lf 12953444497) (lf 12953444497)) (node (lf 133605361344659) (lf 123159127523406) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023641) (lf 74772159692808) (lf 2023641) (lf 2023641))) (node (node (lf 1677893651) (lf 123156241842216) (lf 9003074065242245660740) (lf 1677893651)) (node (lf 3825655849) (lf 119857237147676) (lf 3825655849) (lf 3825655849)) (node (lf 139103322218715) (lf 1098955282677751820) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 6789149493632830849036) (lf 2105591) (lf 2105591))) (node (node (lf 85835946946058649289785356) (lf 1080977171206242382) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 134148203995172) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 882786896194338836) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 9002812839971183280166) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 117657408552976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629957) (lf 8855446067257749012544) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 122609640030288) (lf 1974385) (lf 1974385))) (node (node (lf 3154239499) (lf 10939924496) (lf 1098979471933276216) (lf 3154239499)) (node (lf 1089973376620322978) (lf 1135024762163740696) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116066455) (lf 138553498501216) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255332411) (lf 801715504489578504) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 1008906383028650038) (lf 5838675991) (lf 5838675991)) (node (lf 67623924883483) (lf 1008901980485435432) (lf 67623924883483) (lf 67623924883483)) (node (lf 794719) (lf 1004411578487455764) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 990868890010124300) (lf 8658067521) (lf 8658067521))) (node (node (lf 990878240020267148) (lf 1080983768276009050) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98530627489893313900199942) (lf 102266795671606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892551) (lf 1004403883919212594) (lf 1892551) (lf 1892551)) (node (lf 3309867) (lf 9003074038853966594068) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 1098976173398310948) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 9297861653864642740240) (lf 1269903) (lf 1269903)) (node (lf 44535120453641) (lf 8265105215404137693238) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846266603) (lf 1099000916973879352) (lf 16846266603) (lf 16846266603))) (node (node (lf 900799099506311300) (lf 3342701) (lf 8117540261217354580006) (lf 900799099506311300)) (node (lf 11745452171) (lf 109955994943512) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998050958) (lf 8265105225299742343240) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 1062970465587028060) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389081661512728588) (lf 119857706909720) (lf 9003002001051137835064) (lf 10035389081661512728588)) (node (lf 4093943829) (lf 7379535384781250838556) (lf 4093943829) (lf 4093943829)) (node (lf 123159866687688) (lf 891817738707189768) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658419772) (lf 1062924286098374664) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054144109948558278664) (lf 981890282822516800) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723839311901) (lf 13422362664) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 105015708942372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 765693304540315668) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3195211) (lf 129749620326436) (lf 872488965)) (node (lf 6509830169) (lf 918839886764048400) (lf 6509830169) (lf 6509830169)) (node (lf 13490495625) (lf 9298167921729048674362) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441600868452) (lf 134155384815676) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13624369291) (lf 3391869) (lf 7305739413381651562546) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 112163071459352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716473473078771728) (lf 16913105020) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986667575) (lf 666607515668217864) (lf 7986667575) (lf 7986667575))) (node (node (lf 82814444134824463330082835) (lf 1008895937198424092) (lf 990910671452045372) (lf 82814444134824463330082835)) (node (lf 101717107957911) (lf 8265042150715703230492) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 105012755988492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204256988) (lf 8707836055084459556872) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12550627475) (lf 117661435977814) (lf 12550627475) (lf 12550627475)) (node (lf 12953526433) (lf 14362001448) (lf 12953526433) (lf 12953526433)) (node (lf 1892515) (lf 115461539381284) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 8117396136133673811988) (lf 3522833) (lf 3522833)))) (node (node (node (lf 882786900221427845) (lf 3277139) (lf 1098997064119549988) (lf 882786900221427845)) (node (lf 1368227) (lf 13691387920) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 8265069192104676802624) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449927727) (lf 1098987168514957382) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537279629) (lf 107212047581200) (lf 8117540267814424346674) (lf 10537279629)) (node (lf 1974417) (lf 1671192) (lf 1974417) (lf 1974417)) (node (lf 1089990970752647314) (lf 8265123242996786741326) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2007257) (lf 6272640657369000624136) (lf 2007257) (lf 2007257))) (node (node (lf 1946329093) (lf 900827139535339566) (lf 8117540281008563880010) (lf 1946329093)) (node (lf 31339772715033) (lf 8265105201110486532124) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766813) (lf 122605478903828) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 9002812825677532119052) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736230924) (lf 14631067738) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940559313576148996) (lf 8265042160611307880494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876165) (lf 860288695038050342) (lf 1876165) (lf 1876165)) (node (lf 3490079) (lf 9002902902068126203924) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 7969822193439333613606) (lf 22541129293831)) (node (lf 1035923583015338118) (lf 138548129792016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990904631520952460) (lf 13691846728) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792662171728) (lf 122610311200848) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9731956871) (lf 1080971122617221136) (lf 8707746009480191049784) (lf 9731956871)) (node (lf 4094107699) (lf 837755296490520604) (lf 4094107699) (lf 4094107699)) (node (lf 9076798002144061472918) (lf 9298167937122211463254) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599003) (lf 7231952413996934955016) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659591) (lf 864793393975787578) (lf 5838659591) (lf 5838659591)) (node (lf 102816351084699) (lf 927841584031383592) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 1004418175557320724) (lf 1843423) (lf 1843423)) (node (lf 2105597) (lf 828743699055018004) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 1135030262339436640) (lf 270351) (lf 270351)) (node (lf 127007486189767) (lf 8265006136212335362102) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 97862910869554) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 882796790993436708) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 101160438923300) (lf 1335429)) (node (lf 1564823) (lf 927820693310341136) (lf 1564823) (lf 1564823)) (node (lf 48933166948361) (lf 7600923351756606799930) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 122608834625596) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3457393) (lf 7453313361573549899818) (lf 1138699)) (node (lf 8633913991695749628042) (lf 117653515862040) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434569) (lf 9298167929425630068808) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315699) (lf 1099008059235991647) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956873) (lf 131954482479128) (lf 972885277557686332) (lf 9731956873)) (node (lf 11363464596172407341076) (lf 9297996768450533867548) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 104576584825608357357961242) (lf 105012487913480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 882780299124572168) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107194376) (lf 112163609141320) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516151) (lf 1080973869248479272) (lf 516151) (lf 516151)) (node (lf 942181) (lf 14965768228) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 7231925398996240449556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 972885277557686308) (lf 1409392645)) (node (lf 10805813393) (lf 8265006115321614434320) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 109964048269376) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 1004423676336767044) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944059559941) (lf 3359103) (lf 882803388063383602) (lf 15944059559941)) (node (lf 11745419407) (lf 981890277923356696) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668972421186) (lf 1008926176989413466) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023607) (lf 8117233999950018412552) (lf 2023607) (lf 2023607))) (node (node (lf 14161191059) (lf 105564055535656) (lf 1099008059235991612) (lf 14161191059)) (node (lf 135801968418983) (lf 963882480913006620) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 891817738975625228) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 666609714691473420) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 123158994116704) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 16912449576) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 118753631862820) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 891794094777925652) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3178841) (lf 765703200144965670) (lf 4765048839)) (node (lf 6778331173) (lf 1080976070419546128) (lf 6778331173) (lf 6778331173)) (node (lf 8634058123378647646346) (lf 119859653066816) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194319) (lf 122609103142986) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758472325) (lf 107212047712272) (lf 882806686598266936) (lf 13758472325)) (node (lf 3959873587) (lf 13825064984) (lf 3959873587) (lf 3959873587)) (node (lf 65426915254343) (lf 119861129461846) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105529) (lf 747672310303211528) (lf 2105529) (lf 2105529))) (node (node (lf 10470203538) (lf 1008913530592428078) (lf 1062970465587003472) (lf 10470203538)) (node (lf 35737953443865) (lf 9298167905236374257692) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053652125) (lf 1004400583371014164) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023663) (lf 7969822179145682452492) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 16107044931) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878649893058) (lf 113261375242286) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 1098969576328912934) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 990873288056635412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 91264834306086) (lf 22541666230281)) (node (lf 22542605918217) (lf 9298167898639304491024) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1080976074177642568) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 134155384815696) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706443) (lf 13086556184) (lf 9002902921859335503928) (lf 13892706443)) (node (lf 4094058533) (lf 927827290380107804) (lf 4094058533) (lf 4094058533)) (node (lf 53332287348761) (lf 122610311200831) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 7748461248061741924360) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 927843788759089210) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 1008908577555300392) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 1004423673115541524) (lf 1843297) (lf 1843297)) (node (lf 2105585) (lf 909808493555646484) (lf 2105585) (lf 2105585))) (node (node (lf 778267) (lf 864770297587499024) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 7600959378354602573878) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892553) (lf 1098983324385181746) (lf 1892553) (lf 1892553)) (node (lf 3424567) (lf 1098969576328445988) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1098979471933243428) (lf 1335431)) (node (lf 8191210140627507527822) (lf 1134986279256391696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119310502125765) (lf 9298059835337991585850) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444023324234301610) (lf 122609640030268) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885902347) (lf 3424627) (lf 93463857561642) (lf 2885902347)) (node (lf 1941645) (lf 12214255640) (lf 1941645) (lf 1941645)) (node (lf 62127843434513) (lf 981897982155374670) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566579) (lf 6789032397843495747592) (lf 8389566579) (lf 8389566579))) (node (node (lf 10805715081) (lf 837759151358033948) (lf 972886377069330492) (lf 10805715081)) (node (lf 31339772796967) (lf 8043645193033766928412) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 990896930509520904) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 891787498379329544) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959660571) (lf 1008916278633300040) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 117661435084840) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 108864469516324) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 9002812830075578630164) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 972886377069330468) (lf 4630683653)) (node (lf 15100813457) (lf 7600959357463881646096) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519691862294538) (lf 8855337980866691924032) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484325) (lf 909835989198389318) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206980094170578948) (lf 3506559) (lf 1062947375842558002) (lf 1206980094170578948)) (node (lf 8781505959233624260750) (lf 112163608395800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 1135030265090900064) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 828737101985251336) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 113262784528424) (lf 972885277557784644) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 7896134290838605381660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846489067610) (lf 1004423672578670604) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 974943) (lf 76969840771084) (lf 974943) (lf 974943))) (node (node (lf 33537050976269) (lf 138552156905596) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 1135030259721961512) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 122610311200804) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 972858889278554132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 801731997163995174) (lf 13355786375)) (node (lf 25841275035655) (lf 8043708236831480463376) (lf 25841275035655) (lf 25841275035655)) (node (lf 112713566560397) (lf 8265105220901695832128) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 1062960575552520266) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 900827137522073616) (lf 945857082320977976) (lf 1140973579)) (node (lf 133603213631667) (lf 14630469656) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748167) (lf 123159932829786) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615731) (lf 6789167505832317108232) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 900827140072210486) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 112161863352360) (lf 33539064487979) (lf 33539064487979)) (node (lf 9298167940976811278492) (lf 81370236289044) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1958079) (lf 76971183144972) (lf 1958079) (lf 1958079))) (node (node (lf 720662262378037388) (lf 1008923977362178134) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026932878448541828) (lf 119858445107246) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 1004423674591936554) (lf 6912794663) (lf 6912794663)) (node (lf 3375401) (lf 9002956945263654748180) (lf 3375401) (lf 3375401)))) (node (node (node (lf 79790579942186610048679940) (lf 3162467) (lf 1098969576328626214) (lf 79790579942186610048679940)) (node (lf 1333096278779002888) (lf 864776894657298456) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 100949364644900102929465358) (lf 8265069196502723313736) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 1062964968028889170) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 102265520603160) (lf 990893079265935416) (lf 7600842263877932630150)) (node (lf 7852154917) (lf 1134992876326158364) (lf 7852154917) (lf 7852154917)) (node (lf 12691792317210438467608) (lf 105012487553032) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072701) (lf 9002839845076273135624) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346069) (lf 1080966176089964602) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575931) (lf 927847081589604392) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471084095537232) (lf 1098983322371915796) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17248821441) (lf 1062930883167944724) (lf 17248821441) (lf 17248821441))) (node (node (lf 778255) (lf 1008885487810838544) (lf 778255) (lf 778255)) (node (lf 8486430125394151096454) (lf 13691699254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131956832239816) (lf 891817741928415288) (lf 131956832239816) (lf 131956832239816)) (node (lf 3391803) (lf 972870983906312228) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 97861903990820) (lf 90119)) (node (lf 1564833) (lf 85771570872336) (lf 1564833) (lf 1564833)) (node (lf 48933166964805) (lf 123157516910646) (lf 48933166964805) (lf 48933166964805)) (node (lf 8255266891) (lf 1062954527768805432) (lf 8255266891) (lf 8255266891))) (node (node (lf 110510650499205) (lf 3178861) (lf 990883183661285414) (lf 110510650499205)) (node (lf 10994736874783047434250) (lf 1080949679992307736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532684431) (lf 123158724870216) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 1098997069152944216) (lf 16577896691) (lf 16577896691))) (node (node (lf 44532435656717) (lf 1597464) (lf 8707836081472738623544) (lf 44532435656717)) (node (lf 3825508373) (lf 7084369465202851627036) (lf 3825508373) (lf 3825508373)) (node (lf 15101272279) (lf 105012487749640) (lf 15101272279) (lf 15101272279)) (node (lf 68727329366077) (lf 945830694041911304) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48930482233353) (lf 12886237248) (lf 48930482233353) (lf 48930482233353)) (node (lf 68723570860061) (lf 1135012667535654952) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942040) (lf 105014769303588) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3285391) (lf 8117315071340380995604) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3293511) (lf 115454224334884) (lf 1597587)) (node (lf 6509830173) (lf 7084387473004291375120) (lf 6509830173) (lf 6509830173)) (node (lf 13490512009) (lf 131953878499386) (lf 13490512009) (lf 13490512009)) (node (lf 1639371844329750628) (lf 129755190755388) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624254603) (lf 3187075) (lf 8117540263416377835562) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 12482723864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396716473473078771784) (lf 14631403610) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 138554908754148) (lf 666607514057605128) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3422740499) (lf 927831143905607708) (lf 120952453726268) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 109961632350236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 1098953083654496264) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 1062924286098538504) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361547) (lf 1671331) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 1008919572671741992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 122609103093796) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 828743700665794580) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 129749620490276) (lf 10000375941)) (node (lf 319523) (lf 8855337954478412857360) (lf 319523) (lf 319523)) (node (lf 129207314784459) (lf 1080976073640771648) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211051) (lf 990900776048754758) (lf 7584211051) (lf 7584211051))) (node (node (lf 13758472331) (lf 102265520676922) (lf 9002920932959310135346) (lf 13758472331)) (node (lf 16174669969) (lf 1080973869248479256) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970954113218) (lf 131955220676686) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023609) (lf 972852292208590856) (lf 2023609) (lf 2023609))) (node (node (lf 1946329107) (lf 131952334995496) (lf 972886377069412422) (lf 1946329107)) (node (lf 3825655833) (lf 123155772080156) (lf 3825655833) (lf 3825655833)) (node (lf 123709890977949) (lf 1099000914021089292) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 747674507984289804) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 1080977173353726030) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459221259681833026) (lf 8855301942174068244526) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 6778560549) (lf 134155384815652) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 7969876226739257507860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3195229) (lf 828753594928267302) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 119856431841296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 9298167925027583557696) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 118753631862864) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3154239495) (lf 13087408144) (lf 7305793459875714990136) (lf 3154239495)) (node (lf 1089971177395601554) (lf 1080987063388209176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061571270) (lf 138554572243056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 7231925392399170682888) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 1080963977066709046) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 864791188308672552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 105013293219860) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 1098955282677628940) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489035404) (lf 1135026963804553306) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217785703672605851654) (lf 7379562420672666271798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892519) (lf 105015306321970) (lf 1892519) (lf 1892519)) (node (lf 3359023) (lf 801731996492808228) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 101159096746020) (lf 1106053)) (node (lf 1564827) (lf 864770297587630096) (lf 1564827) (lf 1564827)) (node (lf 48933166964745) (lf 8855446061760190873654) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 107764957872188) (lf 15906726091) (lf 15906726091))) (node (node (lf 109960357789828) (lf 3285391) (lf 801734196187250730) (lf 109960357789828)) (node (lf 15772016811) (lf 13690535960) (lf 15772016811) (lf 15772016811)) (node (lf 1071978770998018190) (lf 9298122893429356281928) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 1062972122370768988) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512728584) (lf 123156241842200) (lf 9003074058645175894072) (lf 10035389081661512728584)) (node (lf 7852236837) (lf 102265050841116) (lf 7852236837) (lf 7852236837)) (node (lf 1794139) (lf 891787499385962504) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 1098953083654209544) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210772) (lf 1008911880586788928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 963880277192015912) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564909216) (lf 122607894986788) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178761) (lf 9002776801278559600660) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 134148203708452) (lf 1409359877)) (node (lf 4362346513) (lf 7600923328666862616592) (lf 4362346513) (lf 4362346513)) (node (lf 14564270217) (lf 9298239979323086733370) (lf 14564270217) (lf 14564270217)) (node (lf 139104127639757) (lf 891820484734795844) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 3416479) (lf 828760193340211250) (lf 13624500363)) (node (lf 11745452199) (lf 927847081589604376) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 981902380201885782) (lf 1728595) (lf 1728595)) (node (lf 2023667) (lf 7231790284410349322248) (lf 2023667) (lf 2023667))) (node (node (lf 10134659219) (lf 1080953531236483100) (lf 1062968266563715132) (lf 10134659219)) (node (lf 135802102669491) (lf 8855337961075482624028) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 76972189581324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 9002983960264349253640) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 119860458971226) (lf 14698111123) (lf 14698111123)) (node (lf 17248559289) (lf 14630469672) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 115455096930340) (lf 1990891) (lf 1990891)) (node (lf 3424531) (lf 8707691946493453205524) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1105927) (lf 3342675) (lf 1098999263142838308) (lf 1105927)) (node (lf 1400995) (lf 963882480107700240) (lf 1400995) (lf 1400995)) (node (lf 8634058124478226456770) (lf 8855365002464456196160) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449731119) (lf 1099000917913403462) (lf 7449731119) (lf 7449731119))) (node (node (lf 112710479126669) (lf 734172510832263184) (lf 9002983983354093436978) (lf 112710479126669)) (node (lf 16174817425) (lf 117661435084824) (lf 16174817425) (lf 16174817425)) (node (lf 8929206034056095482002) (lf 8855446074954330406990) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007225) (lf 6789149491433807593480) (lf 2007225) (lf 2007225))) (node (node (lf 10182728842672787832836) (lf 112163273687086) (lf 990910671452045392) (lf 10182728842672787832836)) (node (lf 4362543145) (lf 8855401011470265925660) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218701) (lf 860278798225293332) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056431) (lf 828739301277106188) (lf 2056431) (lf 2056431))) (node (node (lf 86322065875085) (lf 15033720928) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 9298059828740921819182) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443613413) (lf 122606687060006) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 7969903248337021779988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541666164743) (lf 3375457) (lf 8707691956389057855526) (lf 22541666164743)) (node (lf 1035927981061849222) (lf 8265105194513416765456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062962225558880396) (lf 963882483865796680) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577380161132323242064) (lf 129755190755408) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 9002893914660080746552) (lf 11745239183)) (node (lf 3825623077) (lf 864776894657396764) (lf 3825623077) (lf 3825623077)) (node (lf 9076798001593970114710) (lf 9298240000213807661152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 7305739390291907379208) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 900822190994817082) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 12214255656) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 972882532805312532) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 81367887282196) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 1135039058432458864) (lf 778273) (lf 778273)) (node (lf 113812943986823) (lf 8855301946572114755638) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 122607492530226) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 91264834125860) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 972878680487821348) (lf 1597573)) (node (lf 1826967) (lf 9664004112) (lf 1826967) (lf 1826967)) (node (lf 48933703852041) (lf 105565599039546) (lf 48933703852041) (lf 48933703852041)) (node (lf 16846250187) (lf 12818448444) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812045835) (lf 3482023) (lf 7969822195638356869162) (lf 1812045835)) (node (lf 1400973) (lf 123151745089560) (lf 1400973) (lf 1400973)) (node (lf 44535523123217) (lf 9298239987019668127816) (lf 44535523123217) (lf 44535523123217)) (node (lf 16309182643) (lf 1099008066416705644) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520417976457) (lf 138549404860440) (lf 990899676335603772) (lf 88520417976457)) (node (lf 11363716799950966112276) (lf 7379562406379015110684) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 104576584825608357357895706) (lf 74773166686216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 7969876220142187741192) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 927851487487967304) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 1135017065582231592) (lf 516143) (lf 516143)) (node (lf 876647) (lf 107764957872164) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 7305712375291212873748) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 1062957271447273508) (lf 2483134469)) (node (lf 12953329821) (lf 8855301925681393827856) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 7896107289032050409536) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980517101) (lf 1098986074036666436) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 97861904072754) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 1008911876090232856) (lf 16040452263) (lf 16040452263)) (node (lf 12470404365078690807826) (lf 1080983771027472474) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880279) (lf 9002677715489687502856) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 109964249595944) (lf 891820483728162884) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 981896879422521372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 909832137485139980) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 666609716033650700) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 131955086876784) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 1008923970718318632) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 122610042732580) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 909808493555843092) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 7453250308979743342630) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 1135019265948090384) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 123158187999296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 972888576562495562) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758603405) (lf 819744752043212816) (lf 891813885987225656) (lf 13758603405)) (node (lf 3959840787) (lf 1008919572671741976) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 123159664394326) (lf 48934106488855) (lf 48934106488855)) (node (lf 1777849) (lf 7969741112153366380552) (lf 1777849) (lf 1777849))) (node (node (lf 10000416900) (lf 1080971124630487086) (lf 1098999263142838352) (lf 10000416900)) (node (lf 12953526455) (lf 9298239962830412316700) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520908) (lf 860288693830090772) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2023647) (lf 8117396131735627300876) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682645) (lf 16107724912) (lf 121506840682645) (lf 121506840682645)) (node (lf 918844288368394372) (lf 8265069182209072152622) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927719) (lf 1099000915765919782) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 1062930883168305172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 972868784883204134) (lf 40133852274697)) (node (lf 31338833174537) (lf 9298239956233342550032) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 113263120072776) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974511) (lf 972892974609006674) (lf 1974511) (lf 1974511))) (node (node (lf 11745222791) (lf 107214061027352) (lf 909828285167910968) (lf 11745222791)) (node (lf 4094058517) (lf 10469310492) (lf 4094058517) (lf 4094058517)) (node (lf 48934106505241) (lf 860268901815189512) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846250171) (lf 7969822176946659196936) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 12483584058) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 1135009369000722472) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555800657) (lf 1062954525352886292) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105569) (lf 81369229459476) (lf 2105569) (lf 2105569))) (node (node (lf 188431) (lf 900799095143333904) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 109963377180726) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974501) (lf 1099000916571226162) (lf 1974501) (lf 1974501)) (node (lf 3473719) (lf 93462515236900) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 107756703416356) (lf 1597575)) (node (lf 1318945) (lf 7379481334988652527632) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 13691732026) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 118760074313788) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3277173) (lf 1062942977796046890) (lf 5033517067)) (node (lf 15839084684) (lf 1008906378532012056) (lf 15839084684) (lf 15839084684)) (node (lf 62128917192777) (lf 1008919579919646798) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566565) (lf 630578718649188360) (lf 8389566565) (lf 8389566565))) (node (node (lf 720655664502898824) (lf 864780749122306076) (lf 1098987168514752572) (lf 720655664502898824)) (node (lf 30239992635415) (lf 8265006121918684200988) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139083) (lf 1004423672310235144) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 7969885227341442498568) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107144219) (lf 1008916280780783688) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 123158993305640) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 108858027065380) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 828743699323617300) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 1098987168514752548) (lf 4630814725)) (node (lf 15101075617) (lf 109960827043856) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 9298059838636526469184) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 909835982755938374) (lf 15906676941) (lf 15906676941))) (node (node (lf 1206980094371930116) (lf 3539327) (lf 1098976173398392882) (lf 1206980094371930116)) (node (lf 1581231) (lf 927851479636181016) (lf 1581231) (lf 1581231)) (node (lf 133605361377491) (lf 1135039061183922288) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 74770817515528) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 1597480) (lf 1062957271447371844) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 8265069172313467502620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567305453124927516) (lf 1062954524816015372) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 909407) (lf 882782497342259212) (lf 909407) (lf 909407))) (node (node (lf 51129237020685) (lf 1008919577168183374) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 100067235512366) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 129755190755364) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 990873288056471572) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 7231925408891845099558) (lf 11208351879)) (node (lf 56628003282983) (lf 8265069165716397735952) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306960629963) (lf 8855401031261475225664) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040911023) (lf 1062960569982378058) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973575) (lf 112161125957648) (lf 972878680487854136) (lf 1140973575)) (node (lf 133602945163411) (lf 15033171992) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441649815) (lf 131956025983066) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615723) (lf 765686707470549000) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910035) (lf 112162401181750) (lf 1677910035) (lf 1677910035)) (node (lf 33539064422427) (lf 927837185984806952) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135028616763637916) (lf 122605479100436) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9445859000902036996286) (lf 1098955282677465100) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 1080981571400237142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 13208400242012120989734) (lf 1062942977796333610) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424553) (lf 8117540251321749930004) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79791760533807327459983364) (lf 3228003) (lf 7969876236634862157862) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 900805692213133336) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 8855365006862502707272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 1098993765584724050) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 105564055535640) (lf 1062950674377605176) (lf 1187857)) (node (lf 7852154901) (lf 7084333436405832597532) (lf 7852154901) (lf 7852154901)) (node (lf 1549291054346977304) (lf 74773166325768) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 68727732084845) (lf 882780298319200264) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 48929945346057) (lf 1135009371618508858) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738222026781) (lf 12885426216) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537184) (lf 1098959680724262932) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3162371) (lf 1098959680723779604) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 702640709391581200) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 1008918478931623990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 909832140437930040) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 828760191729549348) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p33496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46da0f3c25103cd470e1ce91c28663093419852998096462a94bc18f252b21cc3dcc8a50f714a4e06d811e84db17c413647df914a1f7a3fac8a50fe94a461458372a51f06a40ee48a1903622823eed2130fb93d862e88f60a51b019c2f88400a51703dc0798028879b0ed41e652898b56007c9024b698aca1dac2bf4a9ba5122a6c546834b16d12a6e1aa8a9aa5132aac5f3834d16f1132e1e184caa50f08941bf819d038d1f1640887c4a50b1bbc1ba45838aca160a1edc04507b53ad632986510b713a9606681e49d334a1475281c103863a62752ceb5037a3a92942cead1d3e06fc785528380860222265c69709954a060d380c503b949fe2b886bb07e213b2265c13f09953e1e1e0861b0b713d267c38f49037a41e28ddc04923750dde1cd837687bb11641ee527d826a133293dc017003e022293cc04302a649de00d8088a4eb016c13752738ade15c426352718bde17ac3af526f878604d4265526d8dde0dda8f3c76f23cd0ec63b983b0a4d70f0c2654a9b95360d24555479590da1e52934c043011d467e12685e704d51f9e07083950c961d9c25291f70ce2467c3f3526781c20ab21bcc39b06f149961cd86ef06f1498e0d481e2a4c3496492e4267848e0144133525f8cbe196c2dc525d84920264144458f8ef6163a92dc6030492026491a828924b346643cd5193877218248c99252a4af00e4928525587361a243468374a4a7092404f8288a4a316fc1e7481b90da206a927c67b0cee1d7a3d9c81d10061eca926c5a70b521bea8bec5f122f9492e2e485e7241149261cc877d047e0ec2923c77d0b1949163b98728a48712943b392418c9648fe43a923d912e2254338523b8c960e5c07082aa912722b44578892a4731d941d352378aca1d9c25285808e5b035c06680c50e5a017c01443cb876a16fc1e552358132474a919d2090eda1d7a8a2c77d228948c636386d50ebd48be04f82868fdf229c3f751458ada08fc2c7506981e2047a7f6d06904f209dc7f65069a0d209d48085037a06e17142e09144a06f40dc2de9038a45b48b489f85c322b148b62de85bf228148ae2dc86a30c8548a609f84ce864f0e5419352278f222052912c4f5159947b61c891eca44700cc1e55221877e018407d840084db093403382b704d9487e27a8ae2a43b029c228521b8356069c22844c18982330a90cc4a50932292a90bc3910ece47bc8fb9215900a484e45b87e6a423081c10c811ea41f21c43e0c8af0f814836338920ba33e20da904c6eb0dd216e2903c6130cc54816126826ca2fb09348be52038c2e114c22780230de216e2900c275208d47fe1cc83b0a3fb1bb42a68728a3f7067c28b51f98c9619c28fbc64b04b60ab2246c57301f612328fac0a708a947ce2b2823323da16048f8c80d10ef21e443b51ef872a0d248f6c233075547ae37381a306cd47a61cd86f723cf19443af51e58ade0e6c37c875e83cf1a5c09f82e683cb079410081e6a39b166c8e6862a97d30d541a68be8a3c7177402a83e8a3c302ac2d685ab0b4e0a540d68028a3bf09d48eec2570102476e3e8879191521e428ecc5cb238b405c8e29108a3af1bbc3af51d591121f4a8e9c02d020a02e28e8c7811025473e2cd91cd910e229c43e51cb8c02189a8e4c6030c4d471e1e5862b2383205c444c8a311111f868e087e0a38b0c3c86f51c38d7e05e419d482b905647064538812a37f20ac45387cea37b170c01e83cea377119c1ee51b98d2a1be417451b78d7e05e427551b59056229c3cd415b8d821b243af4155885e0242049c15b00260552048c093001e02428d9c56d0b1d46b636286d30ebd18b61e091ac8663179c198806304dd18a631685930c5146c68d48150a35f180431551ad8c3602bc22951ab877a10a41ed51a9826204bc10e448d8cc212328b0c5730cc212421ebc3bd07ad1cb60e781d5018a087409791608e571cac3a1872ca2c3093406c8029039e07548b0517584a245d28d3c573091946963ed882790da209a8d1c627234319942fe519f916e22428cec8a71055207e1de83dc8f031e0440f519b8266055a8c5c3bd2315466645387e0a32f00840ac484d8f0620b23c3c78710993d8623283dc904300b40198f608f071e0c4105195877a0f6a8c9c43b23231e2c3f2518f9056229c443518d8ec219c28c5c5d307b920ce09981588f171e2c41947d9914e1f623f1c8a30fc54626088918790ea1ea644b87a8a30b05cc0bb8028a30705d40b88028a3031bb40d5852ca2ff0384087517d80ce09ba8bdc7fb116e22aa1d4c391075145e605482b1052945de09982e6a2eb04cc34682e6a2e7080c10581e2a2e3069c0d58454a2db06a40d3916ca2df45bc8b890af05f244028b8c30505da43228b7d0b721b60bcc8955169840a08340f15019a21a0c3c80c4257848a095a8b1d16b22de45a27afd1631ebe0bb418090069ebf42dc17790249e973d2c79e82fd1ebd45be8b7902f05de42fa8b5d16b060a0bb4180900ca2df0bcc1849000a2d345ac8b4516d826600a42da82e8a2d745ac17c830f1ffd45ae80e82f5216545a680790a905fa43928b3cc73094a28ea8b2c49f092a327a8b1d0af202a0bd486d516180c608728aec04922b9457e023815887930ed41e44f31a2be458401680311e6145868af8ea7006e3a628afc02f006a00ec74d515d88ba0f728adc233074d) (ReplayFast.packedGroup 6 0x151439451f381c2192c8f952db871a4b6a991c0e102194c8629d87630b014bb61c692eca63f09fc91d531d8dc60da298dc77b0b194c662e99194a62f1d9498ac3a926271c44988c885100d4c3e03b810ea56b08cc95a530da54e19ba985c23100ee13e4984c583252a064a925c767249648da983c04907ad4c163b8854f25554c0e3eb881ca603461c2c152ffa4261e9297ec28f0c394bee8c1833ca5f303a423f52ed844a14ec97652f78df214c297ac199038d4bce06480c100514bc62b0852ea5df1ab40b784daa5db129495a52b38c924aca975c3a925720432459c7110f8b1f1445952e983461b9c1b452e78346145a972c5e725c7016c90252e18bce481296fc5d107a94b760b28192a5b71d941d452d98bca122296bc64908f94b5603c810ea5a717c41ff52d1841a047a967c19f0a724b363708516a597110429752c9a3aa18aa907c227241d4b1e22280b0a58b110424652c3847215442c652c1836a1be429752bf87d6122a339c3eb091e1d54276466d8ce61ccc33652bd844a4aee3b483a8a5731eac40652a58aa64a9295bc76b0751483e91b920f03914ad63b583a923e21602959c0e308f94ac63b392af8c924a9c33852ad8c820344239489b901e226a955c23d0b191ede3e087b6a5530d541d152a7a546160a952c2390b191ef63de880ca54721dc44c52a18592024294fc64f055949d62f39274a53b043c948c7ad0ce1499e3c38818a4a31b8428a524b8e2222144385247a46e48e68c3810ea45f033c0ef522b847246ca911c47308de11042ad520380ae016410e51fb8f121f1a8c4c4a5231248da43fc1ff10fd47ce086866f0f5b1eb444d51ef8caa123a8f3c3eb09d9225e3708896a3bf038c08751c78ec614ec2bf519384fe0da28bfc13f0d2e0ba28b6c00f003605622dec70f0b7a1c42396c0470e59456e2e7922a917f0ed48e348bd8062477a45dc39123e522e6128916c916f0e6c94848b58dd6479a457c09f23250f761e083dc915b0e5c93348a98ada491a453c24d249522961c8923891470ed4928489f876a488a44ec609245d225e2b391fa912b1dac8f748798782480a1d5c39107550aae1cb82aa850b0924142428984920a22143c249050d10fe1dc843e90db08bc8bf45818aca16021f1c3b707c50fa61db83e886530e541944265848e0992131c24704c50ab61cb82ac854f0e5c153443b877210ea192c39506490c8e1ca832285530e5c15442d984960b62430c39122b50e9e1c883a6874b0e441d243a387220e8a408c03d07910f1e1da83c6879f0ed41e744b9877612e21f2c3b707c90f9e1db83e6896b0eec25a44bd877612f225bc3bb096d145e2b3851688fb15ac23e45138ace144a407c811101d1fe640887f88f5b20443d641ff90f207fa096c87902591f0e43c87c2907721e441d480390f221823d5c8790f551ef643c87bc801b200c00647d790061f5a3d1c8030f451e5e40187968f1321b43c4486b90da21aa422c86d10891e8643687a0911f225c44a4839912e20e23f5c8970fd51a1645286848bbf22942ef478d914a1e323f8c8a50fe1214e4528852905322944144885915e22b242ec8af10b91ff645787fc8f9b22dc3e64799916e1e6242dc8b710b5214645b8850906f22dc41b47fb916e1fea3f9c8b70fe5220e447889e90d3223c4344859911e2162420c8a3108120be451882e8f3f228c3cf48579152215a41fc8a9107d1f2645387c88eff229c3bf4847914e211a3a0c8bf0e81220645c874090ff22f43a0487d91761d023e6c8b50e811a1644e86848bbf220c2ef47cb910a177a2cdc87f0b351f2643e859a8f8f22042cd41ff8f9a07fa3d8c7cb03fd1ebe3e481fe8f331f1c0ff412d8f6204b23c6c7af025902863cc80a0801b1e3400647898f1200323c2c78500191dfe3bf800ca537012c40f436b87260daa1b3c39306cd0da61c983688a2b159c28a44db8ad2136a23dc56b08f511fe2b5847e88730ee421c443d877210f221bc3b9086d12ee1dd84ba8aff15942bf457d8aca15f27b0c3bd1ec12da61198b68a50b0e6c94243db877a0f6a2c7c56d0b1d0ec61cc83b0a4eb093493a51bb877a46ea7c3c24f1f0d49b61cd926ca4fb0f0c93e5237846248da8f6c76b23d9494e3049252a4370f0490d521d87824872914c697245147d61e091f4a37b0ed48de51b984a246e28f5c39323d5478e1db91e2a35717348d551818a9a460215ec39f057912462b98490a2bb0f048ae43d9877a0f62294c56f0a510f561de83d488af0f0422b445187821142227c3c1089d45de1289176891715cc24544898ae61222247c573091d0ce61ce8338867b0e7419e433f873a0cfa263c3c3098d0dee1cd837a86eb0e6c1ba437387360dca137c24d04dd09ae126826a84e309341385179849e45e2171c25105c50b9e12882e6899f0f0c26744c987861322134c24d04d10ffe1df83fe89df15c427744ed8ae213b2275c57109d50cde1ce833686770e7419d42eb84a20baa172c25105c90ba612882e8852b093c14a4401877e10021fec3bf07f90fe61df83f887f70efc1fd44538782114a22ac3c108a913361e184cc89cf15c427344e98ae213a22c5c56d0b1514c62b785308a5b15bc296452b8ade14aa297c56f0a5d45c61e091708b1315b42c445878ada161a2c6c56d0b194a361df928ca4e70f0c93951b78ae2)) (q (ReplayFast.packedGroup 6 0x20126a9c225269934965878d251aa6379c17d8d5a9bc3172c3534dc38e4236262e786a69aa72c3c692830d05ea354a6b3c6030c552c3e6928d89161e352417b8d90961f34946968d911b120e741cc8b0f05aa0df45f54b0f9b221d4c1cd874b0732305c1c4838b161e30a40ed829d0e51350e230941e9a4b34941cd839d271a0b943468dc31a920c446c84d2b8fb2098a692c2d31a4a171c2e28e369a4b516ca2e8d251ace350ca2e945b1a4a359c1898d2a9acf359c189803f073e0e641e788171112517c14e82d1052e3a4c33291c91bc1502e009802101b14ffe1e791c10c4d359ea2f8d7d061e356a692d45d28b6349469580ff1a9e046467b8051117a104c6b34d25860e5174a2d8d2527fe51846954d43a8be350a9ffd46307360e74a05831327fe3822a05d40b28be08543a582070eb21b5c27591b328ca0c4c7435465975a2ec427a8a92a8c703fc6a7811919ee359c0288413244d34966a782751a4a34ac08c8cf69a4b3494a30d45f0626350aa2fc39b073a4ffa692cd4f04ea0c4c08c8d030d9e3492a2ed45b05a635841898e36a8b70e6c1ce938ca8b30b342fe541784ae505c3ea51f588c647d2a18c39f07320b429fed43127f947568ea8626a8af03441685455813610eaa29c84d087551460079194a89f0e7ca26c39924220b4290bc0e9242d512e17d8de2a8931a2c93554478d1616e2a22c5af052936b609181251b12502c6d6522780660f3491380808fc31f841e654438b4e190aa20c12b0efd50fe28c84c69c1f0bd4707543d801e006c0ab427185ca0b8c2d4801b04e138de1cd839d1c6e4ffc6f5543b813202e2a1cc7811026227aa1bc61b015e0a526a7d4291a9d50d600783d8a867182421d54319cd206fc6b3542f801e207a8edd1db04ad50b62b580e903fd50ae0078268a8530e741cf919ea3eb183c8fa542780320362a12c7cf0faa1f4c8ce87a1111210ec05c849d0c4d508e2e6929aa843026c3ea87a10179507e28c91f4a83b01741ff541b813e182421e5419813602f2a0bc81b079d50562e991baa827118406c541188d2207aa07c429281b17341ea540b87360e7409f869705d550263078642a80f10b402283d8a80b1734a01c049103d46ae02591aaa80311a41ec53ff8d1a0b929fec09901794976301925ca7f71e7c3e953f983b6457a9fbc5d108ca0f529fac5d307b54fce26e842327e317941ff53ef8d0604ac25c53ed80864fae09a81569ba710b46e6c5cd07b53726345927c9b070e741cc83589a9f353c6e4839d0732360c17783591b99353e1cd839d05ca4e343468d4f1ba60c4c6c153e980b609a29f3c38b11494e46102820d27214bae1c2838b182131fe11792ea948f291c63f8c7d093a291263fc4a5093228f2523ca4718fe126c6495303807e0f1c981825694b74f9c250849314b54f9e537849719954f9626184ee8d231a5434853e38dc61c429f0cfa722020c4c80a53df841614c2997c0e9265d11f611880e308fa160a9eec0cf046a078a9edc1b50df214b29ecc7770db14a56116807709424a529ebc0eb01da00a29eac77727954d663b89358a7a74ae41d553d1833a1b8c1b348a9847e22a29e7c6410e514f363b185350b014f2e11c858aa79308f48d953478462126c9a353c78d5a05bc19453c58a7607229e1c7f50ffd4f0629d8bb491670e1c45953bf8a7233929dec49f09262d029ddc499165d4ee60bc84eea61308b498453b7845a064a9dac1a503b904f609e813904394ece115838b0eca0d441d353b1873606a410e53af83520de29d6c1ab088e14ba9a0c07726814eae33080fb091d22862e183cd11421a82963c0f5258d4e260b79388a7534e348b153a78096055a95bc233256d4e960d4926ca30f461c086534583524d129d1c28b06f11ec63d8810c82fb08c42b2810f0f4a1ea43cc887502fa160a3d7c7af0f72062a9cbd397035e0b8a9d0c07703254e5e0f3939705c94e7e0f8818aa73b052c11081c6a7371b84388539985d246e434b852ca72f1a5429653958e9a46e419d48398086022a23ec47d107221d29c9c25905a60cfa9c8c0d703b94e3e16a91ea864f05bc193538d82660b8a3fcc17909d90c9e2b483930d5a0b5419387f90e814e2e1e183c10a554e263568326a70b11049c2538785d20cea9c2c7430e8e14bc10691a69167067437188b303914e0e3dc87aea7030834297537f81724df63d1881ca5eb051c97a537783ca45a40f19377023d4c6e11c931aa6f7035c931537980ba49a29bbc043010a4d0a9bac04302ad4dce37b937185260de29b7c043240600a29b6c04326d7480c04453699e1641e413a902aa6cf1ee440483aaa5971bb496553658432469a9b1c3ef09154d8683d827520594d7e021935da352055a9adc1ab0a8e078a9acc54f0b194d5e42e8870a6ab08e42a8931aa6a74ae48f6535184524d3e03a810ea69b0ea49a5c1c926931f0c406534781c60432952c77125494d161459264a63b067498e5343834a069c014531d870e4c729a0c16303254cfe0d581e2a67b1a2c93747b18f521ec294ec07925394cee0d49264a52b160c94a8194a6731d143a68728a66f18ac446c7a311194cd606b864124c6078c39481a726671bac998c295053d4cbe327847c8d231a443af532d8c9e0aaa995c80d10ee160a994c03901794c9e02e808aa64b1bdc1bc45458dda) (ReplayFast.packedGroup 6 0x55ee203903aaaf355e4abd8ec1080e3b0aabdc40f082a40c2ab8c2332ae155e67639035081240f2abbc409207500be0178ec0aaeb1ab4ab9c3e109b52da65b491f110c155c63b5932b10c102fe1698314817702fc00180baaadf109c02e9482a92f00e4a4b9256aadb025405c556b846a0772ab4c05d07f91cb6126872caacf128ca9348bf8b7e22faaa9c6b72aa554c61179530a8df00b4a37529589f24a5223ec49b08f94f1611393c4a68308a49a0530b89424c2aaa2c5e12a89242e113890aa30f08c48c355198a6e5462ab2c03704ad475e1cd91d6aac700e41e755618b7e46baa16c39728594efe29b93bea64708bc99152a984524aa28fbc39723ed55762e3955ca83f00fca0f53e58d6e4f929e8c38727a14eb62a593aca5b7089496d535b84724d6a990c22726414b2e2a492caa4af0ed492b489d84922272430c76b10c1557e07891eea30315bc8c0555d807e0f32aadd55b2aba25fc1bf8930aabb0e041c6891caab725b44c98387123d556604c8603050d555e2e184150799555628c8454aaa716dc2da918500520fcc2765377846a4ddaa38c44501ea122a212c05d084a49a23fcc6bf0ff1501e2f085e30ebd4c6e2f39470a4971734a034c7b8a76492a530c28b291129762a3931a948729746488a43093631ea523ca61148d55460d5852c94bb2974250849719992976538849314b9553e183830b1d9529ce3788a72aa9b01941fd554baa96104c2069138aa973c7c2028f16aa93082c10181de94e706ac25f854b0a5929865308a73092e128c6674a7394c2297c24a8a72aa8f184c22b55458c1617242dc4a618942127c2498a60aa8717a41fe554180c20872a9fd53f14a6125c64f553f8942124c525553daa7a128424f8a54aa7b294c2518cbaaa77313424b8c3aaa7328fc27c89faaa6f3394a9acc8b09f22b8aa99d5331f360bd47bc5533861a0bdc80455318746485445640ed846a03b410e4f979f2e0bf417d8fcc9f2f3e5c18990c4aa5f1a44174552d8ae603c410e552b8456063a485c5370afd2426484890b0b7127c6112822f045627c2a94cb1b02962ac2a93c6492479549632c85b8a70b150c22093850b1a0804102852f2a471d3c8d3518781c212948c3923691771dac45d552181c61274324847e8b1708fc3be858aaa3f08d40679068aa3b08dc8ff54998c925262a8cc19f2a31546e11381c6aa33089c0e4551790f6203c8f6551586260bfc6c553ef89a64fbaa45d48b168d5436020950caa27331c671849b14d5000600083cc9ec350547b05511855e0de2a3cc01b28f152c622d94b0a9c315c42b994e0aa1f100c8ca550d80b6541aa2fc32b05ce006ca2f51dba3b6020aa85c1332a13011c0ab550782320222a82d50505de0c046f455059bf60bd46f254018ba20124a0055038ade15cc0538456aa0301248ca54ff8ade15cc22e921ca31308c48c454fd86a253ee0c794f98f7a0e9aa7bc53929eb14ec66e54f386f2534245ec051117953c640e94ef8f4650eaa76c1b902a153ae059829ea9d311dca6254e7879e53969be80bca9c7010c93b8156a9af0c3ca6b54e19b0a4a346d04dc38d1a370aa6fc2330ed60eac8f88b68a9bb126c07182312602043aa6dc04329b3016c04754d785fa37a2a6acdd1251a3922a69d2a30cdd534634694cf82660ba25b7cb7f06962dbaa62c0550bba0f9aa08c0490ba250427b0c0491ec25312a66c785299720bca30529782ca08b427a8763252e15faa64c60110961e1c4178819087a000c45154c78e1618aaa62c7510e9215b42b784670e4a155aa61c6010a2210daa60c5710ae6017421083faa97f1194a5ec5d1253552ee2d784cea97315b42b78b4b19c214dc67254b78ade15cca5ac0af0c36115aa59c68d05d152c62b7857308a2113c008859f103d52be24c8ad2a95b2b5424c8ae0a95715c42b79228a95300fca0b54a78d1a1a9a996c0e92659529611387b3a47e16020a7c7b3029d528e27e8a5b90ae2052520c56d0ae615c452d8a41191a126c63c54a18ae2293c2b885732942126c64d54a18ada15c4658549f8f3e1e4aa4ec7690c9208bc24e949ba47a0eaaa4cc767094a48fc91b5497a6fa51b21d2c769074948f691e880aa7cf08cc3b586e10a6a0e2c9f393110e1d52561958358a92715c42b79492a4e71a2c9395493826a1322914c3c3245152462b78573291f183c227548d80ba0fea389c7630e25522e5a58b458a6a2d12a44c6f9036a0de2551c38d070e2a8a98ac7650dc24c529ffc6010b7e4ffa9dec37d05fe47aa969c06725a54eee9de93bb1649475e3b791d6a5a3080496854878eee4aaa131c05504c552162f3945e8ffb22043fe83669d533aa417e82ff1d4d3aa675483131d75509604d86012849520e2f283fca90311dc52c5463808a518c7659481061a3c3aa31d481008a518a8d1d19d110e468aa40c04b008a3adc022804b1d4e0c3c75654638626518aa3fc50b0b1d51f63768528a8f7144465354798b5209baa3bc60f08a551d635984e6a8e7186c22a5471855e4812a37c105017d51b604d80b882530eec09480970efd51aea3387750ebd51a60d58530a8cf1acc286546181365182a31c3111d7d5186300843aa8bf0cac137545d8dde1c929dcc6bf2771507e01b80311d410a4614881b106e54d363458e938a3249f26f3c03f0b8e0f3a6add2db0f32))) (q (q (ReplayFast.packedGroup 6 0x56b45704be9ad2e2fa25f7cbef069a2ae25f4cbe915595a5e1aa834915395a5683b8f0904ea40a2b44d0671dd609d480754d3ad12597a900c76729a61602837d6951741406e300860321293fce5bc88bb17253b6603d8ab896d72a3c5bd834b16d53b2676c901b1fe63b2276cd06f1fe609cc76c506f9df609d48374ff384f209dc7f95089a11248047935695973e12645cc5693a46a4964aac56579136595ab48c0ef023d5a3eb4492baad1b01ec0c9568b892a127c5d34ac7957e2b1ab2dd65b18e95a2644d8bfaa867027ca19507184f209d48384ff584ee3fd2b43ccab1952126464c4b9d973a13d454756858bd64812b41c5eb056e4812b40c82b087559fe6448c770932321ab3ec5e12cf717242fe56799dee405c13a906cac0b0dfcb02567797062be41bf8b748f671d9c3d956759176324ab39cf25208609d4842506b9daa41aab38cc3106aa2af276ad6711daa3b12b38c27704f23fba835d06b202a09d47794ed584e63b52b37c481240d58d61289634ac671a5cb19566d80763aba99bc60301324cdc05c56478b7e40da841c05300a2420aafbd6472bed59ae3b3923eacd3311c622849f186148f63b4923d2579599e29b8ca6ac0b06746a955f7ac0a57da264c13d09915996119822b1589598e11995a98456243aac6c19f0a6e546a619d58d187630cc61e558dab1a127cad4566188ee265ab2fc769075559762e39302acb712646354bfb8ed219ba5facbfb09322fd2951d2a30cd9303e607834b15cd4cae99591ec98671264619565984661dac2c191f1256d595e3b4866aacab060c7cf56538882122ab28c7690cd6593e44d92baac9b030c0659182ac97080c109811eac930efc1de8430ac8f5814115822515092c46b238381071a2c42b23cc2d06fe2d52b01c0d108dd569614593ae8f8b1b8c0ce87c48a2b1b840cf85390a291f163e28710a5e306bc978475b8bd25692054c75d0eb6185414a960301520872609c38518255916403888527c5590e24d8c3284cb0154132527f8e9e1d1c2aa93ce944f28045018387144d45ee8bd931c964749fc2dc47f787060e1459147eb8fd61fda0e6c14b039928061c0838d140159061868fd8ac7f182c3214b1d8a6a2c72b1ecf9f21520bec807563b8466160ab1cc641248958de31e85b8ac6b586c0145633827e1332b18cefd081243ba8a4d577061245048a484091e5158bea9f8a3aab3b56748d9562d894a311a506c38b07122832b15c3f700d158a63a787470e49589e2498a62aa7754ec51a56259d8e103481e5623802a008c06c5427801e509ab10c603117d57f679295fd21f5587e77b90fb081a43caae1c74f0eaa570a55fd61f157e2b12b0fc49f092a2b5ab0ec3831821586e3ae875b026e568ab0cc769074d580e0559602ac2f0b545ff4c19963e30641c38c66ac2b432417a9048ac27409485b82fd2255054e09a8152ac23058c191560f87022c32b06c5e90801582e34682e6ac1303c4245560780a6477601891dcac0b08cc113822d14f9580e30a8294ac03552c792913d0812451aaffc537190957f60c08fd2abe71674af955fb85ee42ca60dcc6916420e1c60d55f9a1ca3e7c17f90a8ab8f5744ae34b1586fa0e241c58b14abef2adc1108b1e839b0e24af19349039957d66238c4509323102af9c59f0cc557c62df9226abdf08941c495e3269207129a5c22507124d2caf155ed8c26114a052c0a50146087250aca1909262852af5c06107f93e5e9518f96ab9f05e4ae7833ea2f745ec9f155e980b205ea55fc499157d579e2f085fcabcb04cc9fc55e3844a0e241d355e1a9121562aefc5a90b5e198a0c7c14b071208841d38809101a1ee43e1818eabbb080c27555db86760ce40ba9204abaf1d3c3aa82dd2bae0cfaaecc50b2791575e105837aa07f0fac2734881849a094419c418fa07e063a42ec85d1101549632e9524abab154495554fb86a208ac0a5838929f5574e27584e702ee0ff2ae8c3c3077e139aae7c25107861a5c2dc55cd878a11baae5c3112099572617f9008ab8f461427655c58a9214baadbc4ed2b6e139aae1c531041613ba3e2c7c5038d03f6010801b01f957060bc833ea6b308fc9ac558982962d22754cea92b1156fe02e848a8a5b080429655bd846a54b2addc53b071a2da2adcc499045a4c32adbc173099956d6105833eab671d9c2c14f978ece15f27b9cf971ee556c63fa8328ab5f124cab855ad89ea3362ad5d1a902f556a624a8c4cab4f1d743ad8755067e0db410e530d8ece4c32ad2c3eb0cc54e0e9c1818eaafb1dacabe54f98456052c1c494f90321568e09d821ca21b1c2c383910cab4306d40d684ccab3f05e419e4d2b9a561f3a131c5dd04c5567610184ecab3743a4779840921e12296112838d1149566642e8806ab2f00dc9fd943aab2b00dc05d93fba7f6095aaa1c14b03153aa67548eb705f63ba28dfd1bf0879072e0e581e9039906560b1818a832306540f58190a07f07c40e35005ab1e019c33095429ee740fc7b982ff2009564e8bf833eab235644ac9841708223b02ac9d033082a3b12ac8cec72086104c81a558f80ce4812ac6cc4f09263192ac5c051244d56267548ecaab0f313c24d8c64aaef3b14abb9032ab0b019426f83feab071e3c040558180220064047557f80b6016419f557d89f24c22413d1c111451f6e3ed882723c5) (ReplayFast.packedGroup 6 0x204208bc5670ad2045c6cf803f1ac6390c408c67f1022228a6b1c31327da358a693c7050a79045e2ce956f283a137408b8daf0b3a507426e805d062649a46b5411780ba16942d185bb0ace158c2b4867f096a1e1ca648819079e46f492b802b007e352c6978b0f1b4a029c241808b0052045c8d448438b9216ec2ce85670ad2392c6e08d231d0a507401f84dd1cfa19fc1e78811a4ce12d2256c5690aca060c27e8865108e21520d0c4ad1c1606846bf83071b8914062b585670c0210da256c1a11afe3a5469384ad1022140441248119d2a349c4088e39095a15ac2b49737102238e42e68e951a4e12b40d08d7f0ad615946e68665094e210c280c8590ad2159436b8e89030614026e6cdcd0bfa17947264e959022374c71c4e7f808a10b40464811895a06846bf85690aca39fc74488111032216427d4e7f895a39fcaae8dc49cff39fc256856b0ad2204c3c08423085e5ce273fc1a11afe39fc7448dc50dae0c1c7054e7f895a06846bf856b0ad215944088819102a216441f84fd0952060c07f80911a4d37362b5856907c617542fe4d45813610e2256c1a11afe100c2568e39007a104c20884051a4e3a2472685e5283a137473f88650f0e20641e785c71b8912b620181a11afe3734693840d082e393474485cd0bca4654007804907fe351426e81051cfe21942e6856b0aca212441f91a1095937362018dcc9cc306fc29f48658ace15a409284b68a5b10e48ce88648343068471c804b0b9a543c0d08e390a5a3984ba3883d0ad61594254973b1d2a068471c8dd32822349c0828d44ae77068471c85cd0a5a3984025856b0ace15a43008437105a1e0cba28dd32e764652b9bc41f2e6d5d160d08e390b9a5d12ba3c56b0ace467421b84390c02026c74a94111a895d16025950e8a5b068471c852d08b2508a296c1a11c72012c29697418b9a207a296c56b0aca5d04220852d19892c8e1de83d1164514b60d08e39009646ac29657438eee4b0a296c58727aa16243a181530a595d060d08e390096159c2b4973f2e82161c9ea85890e8a054c10184eb19a95d060d091ab1c715cfe2b3856519b95cf63bd8586ae77107cb9ccd272e6f3934b9ac05307c9375602585d108b6207a0d0c56b0ad237142e397351a4e06846ea8e4d00a650e41f257338ad61594b9b4dd59b8a5cd469397331baa019c1df824d034215ac2b385652aba204c40a919d108e20fc25481051a8a011cb9c8029012a029c21c8e60ae73159c2b48121026a12dc73f5735ae6a010c6e2856b0aca557440988150f0220fc25480ff011215ac2b4804f00ba0f947265737aaba210425457358822101474484251c995cce0d0973184ea59720d0c413082e38e48d58e88813b466404e828903421dfab97c5552da510f6300843cae5b00b4040562f8ece1602997c0e9265d31aeb178c73093631aab95c6a30d4a5492b94c39d0d6a1d7aa39c0af28e55c960339724ae4f17dc2f985b8ae431dec32a858d040a123a7cad72106260bf47ca57258be20ff2b91c6bb09d95c867b882ff20055c7e34882e4828b1a4c347875e80fb051403e571d957a28ec03a8b889083210440b571b8d121a1c3af57198dee186c1bc52d5845e125c96a529f81d24a7ab8bc38d2b195c5612d88aca6571da4119849f26555c4e35886af0b715c46117834b26ce4d02953c355254d58de3189636a7a708bc9e955938d6a141c0bc959309d55c3e359970d87d6479c109848eae1751b48da9460ae1308bc03a93d3a7a6043a953c075276e1ef48f651f9a54e47e29d0c22927415c1e3de965eae0b1cc41d557038bea5c0a0cac07503295bf63b396fcae0717e490457018eda1c8ab7fc3eb27555bf611884a50b055bee314888d01755be60118454adef42c488482fd202d5bd612d832889c7138c03283feade71acc27644c5898a14c2193c343064d53e61a894f8ade31ddc2858586addf0124b76c5cd23295bae2d385af099a006c1fe56e98c1e115ab65c5ed0ebd4bae97596caadcf17448ca5631ac6243d2b72c24d05795b8e00a801d01195b86117968eadbf15449ea56dd870a0e2c60b56db845e0ea2b65cc3f06fa3072ab3c22f0ed2559c1d4532f8c9e4cbcb6582acadb31a2c26356d7811a015c02e848eadab0ffc03091a6ada7190439543d780960f5ab68c1790ff246dcac79592ad9f17dc2f99208ad9b4cb499796cb90761fb2b64c77723655b1e2f284270bf95b063069230a94b1d9ca524aed87022bb2628c5d108ca190a60ac3bf2d812e1e58c8c15070e31425b8caef170e0e1c5b84c198a6a2eba5abc38116ad2c465888c18ad8b1d9c3b18c68ad87325461d838d1659591e30f9646a5f3193c97c55578066555ab35c5c12ac957663bb95d8ab3f1afcacf558f8be2563a9f2c17327c94eb637a93aca34717048d1529d89464a7299ac55526694016b3595b28bd717ac802567d8cea59f2b60c5e90b715afe31296bda3820f1aa78d4f107995aee009801b011d5ae62f085cd0bf95ade13d96ad8fbe2022ae7d5cf236d4596b56916509263282b5ac015003a023ab59c5e10cc55ac61f587f8ab5b56b467156af84562b42b56d16519755aae2e883daad53064cb53c7bd07455a9602d9684ad470c4c7d956a1891611342ac569f807a00fc7bb569d8822105c776569b847a41a2b4cc5eb04d5595eb2b965eab5b)) (q (ReplayFast.packedGroup 6 0x294425f83c30196020c2b58567191a0f541ed9195002a549464885b9234e17fc106852f08ca33c420b8e571b6a33ac7424cf18ad6159c6898cff1a4633ae8d18436991b27741fa84e509c229441e1808319d610446e68d93234e03c42fe8cf10ac63232675c9dd07ea13942708a510786032c041856319e638cc2098d1b1b26469c07885fd191b1dd43af96e31921277652880cb0ad215946468d41088233ac4ee85e5283a377a4eec5690aca32345288d4108822774675c5690aca33aa4eec0830bca51441ff44e594a215a42b284e513ba11046584ddf9b9a38cc2098d1a9b9b105c2088d0a93bb294404189dd0a6208346c991a693bb29442b4856509ca276c4ee80830e9e4b646484dc58416084ca91853089cb29440658dbb09ca1d543a7848127be13aa272c0cb1b760fd41df8a51010615946e28213234e110427289b3192113960658dbb1b8a13941fa8563042a1d7c04187750bf937160658c709b83083424185309b7713a427382130eaa123a528ca512e7d34be11a906894a329446974da5ad921accaee4a518d6629426cfd313074d29460658a5109d6080cb644d6ba6920e9a65bd6f90b7131c635984ea94a334bc065973f14a215ac2b38c7107d6330a638d6c904065bca528d73f019636943bb922b14a2157c2c34a518ace3694065973f1b3e36bc52887772366081c0418c710ad6159c64e4c718786159c2b18655028a123c26384e107ea26bc6b54a5198e229442518cb69b4b5cfc0658da51b5f1ddc9e44da5ae7e367c06580830ad6159c2b18da52366081c6dd8cc30caa36ba6ddc567195f32bc6424daf8786051424791a7098e13341fa8443004a16e26d2c7772e7d367e0658d99840a5b226c9c6552bcd35c6244848b0eaa33e610984ee99d71224b04865514de128c67549ab8912122c3a793808e7306d497b40cb9ae215ac2b28cc51ae215a42b28cd719f2032c6b889ab010615944e789d119ca358c3769525097e14a42a48ca8819735c42b3856519ba35c42b58565198a020c4d58d711b2615940658489077e273c6b140cb8caa1d3c3aa8083135635c46c98d990e721cd42b289cf190e27446719525094612fc6548a692b8614a4a3485310d3203c41fb8533168e08040d981b505a658d461293d101960e1c3fd906911560f6c388861f08dd36662b585670aca33144e78cdd13a20fac6b195c3097e54926c9cd711af315a42b28cd69ae315ac2b485071ae233049c28ca49ae3141c6974d6ba4121d7a6b1c489234e13741fa820d192214c26aed5c3091132be53384a319bd326e52684a31955324637886f50b71293e32a91a6935726ac28385651aba32a24d5cd5d0ad21594658850b1936357464883c10ace158c2b489ab195e31bc22587770d8a16349558207149e128c65986552e4e1bc43af4c9b9aba15ac2b48c9a9abb15a42b58cf9088233042838cf90882352e2b5856519893516078848e99f333e46974d4380964652697c5670ad23352648c5670ad232446978cd50ad615a42b285430882332a6a0c5690aca32c2697cc91025934662f283f89923324467cc5670aca141c66e4c918a0e20fc2b585650a86110466248838022465a420c5e30d6e16e241fc56519512056157958e90230b04ac747cb8e0a18a2050c56b0ace028239ec8690a7d1a863bb85868c43183430785288bbf00e4045882b079916ee2b585670ad2159467483eb199914f63b893c88107173404144e387f255a468d84dd1a31129e41f882c889b120caf541fb8ace15942a58551192107d644391ae834300440444083810611340d0412d8ad23292050c8230f0220bc409843900060f32045c56b0ace3512041c1a10116168442085c90a7a204c271919d0106348c67f8501007e20446898d190a3249f41898cf8810714cc40a883f102646742cf85bb0ad615940198d991a82140425484a7020a020c6978daf1a863692041c5bb010601b498140838626204c2dd80331032220c40e87970bbe1a84041827505fa1fa40fe873f055a1ffc2b487810ad60f941878245233a14042dd8d9923320ed439c81f503f60d9c310812d001a028430182848c431cfc39e87cb0c41177e2dd85df0d4301d498145df8ad21e042b583e500661e5c39f873d010609d42ef8621848a16ec1da8d4b0f9218843504d4b8b321a7445f4d418b3e15ac2b38d632e6604146a08d710872027c14b8dde8a7b16ec44f8d2319fe00fc1e544e3903221a429e84e31b760c3c711453d8ace1594746853d0e1238a2420c1a1011635e42d085bb0ad615a4420804f00ba0f1c40988190f024674423886907ca14046b584e31c8638fc7238e931a95210642092831a9735746a583111b25357618783131ab935e64208d632aba204c3c085c91b3e4a0c1898d789b3f15ac2b4804f00ba0f94725484181fe16ec4204d99879a499c6b54d719d1a350472f8d431cf935ae2b385690cfe12d26b1c5c91b8121062b58565095221041e3484380b64c6a271c5670aca349a045c08b089b36641878e10822f029c014408b880616ec2098411080a210c08b8d1b1c8a36d4ab7803f102239dc1e7859d09c6017467985a50b46159c2b18565102646742808e5709060c4c6b88043026a00a40568445089a087465a823d0115045e2d0859d022e33fc687803f1022346426e83ff003649aa408c5670ad2) (q (ReplayFast.packedGroup 6 0x38941c78b3e82d3352c73685732ade358c724410799ea15b42b1856f0ae634f401b85d91a3e55bc72481691c6a171c3268403085e0f347368e83103a1e8c3c680ff020e04043fe8e5b08da026c23b94a1017a34ac64e8c9f09aa135c3028607033e15ec43f47fd9a7a00dc2ec8d1f0c9a05a471a85c708060f3440e87a30f1a03fc40b88890ae615bca5b8ddd0ffa5ba40d0c01903411ff607f8e6d0ada15cc74784732392486424e8c9e8f1b02e4a1d809b1bba52dc72d464d9a7a176468f81691c6a171c2b980372ade39243c680ff0ffa19342fe85c90b963a3c7489257103a0c4c17e87a31aea37cc05d8043026653b2326c64d0bb2347c2f38dd104e638143678e9106260bf46ba8df30086466a3fec0ff1a7a19943fe8a418cf23a3a3fed25727fe207472d87a3296e50ec6ee478d9c6a34f42b6856f0ae639b46a58c6b0ffa0f34239881d2dd21e343d1956c82d315cc2ec8d1f1a7a00dcab78e49085a492c0b48e6d0ffb34f472d809b08ee11c43c680b90f364674a1982991bb91e362b6857301fe1c0e33c8a4682d3176468f8d3d006e10b402285732ade39241db82450ada15bc21994b7296237747478e6d0132170430187030cca4724443888b23321e8414480b9017a03fc0ce8a41011a290c02786e70efe145c67c82d702d212cc3c6885e8e07176468f85cd085a15cc2b785fd0b4e560422b46ff88ee102c2698c788c9b176468f864d1ba638d2326cd3d006e171ca0b45d99a7a373474885c51b82396c2ec94b71bba36ecacb45d9a96e377404c8d130b8a377c01b824519ea15c42b1857304ea37449468e49076e371471a8dbb1c46116c70580b91d1e39b43cd8603266e496cb49809d0f921c1c38186ff05ae19342ec87fc9c47179ca5b8ddd0ade15cca4884511d1e006490282a12d2639b26e2d4b71bba02642e280371b8938469bf889e9b83373474885c51a7a15c42b98dc104ea37449468e4900d634f410d82090ae636ec736811f2901370604d803704ae1f543d08dc09b9b37346efc5710ae6014402994d49b9b34f43a882111b9a396ca5b8ddd013249cc73d83bb1c1633e40958e111ae9373669e875104220ee404d8dcd1c6a49cc73d8e0b19f204ac6ba8ddf1c2353cc6f94e0b806e09143c2879f1b81377e2198d7525320a642384dcd806e171c6e2cd5d113e20743d18dc1817236ee0828e6c9ac711dcaae88130f024674a628dd10bce016c9029433055e37726aec4030ae215cc2048d191c91352e2b98e6d080a104c724956f1a3d34aeb40955c99f304940918cf89a271a0433f8cf99be652ac73d4cf18ba25022675c45d00920362665c5c7082a4c0a646cd2b04ad2776b7e91f12cbd20fe0d582390a8e078232fc39f0cbe1d7a271c235019a078a225c0d708e5020e27180830ad6159c2258cc28d77151c9ea444b8ad6020c22587770b0e150c64c46878366277208bc041022d19768ca8589801e520a225c0831a95032e11e85888107032c041874b0e8e1d0c2b1815a87eb33e424740cb8106323468980cb0d161a1c1fa973f1b8a1b3427543f5991a159c2b2883f19b9032e6898c8d0aca36ec6758ccb139e032ca928d63089611042dc86bb07ea1972665c0830b96344c6dd8ceb191a158c2b289cf199533ae1e183c1077e3572665d525199633c464885b90896469c10c8ceb0ebd36ee646973e907f1104646883e9a2732346bc4d0f8b9e190a657c3572a39323664685072366080c1028673195e159c642938518d932be8d982050cba081c6dd80830ac6128c65793851352269c65586550b96343a657cdbb2366100c10180ff0106159c2b18caf0caa04b46894dbb8ace141c9e48a67270a2932646c5670ad2323466a4db5836a1be41bb41cd86a20732691c5e52839344e67f86b3010613ac266801326321954b6b8dde99ff1acc28491e699d71d342708dc087eb086410985630ebe33ac1df83f5010615944d985cb192133ae2778525091129462e983d48cbb19741fa848e89c71b34041412dae361a2c343821509d5032e2e5808399fe138c0658ceb2366081c102820314a2161c2a1812d0106158c4d489a71996343c3aa9525097e13aa687cc910ebe469c35b844b0b7133fe2718a51019633ac2c385430ad63262679c7470e8a5c32675c77709c5332e2d485ad07ea33c2096c4e30eee138c52880cb0b0e150c0964c8da70a04b2271cd4b09c615a42b28c8d19d6352c06585690aca332a675cd4b14a2032c04185690aca0f0c6758d4b09c615a42b28c8c99d7335c25f89cf19e1332e6dd8cd6991b0fac66b49dd835e00a2272c2c117ad138e06580830ad615942728c7d09c633ac1ed89dd0816105c68749dd9c8a103468d44e38bca15942b584e518fa15a466580cb09c6267635995d289c70ff400795690196020c25791951b9a138c2098e3289cb294406580830e7e158c0f787350aca13941e189dd097e32344ce952519e213841fa8c910b72112c24691a7179a083410c80f10a5e1d7c5228775192631cc0fd92cb0ef230ecb6196512db6187c402861d24264c7a678d5250912123c22582132e4616e2646c4e514a2277425f83c30196020c6468ceb07aa465422080152a4a1222675cceb1c6610147224ceb881610447174c8d89ca29444ee84bf0786020c2b283f5191a110422589b30b7132364ee83f509ca) (ReplayFast.packedGroup 6 0x24dc2d185ab28b2237403a8900a9ff009c00b8156a9e714d494b54d5a3a20f32a64c74d0e861b62a60c22b06aa597a132c5dd04c952de3a68724a963082c0ab956aa95f0efc1e09608a94308c4086549181ae11b2a40c3bf07824deaa3ec64909324802a33c50d28ce13baa2ece471c89511e0b2930989ea4c22a15c237076150768b482bca82f0afc4c453ff87820f0ca3e53ed8c924c329efc509279f1accae853c38a163a429c5c6b30a0e57429c4c661077e0f0407d8490a703081415e537f877e0f0432a8490a6fb06ac9c5537b8caa122297fd34725fe4cb29b3c4f526ce1acc4e55357877e0f0c0b1816526ad4d9e27884f52ba2272a8b0c0fb22c14d5e4b093b913954d261879008a6870d5c35a839d06760ce410b81752d061d7a99bc6b50672179caed531f8d26131a579caf3173d12ee93384baa63344048248301225544d67e0902d062644d2989d313061e3912989d3131efe0be47b5531385ee0c4480653038ebe149472b471f8e3e1c643af4af395e656ec5d152f789322e2a978c38127c53e56056845699f33e5467c52b9877e0fc4a238c70a557182c306875ea5470fc435f95cea4d7173c34586a69f373f8c7bc82fd1f3548fe18483012261487631f86330b7145ee5a48c5919c656ec6734c2fa2a63f4c1899042983714642ad4b578ec614ec8bd4b1398362d5c589838d185d2d5e1bf8b56a3f3076c9ea413f9cf604fc8db51f582e631c28f8c68b099946f635186a50b71468e1cf80f3015a08728cbc77328b93a5601c83cc9d271ad419f455da5e21572261c3bf07e205cc27584c30b713a463b8854f0b0d3a3e0628882956306945584e8d88be5022143c039013202e43cd87a323322074143859307993a263908d0e9d0f57640444e858e0e5882741c2270a6e160241ec83d095139f63bb85072791224e3b3849f09f247e2335c8930cd539ee35f95c099f333e481c4e77870a0b549c793c32711382e02f8e0a9cdb0eb41684e5f8c2e147c22a4e5b8bee5c4a72bc145099939362e986a69c971a2c724c5190999391e17e830f06263e4a722ce4505f60c3485f4e459f860bd47ce4e4381c615ac404880d0f721eac0ff818b037706ec0844e3fa572042a71cc37f257938de2cf85af0d4d38d60f0941503b938be06b81e29c3f17348dd4df188ce4a6a6d9c0ff05a135be70f8db31ade0bd46f84d6f87360e747178e8706264e346b74e2f873653446b7830d1c3d38a616a90a89c4b1a441754e238b42190a707c49d2d1d382e2f38e05856a48126f9d3a506ee1bcc353411181e219cc1f5964b08621174b04410b821607b40884ddf95a252bc5654dc18eca067c29c8d52954f16049ab8516834b06946e04a9d8a1645120d2caa715be381411f8779034a2a0416489fb04460afc54c924906ae2a4c54e8d9700f237ca553c2c913f612940d28a810446377cb178767154d377e3bc81a5150214ec6ef8ae29c0b0b244fd84a3228a142c5604df3958237ae28591b29bbf14cc29b8add159a1bb49e74ddd8dde49126e2c3eb2c1106960d28dc185962b826dec59d0b521a9a0d2cacd034a14cc2a88adf1b8236f457187610ef2371491b8aa7a4820afc54c41a59ba20d5c54e8a931b7a2b8c11b82bf01ae4dec54c81e303ca2a9c12d81a5271a0e1416a8157285641726e8c7792a39373625292a3246d37162528adf25862b32657c779195d370616489fa9b7b08dc3b982bf266a2b326ddc1ab0a9a47f414e81e29b2f096c070864b115a4bfc0874d758c961d9cb7e84a5247d358e28d84c69ac3169c2d782e92bb53576b1993b89a97064469ec22b26cd34aead5821c816f4df405b4d1f849e0a7a689c46d2dd211ca67ccf9521860bec7e44cf580720f2a64ed11d224a11dc8904c798b6616943214a71849e5b92537c2392d91290e3fc958f2b3d29061ce81712b46217635a833a8ffb4d0c0ee478d8f1a383c6cb478d9b2e0e6c1ce8deb1c6e4e341898d608c9b00d40de80bc8c0f08ac11789fc8c0b2ccc656853b195115ee0c1807e820f041c6de4169849202643bf410782d238d428981071c91144e2b88573083e3462083c10702d238d4a7f8e5b1cda11dc2898573198e041c0b48e3529fe396c73684770ada15cc662857b02d238d40838e6d29fe396c23b8573094a034452c457b82d238d40838e6d0af653fc72d84770ea21d242b682110ae6327c90c829705920334712872906f22c54620457b82d238d4a0881068a27144c2e08a408a27199408381691c6a53fc72d85130af6347c01882570fa6222433c91cb1d1d15ee0b48e35020e144c2bd8e6d29fe396c2b994c1085a39242ecc477171515ee08381691c6a100cb774513820e05a471a80490b9a543c33c81691c6a041c736866529fe396c0248e8f0c02189c4438781233a144c68f94c1085a0464724808d08ee016ca628dd08a2705a471a81071cda53fc72d85710ae609d46e8928d1c9211dca1982971bb905a60b48d1f1aba171c98182791c0a1b3c748830f1c4905a608381191a9639b42b9956f1c9201ac2e3803f020e33d42b685710ac615bc0b48e5b296e540c90e91f51bba17fc74788bf079a204c40b87811112472433286690cce291c2178e830af6176424c8a6f14e2134c26a86e110ba144a2ecc5732ade3924a62950d1ba115ee08380b30ada15cc8c4849d01ae))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc39d957291eb4b44035827a91db1984af648e78466126432482ce91bb13d4707414f807a04940a783cc8b6b58042d5c5b50b5610442038f1c91ab1dac9e948cd802e1bcc37b97268d5b24cc46c807912dd16d62d58f1108163c522d5c40f082e105489b45a39eba449c0df8fb88b17094412786f906f50f0e112822311b50f0629d8710877b0e2c1c48b4a876727c41d142cf8ed2526a0b7c5c90c85009e96881dc802f009c2d185ab2342005a013c02702de262411982cf295e009c0b78989002e0ecc48383bd0782537c46685330932162c4d24027920e009c28589d082df241c013850b13a20e8448380270a16005c5589357127e0b244738075094a05ba1dfc22b2e0e54aa167c0170766241c4ee88e682df005c1d989070452064c3dd87b90f5221cc08795b312a9007e25291f2802f05bc2fd816f11ee24fc2da83c3059e0efc00f8017011e23d21dfc3b3077e257446e955f058e265c4a680e90c9e096c15687e924261fd440293c7112a266c9c5899e859f262435682cf11b91ab64c4801f120e005c167808d11a905be0b789a111ee23b41e189690b6a0ecc483891502c61ab44c48911045627ac0c9938b295e1ed44ef89c710a255d2356c8f7059223b20b7c8f711da0f0c4b4893f0b6a0ecc48393df2bb2277c48a89eb0d5a05bc9db87b50f721fcc40488fb065123de07f927b11ed23ee12d8957112a505a47bc8f70bf623ec47b89071e3e142c9ef893f0b6a0ecc4ef89eb122a1ab40b792a7276e505c3da89570fe65bd247dc8f7078617ec4b448f7933216d400b801f01fe023447ac90711ab3c7c1d983bd077e1b5c47b48cd8766241c2d845b58b6a23341668f84919b235447a88cd12010f0e1e18017120e007c2da808f0dae3c7a46ac8d511ba01d449b48d580f601dc46a45b58bf6275a2d8c76b1f950f0e4eb88fb059a16c48049289271249ec1df83c3277217ec49e85b5120a01ec466c079119924161d983bd077e23de77688f71ddd16d6480899b02ca272a2d8d27b077e0f0c9dc83b30b6a168c2d885ab02ba084c9bf85fb127a272c48488cd120a240403c8960939708ac4e5807b00ea23724e5c3b3120e0ef41df83c11dda3bbc77881930f761ea447b899708ee477c46e493da4f60ecc1df88f511aa24dc49e80771ddd24461d983bf07822444abe496187c23bba47dd0c1131123de2028ef2876716c42d589610b4616d41df83c3076623d41a488fb2772242447b8403002e007c04789cb224252041668905119a0f8424b8f1ca24323dc2018f858b4616ac2fe49cb92c216ac2d188f511ee100c03c945911992446b048f848767168c1d985ab11ee100c2fe48f792c2241c00f801711ee24042858e871e3d23de4e58961120217ec4b089071222233448a96fd094a1d9c43a9241111e23dc9c489050c9219c24e5c9611396576448049cb9396258448094af0bf625844838911120a24543b5823309324aba11dc779047647fa4b0c34112c244844c48355127d44861d090c18ef2505c86050cd840647fa4b0c93f069a25826adc391033e356a860d1ff04064a24804c6b506793f863b1857e9fbf0a5c9d74fdb8456597a7e7c14b2b193f2ea8b963a9f8f12649f64f858926127c4e34f438c965292707c1652a55296e118923892ab038c070895493970b244c449c381ae07924dec6491c1d26e61c68dc08a07140c52d83c8936b1d949e949ad84fe0a7a4d4c7690ce125564e1938912a9241e4d689b51352241c27b8998935313c44d449b589e24f3c4e549a9abb226a24d8c0751b2d26b64e89367120d26a61de83bf24f610c24b9c6b50db1253e112819f038d249637087650e1d2386108875e91730d043e3c6b506711e2e20284771d2a20aca30473983520dca25ec5690ace12f2258c5c72951009e01384031e3e007c00b808e886b0c3c1868fe287670b2c4c440278f160ef41d991152aba205c44489a9004e0f0489083bd222a16d42d186a70dfa5584320912e804f009c00b91310626055c7de43b38f160ecc21a830f05ea0c34258955d102e222439c830d061e16d401385a3002e05643538fe28e73009c00b83c10dfa05647f18fcf0e4255847f04435876610d41de83c123aa162e068846c89630ef400b90c110663f1a21ac925071e0e0c1c489bd12e6505c4c486ef27fe253c16492450b1626c44708637136a26e43b3924312150ece3c58027002e0f0421a83b3061a055c7e74435804e005c1e1830d02ae3f6a1d9c78b117209142da802707660ef41df83c107860c04187830d1e8653fc7e395331f563f2c2e3955d05d20b9c409881b0e724ee41958781136226b47c284b10bba531421a87c69e8716d401385a3002e155435381571fc522e61de83c126fa22e42889491136122e678f801f002e0bd418690cd1fbe22e4271927a8f171e2c7fe900920520efc81e83c120820ef481a8027002e543c7a1809b2a06193405e94ed1ef1540e3cd87a3233a20741e685930136540aa87c78b052e3ff2804c3bd206a00e414b8f428f170f0482085b5004e1e2c3f2925306b60ba4804835d20511e2e1e090410c12027c1df903d0f16540e21d84772085475693d8f1e928300c42e091d504ad24f64a083e112793c7e1de83bf2c02540c78f4f2380721f84aac4f1f87823c8c1df8f1f2c92168c2d585fd290259847925503ac92) (ReplayFast.packedGroup 6 0x24c41a4822504b607d42c789090a2d163e42f88630fea203c9e391ed2cbe27844f689ef0a0e163a0fac2c7068a25242a9896b04b60d8c4c98251049e0dcc0d4893106b623bc1c481f4921314cc29b858d13d907d6126824f20aa3fac83d92530b8246640fa48ef86b60d144a4855312d6093c21982c704b60d8c126829d121241547f58f4724a649644774909868a09441278373035224c41b18389132523be01b88ef13750d16128824f06e606a4494838f068923be16382a1049a093c31c82d101fe50ec05c809b20ad0d161b182c711de0d1412d890891df0944127837303520dd436d8553036a256c4b188ef12350d16126855306c624241a2835920cd2426128824f06e606a41ba86db036a24d44a1891911df089429c8dc113324c5a475c225262d0d8e16483628aa70944126824f06ea0dcc3a695b486c70b1c128824d1276154c165895706c623bc4f78231094a1d9c92096fd122e01d427a8d9713c239ec4b5436392ae2584165893b0aa62434475890913ca06d44be8251122601d41a983851dca0d8c16a8966921308c416380e10aca0944126891300ea0d4c4848ecf0f8e096c4b3490992260b1c1cb8251004a005436783571d52259c0a1815102c61ebc48481a312f919ae335939a921b24ec2a98957121a23924dfc0d713452436163864b0ec6038411884a5248248dc99093cd0a66243405992910219243616380e10c96093c14f861f0cde22643d59351121a23c44d1c237267d255e165893b0aa60b1c12788d3128e2524118864b094a255c49989a3123208dc4db9187133248024dbc5330a6a250c49c81ab1c5d268e371824f070e14ec0ce8c7b241e266630f94ea92af12941638251049e1ce492193211231254e126824f20aa09d47fb493ba4921b5c8a2490f90764be23eec25b23ee1f7413d48e38b4a16cc12786432c460a7a2a9c9ed0aa609441278385071e25ec39c892c8aa723a400e824d002a154c26b80891da1135e4748553003a005426b80891d7d154e4a28075121d135e4a282c7003a005412d827304ea2594044836386ae3baa1b0c2771fe10c86128824d0f8d0b1e4a984d706420d8416383630936234a163c957058e24ec24c8946863f0e54128824d049e42dc84e831f20e90d861b084d712a60afc49a43618642135c4a989570ed6154c1b092b72a4e24ea1b0c36112a6135c1bf83811292246449c824d049e155493f80d72839154e161894686c3254c26b836086c7255c49d4361933224ca190c4d70aa6251218fc36106c60c7c190887e89af254c16184d711c6154c4a989571366268c24c89b691c7254c160801d049a0054471808920d526f632282ce9317038c9e948e38682254c26b855312ae0afc47188eb138a27a44c8891301c61dac4ae48e38aa6254c4ab89b31346239c4c144d792a60afc26b48d5a00e40541788f7689af26f42a9895312ae238c26b88eb138a27a44c8892f0936038c3b5899911aa25f4320837f1a3e02cc63f44d791c626f42a9895312ae26644df955b0c82347c05989c709ae263c3d8c92d06fe25ea26bd55b0aca129411889c9130a247c4b680e3268e06741c987a50f521ec441b887502ba548491b96fd07be135c29984f113164ce427649c9894a1d9c4e4837f124e038c4ae88f0939312943b3897501c6257447e49c791b623641bf88ce937f254c4ab89bf139612944e349bf8aa6254c4ab898f137e24b4474849d0c9248f2471c9bd0aa6254c4ab824f01ae242414f861f0c822354471898f137e25ec4f688e9093a19241c096e091c7272447188db11b223bc324849904660e04b4749c9803a093400a84a5046227344e480891da927264e8898729a60e0432489c893a325d44b6864929a5273625289cb803a093400a902520ea09d40448f0491ab154c4a98957049a23ac4e289e9132225f44f7849b01c60e04812907504ea09cc46a49c78932238a4dec2c112a526964e789290a6e27324d0c22b06aa0b3a4cfc22f2cbd266e2a891688aa71ddc2a9499984a2093c1b98375041a1d3c53845538aa6254c4cc82c30b66093c4cd84291d22161c6288467053d266e4cc89570b6e009400e85ad002a142c74385870862150c20084cd1b49266616189978b4a16b42fe49898a86115a4b7cf451e7609d474e49698eee16324b0c01d002a02224aac22f137923de1c096da8aa7254c16089530aa60b0c47b88df12ae268c4ca80e3136e192495289bb057e1d844c18939045e4a7247bc8df12ae268c4ca80e31246088c16189b70c920afc4c189390ed24a722a9c8df12a6093412785532c4623dc4db8657057a0814a3f48f7924625544dd895312ae268c24e86490446093c15f88f7130625c41bf968f0c3e0a7a4aac95312ae268c24e80e3057e260c49c92db101a1eac9a889028aa7237c4ab89a3047225542a989bb28fe26dc24e87611206255c4d180e3057e260c49c895d86aa5c224abc0fb0cc229c24aac50b27a92536324849917f524fe17d81c4927b19e468f493781ae18e468f4915a26640ac17e90ba91f7050c17f88fa922314e4492490984a2093c39c49078c82035c68f490580ea3baa19bc35704a2093419c83370e8a4332480c22900ea062a47dc2511c8a40ba2c5d07d205e09d478741b5836a162a47bc251049e4a1232dc65b057911fe00b96cf249d0f861f0883710a2)) (q (ReplayFast.packedGroup 6 0xbf4850434585120532046c24f1fee0944847814d0dfa19941668637053e427c05986291116206c0468919033a24fa046c24f1fee007400a89531dbe023473f84032aba4262153c251049e0534942897b04a2093c0a69285068a25b416382a105a20944127814d250a24cc16388d901c224741138637053e02cc1b182a704b625641e08425901a1eac084807511f90f06128824d117247b21b1c2c711b203843f687ab021217ec356434584a2093c0a69285059a25c4144c6411219097e163825b126907d629c939c83974adcb6d88e8836b020c70c414d83ea269c0a681b506c6072c0dc955b04be0b34486861f051225b44c88761068a143c29c8552868b03fc389898f0a76089c5ab87c51166506c01a94ef10690a26486861f13a608941a282c684bf0d8c0da81cb0372556c0fa89a7058e264c11282cd078224320e5c9d9134e07d40a68433036a0d8c12f955b084a0b34486861f0512263c0e583c3058e264432585a5240212644c2951f2d8e5822144c38112ed097e4d381f501a2053421981b506c60b34486861f05120974212825f12da25e44bd86e104661b7c98b425f84ba0b34486861f085614cc2a987652c8a097a2a9c2c713222634325866a8857138c2368dd325a10f0eb31898f045a23fa144c363059a243430f82c7123e24bc389864b125a08ccb2841f5934e06d41b182c70542093c16889370c72556c14f80b303ea0a2448f8931119e1d94070822f075220343d587108557463c314428993b20d8c4c38363078606d416382a105a2269c49b81f5049e18e414f80b32ab6053496d8dc1101a1eac15588d901c204244a98609013e506c8c8828885574b6c40287fb101a1eac3e18dc106c60f0c1dc82c70486154c0ce874327a24c7429d81c5013e506c4748123105e0384084807100da1e120fac3632ab624d44a489331232154c3a1853b128905360da8363058e0a840a681f50556247c21282d1064324dc4c142ab85560d8caad8425058e0a8419082d0884b08e400e85a5004616cc12780cd059a0a7c9ad86432baa15444cd87471d4a4f5408f8425085649a2155c2ab06c60b1c15089310e260b4449b89ba85571c4c155442b885635146894713859a16942d6890885571d941b182c705420b441558919119e038411796db101a24f43d580b30e23042403a88f08557005c4b085b70b4a16cc12685ad126e297465b907320463c0c13a893883eb06d415581f48dbf25fc29a8978864324dc4dd838112e10aae155837d12ed0aae1b1898684bb06ac2a584e283eb05340da836303ea264c48f896d131e09740e5c2c7054214cc29a898d130606ac49b81ca84bb0d8c4c987630dc60b1c150824f04ba0a7c30f93e31162200c973898d03560aac271832085570d8c2a5898284bb035c4c141f5829a097449889ed055608cc163824f03e90f064f7864b0c3e59444f742ab81ae26ea12ec14d04ba0aac4944319849a4d8212ec14d12520d8c0a6876504be201c442825d063214cc40487df04a209348b983c109c63a4c0d582c70b361b7c12d88f48dbf259429a89628b370d541a488f88783093c14f8363058e0a84190c67905a10c6616382a1123225144db8939046a24dc168425f87524adcad4425d8eca05340da8363049e0974388861f053e097c49680d71365097e127861f053e08cc95b880d0f560c6412f80d11245097e48c80b3058e0a8412688cf05a2588c070810904be1184839827520450c66127861f053e0aae06b89a684bf0074126801520f240ac13a8f0b0bf6023212ec363058e0a8437086e312f224740d58971126e152c0e5d3dd05a1066606b8970829b06d41b182c7048606e4aad89d910c60f040f9819d033606644b68933118e25ec96d853b1012203440288070fe21f0c909888503961cdc36f86dd055a0aac12d825f04ba0a244ac87e50fc60c843c4859b0682094c34f814d0631072e3b28251049e23ac387861f0d360a7c05981cb028623ea1e0c363036a06e4aad89d910c6009400a83c11002203445892db12da263c37193d10ec614ec38782ff05fa238a1e0c363036a06e4aad89d910c61f0c38987fb100a22ac96d824f12da263c3718763278a26641e0471390061f0c43b8363036a06e4aad89d910c60b1c15085a50b66090c126824f0e26232449a896d131e4f4498e853b26424f14140951b112e02cc42f80350246263414f82d10c86264407f8499287626143cd84410efe097483947138f86094412792db100e2214477897b0a764f14a8d80b302860a7c30f87130d3623ee72388fb200123be2a9853b139d238e0a88f6e90c727641b181b510c6238c16382a1290e0b42471c86306c606e4aad88ef0dc614cc0dc8363058e1694126824f11c6150c486861f1d1a23ac839909b13222634152866b8ec219aa486c2c70542093ca2b829e91c716942d688e3121357642fe48ef8a660d8c0dc955b12da25f495e880d1006225c4bc854312e1218e1b181b92ab625dc1b18743130d217e1b1824f01660a7c31c89828e8708940ce877b25b6203440287c30ff64f442a98533127a02cc0e285870d9a23ea2c7c679053d154e96d8807110a1d940ce824f25e226646a941f5853e187c0fa89ef068b192cb2841f58c7226ea0dac363058e094412781b506ea0dcc2a986db0e86065c10081a9068a264c4a4896b13ce) (q (ReplayFast.packedGroup 6 0x7ac0b3425f8bf6265212ac22f0f4a1ea4909880b115a1ccc1d541ed82ce07240f5c937003907260e489b28397059c00e893711bd05ae1658167811a059c1638251049e0534942801d046e1dcc150933512e1059e0a6801d011a50ac0b3894702d632bc4b3416b858e0944126816a82cf02340a6801d28560b1c128824d02ce234c19b88d702d70b5412d8fe7061e1b3c8324167858e0074150814d011a08dc3b99335003a05343b982371b76059c657895e82cf005c16380e10b6e16b42d285b3196e053400e942b06820b540e5893905aa0b1c1cb825104860934127825b23ee372c8298fe720c21fa43f6828305020d7c12a825307721fd40ff832502d6059c35586a923f5072e16380e1029a0074a15834103d608a4479825b23ee1fac19141c9803a4a940a6401d803a0724472401d8e2600720e4c01d127603fc0f6814d003a1dc41278637053e588c2a7872b0d9a161a072c7710a89023616382a105a1007e0418dec803b0944127814d250a023400e897b070624b200ec01d05920234128824f029a4a14072801f094a0722072c1cb011a0944127814d250a25f41c1892e803f0074164808d04a2093c0a69285058e007c14f80b301ca461c0e4c8d90706233a072c01d0592093c14f9623029a14cc1e19638803f1d9c163864b054e00741d0808d029a187c32092010546248c0e1801e803b261c0468251049e0534942801d053e1904491837f12e10076046838904a2093c0a69285011a1ec40e580e5003a247449781c906ba0b1c128824d1232096c83141cb81ca023400e8251049e053494282c7059618dc166829f138e02cc0e587b104be247448c835d04b60d2444a8809100a1fd490983250e7622b212fc22f058e03841bf8933084a22520e5c24f029a0b2c0468251250a097a072c08d04a2093c0a6928501ca072c165825f923e0e0c4b641cb81ca072c1a241ed858e0a846d941cb811a0944127814d250a0cdc1e089588393129449180d1138d048e320897081cb093c0a6808d04a24a14072837d123903961c4808d84a2093c0a69285011a07b407289591236048c4ad876b03921dbc31b829f0166581429985370e521bb44b141c9829a0a244af4123829a246c15382c705920b2c46b8967094a1d9c92085811d0614cc4b1895f01cf1bb4b1c40e583da0a9c00e8251049e053494282c7039224740e580e512da0b2416588d912fa1f9c49940e584a2093c0a69285058e039412d893281cb0944127814d250a0b1c95b8261101a25c40f980e101ce03943e1812283970944127814d250a24740f6801d058e0934399864b0c9e0a944be8975059618dc166896d053e072c0599623101a1f0c457951920e611044bc41c984a2093412f81c88547260c16488de84c34adc90a82ac84bf0074163828303da15940a686fd072e094412182a50546098416a9001063e097c3b592b7100a0d9c1b1819d06ca190446187cd217a1aa42e091cc86cf4adc40287fb058e098412d814d06ce1b9426b86411271135e1289001029a1bf412190bd0b8223148e6431f858e096c153856505920b2c4a388d30ece129418f42a7846608c4113891f0592233a0f6c08d12ca0b1c128824f029a4a144bd824d128a096c0e4c2d520b9023619b81ed131e24b44d98251049a39ec4ed8569044a093c0a6928512f606741638641053e02cc06888e901c2023440688b9074502360a682c7072e094412687c303fe07240ae808c83db0cdc128824f029a4a140f68197054e0d8c320829f0166034495b880d0f56135c48e88cf03464d1c49592cb124d135e0cb8251049e0534942819d033e23644bc9347259625d21b1c251049e05349428971033a248a153c96d033a247a0f6c337058e0a9c07081ed11b60b341a241ed858e0a9c070833703da233c166836283db0b1c00e82a7256e20343e182a301ca039c07081ed0246093400e82c70546009400a81511206052c7c14123849a3fac128905d029a1bf4121824f0c820a7c83d80b301a2180c2e081c5118218ac091803b085722243c243c38dda2692153c565066e0944126814d058e0e5c1538641130608cc95b880d03fe057474942a78aca0cdc0a682c7072e0944126824f053e02cc3e386b507861b3c19f872b02ba14cc3cc87bf100a072495b891e811b0cfc2999338803b0234165808d029a0b1c00e8919128a251c164864b0ece234c252923b0fda484c43b8891246e3a0c33785331286187c3769244803b0234128824f029a4a14164801d12f624b41c1824d049e135c82a401d811a0944127814d250a0b2400e897d11b21294153401d803a005404482c7049a093c2158ecd1d723b7c12d82731dba0d5c1e0442b858e0944126824f12a60cdc1e0825b05aa414a1e0c38312350a9e00e824d049e00547fd905904ea0224770408d811a263c1538345868a260a153c935029a0b1c1278015059a18dc46d829f01664bfc4c286550bf65b5c4c0807909423b82046c2a704a2093c0a69285011a0dfc496891904661dac1e082cd0c6e271c14f80b3085612842fd892088570b1c070824d049e04347fd90590f5209cc40583aa87830a9c046837f06c70d14491408d854e093412790551fee0d8c4968945044a09cc1d1880d0f8602341a289b286c7093c7fb8251211e093482a8233256e20343e1808d068a24e413990930d9e) (ReplayFast.packedGroup 6 0x24be2b88573124524ae1848d8a924f0bcc1778dc6924717942004921868e2fb248fc91f06a60d3c555491f951a0d445bc491b9b6e0c1c6b94919a9ae38b417a8df69227179c2fe490d992a113c56448f3a976115a373cdcf04ea34222b7c4d323c515b60828e108ac715bc2b889192452246c6b64451921a2cc2227c4f509f2323a1e0c183030a3412193c9031989068e19385330ea21d2439481a30c820c9e19394b9064e15b42b783c1168a2d1a1e0c56d0ade53da1c9c49b1895098611588f281d303a43278260864f068c2998209042238ba14dc49d1989068e29987510e9215bc2b981a3123e1ca4393948f053615dc9398922853715bc2b987510e9214cc48f8729291e1c9c4899273124e14cc104821103c21d443a4891f0e4e1ca40f1829b24ca53442b8933d0ade15cca4786d12a0a24aa0d1c5330ea215b410482110346308419389211fbe078a193c7510e92084493282990e51068e2b683270346294a193c56d0ade32d43738573193e15c465882170eae0b3416082c919762f4c6228b9f0c9203a41be8769069e0c9c1d28bff100a484c3fd82ad272647aa0d1c56d0ae6327c07181a317a60afc1618b9f188a32ec3b4849d12ba2b420d1c56d0ae6327c071856f196a068c1c985711962158c1e082cb188a2e7c1be822f069e0e8c40681ff02ca2b421e0c35b078215b42b78cb50ae6327c10b87571976127473285111caa4cbc227845104b216bc01082e9125e37ba1e0c56d0ae6327c3a894ab126230844998c4505920b2c5298cbb093a37bc16a83c117fd24cea55856d1262308429987510e9215c42b78933197a5b643934933872215b42b78cb5034615cc64f85711962158c568816504564ecc40681ff285a038c5e982c114a524c63a8821106ed24be19f9616923f15b42b7891f195124ae2b78db128f6369a494d2251949249e73c947b1cb1248e72a947b1cc924862b6856f123b247465e8cb50a722ce248ec91d167614d459b491f995a14d4653491d8a6e14ec65c491b9d020c4c6d84919923236046a682fd1aa92466a8a8df705f6371a489c56f1226245eb338b32922715b465449118ec64c2a486d60f162d24265518a7b070229f231dc62f0c762002483c4f509323302481c49b093a338a47fc04126d523f6116814b0a764e7c9ce48fbab1e1fe247cc5e10b9a107ca2883fc9187522417544e9918605cc27448f78b7a51848c791ca91eb1acc36c48f382ca53f20fac19f03e923c63b38670919714e446548ef8eee469c24482052366142c28383fe8fb7058c0b287da91d31df496148e58c960b3a46fc54b0356237a471c0652a8123862fc85f50b71237e11a922e91b70ba48b142ffa05e0bfc80047ff8ffe1fd4b0848d981f200a246bc645091d234e06980c50d55233e067956a9197067c928959911492326ac7848d2e49231e0cf8227154d23162528231248d0f662e6804908ba107c1ec48c389ce1fe435b82e691830b0ca1b48b99e5a450c20991508b5b16b42f385e500d200a2459c6ed0e49030e061811e9163012c9f547db8fb60992457c5e7049a172c364815b2e3618642dc48ab8bd25b2a453d1a504c5005e00b91bc912f005c90e4895802e58da449c0171cb5045e00b81169123005c6484841802e2102343c0170d0d1ff600b87fc90c7005cb81485f802e5b3a400c0172e251fde00b92fa8fdb005cb9547eb802e5c9a3f3c0172c691f9600b964c8f8b005ca9247bf802e4dda3d8c0172a891e6600b93d68f17005c92f4789802e4dba3c2c01725e51d0e00b8eb48e5b005c3964713802e229a388c01724651b9600b915a8dbf005c90446ad802e460a355c017230900a600b80288b73005c2dc46a9870a4e3a337c1650ed64c22267c6930a36133a335c025002a055a312c4410395181e21185fc8b4b00d4b85459b86aa154e11596a8811b0234237454580720f22271c20f11c1135e128824d1d2513163b288f688570e3448844258c9626a21e1c5bf0f150f063bc934286d308b4449412d8ae204b21b3c23313b90d96a9f8c6a86c7038c96a435f8a125c3a1aec76b2c750d163498d62866f1bb4ae243258466181a190c0a719d50c7e2838da48633116c67841af835e1312153c76b2d89020e0418d68854b020c71842a38106345a144c0831cd50a0e0418e028503020c6d5425f810634ea121c0831ce107b60418e5283d7020c73141cd810639ca0e4c0831c8106660418e66831f005c15082c72515059e11581cc829b0d440c741278c9256e2091c37d0fed0236239854b08ad01c62df8624803b06640e4812302ce06640a6808d0ede007431b91fd059a0b2c127829f016626bc37381a30aca199437e82c7072e090c46f8983119624e40708231256e203440287ab03fe1fec08491eb06d201c40368319024e0a042158628811b007404680cd03d600741288025049a005435a94b1067d023600e808d195e07ae0cc895f0332048c0b382c704a2093416a905d04b624e20ccc01d120e0532091c24f04a20534942801d03320944127814d250a048c14f416782ce0534127801d019a0a7c32082c904a24a144c1837d12e1072e07891a682d715342714167803a059c0b58937127105ae0b58167003a0c84128824d03960d043e3859a8397072c16381ed23da20343d581eb264602cc49e816683d7072c0b384a104be)))) (q (q (ReplayFast.packedGroup 6 0x43941898f9e85c30b842dc4b8ba2363c14204911296af20043884b4fa04611dc8104b45abbe1ec259dc30b205d2ce60998028966f046c089821c9663015cadf4b0593f6052c5034ae9a4c250ea572d4b305ca2a8e0b8900894f722444ee4a71816200a2520c49f14812976183830b209129062498c0294371c2c38491588f9722243e54a198b8217147f24a15806e4fec500c03728d927c630091be889f113c27b84f3150a2ba41c68ab6889f27c4500838d15ca113c6764a0195662f1462f836918b927c65418b4d160a0da45a749ef89e613d454649eda87605a43cd49eb86da0a7a4f4c3132261279e34882e693cb12542498cee93c3125459f49df8cee579a4eec61708ad276e385862893b3411c822870b2049275eb5b83aa93a7284424d8b8a93a3590c51549cf939e334424b8a74939f1284b1349cd912214ba466c39b119a1d7a4e5cf9b06260bec86749c993920c1c1778f9893933e9c17d90ae938f06b401449c5942a125c2508ba693773c24204911c936f172474649b3a1d206147e249af8692096c12a435d893e0d724d4c4f9094216c24d2c799023d0bfea2e82ff1edd0d1e1a38e289337104c7f649999332266c5088b931a8a4bda4cdc49f092a28646a28ba693332e545dd8a1b092635145d449959082571a308cf870c2211ba4c9c18f05792646031805f0439263e106921b22e21964247498d80b64c6c14f498781a2377a2b6c0330ad926160108156930713ac0b981569303010c4a24573873e0e742b98d4e92ff1bbc393497d844a0d44aa1497b81c6192494e4979846e4a3a471c71302dd041e08388e292ef041c9b548ff820e23fa457c107115d22ae08388aa88ff041c23f4975820e5c7a4b8c107234525b608392aa92d7041c9814967820e395a38fc1070e3d25960838d2a92c7041c9ae4961820e46b24afc1071c49197e083865e92b7041c9af4959820e2902264c1070991255e083952e814b041c0524145820e05124a9c1072e35252608396c0928f041cb944945820e46c2076c10701d9250e0839406927f041c927493d820e475a49dc10728d51a4608386909273041c9d8413d820e04f23c4c1070f1124de083936c926b041c90148b5820e22d2499c10724e11cb6083872c9263041c9184711820e1c420adc10702b524be08391e89257041c8d4475f820e1d7a10ec1070439249e112837f1ad64a1a48dc8010db1246602095068eaf041c0e791b087fb041c47183fc8ea3002c00280b88d1f16a434792e3067d10ee2cb843a86cb0b341b2474984b63032373c5a90b4217f22b9cbf904b62f322b8c5dd0f91144ea7484772996208a1e0c2af053d085e61b84f51555084623393068413321c64184f51581068e5158a011491056613a8256820f041c3678216820f24640d181070412371c6fb8e2d061a360409983c11d164fe46a393751a52084428981590372332c71d94bf1d2e39d42e081052b29144e007804b125e38ec3a4965c842308246e38e2d061a360448c8df7042e1d441088275124e375a1e0c6d7042d082610b857304121b5c71042098ae624646f48d950626357c09993750411086e02d948484130f042b981a3020e086c2b882091a121b9c70985131ec238546998e1b023e134c0828a648dcf15cc6ca8d09082a24646f482170eae0cac37347578ae636541898d5f1a12105448c8de90266085c17383590b520afc13586e78dce59722b9c30f0eae366c1888d4d1232362c10b892b0ae6204c3c089311b0a5214007891a8ae7170c48c8d8b0346041c2b995571a02010cab788331b42076c2038e951a6124c6187831112560f043ab8d4d123613c40078043125e3684abc856e9257085c36b8db6924f0cac8cf95112719246e18783111a9a24648cd8d8a8eaf0c3c1888d4d1232362c2b1c133274d0f061e08db11d020c3c70e43c1895e49cca498562842f0f0410b8e0d1bf60c3c6c742179262172c1e089191bca1a341288751042e08443ab917529a20cf41bc86a70bce0a4c00b49198782246417c82f51b8e1b3c6c7491985a6246c48c8d9492370f043678dfa8e9334a471d84091c9d0f0649387490d9a0f0448d4749924e172c1a08751042e08443ab893311020cec19e868d29a2179c9b885b88783249c93983c10682085c2b887570ae61d244958935126e0c044998e1d067a134c9468e14926f249c9398749078224ac49a83070ae215cc49e928d1ada134c6b2492b8ae609dc1398db11a02134cab78da08e930f041a7835306821d242b8820923fe2aca493c93b124e04cc9ba892a926b36c426994e092570f0449a830904f234a21e0c3c1126a0f0449c4927924e24ac6fb43c18d9a0d041e0814312610f061a08757042e0f0419e85e71102172c19d868d0b721d4410889371a9a4dc4a6849378ae215cc1a08757042e0f0419e928d060249cc2b88e211c2a38742698bac878324dc93985710ae624cc49e928d24ea0f046b98d6d1aca33ec269818915290f0649b8933127a49d41a092730ae20c1c6db8db129c20f042698a94927b35441838d84926f0d0449b8930927724ec6e3830b1a9924ee18383091b0124de1a08757042e096419e8933126e24e618483011c5924de49989359b8e0c146ca4933868245d4a828d8b05da3652498c931126635641808d5e92670c1c1868dfa9263363c6a683031b29) (ReplayFast.packedGroup 6 0x2ed2770cb7f176a0e3457b49e1a7762cb44f08b5298230e346084be9a0122dae5f48b6a9daf32a452684a5195519beb43866e9dab519465c95ad04fa0c94b56965e9da7544c65c83252cad2d0e5a38b4309ea2a02768d5131d9a0a6e252829a9d9b28c4a6f8a689d73081c0ee4a0b9682282c24d8b529d6b1f142474287a2263d74143909c9d531ae43fb4ea5ac6623ea711c5af1c453a5e00992768cdf310c6548ca50cde2b326adc20303b923363ba88cc8adb104c2b648c78a6e231a5a2c2251ab51ff600e87fc91c7101430446758cea2d1234bc60d11c51a3e34b868e9d2717046b348c38d1a230a061c0eb01853a2e11391c692ff1dcc4bf4e87893a4aca691c4271a4506be37881ae88ab146422c859f08aa00842d084cc9c8708a47214e83a5725bca708c0331c2123ae1c688ea9ab7159c6ad4df3835237ca04ec24901393a0695187f892931afcb6847bf8c1625220ecc01d0f7d074e0ec81d311fd39fe853914b211a453c304914c85c30c341878fb0835b06b41704e799952326424d8a4c9ceb428c89d907f2272182489e4989931211ba6c7cffd1b1e410a30ec01d0c39297652e93e09ae735cc8214e418d1a3902739d57f1b95319e0ce939c96ab2d541c58c669ce30c3c17c900a86770cec44086ac9cd732e4a948fd29ccf4054b2e90e898cf0e3c58f4b5596aa0e246334a9f98b60e3c58d47f791021fda490c14509d50d0e490835106862a7a637c0170db12dde5cf957116f50b8600e82e106f12dc609d821c96df0d544848b70878743ac8798f55220e43ec1e190f895fb2dbc549488da8da22348e5440b881643a420390f095db2bf45764b7186aa31bc5544afd96e20e341bf8b7695db2bf45768aee9ccb37941ba4d9f84560e2c3b28d9e9cc73394612838118ad15ce2b98b9298bb2adc27b8c5c9cb72a1427b8b4c983b13dc65842e185260b841bb474386fe307230ec7430c3939661168aac9caf13e45584be796f22f0412d8be69ac7217c6b14e5581560a52261c025098518162ba860498df0dfc5444acf98de13cc27c8ace98df31bc55e4e53881a439a727c85f1261391eb0d82e29c8b41d481282751e093906345814099f33dcc2038cf89c771c1c7944d29835634a2718c85f1ac61b346b7815a9c5f1bb43af4d29841e138c0d48d2887c305941f04e2d846a033c08f4e29a7ba033c96843e183260f843da4e25ac964022710ce2104f209dc7f54e219d7e09cc7684e1d9d5a3e0c13a8f6e9c37353c68382751b21386670c8da59b4a105c206911c9c333c14892840f22353856892911b080e444a6fdcd4f1bf609dc1398cfc9c2709e4abb84131c1f10348184e0d8b7e5af43134e039116206c44f955d1d7937ee6a78d0304ea36326fbcfed1dd9102e208840b21cd37be13c82731dad37b63ba86770d8e233247dc8fb1cf537a6448893e8e1b1d9438693112765379616e83589baf481400c8a7a98ff08f408f43f187e20fcc63f4dcf8d0e14aa2a2d3c115ed02de01c80b70a8906c610581b10d2a0cfa0d9c379035a279c1ba41b1836606c437d4dcb873a1ab4014821d02760cfa6e3cc5318ae2ac462d94f318a934069688d0095bb2b7456f853515c51006968921120d210026e0cca9188624a4a6f417b926a05ea48bc91719511f963f2964a97e72e245f98bc88aa705942a94af395e62dea6ddc801119936de2ad8d129b670e6c10e4db1803a005c3924d819b0240ec821840f1d8936ae2098d9a9b17104c6c54da788ba4c1a6d2cf0108163c226d0ced708163b4a6cdc5c704ea562a6c7cff1207a4104304c6091b1d36562df87052d7d363e04f847728a653a26c5c05104ea57c25f9c25b17e531be27a8c6e9b0b59c45c44d81ac4a105c2058ec29a5734ac2058411206135ceabd90329adb007401444ab873a16e435c86912bb5129e23b9461094e12aa6b5cb790b622e4a6b4c0ab00512e3e5c98a8d09ea2e3a6b2c55911661582544c9091511358e3b78724975b2b245558a7f13722b0a52ecbad14ba0c247ec4d5f8426469a6acc04b2dcd355670084131a052a5630686fa93df2a5c4f78a949aa71ae419f461d8c3a16e26a8d55309864f9237bc6f70de623826a6c5c30b8e591c8284d478eaa1d1c36c4c37986e3bea65ec5e52e4524be1cd875f125e32f269dc759042a13b245cc8b91a763c642088f269a77105420b913e86f71bcc1bd4d339a623bb42088ef29a63105420b90e89a5740d4202903c963b14ec58e4d2992da1bea200c1070801347e8e192d29a2f56245704d09820e0ffa682c99104d1340611a81de99f71ae43af4cf1925232a2676c76d128d24ce499826e99d7079c274492192422ada660c60d197b1bcc2dc49cb9f36272cae4904c99732ac462984f518ad32de5038a3114d256ec5364cb594ce14d45364c91845a27d2647ca59093229a260dc51929691af62b08c1b08dd1ae635e86b90b7131fe44886870a5d31ee32f80168d97185c3af46c38d861b2c3af4c6b8d2245da10bc2171875317e34a86fa97172e2c62f8f01080a3bfa62fc40d0826444261bd0ed082643fa601c1891805308686d8eeb08264352606cc872bfe2c9a601c1811f792ffe775965521bd2fee3b6872497db1db43944bd3aa76124c5174bc583b2074c10e4bbb8aee40aa5d6ca5d1eed2ea62e5868d1f0d05ee0bd821c972b)) (q (ReplayFast.packedGroup 6 0xe4e36781b101220b341c9898b0cde26224c5c63d2d8d26261668fc48cdf06c40488393059a18fcb634609a912156a1c9c1b12d5606c4b5d937503620a641c9948901220b34b5d86e708a70ba417f439383621b5c1ac87f90d6a02446d782cd068201ac1c9864120ae19ba1c9c0911b5e046416695810dce59f482b86d51f8a34a46db4253986a322c1c68b2683a742dc17d8fb883631b3c2fd81b11d2e0d6435a82d104a61ddc28596c904060e4c216820529c61a8453784272756262c0d0801d080601ac22980412a1a03640e9865b057a4f0c470874f1cca182409191168c13048c7fb90ff0626447c85091230c1241f2229c50b0d420d0453a86131312114a53ac46f20c50e4e14582b3055e255c19f42539ba6109c6c786d50bea17e40d894e305a24eac4c5835921da1ad474b81a1003a100c1a0806b162a114c55f8a7b116629846778947016624640e980d70c8a55fc9cc95f7032e42ec09190bd226a0e4ca328cb91daa2d0c12982cf2bde29d4483814b0a050e4e65b839322492c562138d8f0daa17d40d894e305a24eac4c5835921da3a5c201834100d62c54020950d052e063c32d82bd0e9e36c483182972a1a02cc23580d7193a14cc12090bb19722d0c47f90bd032e4d2a6c7c1b102a933be14f84730566147c4a34b1585a20a7c14582b312ae0bfa4c5c5fb084e06c40d0801d08060b4414c93ab085a10bc2fc85f50f7e16e44c586a129c62c5422f9476962b29bc36a8b151fe1305e1879640962b5b2410f8a6f0aea187c1ac83410c820bfc19586911bca191464e8123222e43fc7fb90a7007a3ff4281412382462c5460b4c9d9cea363caae84351026447483b8c9d2235262e2fc81b1003a17d436a842f084e0b449d5829d0c3e0d648768e9703420d04035898b28ee29ec320845f26ea251c32281e52bee33bc85d8cb72cae0e4c735498b8f7e007436a842d053a262c236816f10c61c9a4c5c06b03620d6421390ed05a210bc36a87bf29c6264c2fc801d0bea16e49d582990c3e100c1a0853305fe1a443228fe71da6262a7f3cd8f1da210d4892499386560bfa1c9d0bd14aa0e4c25294f915bd1616020950d1325074e02081a103a6504a2afc585211e157a229c61308a529de4b6816e944f289c5364a7594c63f9c849439394620e4c62b4a6394ee298c53a849d19a1298e24c84a514c53f9e7318fe72a2525de02181d703a225da2a9cca5159a154c62150ed8a121fe2483d5ad120e52b26b4c5092de506c61ac8087003a047408a808503621ad46b4912f043a05c408c90ed224144be105833f055e47849715121810a06c408a811d010e00741ac8d6913020bfa3fec14511c106c608c829f010e021408e8115023206c44b187fca2371e04a6251179f7244ac18990249fef40847fb901f1fd6238c81150ff9f1a3e0c7da86091f6d2c063258649160106c616081b099df56b4b2b8cb88363576400e8087010a047408a82cd084e17e42fa87bf0daa1b1c97281b106b205bc677886318e61c9cb5086748363190497286d5003a0d644c08cef28e219d40d882fea1e3310c1c58caca1db055c3fe4ecd94ca29a44fd84f51d993f9e24c8fe6a183430418782f52185430681c82f920050bfe98982fe99b7339490f8cdaa17b1d9c3b08ce4a17756b48bd5063a0c63264526849d1955429eb51911883630cb409b832f043a00a44b681b10ebd35a619681371ad20872851d0451faa0c4c8ab509f87da110c2dc509d99b614d466a4d5b8416356a84cc8c1053d372e139965c99df1ad46e54b7185d2577c4ab4a7794ee33bc24d8cd2826f04dc5b85093a2321c1488b508f91221d7a83dc1a517be33e627a8bda939733e44e54e49aaaa16bc724503b9582321c64184f5207541ceb05868d1b6704ec09b8db305c9262e65c88bb2b5a29a44c58cc4a0c729346558c431932262e3b4898a8c27184c30b8930a0c3150ca4350599582052c59350578b9259f4b638d44955b005c2ad434f86a60d3c5564e2f8ee638ba353c6a715cf577c4a946cb8c261b2a52acb49140e12945a34a5394aa294a56ccb891742127c5cf4ac797622ecc2528a168c2357b43084abf93ba551c4a34493958e2afc56c849315cd41560a5819099431f146a24a55a432295424d8ca0a0a72e645d0849d14253c668b28f18a0a308d4947504185f20c3c803503d98da32a4621932b195540ee6458c3519062b041c585529a1f38dc6874ced99da0d62499c947126531ce00e8710959f2b3c63946a58d4a1c42818c48b09124eac102821301512e765ce8b9ea0171ee44804ffdaa52595cac44ff1a28a187c5268cab16663264621838912a93fb61a7835315613f9e2528a58941b2d542528499141a28ba7efc39d0d6a25b27e5c59d28853f167b0816e9f371db43934cfb873a33ea7c2d1271eca06f47ea461190f21d7a1b6c36d288a0baa2d3c5a70b3e16bc3084f738e16070cb7d4f618b4e167c2fe4c1d959e30745684f45971e32e41aa8ac0993f2b3427c8ca88d7b36bc35e4a5394a6327c24e8cba9e3b3c74a1b4f3ba8e636d4a1b4f2d9fa63d8c0de91248d7b1af42394f1fa3a2531278ecdb529693c66b2d8c72983711bc60d847296db26242394a9195222db41a58b7c96eb0e045ba4f1595fa2faeb4b8beb069a2ac2694c23503ca0774107871f1a513c465b98b7f0702) (q (ReplayFast.packedGroup 6 0x17ec166801d1d22150c5448d330c2e131c449848f1a5231dc6418c85171a2fdc5e58a3f164e322c61a8ec70dc2193c12d95310e0e23aa449c77b2366081c33b85f30bee17ec00e88931a524f6230bc77b2366081c10282030cee17dc2fd801d0d660c7c30b89210d96469cb754af197222bc45bc89b9172d0dfe5998c4306fe307a490ccbd0b7221044904cef9dfa0c4c75544c7828a131a1fcc4031a660fe25f9cbf306120bcc75d4bf39dd20bbc7654afda156404417e90ee93770a4c2dc497393764452033c0670fed04b62fd82cb05860b3409685f70be60f544b983f915fa2fcc2da958f07fe01945f44bf3859a17ec09682cb0bee0f544b98d8507f12bf65218b6a92e70b0c16585fb025a17dc1ea85f30cee19ec00e89732b1e2bf478a839d0d6a12ac2f6833d0d96357a57ec2c30bf604b42fb83d512e6563c57e4aa9ae3a2aa257ecd3305860b344f5971d14862aa65f98ece87f343ac77b90fb08265c72096c5fb0cee19ec165812d1daa0fe45448aa90b6a247a554cd6f0be617dc00e889321792a266b78677003a19948758ef7220e43ec2df803308260f2c40b88890c4e17fc87a43f985860b2c33d85fb025a3b5433b801d12e6563c44983f9119a1b64a68899d8f8e3c524b9c5b504125bcc10a86178be617dc33b867b003a185c55443f98cee17ec161812d1daa224cac783f9171a5a7476448938be6007435983f311250fe6332906b1bee104454486fd1bf619dc33d8cef0db10aae72d8b2c825b17ec33b867b05960b0c00e812d0b9a17cc8ca800f00260fe4155899d0bf604b42e69195001e004c1fc82ab05864b842f986770cf60b2c00e8da10c2e27bc6b78d2912e62bf230bd6f3042a185a6d0c2cb1bf60d8483586171e8a360420b82731b41185e2d785f30cf6007435996f32b6e37a4365820b13990fe62f986770cf600741ff90e929060fe435991a70fd61b6410c8952855719ec33b85fb025a0b0c2e69195001e4b8470685f3003a199415594650d665bcc36c82151a510fe62f9867707f2520c9b286169c1b17348ca95010be60b3400e8dfb06c241ac4b78e0d1a52518a706c417020a54e45224de98d6651d4adb851b127d185e2f9867707f20fcca418de9234e084c63843f387fe34640308443234d0aaeb0f82aa825b17ec33b867b05960b0c00e85f70be60fcc0968617133b12ac78a46178c2e0fe44a39056825b19ec33b85fb07e617cc2fb801d1c1a2e342da83f911261fac36c8d29025a27bc6b743f98886111c1fc96eb133943a62f9801d07fe520c35984430db204b43f54e0d8be617dc33b867b058600743328dfb1a52532436c8947112609ac2ff8e0c87e717cc2fb8677003a11bc23580b3052e035c69283f30e222edc49f4f73adaa3462706c3611bee41ac2088e0c9d933bcc8748ccb20292ede448855a85573bdc88390fb21e62edc88282ab22ba3d540828e039ee6437a155d10521f6441c23890f9052e11dc86f90970e160aaca194bb788ce11647aa8bb721f12aa62dc8841028a139a497d0eb2cba405a30ec2cb052e035c230861d15da4354b2e900e8c3b00741cd892f0e9a1874348837495133b246fb86290b7e380a484c90915122aec1bf8aa8a0ef006c83b46ff9dee3bcc7788eef0dfe3bd2569cef303063e9a4fccad313f2127456546fb8c321bea881c23d2d2117b6b9285eca15f04dc1734def9bde42ba615cc2b2389274e4e98b92a203093c69443f38e9a1abc30e406987e601a287ac7750bee17cc44990bd9a521b62684c5e51a1142ee3af89430cc542de2f285b4a14f123c07c92e09c1b3b247068df6a143250c2dc436186c259e235cc6b9067917b6acf83f92a9a17b419e40fb8cc203ea849d4c9128d03ee07d82bca11f104c87d4de98cee19ec00e896709c237a25dbc105094d2e3e6a1846e93df2e3c4f784f909ee2eda83bc019036e264219cc6b90671415e2da8a9aa07b576c8cf503b806600f47554ffd91c23fde30a861902b53f9eac784309dab012cb764ed384ea419a763d0f509a6440a73ac30f21b537be88082fd20290d866f783609ce741c480e4e6b8f8a072a6dbc99125c13586970801b1ac134a636486c11a51363e34487171bc134a63888cef92a6378265bca4304d2563c13581772e4532762f285fc86c30d847634c498c925942616c13b06f130ae91f9029060a41325cacb95201d2b3e09b82e893d727ac5674c238f8a122260ecb4718ae0dfc6124c139826312258acaa9185a13d46154abf86fa0e2c6114a9f8dee0dd253ac3bd153d19be3378c86836306c41ce835893d7100c60e49cb87163392347cadd09ea42721c9c47308de147c4ee41b18d9e0e4c0d880910582047408a81192d765604b5a83590d6a1a3c021898129b61ab449c8e7305d2511414f498b98d214d463046bd987e30ec29a8c388d1f0d640d880910582047408a86d70d7a46dc0bc89490d1e568410e46bd8362024436b8daf07260d6435a898b0d7a0b341a08cf12079262e048811d022a0464b5d95812d6a01141ed802929b239cc2d0893513d60ba235ec359072606c404882c1023a045408c82cd2d765604239960313161b5c35e876d0a922afc37384cd236e348c6a2874f0e491af66d78473068201ac35e855b236e1484220903b043a523419689ca9317580c8288989a86e0a7a337d4df1869) (ReplayFast.packedGroup 6 0x7948b99169028604cca2d85f1074a1c341a0835915ba46dc3de470da37255421d2c34118ae338c5d889cb074a20243dc8c7119ae2b7c0b287bf120205bc7168a688be30a740f2945b02660a645a143bd853202dc4bf88930dae069c3a48dc1077a15e42a28359065646dc46e96948af30ef42a28b4706b2024c56f832b0296387205bc2991cee1ce414e917311261b5c0d38749003a187c1a083590d6a0cfc38980b7197a15dc2bc869f0e1a18fc614853514e6226c65c85f118a929cead68cdf0be31fe42f88a729853316c6738cdb2a6a534cb58864919911c361ac861f1f9638341608cab1886327c6788a4d18da5ac44aa8c988d3f5b7462d837d185102de0dc8c5719c62ec456f8e6319ca30941d28f4b0dc6201438687fb0d3e3a6466e91eb25d20bf404c8ebf203e01ec03a80b69d3332a40dc850f04ba14fc534886900ea2064ab18efe8e271c4c7cd4e7781260bfa6e3c2bd05a12d0e3b68f9b26761d3c4ab48dd968614ec66d45458a8a2ec244dc89b23d91ef66e3909d23da1ef446e4e3195822e3403a8a3e9b83190471888938dae069c3a4829906820d6435a891512fe0cb419584eb1b8239dc4498cb90716336a449cf2b2096224c13a908c9397272c62b4e77a25a39c6785902b20f209d4a324dc1853225fc27586411b812dd65de8b7517051a4ea44963306ea0dcc34995a09c63245c3768f9a8a5706ac2954e0f80ea352a706c32b240a37eea1e82fe9bd32ec42d88b7e877b048c5aa83bd29122c7658e8c5a9a6740e478d8275210129de78b907f04ea40d24bfcd332c65069e1ab81a7075e0e643a4801d0dae1b1c2e48a770e4e25fc43186e90dbe1bb417285e5197a16d4adb8208834f18cc31f8641057e0ebc16483ad0e920a6414e86d706820d5c8cf861f073206940d38e071bd22ebc5d88bb3142e2ed429a8dcc834f007465e82ff122a024c93181e3035645cc0d3868f2de6248423684811a251a3e66d868f184137a67038de903ca37ec7068b49140e37345a34e0d9d323d240a582751ef534cea44917e922b34cc48a4e07a9124e5a6fdc1e513fa01d474c948a9bd3024c931938c9baf3b2c17c8eba9137226c3364db3ac6629848bf41b38366368617295df12e906ce1bc81b3041a577c857474983621d248a28d850a161d226c2d2a10361357e3df816e962b0e3c1c18b149aab4104b0a4d339ce2413c17a90d0997b32f469982f9269134ce86782f5209932f689890b905fa40a265acdb305cd1d260d8835703621d249504c5d941a322451f84a5190d30866038cd7184a39dc66e474983620afc9f482c91d2e538c0aa84270d9e0b2414e8a0d1dae1d244bc8c1785c60bfa3a4c2bf05920a6432082ff05c6079ca4481a509d2156c52a8ac702962ffc1c78f831f7a3ed47df8fbb20f61a3c269874897ff2f8c66d8a6d19ca35d46734a0da22e305c82483111eed282e5318a0d071e282a1b7c0af06de0a52544d39528d1189e544862697ef22442984be98cee23325f3cb2d09362c925c8ca1309422e7a5c0d2db16f92de651c853b140529ce9d68a730b710bce5bc830b05e63e4a5bccfc305e242fa578c6df0e492aa69778b80904f209c31445538aa6383c7604553880a104c76143818266255a0d1c68d0f8d01c63828070818f19e4063412d84062fa2063c1a30596031c36286771e2a0e743e3900902e21872063c2c303461b14166801d0cee233409685070bf613c4165877b018e154c554885f07012aa64a38961155235543c64553a13211ba1c0cacd195a310c5cd8c6d183e01ec1c08552818f068c00e86770bf613c41658e31018e43c46108c6c818f068c366812d0cee1b1400e88cd01661dec9aa80c70126349457840d5880a3bba063c0c701aa1fda384d10d221e1c248854a1d9902292424d8c9493ff0dbc37d47cb9b6a155a30ec775003a23344ab457382ee27fa096c5fb0cf204b450e82c3059619e409686cd0bf618743328f1516f2353c3c68e011c0e340c70485bf0826227c2b98be7102e1f2ca6f4b798cf21dd409686c50d9a19dc00e88cd15e325d48b14ab384623f8250ed59f0a1901c603888a293ff03e4b1548a7914e53124e9ca0f13fe0e3450e49d193a230ea4e2c9c513a52a268e083cc93fb32d453448eb85f20c447c8446b890611aa449cb7f29be2ec237fc22313f901c68e080708c3b19e427881a2842f085c62e84f909e62aca30bc2c32b1d131ea05915e87f3034c06287f6834717ec2fb85f307f2465400784c7025a068c3bd82cb2366080c267d0091e290fe61fc82591a9e068c2f985f70bf604b43bd801d05860b2c33b958f233e48ac2da86b5128e12ac23f86f50c320a7c0598af1175a0d5461a43f9834617ec096877b059646cc1019009153616d44498b6a834717cc2fb85fb0346465400783f9098f0b0c90243f9834604b43bd91b3040e080c33b85fb0bee402476a919500260fe49ec86af05ce0bfa1fcc5f30bee007469441a38be617dc2fd812d0ef60b3400e82c3059619dc8d985872456080c102820707f232dcac79205233e16d4247801b0d6a251c42e84ab27b211fc46686f50c32375c26794d10dfe5c7414f80b30c3a2eb403a81a317fd0fe6096877b2366080c16185fb059a402426383f91551131e096877b2366080c80485870a66081c102922b0cee0b2c16185f30bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ca170c2e1122e282c59d8f6e94170c141818f7e85c32e54170901d06223db24f4c03929c9260e4c19319060a0c248124983a63239d480a4955a0324382491ccc106f1245e183830106123f0a179c2f32bf1245666d91c28eb704dc171443593d210d4ae58f788e871d6c27347138a1629ba229c45300561c4c23287428e271c4c3b8d2df00551c4e229802b0e26119421486a08e271c4c01585d10c86114c3bb8fdf06b11c4e01585d108a61dc4318801d0682218c168835919f61984389458d8912122c3a3858c8c43488494682bc8af332fc24e8ca28a571da41d5895d101207dc80544538056114c2e883d5232a116c02582d1091a291c50644538dae00ac49183190532114c232852b13861884168848d1652283450587390aee06c42bc47399f7e40ac18991328c430bfc295c02b08a60f4c8cd802b0ba20074229863310020f4c232892306320a6430f80930e720b4424688b1130614ac3438915197a15dc4fe8cb92b5a398c4aa8cc488a700ac491831905320a7400e85d10c86388c94d881f0026114c0f282ff12fe0ba41738621264a245c1068b8714a5114e01585d1103e004c49186430c1a4a6c711829914fe114a594ca0d141627a248bc9172145248e49182d0945b58b45164a7fa75e57824f4cfbd13d240a2491c01d1246218c7cd49238dae00ac2e8801d0c6220041cf871f0cc20adc3228641068206bc7408a53297e187c4918c2e8a9b52f401542ab8a9a0aac59484f514fd2e1e35691a72bae1f12356c48d2b1e1ab252cc7c5234d26c6535849514b1168e4d885a296bf36e40df8d48924756b44918cb8968710042474b0d87360b8a32fc65f146d2a7e81281c31e812a0e10291b2822f0074a05811687f7041c1fd4a73a0ee4812538c1052b2d1636102858c94cb50dc818465f8cbe28d24dbc6f706ed26c60e081c31e6d248e19294d283a7074c18682f51f31243e019803d1d4d240e34b916c91b30314069802884e30cac13846ad8916122407c968489c7083410281dc88a326140ab86ad02660cfa1b8c32d065e0dc4271821c834f11440d38c1106b60e1c22847498c92192c5c38b01071a2f6238cc90f11311a6617b8f768cbf12642528a2e8c13325c64a84991901153672d84f909e62a0a28ec49d18991326580930c880303d446c437d86fa2c3217cd53d22ce31d216fca0d299e1a1a015c6cf005502de325864916bd00ae3a4802b0dae240c05b426d85920d6205bc6d7005609b405b829905be0b248a2840118ba0be43438a470b92277c2fe89b725b110061cc863d0e32277c49843ef845226c217cc8dd0c124e3216fc26d06b100ae136802b035f0afc1ac402b84da1b5c015914506b100ae36b826d016e1d2400e8299053a10c42e486d50d8e17d4a2687bf0b7206bc16f8d5f00562374348869527224ebc7168e6d1c8d00ae05b86d70e9210c414e944d0b9217d400e87bf0b7206bc13686d50d8e0b7c6af854b136e14cc14c861f00561d3c3ad8675090e1a646978e6d099100ae00e8a9f289a17d436386d508620d043fe83ef05a20eb401582f9234e4e440a181a517fe32f461092972b5a373453242f99bf6248a015d19f0862100c26883eb09d6130c10581dd02ae00ac0d28cbd0d0e29c4a8982f90792206442c84fb1b9a08b4a3e8a5887df08d4b25892108010b7e14e944d003a2d5c16f875b1a5e39b42a641af8bea1b1c2e4826d016e1d2400e8299053a197c2b0855b136e522444881af12620b8c33a869907de14749638a730051197e05b86c70daa1d2414e865f14e7024c0264a7197622ecc6e68a1685f3272c69982f916851a1e6aa96128a9b25b400e82990c7a1c642a6871f05be4cec60a84871c8e132434c465f92da007414c829d0c7a190438f82df0ab2121c24087c507de06bc3438a7084db197c36b826d0e92240a3dec5c91939197e3de82c1057e1b5c13680b70e92007414c865f14e61ddc2e489df0bfa179c9c091b294e70d042e485fd136e179c2468dc1148e0824b398d6a8f7b0d5c36b87bd1b5e0b423dec6d704da1d243de89038b9222ae85b85fc8f7b1b5c13680b70a660a641a08c29041219ba34bc1d703a2087216fc7190e3e22ac331426d873a02dc2998749003a0a6430f834105be0afc16086d708621efc2f286d51cee488413680fb057a248c322800f0036055c7068697236648ac10f89031abe29d42a18e1d0f7a29cca9449038c823fc234bcecd141a240c7688907198909b62f292210b920adc946826d234e117c34b4e77873a00748db8dc1056e1ff2706cb7f174a285ca4e8bb285bf0e743a4801d05320a7436b83570d6a0b44614843125a2592c3df85f50daa2384ac78401067e379434882df040a08d45b8809307de12040268a709b8339ec66dc97f236d30a64a48693236d2616008898496873b9c82f8275200529ceb28931519bd1c4e3898b9a8cbf18f431887190eda200432f85fc816302c4355426da2fa09b467d4727820a33f236fc01d0c7a1b7c39349cba03e42d417e911891bb4e348bb8695275d0dc610e8371159d226e356833e91272d242518a068f7b316c6738cc912aa29b205bc0b70e871b5c3504713a0c6293403a8acc8be32ed41c78af687f7142c28383fa877b2e94ab38a16874b3cf40829024834f1d0c61f40b78e920a6414e81a70dae224c05b897f077a) (ReplayFast.packedGroup 6 0xb840ad8dbd14f5256e6e981190c8211ca0bdc2c905f607443fb817b0232374c23985c908da183c68980231082139c3fc95811f2a52d40d888e10bea1a2c19cc92306d905ee6e981191a265604011802108da11cc3078f950b92047408a817b059206c416092e50672238434682e091c70b240e887f705f604640d882cd1aba0b841608ae68fef074408e8115073206c41ce8f151b1a355c63d907328951f9eac08f6108ad08ee3448f5883a308ec02182fb1ba6047408a8119003a26140e88d83182908ee17d8dd3023a045408c801d130a07441cf87590475074649589810f1206ac0e88d128477303c4c292e500860bec6e9811d022a046411d87f70fce3c54b01829912b6353c3c68e011bb237f44718dfe8fcf1fdc8398f1d053e5ba46da8f15184609740918df912890bee6e9811d022a046423a93ab091e51c4972875d1482100c2178087010a303c17d892b1ad90bee3f38d6d0eaa1fdc3ae813d17ea31bc6d882fb1b1200d401e8f5085f73fa417d905a9b633e447b68fa91f463e846cfd3ef24ce379a6c4cd8920220bec8554d898792204c3c094c5215a0bec8094c6f9eaa43ac7d5906d21e600d478f83c8981f0b240d84a419b0a29040218115091e0b34af38bf98b960b822cdcbb50b362b8a5fac2c91e29290608c8dd3022a123cb3e8473059a579c2e5875d011e01644818d8505c127a6b278424846708ccb578c44846708cc72c463b8eda18ec3178c6e86970b342498c33069627a45208bf493d30b34249834b181e27a45fc45e38c7a17f42f1876d0ebe1c5436c4d739ba20b422a3c547279535ae01891da9abb15540f24d5598ee127451f4b678c6e00aa554caa916cd11a623484670e55354606780269a9b1c146454027846a009a699c5d1005517a62f4966e93ff1a444ff875e9a573d844cb85c92cfa3f14400871e95cf37843648ae68f974e943e54c2185823082687c5c1259259aa675cde10e2e056a52ac25324da0df652a838906f932460288eea98f7355c6c683131c11308e2a492ac9843395414f4c178dde2fea609c5730f09303604d843c97e71e1408f48f38aa63034479830917e60bbc20990c291e758c447982fd080a42b2606d1491bdd2ffe75a8f18962b35748e14b0d9a9a40da56ec4292ddd2afe2e98d429247007449146638cc631ca55bd5f32bcd19be606866e94ff21042774a55ac3a2c5a505cdd705ea0c3c77449c9a7e216d2479ce531dd923564e488d48a4f0b348348f18815b02b429388f293fb17148ee49e9892a300234cc21d026e02aa0e9c1d3200e1a6481244e9864a13a24bfc32512fe08a451a46ff84421bfa4f3d2e51fcd272e8f2832f1b69271e55f8c1292ff0c942748ab6922b28cc51a85351471241603a8e428dbf1fe46754695a182272a32fc3eb1845147632f9587094a1472347c53518a91886115822f13f513a61188c9085232c344f340b181625bca0d9c3730522271a0d2c915034a188431c802b0c8218cc232845311520ebc1d682bf07320f4c22d863f06820a7414c801d06ae308404989050bea238420f82ff086a28344bf8e0709d21a540d99471197e00a40d6868f086a1ce458a8a548c43069436781a50c420b2c01583af053200741ab89e90bea218c36f94bd153a174440f8a7f0026305a4f4c621059606941cc8d5e8c43188448ac6cf034924160d28905059610a40154905834a1b44310468993d23a52310c1a50cf2114a297c74f0a5d173e3188b56834b188492482bf0b9e18fc31986390c820a7400e8779100237448ff82010406241436c85f511c23174935868d0d12024c9248f5f034a2ffc5638a5506a60e3c5c349058c423744049870d8d9a0b82344c45f17ee156a310c01d0b9e18fc31c82d1073e190414c86210d121ddcba1850b2366024c35082011b1236f46948d8f06f21a3415b81230f8e3c54b1e46898b9e190431c86211b121a341688689073e056c33083271ebd188600e85cf0c7e18cc40086210a164f62310c5cf141618e4168864105320b8431085f5003a024ca718d2b1856458c1b6895512fe04cc386891513fa519456e869f1fda2412310c45f08ca123417085f51a8e007404994e31a5610c4310891506d9282e2e7863905a2108c9d583271305173e699801d0cf2173c1cc87791a1e18c438a8943002d173e69985cf003a31ec318871b1002282a63dcd0f1a65282e00e8d0f05a218c438a8c7a92ab255450583050602413a1f6c3ed1d6934ce33c8d330ef2547467d4d33803a0b4469986310c7a1db440086d90846142c9d58a53130534ce17082991c463f2c00e8093198234ae2e48bd899f7024c1704cdb85c23306a679162991f17dc6474757841e1d5a2a9c5532aed0db69d482e0822f509c08b40ab81560db20b5c1ab02d532fe07c936286df186c1b74ca3873238ba64bc0cd20a12ce61288b38889f100c2274ae58d1a2b921f0c4f707c132562d08d5091fb0e3c47e46f38de63992647c7751b751d5e100875698bb14247414c2f9a5635ca616c3511b3d30a63b68db0864f544c1938c8e984345a44b181e4982b0b848cd916298230b848bb916297b333049d740b18416084c0584b95970e070c0e08f32864f129419342e785ce30b417245a38b463e125c3cf9f21c206fc7a74b3b8472078a594c18503123ac2396c2591a9e1cb2505d02b0612)) (q (ReplayFast.packedGroup 6 0x250c2f186ed09dd05ae0fc8023289e0074149863110020a345b3876d03f2190411a84e30db2008c160816b06da13bc2d490690cc513be318801d254a22543d8927d11c2179438f850d22e613ba271c76d003a1c8438a86e503c6083c4a142938eda0db400e829f0d4a1b7c271823505821c74351943d130a4c6c394839b05261bbc85047298d9e534414a899d1fee378c6c682f51bf11c765fd86ef0dd645e408f46dfa8560afc367898517f6465c375829489c707e4a18829f051a007495282d1268a0a3c15782b310021c442fa82df0d9e2b9438e847309c50b7e0fc92a52e5e0b7a352c36d0b5b008ca7144e385f23d7a1b6c1f9254a35740f28d5b0df2138c01186a5053e0b7c367836c85bf007416f44e38df207946ae81f909c618c474486df1a55138e146804d0eda1be46ad84e3003a0a7c39482352ad6325c94093b5184216b47fb8af08e5307e4394829f0df2356c1b681e48e53357400e92a50d9e0b7e5fd86ef0dd2218c17c82de86db07e400e942b05a24d1414782af05661ae438e836c8df3083c75c46df8eda007436f46a5834a34aa146c5cd0ca20a34a068d431ab90a362e686511ba61be4a1581f9003a10a420f86a5053e513c39482d1051e0acc14693ab0e8e0794170871d8e3a1c5c4a990a08e8f1734328801d2536012c2aa972f08e22654a5a933d23011ca60ec80270aaa508a37cc5cd003a1db4367972f24965034328929b0dbf218c01381a50e491a960d28641297a009a328c0d701a6207a0fcc5fb03f118ee16192e0821308bc084462f949a1284654459b80a209d46b541f98c6e1dbc00e85b303f2166a2d9c637003a358a0fcc555281a18dc36781f88b37217c39444e18bf602420fcc01d03f258a43288653002d07e6166801d0bf6217c2f9809117f6031c36081f8897717344894457806e5084ab2440ba0fa3fac17e905c86e30dc465a43ff8b421674a2f40038cfe002c00184bb079d0fce0f393db272d047600e867b0b9a107c2f281450b721b2c27083ff07e650d208ac1150239077610582370732102c0ee811911fd102e105823707320b2449b435d89f20d720fcc2591a9e0934352417d8ec6244494a81f703e207e40be43f786aa0eaa11dc50904750d3e0b284f727410bee0b284f72d1909f6283914484770d5c521411d8a0a0fac6798a83091d04561f587470eaa1414ace40b180462692042c39308de481c3af40238046109c6c28084811f327c63640858046109cab78d2307ee023c02182cd17f25b1a011c11d022a0b3401181d105f65b2400e823b0ff2021c04286e713d643ec8ec8bfe810b08ec042808786ae06c2042c085004608ec08e85f90bea07443fc839d2d9202c417d8dd3023203fc04386c919e2166c1e192e5056e24cc9d58878810f0214011801d010e08ec08e811512b200a405882fb03a2374c08c80ff04fa166c1e196f725ca0ccc4b8427d823a0744b64823b0ff2008c678423b804604740e896c90b6633c431785b30046007408e81d12d9204541668d3b2de605cc36f820b0476172c22b8eb504fa560478c878911a909f636486b303a234ec00e88e11fee0d3a11dc1d12de6057436f86b30b66374c17d862f0816008c00e811d2d9202c408c806b059a2c346a38def11ea45ac6a2877920de377c78c8afd046657d404383a32b8e202404a87b90fbe062c4be827d062608ea317c1d10d9e18bcb7981730dbe4dd417f462f8b66008c08e81d12d9233c22d9d27501620bec0e880231ba6047408a811901fe35bc2cd86cf086a32f449589810dbe1d6caf489388b37441c83690fb1eaa43ac87983c30b7e00e42028e95102620743c087a3298a50ec23a862d212d02c614c82fb03a2374c08c80b1059a03fc01590fb1eaa43ac8799097202e00e42e3840529e102c6058811d03a25b240118dd3003a1db42e482cd005618c440086d90e2a005c6788d3b128502c608e81d12d92008c2e482cd0532374c08c8c7902de3f14a04963f0c1a021c01580b119e2148e6b7815b1855139e1668ddf06aa57d222bc68b28ea33c21a7c1d10232021c47086cb01610bee01182c902f50b1634685b8850f1b2c85d41d1885e1b3436b96bb26ea0b820bdc34f16f60d44547402380461b3436b81d105c1008e00e811d2d92374c08c802308de1724143817b11c61fdc16682c51ec259f4400871f0ab50b1608e96c91ba60464011846f050e05ec47187f705f617d42ad85c90c5e2d5c31d8675058a06c2011c28702f6238c3fb82fb023a117c27380232d9217d422b855b0a43218c5fd4457955a1b0436486ca804716cc011845689cf0b343f3428785921fdc08e811502f6374c08c82fb03a2152414384e708de148449a84470892007416681b10a4636d409b8029010e1b9c6f082e08a470464160933089cf00746e982cd00560b0433a815b05c10a1e0bd85490a8614cc47187f703a20bec6e9811d022a046403582cd0e9a1b6c37886f50a3e146c29186f908de139c10e861f0b920574164802b05820a6400e92e50b720a1c4ad859b0bea30ca2cdd5f70b362bb45888b6f29bd166e98b859a92b757dc65c812311c24c5ca9b4287abee0b3407f895b197256b409189e91c2a0a1a4add13d21f63d8c84290431e5a171c139959482f71fdc0e882fb1ba6046423684730b9205ec22482c90362256c00e82c10cea) (q (ReplayFast.packedGroup 6 0x3e3c8e4849d0fc511e660d862c876b3f646e98fc92ade3f342028023127605547f1803f0b8e0f34409878112663f9410d8f8923c61354a6284790ade177440b8889076a1a1436ec2971f1d1a161228d7f1af6180c74991c90f921d8436e887d0d0a0b4ca2e421b84360bfa49dc9331fca374c7e48fd92ade3f34202803f0b8e0f34409919912763e24972805b26360a847c795592a1a3ce2499cdd31f923f64ab78fcd080a008c4998f89127224ee6e58fb0927319e401549338cf217240d289128f1b041420b91dc8ea7141cb7947258caa24ea21dd19d0f02014c23b843b07cd092e12594408a13142463847238eea1b620ebc0b30e4a2c3c392878d1266075c04981db1272353c3a9839b0e960e64a1880ff0232033414e872315da385c7138d8b1a0d24e6499839b073250c408c80cd01a2256a392d1ab03ae1d4c1cd874b073224e407f80cd0232034414e872512b2256e1bf8e1a92b3353c1cd839915da38ac6838e171b224c1c20f80511b4a27f249cd43112671d2c0eb89330eb2360c36c49339a9e09640e891ab0dae031a0ebc6cf03ae008c07f86cd1ade353c05980d125321e3458789391266340a49cc5c7082a22f2499c39d07323c520ebc39f07321b3c0eb82d11a9e096406385fb157d075e36781d69223180ca6341d7a4f2008c0eb8091034a0a7c0ea81cf11fe17eca1841d785320a5c6e88023012217ec0eb8dd308e6008c14f82d105165344021808900ba4eac0e88f5f27aa294a0ebc8eb0046075a475c2cd09c1238e01181a48e131c2487290e10e0a438a46ac03929cd234e0d488dd06e522563628be890f302cc08547f785665aca3f3cc9120cd049e166812715150dc634883708fc700dca1d47d18c06473c8e44789abb233c2273c14b15ed049e5c28b83024e2df2197c4e720dd0a463a2832f0521030610182130182047a38ec07b04561da4b5b83f6870f3fe41c390950602426a1c3c6cf214a0e1c7fc462b8c1a056a1c3c30f2135025604a8387218902b60828daa812b025483280ad1dd20144806827500620bfc864840d0e3a430c2e6862b01021e3c3c887810fa253a48638dd522ba434cb358f4c8c571c7486185cd05fe02b477490c9020a3d346f890d1012a4194806827500620a7486985c1052e095c84890bf0fa6180c38588890c551c760568ee92192103404a90652e6240321c3c09520ca02b4774900d04ea43241c390c3082659721c3c2ff0b9a107c6a140ad870e0bfc021802321920254832900d1bea1c74aae88130f021e2413981d10ede42cc86790c5250653a4a6291e30ade06c474b805700b2431c23a84d121960eb4056821c8f130bfc011900d0e3a59723b7c023084e4c9a38ec0432192100c202871c8e3f19e43de40b1884e024203ec3b90076091404d8a010f361e743bf879100f902568068095058602c477487890e3e12ec86191630dae433c20a955c8e3f1e242f3809505860b043b790d301623ba438f8f4d217e40342e08403113e430c2e68429083e4eac16f91bb21924344350870b14c51e262f3809505860b043b790d3217e403415790910c060a84409881723322224142c285070a3a4a3b7c1a52cf51c7e38f80948ec7069404840b1812a0b0402d80b1216602248068043060e3e72058c05b03620b2494182fe812b02547a6958f218a4b8402f8063001e4b9477485e704d609346fa885d0dae0d5c867840f217e02c416886771c9e17ec6f692ea816337d459b875705fd02569728ee9201a025486985c10ec64b84ac780b1009e431485982792192041420691dc8ec70254869871f85420abc8489693219115ee3d091d281630254059829f2b1e4314970801b001e02c404a90d3049a1c7c16886650af6432478e8105081a129c863471f8bce0d5c135457b8cee2d0a058c0b3049a01ac16082c925c2563c36b90c5219e103c058809b0132431c84894371e7642fc78e951f25a226dc52a40b18036013c00780ff0166403401880b90f3a1e44058807f046a060c8b68f9c812b02cc2f3806b0cf217242fe81a525a237d42f386790b9217f4806809504f242cc0d2871f0dae433c198840300620a64160909125c250ec007804f003603b43ce81510f2215ec7ce40958e3e100c2e4900d00625974861841f218a014c3b180810b221e3c3c987810f3e0f9c50080b908ea431c04a845b28ed1d8e806956523ba1f5420187a11402431c3adc45b07a91d1e0829235293e5cb2394c63900551c7e08290c88e3b4c9c86243879ba6430a05ec0990fc61e7c444925d017a0e1c6b346dfa2fe39ea352c2cd1955198e71f899e8bc723acafd8fb08a43261494043f98d6a0fe48b9900889df13ac00e88d31ab50c9620092be821b0434a50897e85270c941d541f98c824b7a0b5c16b053a07e40b580cd052650c42e580d7003a4a9436786a309de1e2c6b944ef803a1b0436785cb02b61c4437788630bce0be45728f5e89c70a5c6e3436d8e8a52da149c29305bf0074290429382d61cac0ed92a503f2033406b829283af50c44bb416b82d617242cf859d18521bbc0eb82df184255aa16fc1d702d6172cb9781f9254a17e42e5829385f228320ebc16b0b92172c16f816b0b920a7c2cf859d18521bbc8bc85cb0e56075c146c023023d05ae1b6828d03f200743b682930c622d9c400816b034a17f437395e72862) (ReplayFast.packedGroup 6 0xe664998073281a50c41cf839b03ae19e44c48470841f077c1cf8399041e0b4433286f91a9e129c68a827503ae34e4b3587d3111200c42e0807312661b74a06893308b2472c72846dd9a7259ac3ea87a11cd21b74728839b073e50dc9fe8dda8df301cc76a8932873b1164a06420f9cde081e33c943083bf077c25381d700e624cc1cd8207041e0e646968dbf0e4e36440fc8a270df252fc0f141df894e075c49985cd00e6353c123875d04321d2c103839d1b5246cc8d5919503be35247988d2d19fa003c8d38da31b5a0144a4184e308ee3672271c3b9013653321cec4a7073a36a2253cdd312650e7610c875d073a469c0efc39f073650dc0eb89330b9a01cc6a78207041e350ca068d2d0e4e33f46c38d491e6211640288dad03be2d7c46889ec873b075c49985cd00e6353c1cd839d073e374c523866509c64654696872719fa003c02894831b3a10342538a1f1446368c12d94370e8e361a271c073148e19e46df41d792661734a80807392661d7410c895912ee075c0398da91a9225c467e841f0852123c6b781830bf6261ca18421599ee0c3468340738bf625fc499842d1a2a25f4690841f1a1a25dc10a84291ade1d6427682190eba123c4ac8d4f04b20e741cc895b08ce117468e8d110aee11dca32807309c5256e499842d12fe34544bb82190eba107c247895907360e64529906f019a256a4bfcd4f04ea24cc10a84291ade1d6420f84ed12b251924bec977282224ca4bbc9710bf6513a4b8c42d126525663a582071bd5115622c845485af2ba416b89ec9267360c4998d4f04b213844ac944e89c30b3427080c692b30e7c1cc802305a124ee20186348e4f1c9c6d449338166075c6924907a85236da43fc5e7207920f63b495e28f2f01d45624089845208b4504404f809e02222b8c5bf11a91396011808887ef041401687970f4601fc00391d2869b0edc2b842adab621fa204ec64b055901ce03982c9189901ce0118c0115ae0b3466780ff138220f459f84e502c60d34131807b00de01cc0a5876907ee202c4478805242620243fa864b084a096cb0882a905aa496c04e483d95ae0b34667876907ee20149098235058203345eb929323ed027630195ef013a20f23f3ceeb201e419c3f390e504ea27f222ac455103e00440098e48829f10540c1814e8b6f16bc2db43bba8b631aa125c3bb04951b762e086dc8fef18543fb40038b86000a1fbc22b07ed1d5e10687568223008c08842878c820a1a148c755052121f602f8e048dff25fc274c57509d1089e11386fe8277008c71640ab827602aa061c023018518d601180908ac318d4699455f8abe15823edc575120d1f262e58d288cd735848cf44518cd61142313c5bf0c4d16de2db8c948f5b00744db47218bca3dca380c01d15e11b962e591008d0b152c4df46678a9e5b4a304c0172e01166e3908fbe8a7b3884b44436f972a2e1c7ab81bd1f590a1e31e863718da069401182c904ee00ac214853d2536504416092d1053249943678359129233c421a427798da05ac049801d0c6e18c42fa86e505c1099630489e519a6127c668426384560e24b53897c84375004015417f821e1eb4478410d84624c0408641559876129461e41039fb23dfc0aa8eb702063f2410d965d04ea09e47c4817f1f61040e0aa8eb704c6100c20f8fd91f9a014c2cd82e1020605fc14e8f891e720414b96878f0fb209940d2831b04d9040e170859b02aa3adc131841f1f9a014c2148fe31fb205fc7c48f7f020628643c68f3884c7055475b85cd0cce3f641318fe3082e3dfc3e485fd2d722a342f281891f621b5413b8a11020a0a1a13bc0ff2792266212bc03104ae22f43e7849d2235098e7ec85cd0cce1b4c362826304ed0c76a1991b50fc509de64e8fcc84c71b5c7d8827702aa3adc2e68053081a098c7e88685050f540479c427782aa3adc2e6866704ee1c02131c1551d6e503422e8f39020a103402986671afa5cb43a3878f1f1e1e043ec826309763e22131d4c504ca098c23a831d054202541b782868f93055475b85cd0cce09d4380c9131f111b7604d966b13e2180422b85391a1d1a1604d802d020a10ecac146678b3619e47f281551d6e0b3433286671e7200b47bf8a1904ae1f543e987a111123f64a378105037218a437e82cb13a63f0a333c6dd0cf23f94301859b02aa3adc33289411efd166e0aa8eb70b363ec413c8f7e8b37055475b817f1f1209d47bf44d5859606c20bfc3b5058605fa1dac5e7076905fe2f3817f076b264c135417f9afa0adc0bf83b507fe0bfa1dac5e7049a17f437b893082ff0adc6be817f28ba3dfa0bfc32b290a006c36a895e8207100c7f28a1900a60edc01883411afe35ec45e82750bba166c12b8c8d04521f6c3e780e1052e3e3c3018103013a4e0a081ca1900623f9412b87d31112014c30183b70f9e02743c0840323ba35ac0bf82291afe35ec7ec81031282359c3348667093a0f947e184d50e0221fa10dc4131d6e05567bf80230162055423a8dd31f92171c01f8fd91f9a4eac20292e5079a3c7c7c441559ba63f242e3803f1fb255bc7e6840502aa3f4423b83cd10261e048ce94e928663e244218f8e82ab3f646e98fc92ade3f3420285c7007e008c1e68813103a205c3c087a3111224cc49d81551fc6086c7c494c50ade3f741da8fe51f92171c7ec8f3908f2)))) (q (q (ReplayFast.packedGroup 6 0x1cc4a1469980e624fa348c0730d2104f6039813c8cbb01cc49b462b80e622d230ec073126117ae039871082b701cc0ad45dd80e624aa2ecc0730ebd0876039821c8b370adcb52448784122b7c27b8cd6890b12145e989d0890b2744250953a857701cc15d88ae890301cc1278ffc8803522c9df94f519c1051603995df02890e061c1803686cb08a4987432f859a0cba196cb292bf90a461b28f1881570694054d3f70055021e03981330522162436a86d7049e121c043832d0c2a1fdc05596b90096238420080a90406258a054c0730c2a0e040548698870301cc10083ad05a23794ade8883052902ae039832d02660a442c487f70daa121c055820104060eb416895bd012502ae09982910b120cb43fb86d5090e021c36b80ab0902121421880a90dce45da196c0730daa24c41c086ef0b3502a6196832b2b4e02a22cdc07302660a441dd8381139627fa055c0730daa121c043829702660a442c486d7049e18543fb906905a20d5c0f3917701561b9c65f84010e8625922c4c0730cee1872243c07305160acc1c0408780e6008c0d89283010e0eb405589348803121c200804b08611366b0c886119750e6621580930731129e3248c408857052c56643d982ca1dac27a94fa873f01cc353439ba13e296216cc48308dd0b5e03987450e9a1d541bc838084e325cc138840f080e3bfa138d111082a3c0208ec6552756429a01bc0b11f66173401b950101623ecc01b8fb904e23edc08e8399085a10a420f8ead1f7a3ed423b86ad05ae119c7df85770d42297c5d3807515ad0b5e0588fb304e204747dc8fb7085a3ab4356841f1f6a11dc1cc8b99149601d4565427181623ecc01b82578b9a457208ec0b11f6600dc7dc839b1f823dbc2e08f831ba63ab470e811d1b4e0f642018fb5052e3e343018257128104760588fb3006e3ee408e8403083e0a5c87f411d81623eccb77803781623ecc79a80371ba63ab201bcfb900e601ac1cd8fc11ede0b64b358e1d04f23e7c19880b11f6600dc7da841f11920ed42f592d30dae047463840379ede0e6c7e082d92cd609e47cf806b1c3a00dc1cf8f8c806f014c1db810507363f047b782d92cd609e47cf806b1c3a00dc301925b2d260b5c1ad82a104e23e4a1cfc2af073e467a16cc06b07363f047b7803701623ecc2e685c10f9e1f543f787a11f720414a1291d3246a1d447db80071f1a129c201842923ba387421585e7055e3e1c8cf94370cfa0c6c195835b05b23e4a253c7d50f420e6c7e08fb9246a3e347b791d3000e170401b94251f6e04143a887cf108e02c47d985cd094e1e348ee8fbd081a3ed42f28f870cfa51449f893f309a212e47dd44a780d602c47d985cd1ede007413c8e1d1f3e12ec36389df119a23020d7c5bf0fc22272058cfb9035e3ab4058841103a23ef2058c39b1f8206bc75680b125ca0a8402d931b1f1a0fa4a868f3487d316fc79140b19f0602c47da85dd00aa129c7b784d910261e041f484d11f7253a47db8589035e074475645899f7a15bc7dd839b09960bfc34596d91bc250fc2928bec89b300fc1cd83cb1f8102c60d78ead073202c2253c1af12763ab20d7cf6f035e104c7dc41af835e597413c8f9e835f1b5c0358fbd199609e470e81af1f3d10ae1cc8f9f04f2300c4f941af8bce1b3c17f832b035e09aa1ccc39b1f8203fc1cc8fb30b7e3dbc16080231d5a129c7da842b04f238747cf919f0d9e0cac08182fd1f25129e0118ead05823dbc1cd8fc107323ecc07f958f1f06362c7dc442b8812581a1ccc2cd07320ed62e685e5083e17f21ccc39b1ede008c7568fc10b820b3407f8fb5076a12ec7c1839911790ed60118ead1f6a014c1cd8f6f05823f042e080ff080622f48ee8f8304f2467c7cf839f86561b3c17f439b9f720e6c14e8f3487370e6c7d986790b9200ac14c8f9f1f1a3dbc04c85c70ada3ab401196c7034a3ed448984051b963e0a1cdcdd307360e7ca088f6f1d5a107c79a8fb51f720414215805302060c247cf81a5058227f41da8e1c88570e7c7dc8dd31d5a0414059841f1f6a10a41cd8f6f0cf217440d2829925a2009c7c6842b08b63edc18ec477063910ae039801d08563efc2cd8e892c7e18aa215c53301960a1c48e94091f9627321cfcfb90cf2374c75685d112263e0c0288e1d28023cd41cd8f6f0062041404087930f3e1f8c14c8f8c8737374c1cd439d83f20c621cdc4031d5a1c7c7da8399881a3ee2176c30105da0c0c7b54225844a0e3c1c48bf0844b2c1c1c58b0a82db4b6c4038885101a200c3e188050eca08941c88567262a1b844a792cf0a2a10ac2de80350772026c8e5867f024a2234443919d108e518425c80e3168a13640b687cd0efe193c4a84215842a331c2518c76842b127410a42198caa1c849bd4215892e3222107c04b008e11ca103c0232c95077e11497072741075e69e952a80e7075c2539211094e077c37c8215073201cc499839d040e075c49985cd00e61d7410c91a7041e197469a420f84321d7410791a7040e075c69b81df1a9e09d4039840d0bb1081e0ef82070b82353c13a80510732129c0eb86f91e62083c49985cd00e61d7410c81052cd60e6c8ee942508b210348ca91a70b1238f2103c20703ae34fc6a781df04ea01441cc86f9041e24cc082839b08ca11646bb807d1cb90e6e10780731266503c51d84171add) (ReplayFast.packedGroup 6 0x7342e98d7907d612246b8801d0d161f12192c5670ad2150c192811519a90c962b58567198500560e685d3010615ac8c5940f14a2004c00a804503320a8c0c184ad03d61a2c22a94490cbe2b2a0fdc1cd0ba6020c2b5856503ca07ec8c5940f14a2004c00a804503320a8c0c184ad03d61a2c22a91f128921aec32f8ad683f707342e9856b0ace15a42b281fb08b2152c2a883d313c6333467485bb064a4f9432f44b384be07342598541854a107c55f44b383920a940e692991ba60a8c2968825104621a441784b30116090c0f68459051206d42b3856503861c2c2a044bd8d0604ac25e4723905e14022c1c60d02b514b62b585692e6913ce43484e39032379c1404387813615ac2b3852d070d12ce22d808b03d911ee2b58569105a46743c183e1902600041f243878ace1594730435f830a216427f435d903206fc39e434f811620acab141cd839a0a0418781b48693141c3bb88f4855b15ac2b4805308120f9213ec2ad115908fe42e8f1482db008c0b682c917d505b60b682c1019a08d40cad2d1120d062e04c809b070d05b61a080cd1c49039e27c84f315b5037e1668bef059a0d541a48aa0816b0adc30e407380e63fb45b0407382e6288405a8bdf00e6128441e8bca80e702d45ef817314422a6406f8bcb00ee13e40488f2501be05cc5e580b517be288454c807702fa2f8c0b68bc309f2039cb7e8be1012208a4163818b177e4d043dd87a923be2f5442f807283170d5c77940e780ee08a443988750f721ea40c981f706c9037e06f8b03016a2f7c13e816d178605cc5108a990452039c2c088730f72062c1ab8b61177e052c0ca418b82e6288454c8229016a2f7c13e80e70b0221d43d480df160605b45e182cb16c22f8403a93511de6477c06d94a5084e235c5ea40e781be2c0c5e880b517be05b45e185330a7614dc5f180e717b9037e05a8bdf17a205b45e180df046e1de499a868508f5037e0b98a21153208a405a8bdf04fa160443a87a910e61ee40b68bc3195e2efc5b0816300ea08fc059944717b6062c8ef814301bd09f63b38784847f2a640b98a2102da2f0c5b08075016a2f7c8c4835c81bf2f546ad8cfe816b05b45e180b5153a037c54c8173144208a40718bcb00ee0f8413e8bda81bf05cc5108497153a2f2a05ac16d178608fc3bc8a9902e628845ea8a9d17962f449ac938517c646cc9618bdd0a0e2c0c5ed834f0f6a1eec42d87a9111e145496784b3016a128c1ae40b5953205cc510807712a20d9408580df016a0b2c271866d17c105b60b98a21153208a41d087230746202440687b90f56200c1af8583179601dc1a78bdb0a0e05b48ef8bd517a2141cb6f8e91270a2c0c18f8be317ba12bc28a416d82e62884251849717a22f54748816d17c5160e1af817314422a641148723074620342c185332de1160e54c85831606142c3e18bd10d42150c5ee819f2739160eba18bd086bf2f7c1af87e517b50d7e54c817314422f7c4d48bcb04521c8c16386b306be4ad42c18bd519fe0fac10991ef17c2239c5f1876d10c626f42ec48e78a6a2f44b298bdc8b071dac0b98a211532038c2c1435f82e62884252849b17c22f5432a835e907b05cc51084a50f091f960b98a991442059427a92a716c11e162fd8be08e470e241c58b0302d62f8a2c1c95d16c115ce37386af0e4511ee5f1853517b90d761658be0820f041ca41416d97862f849aa938516062f744dc853902d905ce166883d126a0b0454c8be104560d547ed8809101a1ee443b817317960d7417d8bdf1cfa2f6a0b9c2c1107a0b345f08769126a2a641aa802308f62efc0b195d917be05cc2d894fb09322c0c4988bd082e70b0423d95d917be20f41d08359126a2a641aa82cd17c20b1c27884f517b632dc0b988e717a905ce0118cff0ae6592c0b9878488f70b0423d958f107a0b3449a8a9906aa2f847ed880d10ee1da411595d90fca43b45ef8cf90b0511ee41e82cd058224d454c835517c23f6c406883b10ee1da411595d917be1f942c188bb09e213d42998bdb2d6239ec8768949236e2f541ef96330c9211ec21992c08fcb0b04aec8bdf00460b345f08a99107a0b1c24c8bd117aa1f9467f951f17b60f645814927924e309a49bcadf02962d1a49ac2c116c121463248ba489b708ac0b282fb09ee1ed43dc885110125c1426d493388562cca498d51f17a924ae03d835320a924861c18c66907b0b241608bc2813b027490a883c8e9b1acc33091e707d645840b9874d28e9247674886cd0ccd240e0089332842b100c10a89b0877b2ecc5bf83bd17191c960a5803680e701cc39243fb80e60fea042c07301090dc6039837091ff01cc4ff48d180e633aa45ac0731b41173e03985ce915f01cc539489d80e6240a34bc0730d2d21860398d5e8ffb01cc49047ef80e62f123e4c0730f911f8e0398ace8fc301cc684455f80e6157a372c0730dc904de03981368c2701cc30947d380e62dc2308c0730c211b2e03986ca8f9b01cc63947bf80e61ff23cfc0731c9d1b0e03986c28f2701cc682478d80e626421fec07307f9041e03981068ebf01cc47f447f80e611fa3aec07312e91d66039896c8e9b01cc4b5474b80e6259a3a3c07312c51d0e03989608e4f01cc4af472180e6255a052c07301491c7e03989528e2301cc3df46f980e654b236ec073128903b603980ec8d4f)) (q (ReplayFast.packedGroup 6 0x3db401f80551e660a747d786030c4e0ab4170405580aa3aac1528f8b064b3db404cc0990b8e15b2152c0551d5604142098f6d1b3655747c0881d1f3e179c3d182f5061e28047c8810317523e9202ac2e105123ebc2df803901660f141528f81055a3a5431388130b2e180430187811f4a3e2c31a842f084e3eac7d1805507ce15bc23a84791f510b6e346838b071e12043f586c9187a547459742ad88221b347d542a585123ebc02d92e526361b341508f8b1f5610441f442a38e361762144c0230ec50a0e2e080448503096c456873b065109ae2f28606800b1b04365800484bf00e4019803f1d350946128891719dd094675e954f1d4d02ae05588a8848704142e0956523ba1f54003857a83fb45543839156837719dc33d801d068217cc2fb81bb119a0b0c0fe815903ff19dc00e88cd0cf61d74551858883fb0d0416582c32bb63c520ddc6b505963c5200fc0750442202440687b90f56007c0dd890083f703c46a28eb50d1a351a07cd1a701f223ba0f6c85f0e8507ae265959f03cd07360d2829e83934a64025868d1066155472641c39f2e23c20c5c0ff031602e20dad0052cb2311a033c01900cd06662738a9282b309ac33584aa828f185c06341398caa23e209ad13d0962410a095c0312cd9045e2e183ce8147470474940a180420b6c14a408397ce281202ec5cb0d4e17f2027c3350bde09bc00d8726804b0a84163878a800300043d7401f800207fa00bc0010e81003659c833a80171e3413740098c5e31b2002c5cb0e3e16e2000c14705020024151800b000210540c180048013005c02e89190019000600081c9054a002c00681cd0ad215942e9800908061084151818309fa2154a08915d233a090c28081ec8017020c00580170a82073200bc0010391002e0058083001a011c00f801703aa054a00fc00d003a04d40238001014600a403081c8802f00340238017039e054a00bc00d039a1a2c937801d008e087474786aa8017020c00b8415050255744098847233a07342e5800d008e00042b585670ad200740f581c9096e12d425e85e50016166433e801f0eae10fc2dc94d12e3207b200bc2a3004a00040e48427002d009601182a2802f0a8c000883900ba0722002c5690aca528caae40018002005c09c8005001a15ac2b482a50332090c2df8407004a010401183c710261e0402783e4802f04e4002800d0ad6159c2b48463054a06640f68407002e164c2c88437109a0f8a00bc56b0ace15a4050847b07ca001c21c4001839a005c000868b048619e4036c06d0116029e00e87b080db31e47e5806c81171c540ad406d8f62172c2c185b8800300040f54017804a04e400282a50332101c00b81ed001a008c08b80a7003a010409c83df039a1b0453795c71a8100960128005054a0a8c2df9439055901160188158804b04e400280251c66103c6854025827210242038d1a802f15ac2b485bf0a0202848ce83e0800b0014004c1cd0ba654040064005880610b400681cd0ba60a8c296941122ba208c121872303d9000600082a5000a212c41781cd001a505414485d30ad650448ae8243298607b2002c5670ad2219425b8121001a542404140018ad6159c2b48147080e000425b84b5000a0022000c56b0ad221243c3878310320f8c1f2859100010026004859529aa0f92006c25f039a0094041808b00da090c095800d003e09448ba868d0d6a005c022400d8256097c0368243008a01b412181cd004a020c045800d04be4d340f584bd0f0e206492b412b801a01b412185bf01160094041825f007207341e585df102607b442381b5003e12f409541b584be003403682430b7e177c0f681cd004a020c045825122ea1a3435a80178d921b2c3648de11b1e1a9c00b412ba69a07aa036c56900da07ac2b381cd004a020c0458dc3003e04ac25b884910ae00342b28139033213ec20a840708060a8c9bc81c880db0094045801d039a020c3458dc90a3601b20a3c19902731b340e6408b836a0a24006825f0ace15940e184f30a7d009612f800d0072159c2b2808b04860094144835d114500960e685cb028e07ac12f800d0116090c2df868b0ad6159c1a781ed1c9650fc28c8025027213046538443108216e436685e509d9022e0e6814703d6097c2b4856503f607f40f686cd0d9e022c0cc828306be20c20fdc1fb04bd07f622f860f2aaa00847254147801a21943c384e2801b073415285d3001a100c12f814707aa073455f8459010607ee14481bf039a159c2b485650d9a1b3c0cc8283030a14fc27f885710cd07be2e9875a828f003420182a504be051c0e68abf010607b412193f7070e0a220a3c00d04be01160f68045050101b63d8815a808b15aca30919d110e20d43eb87a30e7e07bc0fe87350b8259ac500929d239500568da9418801b12cc12f81cd054a020c0fd800d051206fc00a8a5104be0a240df80150ad615a4022806d167a1414350406d84be0a240df8569022a2cd2022c1bf039a174c2b28a85103e011415181830852066200ac1cd0ba615ac2b385690aca00541e996f1167e24b45a88b4d08820fc44d540158ad6159c2b28b25165a4e14595400d810600d40e6856b002a116423281ed04860ee404d808b106a1e8c3eb832527ea0a0415182452cd65064b85814700da0032192c0830ad6159419284ad167e06f40da44ad88b2) (q (ReplayFast.packedGroup 6 0x69414e80990e52026400e8023059a0c641e992d105920a6420186d7083e4f7406582c122da220c41981530366373c97082c5080239fc0918e7081330b342a64081962a2324acf407d88060a1a036c09320b20152029c0932a520152022c3050606040a003c0071dee01146e990ea808b011488380071dee43ec02986650cf619dc0368041052e1dbc80b909721e600fc30184050c4d01b67aa8039220e16fc00e90df053e405c0368e950c4e0c3c17a88170bfe4424858888905b618a2036c0071dee101487985e51a461b9447a4053a1f6001c77b91d92d8e43cc2028045220e008c80b955d1026205c3c0888900a60afc8a292e520da53a4a6290f908ea291c529806d053e30ac78e868d090101b62df829708c2425c86f89112209014e02290fb000e3bdc8ec96c721e6101480b955d102e22244099199220e008c16882a100a60a5c84b90df0c060a12029c0071dee4764b63802305a24eac15083c5008a43ec8798405220e3d541e183e9212e1fdc057862d0726148a022c00705123bda018c06d0d46388a003c007008a5bbc003836f21d643ec2098045000e01ac8ec892f06c2244c14b8147203600c2022c007080601148838297212e180c0298031a1d6437c80b8031000e22fc17a830d0e1642c402a95e52209014e0358052808b0a74003c06b1eaa01f402281a500a6001a022c07d0cf2405c7aa806b23b2244c836836121f60114056839d21d501f60358053220e405c7aa802d00d643ac03e836102720f2c40e87a321f602641fb946f212e06e40a5931b22da015203ec06b027224ba022cf55202e43ec05690eb020a014487c8a0100fa1e743d080550f221f54b9680450806171455f910880a743ec80b805321be012417a830d2162466c02a40539dee027c1da90f300a60edc8ec8f55010230ac0b48121220d05a61da81a503de4fdc12b86a10e05048677b9017006204e48ec824306c2244c3608121212e0aec240868d10fd0486082969324b627b4150835b024252cc43f409f827207ec7aa81690cf2441c80b85c1083e43cc87d86651dee476414b9097013e457487c409fa396027c21d888682d307ec0b48f5483f743ec33c910703f643e477b802d0cca041444685c1202d07ee87d85fb0cf2441c166866502723bdc0828a3b08b2380c8824147803a0d84161867b0cee179c8cf8005212504e677b8147003a0c747aa802d21f6103408290f3076a199409c8679220e0b0cac7901706c21704acb8941111a425c2ff90f9191e50da0a3c4031dee43ac20481fb028e43ca18ecef7063a423c875431d880605a68ec95008103020487d40079dee0b348758007080607ea003d0eb000e171c80b400781663bdc8ec82cd01fe38440038169244d07ee8ec8409193a43ca040cef7010243ac20991d9059a24bc0b4c1fb12260d82040cef723b2020416680ff12260ed4af383611b5e2662040d0171eaa00b407f840303f6107c12190f3220e0edc02982990102425c86f878f061a05a402a8121274d07ee01191d9003a0b041c3831d1a8a0d843aa81fb10fd0e1eac78360863b008c160801d1eaa43ec8ec82cd01fe43cc2188361202e179c1c39107053219d42e7909706320c7487c4387859a0e1c84b87f70dca30aa1c3c61f13590dbe14e910686bf1bd437888e086bb27ec5708ab1293a2b521a7d59b1ccd0cce211958484df018c97082b7007a179c13783330662458a01ec5e7049a1f2201dc03f121d00be01e803b005d0d36ac48093006d0cee92686a6866b0b341da411982321d7a190c5292aa20c82194c30d061e040a192d5d903490b1636395c6855b46ecb7842a5a7562992141cb9d15e509de8948705224d095e6c9848882ff08c40bf407f8b82115a02acfa700fe3ccc02a8fa104ee095c7d2427780aa3e842e6807f1e66012421982771f5a500c6e98add2a023aac7d5841f0aee3e8c23b82832de22e9c56b80d100ea297a141ccbf28e21224245801d00521f1410682131c82351a13bc0551f42173403f91bb1e6501fe03f8eab00aa374c7d041ef834a07ba03fc2771f5e3db41528fa500aa3e842e68105005a02cc00e8f9f053e186c14187cf0faa211c3ca87a1108a474c05d8751000e0dbc22a84591f5218b4a39940f08ea143c7d5841700fe12a427a84b685070a0c18782f51f02040c7c885e705890a9613b8faf1eda041401680551f421704446970b0cca11dc1da8fa284ef01547d085cd020a19e47b682a504ee244c0fc8f810632014413a8fa52e5a527c500427785323e2c15280551f423db433c8105083e3e8c18e8276854b01547d08f6d0cf21734201841712263eac7c082750d9a040c2e282a484ef3e9422d827706310a9653882991f15015602a8faf05123aac14c829d1f160c94799405580aa19941e285bf054a3aac81d8413113e20743eb8f6d008a00747cf82e105ea3e042e58f9112261a3424086c10d9a1b244708f8b13ce1b2c15081af1f490a9649d8f6d00aa187c33283c52aba204c3c082a51f020ab47c5829705c2172cb638fa329d253147d28475015e18b43fb839302b50ab67b6955d10261e041228055004600742df86650c060b842e596c71f461b0436494e9069a3e9433e86cb11c20242152cf6d007e007402d859b0bce4b9498d82a11f1606bc1708fa50d92001202ac2a51f16015414b8f32854b) (ReplayFast.packedGroup 6 0xc69fb8586802300c40208635085e00448a280231d2e068427282d1031e036402c87ef27a900c601181a10061010ea608acc806300c44c686350022016c021812d8e262cca02dc635084e10bc008914500460b449d588ed0c5a366415e40438372010c31a842f0022451401182d1084e100c018805b025a06cc86b90d921b6438c2899066825b451409696c8813f05ec15d405b86120dfa021c635085e07ec008403180460694925802b006100460118ed70022139402d805900460244201804303a21dbc03586cf2de633c48a39085030a2e7c5d08a13013e35d4453418587ca001a021c0110ede008c021818519324eac16883ad141a4a0c8b6865d131e2cc20c2c02300d632a46558a4d013f038c324817e8087008ca718a5c8023004402140319ec207440b7967b00621db435886d88087008c0488403159a010c9258407013e26cc0c28f7706a6597204fc0230122100c0e8924b227a410c1f2965c80231b3c02186350082238c0f280110026027c1d78d64813f06c4011897903a616bc04f41d385d2074a203c055202a0c3486d43e586a62b321edc35724910f0e278922a86971dcc11b834a86f314d4559434b857e4cd20a4c1490b7a223219cd58f02390b762d782dd05290c962009368860301f40d241e18a86161a0a3c07d028e4b7a0ecc91320d5051e14e81d903c2051c22d9609053a07640f084651c52592c32086330ba201f414c861f05820b246a185a3290e13c400e82cd2bee143453f869306020c945908b2f15f62d4c5898b4106aa56ba192c4c916022c7c588968e86030b3454384c91509051e2328e290ba201f46a181470b462a020f0c5d100fa0f6a0ecc5d100fa0f6c2e8829d00fa0b2416680ff2c96244c7b095e703f240246288d4502de38a4a4389e1069626646198265071a5a2204cc3d307ca2c8a03ec07d0d9e007403e85c900460a64166871103b2218406882c90e524b44628845b0bea0c9449193dd139a026409184010e71076603e85c902d617d436383250f9a19140ec82cd012600dc68b861f059257dc0f041d980fa1c4400e88e102d60a6416486410de60dfa03ec07d03b10b5e35a8c1080fb01f401182c90b920a64166861f0c8a1d3c305963f01a20b0496896b306f241a4a8f8123043e024c01b8d1703c35944a9441d980fa00740ec8dbd0f91076603e85c903b20b04011801d05ae0344232830103c235442fa8325176e1d0a180c02325a2592c2e4829913ce17d4804833885af0b3403e85c903b23a3401182990c863f2c711860d064a0b5c06680270786330216bc5590aba522446d41d98582007416b85af0c1a18cc30781cb0b06101c01181d900fa0b242e482cd064a0c041cdd2e1285e279a0ecc0cd03b10c06615898312aa15dc180906f16aa5a2216bc01d05ae0bce2fa87c885af008c03e82cd02de38a467d41e18126008c968964b046a087407782990d9a241c8b182d7067a237209ec39b1d69011602282f281fb03f409e41ab846e06ac4d1811903c10ebe1d781b087734b6cacc92ce876f0b345d980d10a66127c24c83b70c820ee45c680d1040e33fc5d243b98ece0b24afb94650afe21ec4078b8d174a03c4164802325a210ac5bf801d077238e45b986ef26e630a2215caef14f20d44a6f43b78a66156c1db8b8d174a10862208dc4876f1d9c16495f728ca15fc439887b10a6203c2108441076d10865d58b8115e90ede06882c9076e582431283df00461d543a792d12c9614c42658db5067e2bb495d8aa8881f18ac377893d0ca630a2203c7b10e85030675480c10d7109de6f287ac82af09dc89541198d9e0754023874702261b5c9f5815723ea073c08c943d2336101c8fc81db081e011c06b9740881f0f1c65e868704120c9c67881a508d610c2203c047233600740ea8747130a0b2c1ac86b5113617cc43e43bb86560eea1f8c0db03e6464c15e43ed92720a7a1f4cce3198a527462b43d586aa0f520fad743012505de1c781f4809f1d14027406982ee01a21f3c3550e39011602285e2877316741dc43e58d6e16da033c00f00cd04ae01f812a87c719dc3fb43e1808e1d5a124c2490fa105f6250817c87ab08ac295426386a2098a1e5c34113390f1e20189c8878700745ec43b98b520fb21dbc4410d590ec65c88b88873b0e741668c6d093e32aa1cecc6d09422932146c23501e2033414640d381a607543a343998dae36ba1c3c1051d7d0aee599809305750dbe07087dc865f0e64599430780961b72180c32f14a50aee215805483cb079415d40b1860e0c040584361987a1284632435ba48648da199cd1f0f8d0c7630a86190c390c66091830985160a7a182c67f09a612e2181c2c10481097e12f941f1d8200b479f42f1812605ac71b42db804641a2162c30d1dd50aee2d18b3285471b9436c4145973e2b441aa8c44827b051426640fd81fa04f2144c0130e950a162d485a1240a354a121d58f2d32123a0fdd145036107be152829e83673d3c0118dd30c6a3d6c2018f3d039a372c4218f4682d300dcb1e830705e240020a9c5e50665051eafe832d15a504e60d283b1040a04e4b3e87bd091d04e69248a470b92244c1d8820320121dccb3d86a70dde0afc45a8f5e82431c5415141059c4209e4184830705de3c3c01b8ee5007a466c0079682815b38847698eea813f0afc14a81cc8133))))) (q (q (q (ReplayFast.packedGroup 6 0x32240888cc70c9e058400b41498dc21d94115819f071a14e41dc89b9008205240e340bf98b21d940ef8ae104560eac4038885100a1fec40687c3176604ec66f838b02ee2d2405f8143192e309c9de892527ce14cca438ce2817f2b8411583ab100a484c40487f102e6352c0eb826100d6058c66c951f1812331c94f825904ea02fc73d413b82be09745a48c5915c207c4673930519c61dac1ec94f919b204ec5d9807b1911057e278815f0a86032a0f8cae118b21bf412e835120c245ea0b0d32d253e176c124415f99c62b84ad684f9191204ee1648c5903e2111c2248421198e2b8403e801d01a22ecc103835503f604ec0b0847319c602643b584f102bd07ee2a585490a8614648bd84f118e107c603e802301a24b4423883370a962b845a48ce703cb024c09641618a0a032a09dc07d046a04ec06788df275a030c1098473013222c41e8841d14fd057e62c8ae1045a05cc07f89d51692345c1c494fb29f20d441d381f102be058440295ef242600b44f6932c82030fac22089aa81572ecc570801f808629ac03a8355045e0e8400f8ce3015647b440687ab03f207ec953835514d6007c055822f00ea338c8f6880d0f5607e41d0821a803f0d541d09743169204040f2801f0f52202c45241e581660d54535822f0742010c00f8765071a229440688071006221410b81e5198e4e1466f83b90a721b8447b804083cb0d5445280750722390c0ae816302ca302466c86bf03c9085e1c6822f0c3e0c040208c8919be0d8c9c28cc682030d54535822f02021ea44058389074504065358075021207dc131401f94d601d462c83550086339c1178391123a338c05591ed101a1eac0fc82170202007c10dc16519b25bfc16842178b6207ee16896ff2b5907e65358cc7064e477a0f2c01d06c6322428284eb095e232c66f8543097e11c423984471645077e62c8bb306aa2b820e9c355176506ce11684f92009069639787370ce102ae67189a9191102a6015830103b101061dc85150a224c52015c67900560c0402080a927ee1b4435040a98cf2010405480ab08a5064e1d68240808319e4367802b0082283409cc5630d0d01061808040824f04640494041824e158405487290c72116c0208a46824f02a433c82f88153064c03e82c9015204e40d882cd0056119410d92d127ba57dc160964b0c82116c2b083410c3e1b5c3de84bb28b25c8cb0481a5176602dc4f79657024d069672296730556113c10b838d1219064e03e82c9015204e40d882cd0056119410d92d127ba57dc320845b01fe187c36b87bd2d7212ecb048999030a30cc4f0826526d2386429d8c93189231f20c2cc3313c20e341324179871a2ef2054c0a9290d04e603e82cd0ee102a603e82cd015104de1d882cd15b104b61c787248113089c04440f581162fec37786e719b5022e0b5876d0f7a59ecb3e86b10d4e022c36c86ef03a204e432081f906fe2e2c143408f81262c1402a405b851603ea021c12d18da2e6c4d3818518862b341aa808f008613c427b8777194a016c0d291b31b5e080c1028a4d05a21d4c24b861719321954527940d09c2184c2fb87fc80b706146218b9b159a0d54115812d18da016c039817305862934655876929820f544bd83e7059e25744028c9904b21cdc32281f30ff603ec13f828b183e0fc417b836a80b704b46368043159a13dc65286b3030a310c5cd8355011e08ac03d88e519560b3452680e110da26d44d78255195a2ff412c8637081e564a021c04300b606146218b9b159a0d540968c6d05860b046558a4d0ed2077c0fb895c8087016c096818518862e6c5668355045631b403d807300860bec652812d030a310c5cd8acd06aa023c73e805b025a06146218b9b159a0d540478c6d00f602442838f2480871eec3dc87a9101221b402186a51499016e096818518862e6c5668355011e31b40d28073026e293416884970ef6326432a819317fa016c65284db07be251cb9091ef091203d472f405b973604b4636818518862b340d28073026e29340c98bfd05a2125c64c865506aa023c3bd86bf0bb205e402d850718e2146c752419386aa058cb88825b0e621ccc13e4137834a01cc096818518862e6c5668355011e08ac636807b134e0b3411e8cab29820f9c24a880904b2096c64c87b917fa03c417d8193194a0574acf8e7b0df206c409b8c1325a106960968c6d05860b0464d408f9952023c1ce85b0830b2b341648a4d057e01cc070812d18da0b2c65584a3173601e4325817f19520fbc1ed8bfc825b2e6c5668fed025a32a41168185031e293403a82cb057e32ac76b80730ece365ca238bfd047632920c7c2c9030b04b46548b9b1fda2b346218185059a05cc0c781a5019a2ccc1c4832e834b008c697964b166633fc1ec8ca4831f32ac65491ed101a20ec64c9687242e4be42d88bfd07be13c43fc8928830b2e6c7f6812d1952310c8f6880d0f562b341168a4d034a01d429981850bf632ac76b836707aa198c4948143126602ccaa48cfe825b2e6c5668a9d18865764526812d0bf632aa096c0750456530440687ab031e326408a8ca502ca098c09641a5959a310c1158b9b06aa32a48f6880d10ee1dac2c085fb1dad063e24e91de830b293464c8e7923bd017e718805f00f601e44fd405f942e01dc549405b8a0e1a8202cc26900be090a020c7bd04ad) (ReplayFast.packedGroup 6 0x1044aae88171112204c8cc8efb0b8e0a5c8d78eeb1dba0e1492940d988c63bec77685bf1df23af46f3881711123bac3858d67052e3b72055c8130f02172c4898ecf13be17f4366815b0bca001c777856f23c63bd42688525263d02462e589df0d921c7c468406388221b34003402180422afc02a82c51d7900862e68d4304a1006e00d80e501b1006e2d080ab0b9258a41b680630bce21f40b5809105d21f8c00d802125c2199c18140918b4217241b6859f049a21fc16188e1012103962e482af05821684055962906da018c07283ff0b920a7c0b580f5098e0bfa07ac667048103961ff83310b920abc14f85a1015658a41b680630bce21f40b580e50bba0bfa072c0a5043a58a40db86ed19d903662d080ab25c2006c174800f02d6054417f40638bce05ac15f8ca325c2467c457801b00c60eb49c340218b92004c010801b25c24c6c16080d9053d02ae2e4859f0bce1bbc61440998dae024616080f4811f4b8419c80190725022600e81ec80ef19dc2d9801d10be056a014c01d0f3d007e00f816b00ed007e00f80171cc601dc6128adf011200a408c9509026604bc1a3885d180d00a600b8c5714d2007c6128ce5098a201c44288050ff6398c03b80010ed2010c01485330a964f8c66e861f135a4ba2014cadf01122614a1e801718ae007c6728c2514d20074000814306a2131440487b901220a6c2518c870602083c014812f19fe335c0b2808e8123050c1ea8bb08113005c62b8a69003e30946728e6300ee0224000408f92022ec2044c4c5100e221440287fb0dc600dc04493bd19ba010c2a589c281131da438785331386010a03bcb4700ee33940f28ade80ef000400e8a69002e315c00f8c25168e307471c8809101a01dc02180b30f861ee43b4864115be0d44490814b0a662ec470783d5120213c414d84a302ba05942388473190e335c2228443013101de62b8e39101a1f0c0ce8a69045e07140a58ade803f005c168801718ae29a456f835107d22b7c00b8c5706a200043b48a69052620243ef828b01f609645d8807504f5005e0488093003e01dc1d08ab1002e2d1c0a5808900aa3fb45d8408982960d041ab8bb1180e058c0724017803e0e8455880910002005c57b80fd01c2192c252807502fd005e0488093003e01dc1d08ab10112000400b82bf00e6010c320814b015600dc1ab8383011e038425280751b2e23145f285331bb902ae1d08ab1029600dc02a83831fda023e5b98ddd0a660d6a00bc091003e01dc1d08ab10112000407e84a50ece005c9209320802f024c1d08ab102222ed403a8fed1b2e005c02a401f8122023c5368093160a007c01b408f81561bbc0488a171fda023c01586cf17f502ae0488a29140e024c5828380812305ac048807714d200041d08ab1046e285c15f807306d228fc6578a2504b6058c3258fed14da010c34280d714ce02ac51481a9251e234c13f82a90fd21fd419182d30f5902ae16a87ff0d5102461d08ab10002024415f8073015604ec5da834b008504ee0218685175e14d41ad40ab81c2374465784a50ece08a403a83ef24822314299816b0356302c9e68c04812301dc1d08ab100020afc5d88caf00e601d47f6836f180d01de0b0813b00ee2a74593407787422ac40558b0500ee04ec449840315ee02447f691450dae3bca09dc3a11562052c055411182962d2a055d249012602ac1d08ab100020d0400b80370be2058c0888a6d12020afc3da80732426192cb8a4111806e058c00f80e592021ed490987f3050203f200fc38f140d005e1ab8b09025a302a000c1110ef22ecc000801714d6007c5a48223003a2b847f680bf00ea00ac1ab813b1812339c45980e502c61bb436195430fda1eec3d481f88003007c5a48cdf033e04445d9801714d6088c5708d171fda02fc03a83571812058c1ca800101c203f209dc01f16920e3c1a68ae081fb0afc03940aba6b2010a00fcae10276007c64480fd19c62b84055801714d6492415f8bb3068201cc07083650f4e1e943fa9213195e052460440fd95c21de40b58ce7003e322400b8a6b00ee05f41a0951c803f2b8400b801f01fa057c671877d078503f600b8a6b0452057c671877d176601d405582bf00e6038408787a70f7249241a0823903224b740a18cd9107e141408a86b301fa13ba00fc01f18b104460888c5882bf010c00b8a6b045202ac0888c5902d6339c3428cdf279a21d43d482bf00e62ecc070934e8157005c0af80ab18b1057e00b8a6b02be32242508ce302c323a4021415f857e057c3898ce282bf01cc0b58ce7002e15d419380431766035c3428cdf15c2057c27895ad0d6633fc1f5903f1ab60774458843082bf005c535837910de484c43987f5002e29ac6578dd118120d040a4c163050104ee62c8017003d044600b80aa803f007c5d94017802e010a05fc0931a2e015200bc2c915c23164115813b19be005c673930519c61dac05f816b1692242c43d880f03a60eaa05fcc59002e339c9828ce30ed604ec66f80d115c213c4ad68023040e31c40b592d12c662d2468b835124da14dc493401798b22b845d98355017e13c462c87650276337c570822b01fe0eac40688070f86200c442814916925b7c62c80bf15c204ec66f876504560eac403888507162014909880f09e21b840b9839713aa338cad6853527ce13e461685bd0d3a)) (q (ReplayFast.packedGroup 6 0x2df2064c023019100f6011803d01933b147828005061e3ca201ec07d0222043408382c1007a279c002811b204a412418880c91eed046e20180ff117a41d4089c30f211500f60a2829702220434019807d0806001401e9047209240947428ffa807b051400284f10222043416084032cba28341f0803c8193051406680c90226046c36e4145824201f4011811102fa043416082c92c964b4409b92e1028a41ac363805d02b50516011840301fe5974762958b1fdd04de076916c823f174c04982f1130a37cc14a4111878a04e2083c3c5000a48b201ec023007a001448392e1141a08d48b6403d822241aa008c0110046001421885e5003a047c11a95d9159a592c8d3803d19fe1d3c6a38341020e04dc0a28cb102ca24cc1df414596d214cc3048604826f2cccaec8acd059a32cc1ec8cba820f1e24008cc6d159a0b3407f8011020e0d0436b88b91b5e08cc12f813715b259a4148807b09b211d4697880916661ee40a2841112550516750970b1e2504de1a08acd01fe043409b8ea3292e3c8209bc41500f62dda083c005059a00445668137245a041c779807b0359041e09b8107059a0044b258233159a0b340a28b6b09f206d480496590d5a129c6234107859a0044968823d2d36041c0bd959a826f0b3400892d1026e08f4b4d8107171504de166801101fe0a4423a960904be04dc61b881115b2266c4b7970b1de104de1669669159a0d5409b41ad81fe40547a98a1521ed06ae82c803683531a7c9478a748347048c01b41a1812624dc02a419f8daa0c743df419196ca2e0cb3b89e882ff0b3476c8c3c82fb001458641738d6a00149ec4171859a2b345c48bc9186231d432589a082c70c0416f4161800a0b7a0afced50219057650d81fc80ff06e403f415b86b2592c19f4139824204340a886cf02710546002898282934cdc8cf41479e4e38ec782413b85ba26ec1744121800a2832088c6d72ce50436002914120660c3c88940fd8056094407ac5d10602350a072cfed01b32a4c1a88b7e817b503c8d940a9ad661d0a034cff51ce50176043829e80b7016c02e8103061e3a9a02ec30d06223b2a02dc0370b160c4c75f401785920b2c00b4005800a17ec31a82cd0376043202bc547012500f632c91a6800b0014164801680631b2c237400580620b44011805b233e1b0436486cf0d9a172c02b80431b5e00144ef85fd00ba1b9c2f28d45007a051c0908a9504ba02a40c28068815309c454d9689171900f62e5803105a2015c02180050bfa1b2402e80d1007a36f448196ec807b00c416885cb00ae010c00285fd0d920174068846f08e6147c38b833a800b034400e80230d921b342fa8301007a11bc21885e9000900f606880a906021a8c01e40a9883e0c0436485cb03de0e7a02bc6c90b9602a42fe805700b902a600e803105a2016c2e585f50dee06b40ad960b06ea0ddc14b83e304020b6a02dc0310d821b2436786cd0b96220402d85f52bb61a3424088e10eb21b2c05482d11cd602f49b9820b20120a7c068839a817b1f4c3358171067902a636086cf0d9202a4866833c81531b0436486cf0cd647fc100937280d324240d38b130e9206cc588405b8d9e172c48985fd0f8e1b2402e8ae500af1bbc6de40318d821b3c2e5803100b6015c48987c7067a084c15e828b15c9015e2e586cf0062015c02dc025056e068a02bc2a1058e0bca01ec481053d00c615082c70b9600c401e86f702b600941599254807b0afc01885f50b9600f4b6393ab00b649d40088dd30d9a1b3c1608e970d820a8416380bd039a015c2c280d7118600943458f15024603d202dc6c10d921b3c36683e30545015e1608e970342073448c80d700ae45b40db80e4807b016c15b803c80b70a8416380310bea016c15c87c880b71b3c36682bf0b961b0415082c7006217d405e82c10f923c543a782b3000e00e402d8661039a01a4b06943d01fa0152034c6cd0d9e001c6f0868b0b9610c415694150ca20c84a3281230649016e2e586c105420b1c01885f5017a378434586cd00d251d401886c90d9a1d3415f85cb0d820a8416385f5017a0b043e48e370566317426181cd0416542446c80d8806318d415f85cb0582244c4ef811105160af41068205021a1b3c36688b722ea016c14586c90b962a6c455940d2dde38d414f846500621c0c05485a3065a29e2088c6cd0c6a0afc2e582c10dce044417580132dda04344558a9a821b1b3c08641118d9e18d415f85cb0582244c1e5810d80be00e207ec18306b903d600390dd2152435486b8d9f201d039636085fb0bea00742e582d1275602f406c86e50579036636785cb07c60094346837b024605a205ec6a3004a17aa055c203042605c45f9409181c6192490692d6805f00bc7b8406381c6126c0864039808602f401080bd1de63bb406c80631d3a0244236803901ca18e405583c8817b172c20183011df603d42f2841f1dda03642378eeb1d3a33d440b80390b7e02f476e8f870d1a03f207ac3011df63bcc07a8eed08520f4c00381111df215dc775870b027601544e181c1168e24745a5413b9d7a3bac8cd82f51dc5044607a8eed1dde0c0477d8ef308b250547788e9d013611dca3088350f463baca0a8e9d0c9a01540e480fd9dc60bd475e40f5878a1b3421840e588e60366072846101b1039614e8ebd1de23bcc77686cd000e) (q (ReplayFast.packedGroup 6 0xb340118daf047a25a402495d91ec2440c054834525a20174b25801d009a26940a0825f18fe03acb4d8ab70d8a1ddc01e8df712de170c1e78043103a418498287a313ba23fc0c5405d83ea010a01ec00500ba3bf401e8eca80bb41c40344049800a0d2201fcebf00923bfc01f81051e1a03f477586cf1e1e0174785870501463b7c17e8ee5010e01fa02ec0fd1dd61b3c787811301ce041407e8eeb0d9e3c3c189805d006d044e07e8eeb0d9e3c3c1898037008e076c17e8168820b00ac77580fd820a01242588efe80930124786800501f901260028f0f009201fe18980368093187c024807f1dd6017407340499e0a044c0248f0c8227044c08d40498092173478280051e1e207c2e0846708ba3c2c7818705235e222c4358313006e46ac4588f091e0e15dc2888d2680ff3afc1c3807f0126012cba091ab1e123c14785857727aa06ec714801e80ff012c2e68e1f07ba05c474f807f1e0505c6177816990663b920afc2291555057604981aa82af11042978624828b3b841de4085a446021209ac2cd176600d40118a9b092a127c548969b0685049601180071a623bb2054c023059a5a6c0548dae81eb50dc23840ab804608d4067951f25a20ff2033c6b500ce2204011881101564022065cdd31d7e04d481480cb205a00ac33c900f0312409420b80f500fa36bc55e8ac508ca2eea065c1352052374c75f8157000a032c09a90291ba63afc2e681450422350c09283a5006e060c19a89f6828b032c817861f028a40aa0abc417204905163958d4c8197100c20f80cb2056387c092d025204204d48148dd31d7e3cf41d2814508b21154a119027006e04940028183205e0fdc4278304828b00b48118b4f2e15032e81281352052374c75f8577028a0e940ab85330c3e1a6c382872b14da032c6724145a80a04d481490250aee107c22e8b4f028a055e002902e828b1174299869b0e0a11a4672858d199104d68d580370d9a40bc36b830b201d0486158828b0fc5046e33c80f4822f060c01b411380fa5002051c0a31145039e17e8ee4816f08c49a991de8163121c073820880e30a44019c121012600145068139022606ec01981db023243f2019c1390162001403880330a6619e408d872b1746035c049403382a219e429980b1000a046c019867b0cee19e426a8005007e1994413868707764222058c0b1006600fc33c8665006e3f5c3858826816300cc0a1830d141a02c436790da806714cc33c8665208e2764019969f104d00ce038829700e2011c3328679208e40944ed888b10360f147fd80050c0641240198d950ede074461740718cf20a7c0028117130500ce33c90470b7e0f143328ec50066227c03880b72b21046e0ae815682270f140894117941a021c3434113858623ac089919f018e005c1ac41138bee1dd42f9801d0d6a11fc34c88910b1e19dc00288ff0d0d04360028f671eba0c3c7a040e9948a28f40748a1e81eb0c0407a810d0c820be2086c301123a4b7a07ac5d101ea529c1808d5900560b82081c9cf143903d601580f5019305a41768055061a0bdc7ff40bb8b4e023202cd3ab00b102de3669048807b09cc76d4035806a040c05d85330192044c16082c9007a045c086811b016e04d420a89ef1fe6290c54d40b7807a0324089806b05920b0405d8103006a045c08d810d059a2ecc299964b09e202dc8348d2f043e05146a281cb0e86204421986db0a3e40240af8b5915de3d0c5c1415f8ed2057c3258aeb16ca231c5b1415f83860d0c1674145859a040c5d9803d000a0b0416486452cfa40145b28b8303222be44f48c1702f102de05b81c317262d945d38b8308121c64212411b80d6592c968823d2d365b2448383fb20123c541a74117806a00f400283c502be297201ac0c900d6044c1668103176602ec299803d000a0b04164964b01fe0d0436b8daf1fe6045c1e283b509761734b5c815f21065bcc6c094591a8a27bc2ea80b722a642147b180351fa5045e01e80c900d602ec299810305920d0436b8daf1fe604342589590820702ec299803d019201ac08982c105924b4408b906b1022241c11e811b123e040a08dc139078a01ac709959a822f04e41e280bb0a6600f4064806b05820b241a086d71b5e040c20a85b5102259ca081c11b0206192c5e088bb1799040e0818117038630ea08dc2cd2cea05fa08bc103155630ec0c387b28207599416740bb819201ac08982c1059200f416680bb020600ac2e481d8820704e41e2847302e201ec56640bb81fe00f4064806b02260b2400282cd176602ec1da84bb0b9a5ae46a282c1016e51642ea83c502be340484181170206046c7a081451eed040e7b38103028b06fc5778a7904560604167411b8b8a0c4c07f803d022602ec1e2815f1e6e168caca41179eca41148ab9087006a3f5205dc0c902262084086800501fe046c7a090452092045c40e87a3153e02ea08dc4b10219044e160811b2b1e044c16480d1019201ac01e93070bca0514ac895850dae133c80a4145807a034416482c102e1046e08982c905820344064806b007a4c1c2a981708227032408d803d0226204416482c102720f1413c80d100d605c42da86d72b35044e13a806b1c8a0014089411b81a203341668b3305820b245ae8bb316f6192c1c480d1019a48f45994035806a17146468a152b2e5654b6681bd247a) (ReplayFast.packedGroup 6 0x1c4e240c9803a157a061c00720a503060038ac6817f001c19340bd803a323a05dc01d1bd902e600e86f6815f001c58240ab803a2332054c01d11c1028600383b2813f0074448409d803a2002046c01d0fd502160038a4680ff001c168407d800e0902039c00713f501be0038a0e80db001c5174067800e28fa02ec007145501560038a4880a7001c50b404d800e28c2024c007146d01060038a02806b001c4fa4023800e28d2010c0071471006e0038a56802328cc003c021003600d4020801102d6033c00382c900460b3436a86c709765ae476a8f610bb2237c64b8c5f02b5010601180111c5a03aca8f80cf000e00ac02040358036004411a803500460334293401b831e0044011951f019e08d406180070056006c020c08d0c2611ba00dc18f07a6001c00880231c5a03bc06792d1119e006c13680278d6a114200dc011046a241a008c05d0046001c00882c9004e4b44b258021009a1b1c00d8a9715f22ef40968137010e4c6c0ad401b800e0134015802300220b2418e824f058201041668bb325a2008401a849f0036012447083b704ee03d2024c0210046001c00882c9059a009cb258341006a41bc07886730505004602082c90092008c00e800725a2592c00883350daa0d64160804d063a238413b82a5052a0f8c00c869105090136003802b053d00460298049003a008c049804d058210c42f28007004e4b44b25802b059a0d6436a86c70bf20cfc14f831d014223843cc813b04ee02bc09187d3034654a4b01801080a701240118811086101260118035003601242da8053082e104c4088a7680a7024c00d804900aa001c367805280ab00d40118eaf08223aca029c03500465644029841106263c6a029c3131e5d0126011801b059a1b9c164801d004e008401a83350b9a32840c28da4804f1db401382c90582001c015835900921b3cb148bfb0e421bac050829e8093008c00382c906b21ad4b25802b059a0cfc02482df00d101263678006804f001c015802680831b5c003401b859a000400d80218732001a00dc01b006a0b34b3f401b990e0b2461a802300fe34bc59380070682008c03f8d2f00420b0400d95bb008213c400382c906b223ec1044041800e0d048f6880d0f860b24011807f1a5e57dc010801b0a764bd4160847505a6012455e80530dfa001c1a091ed101a200c3e182c901fe2b0c5d683b92e2e16940204053800e00ac16684410c4a5ae4b0140498a76001c1a091ed101a1f0c40487f10f721d9c07f8167273a23f40a581f3033600b418a8317017209142e288bd0f3602744a58b5b00de1dfa010c007059200ac129802706f9006e003834123da20343e1802325a2006c010800700562b2455280278d9e305a010cfcf1916321496580428037008c69792d11582001c1a091ed101a1f0c0ce82c9006a4e74299839d0aee055c3374007800e0b341da801b000e008c16480270806012401a82cd01fe17344cb86e72d7232844cc849300f6008200dc0070046010c068964b0592009c2018049059a014c25d9008800f008c02180d12c960b24013840300920b34003805309ae402437385e7112e006a029c40300a604d200dc0432c0610cc1648023004e100c024800701a2592c01a82cd000a17f402a8bb3026a5a2c24f9009051a11045c18af91772006c1dc8bbc80ab010c0688023059a0b2401384030bfa001402480070582592c0b680530d6a4024033801b25c216d400c86d30109014e01a8343093e037a003c0430592009c20182cd132e1b9c003889700a9001e16480270806008c1668035132e001c02480ff0b3a17942f080531332124c03d80d51dd9015602180d108e614cc01182c9004e30dc00384f1006a012403680551336104c206881121cd01561648027080600d40118043000a3bb475e8efd080a0c4c77780550156024a036c035059a2eccb45849f0cd20a345c18a97029a2be2003c035000e10440924053859a1b9c1358ca0804f009c06680d1013d009e01380bd00d9009e01182c1015201b403e8049059a093c13f80e70226009c078828d2bee488c0498053017e0f4c1e880552cbe04f40398199100a16bc32592130552096412d80c1044a5a22013c06d0152039c160807d004e205403380bb1e3a107cb0140bb80fa044c011964b03d6142405d402780da02a4073811300460b04968964b00fa03fc6b480ed01763c74b0180c9046a009c3c9811f0fce1eb434f40c98126032205dc049006a0b3405d805303421f6ca6f853307e6100205dc023046a009c2908563017503b601182c125a2592c03e885d020a03f411a80ed004e1484b01804b1671044e01182c12c9601f478a823f01fa0414b018563004d0416011806721da093c16092d100fa012426580fd08e2156c1af853081fb093c057861b05ba2382073c023049e0b04968964b015201b40248035059a05ec04f82351a5e03b40f1906f0c5a4b842ab85f50bf25a248048bf7000a079c8b540bd80fa0a7a054c06d00fa0582051c6b5000a1b62036c06d00ff0344636406d859a012401a802300da34bcb3f406d923e01b2034c913000a006a024c049047a008c160805d03290126024805d059a000401a8069092a57645c6406980465a6c5d240498092017606880428093008caec8049047a1ddc05e8ed5123a0b240d4853c8093008cb25900917ea)))) (q (q (ReplayFast.packedGroup 6 0x24431a8103000201a40268c5b0946051a081c091186903c6324918c8123024400040c9a59e10cc0644091809a2dfc0218ab100ea02449c2811502065d0c58d8c5318aa059407281770f6e044a048c50b189603c40268c4b008604e41e2810301220f7c08240918c920c043b0843100d64634048889908661eac43c846e820b1924a90920b2319040e0348c5a804b17e4054802525f903361f580cc81ff0f0401840fda58a010a07cc38d247903d600294c88073035401c40f1893a0132074c143138503562d680d1800a0b82066d3ab025503262468030818f0a3c32d40c3854200c2060d2c5006102fe9d580308017002c07a40bd801604da052c00b0149001e00580068003002c000401f8016007a05dc00b176500ee005803a8167002c08f40ab80160412051c00b01a9027e00580d0812b002c2bc408f8016244a045c00b01850226005898a810b002c373408380160302040c00b017d01fe00582a680fb002c042407780162f1a037c00b189d0126005804880cf002c59040598016318202ac00b157100ce0058c688063002c03f40298016023a00cc32b0191004e03e86dc801b0bd404a400b8bf619dc00585f30bee004c3ba80190c3a027c01486c7000a010c006867900aa23fca5a8b8f05fd006600287750ae60b5c36c401380261b5c47580c70bee350c36286cd03fe0112009c5f700260b0ca2892e0802717cc2fb8743013e1b1405586d70112004c62f82c30291004e36287750086003433c80308017002c007c0052dda017ca31400b808619e4006846f001602ec46080548017003402188eb0bee17cc32a8679001e02243a180fd013e002c23780c70886047402c8c5f02a62172005c7750be617dc32a800f0e86027c00c800a801f1dd402180050bee23d409284430281002e3ba80432dda004c2f985f70caa1d0c04f80fd0d8a19e40058089000a003c28683f502a600cc42e80810886317a019c7270089003e021800d0cf2003c32a85f301f2110c05e909880330a24b76400f801e1b5c33c800b0e19003e00c800f00be01ba00cc0670c6a01dc01980191a325bb4aa5406f8c6a019c00c800500de0f1a033c043228a4d5448e8067171901de04180771719020e03b804309e245149aa891d00cf00645608c3504a60d546418ac1186a2c9c0338c7702ca4aa41c8890480ef00cc20b84f10c6a006468c85ab000a01bea3196ec8033010c3bd91b304065cf42a1800d0cf21d4c18f94832dd6003c00c96ed16d900d6037807b006901c6505803e80ab163c006c8eb0bf6028c36b811b001a0b0cac796ef0b69003616182cb01460d0408d82590672003401980b300aa01c406680ff01d6035c3b280f1025a020c4eb880d120e0e343e1819701d24f143cb40558236028c14b867b233e0cac03b91b3245608041b9808a801b00cc03b80b30206320402a8bcf228a038c0068c3f04aa042208dc2cb014602ec05186c702360d640918121008e023608c88330119048e36f91b68243028c36780b10869022e0d3808a8237028c3bd922b00ee02ec091808a8147028c3628677024202ac2fb87750586046a051c0a30243031c2fd96ee81471dd416180a3233d03d6530807e807300e477e8ebd061e00fa04cc041163e12842528b170bf62c82046c88301e9022e02f803e80d300140b1800501162fec37486eb01320234a64801700d201fc1ac814502d604b431a872b0dde58a41b6876d0242052c1b8872101ee04fc09a414b80d218d419f8e7b02ea04d61e38134824301fc096809304220a7c09082fe8133052c00b809900fd052e002808b2c52022204cc00501310516002808b0e56153c02140af812602ba0a0c5fb043104f6117815e825700cc03f40398d9e00e2027c755009d046e2f3811a82270884aa140ef8602029e0538679002e03bc31f891300fe0a6407d40238946127c01140af815e00da077c12b0cf20c0408980ef000104ae095802b0d9a260a045c679011504ae09580050056458a095c299060204ac33c802b0dce0014a6482e682570c04095802b02e504ae00280a70cf200ac31f89132012567c105820304261f846a3848f010a04aa09dc4a514b65bf2053c3010cf2029c045c02b0115029e09d86791c4605bc053860d0e8504ee33c813b06023f1209dc005005618c431e876d024904de0aa805c80b345f402c412b8056260a065c0cb203d0326171947905c902965d983a9101a202c3d5883b111e2e9402992b5268e3a1c4a6802d176a026c29a80150879023e00b807e80770d84024400b8dae002a006cac9172e01d402a400b83a246ac06386c50076023c02385e703aa073c137800b014a1e34006408fa2da18ea01dc1d12356031c2f3803b01921d0c161808e8193195ca1e9204807700ec8d585f70da61b140e880c70bce1b3438086770bce032443e826f0d2d00ee8d58473008500be01d812b005d04d61be815c800f001c0a24083800e020a00ec01d033d03a600380e88207001c0814063800e018a00fc007003d04b600381928117001c0454125803a246a08fc00706b9046e00e81588227001c10a4105800e27e202fc00700bd03fe003848481fb007444a40f5803a226a078c00705250026003800881df001c6aa40ed800e1882075c0070dfd039e003891481bf001c27440d5800e1472068c0071459033e0038b78819b) (ReplayFast.packedGroup 6 0x1c28581e1003e005405d885101f1007e05d849d002a2e92003c0690016010c5da80310022001c9c28015891a10cc1dc8bae801701a4549800b003e00441a88011045602ecb2f880d10ee0094029400b973603bc034803300162dd406b802d053d002e019806901762ed40298f11002a002c60c4033817600cc5d884a500a500ce06c8de901b206e40348a9328ca00cc5c684f9003d00ce05d801104564aec405888f019a00cc5de80f1174d00ce05d822b0ed2029402980b7174900b61458028804b151491b4009804a034406a800f001210c2012c00522c6009438980170062108c07a95a501aa001403480d1060204cc01689830d3e14f4041402d8e5a0f02012c09301a1006e0029162801f0014007801b0852532401280292b4a4e8c0168201060e0b82012c017001e107c05f8017005a00cc018801b001e10a4a6483010b9a1a849ec86af013a00940638459009e4a6c022403381020442016c01b05c2006c00b803101ee03cc0258b3922c5006e00d86cf141a003c367801b002e1a1c36383010096021ca4a829f004702341ac401b802e003c018802300361b3c18086d5053e0bfc18e82b3004f1a440544023801e006c180804b002e03fc013401b824e003c20f86cf0852374c17f8435002e00a4034801127560204350846701560d64045801b06560e2c08b805a8037025400d40098066008c01984230dae00d404980330a1a137c34b84dd01de05ac0ed91ab1ba200242f68333090604cc2378a890aad00260ed80ef007645d48bb89830b5200b4004403b8076120c226807d1b7a45ba01dc0ef08de1f2c0048b6b138e436a01ac093235603bc225804280671b5c019850b012600d46e88030806b05449d580808067024c0198add07ae22c49d38131025e519c2a88b3a804f009c1ac40338dae00140198635014e02146e88031006a23cc09994cf22ee0a2c1fc872d053d00d60b580a719161c246e8891e8067076c00280850dae005c66d803101de0c22016c2d92bd5008e283850b27e245b40328061047222744b4402180f201ec0394015894a004407288ba802303bc01d801100d201fc02680150002316c29a86e1004600840218b1b01ae129411884030059008e01d804d002201a400a8001094a08c462d93cd10de216c41b84f10a2a12bc0118c5328ea00841ef83eb2a42312a011c03b009a00440348015000212941188c5b279a21bc42d92cf0866145441b84d32a4201546254015800200ec0268011006a03bc25280430046315406b854b1972008400a81010f4a312c41b805d1d0d008e0348c5b0076013401188750f520056008803b002a0082011c4a526422c6a010ce571869005601a8011197200ec02684a516fe033462580e326a22ac2008c06918b6005462a804d002200ec03f8035004657dc00a8b1d0afe21d43d48b7f0042019c02084330066526458c40418dc22a9c0f9935114f900ceafb857f00ce49042468afe804300ec03f8035004657dc00a8b1d0afe21c43e081771561004601d807f006a008cafb8015163a15fc437885b0146026401984a5004203240084033806a028c0118099007601fcafb8015163a15fc437885b0066032402c40238076008c02684a50001008e01181b9002a00ec03f803501de0104010801101ce15f4437885b0086035c024805d8866573409c4055891a04aa024c6e108064b340f4802c8083316c00a803b0d1e2dfc024803b2dfa21d444780410046100c0dc801500aa010c06b805d01ba04e4344810c80bb5bf443a87a926a22ad202ac03b00fe008c021803b01de035c3708231080606e401640498046100c0dc8015007601fc077804900660164044823100a9008e021805d006a008c0dc801500762dfc031808901ce5bf403c887310ea04ec41487a9111e037420d806d0ae219b2031c05d006a008c0dc8015007601fc5bf857d10e621d441487a9111e018c02c8c630022010403c806d0276106c06e88d480c700ec06f8035004601740dc806301ae00d4011810c80db01e40854063807601fc2be88750f5221cc4148b7f00c6012401980790dc2477c087806f01b607cc0708aa700ee10cc330849107be1062031c03b00fe2dfc02690050c8e19242be8875111e0694439882900f204ec20d81f301ba2a9c99491b528a9017601a80230372005401d807f01de017409e8c8b0d7a30e402ac6e10086035c01640418c4619b2016c139021a041c344809701362a9a00ac03b006a00540168030802b00c40488b7f00ea00ec00a807f006a018c05e4015806203f400a809100762dfc020807514fa2aec02a8aaf0a765262020c035014600ec0248041019e01b432494a4802b024401d803516fe0054016c0eb0092010c962809e802b06e4016850f00fe01d402a8015017b03f455740158462192423e8fc7002a3032048c03b00fe02f4a6e8031012203f403740918076024405e8031018201fca6e82312dfa04ec43981f70f72010c2a592c5155e03a40c640c180fe537407e8b18817b00c4024803b006a010c96280eb013f028c958806c8123010c01d809100423a2c43a888f009200d401892c5014601b432488f0812300d401d80910146030404f4091807604ac03f804329ba4b14625403b806a007a011c0bd004600ea01ac10301222dfc01a805d00ea2aaa01acb7f00f200d2081c0ef000a)) (q (ReplayFast.packedGroup 4 0x640128015007602847a580310036007430e9557048e0144406868100661b6c40988031142092c09487050006026c28b400d80160c0409380fe80171b5c061800d000e003c01786cf06820bfc1ac84350d6a0cac36a805b0016011418e8026801717e42fa800f0602100c14f804b018a035c05986110306002a006c6cf02c61b5c008800f0602100c17f8b0d005e10d41ac80070656016c000804914ea00cc0068037002a02bc0a78ae325da140a005c03d008600d40d7800a80530c64014404b81f600a2024cdb30051011615980288017002c7b8404380163df2020c00b201d00f60058f688077002c7f5403580163dd2019c00b204d00c60059000804b002c817401f80163cf200dc00b20510066005902c802b002c065400d80160064814400b801600ac012400b802a006c018801500360054005800700520f04367800d003e01c2018c0150d9e049c17f4025802a006a00fc2750815003600a830f0019006608b803e802b001c0148019002a00a407783c1056a0014170813301a6457a00cc0ef000a006400f80872a160a7a00fc00b065200dc189858a8033002c056830f007900561ff8019016a02e4047400b801601ac01c80170361002e1a080d4800f005c0058777000e4b0c021400795ee01a4008800b00a6010c5da80310eee) (q (ReplayFast.packedGroup 3 0xc000801101ca00e4010806900820e2c64540038d8e005c1ac80030012001408c8047011a382c00940058012000c0158001002e0d6400286d701fe0a7c0438cbd1cf602c2004c003024e000c015800100d21b5404286d7053e0114016861d00ae1bea001c001002e0d6400381b1000a0bfc195805f00b5000600480170362003c18086cf00162c341a084030186004400181b902d604641f680ff04be021c016835900e21a5418d83cd1026207434f800101da1f643d1803b003e099ca3785d7059d000e00586c7001a000c02380228007003436781630dae00440058341001e0c04201829f04be00a40438045007e) (ReplayFast.packedGroup 0 0x17000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33496 : (runProg 6 (evenMask 217) (s33496,get4 s33496 0) p33496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h42 h76 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R (R Z7216 u82 82) u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),Z4756,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5628,Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z6466 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z164,Z3773,Z7361,Z164⟩,⟨Z1037,(R (R (R Z4914 u42 42) u76 76) u106 106),Z1037,Z1037⟩,⟨Z2015,Z5767,Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z6672,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z357,(R Z4084 u76 76),(R Z7672 u104 104),Z357⟩,⟨(R u26 Z1299 26),Z5094,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2267 u60 60),(R Z5964 u82 82),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3186,(R Z6830 u94 94),Z3186,Z3186⟩⟩,⟨⟨Z579,Z4514,Z579,Z579⟩,⟨Z1504,(R Z5262 u84 84),Z1504,Z1504⟩,⟨Z2478,Z6168,Z2478,Z2478⟩,⟨Z3318,Z7056,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R (R Z7239 u82 82) u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R (R Z4806 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1848,(R Z5676 u38 38),Z1848,Z1848⟩,⟨Z2755,(R Z6516 u94 94),Z2755,Z2755⟩⟩,⟨⟨Z218,Z3848,(R Z7443 u94 94),Z218⟩,⟨Z1129,(R Z4988 u76 76),Z1129,Z1129⟩,⟨Z2048,(R Z5793 u38 38),Z2048,Z2048⟩,⟨(R (R Z2986 u42 42) u60 60),Z6721,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨Z406,Z4150,(R Z7707 u94 94),Z406⟩,⟨Z1356,Z5145,Z1356,Z1356⟩,⟨Z2330,Z6022,Z2330,Z2330⟩,⟨Z3220,(R Z6856 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z630 15),Z4580,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,(R (R Z5282 u38 38) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2527 113),(R Z6200 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,Z7108,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R Z7267 u82 82),(R u65 Z62 65)⟩,⟨(R Z810 u76 76),Z4862,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1899,(R Z5717 u38 38),Z1899,Z1899⟩,⟨(R u86 Z2799 86),(R Z6575 u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u86 Z276 86),Z3895,Z7592,(R u86 Z276 86)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5014 u42 42) u76 76) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2122,(R (R Z5817 u42 42) u106 106),Z2122,Z2122⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z6754 u82 82),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨Z455,(R Z4232 u84 84),(R Z7753 u104 104),Z455⟩,⟨Z1394,Z5169,Z1394,Z1394⟩,⟨(R Z2372 u38 38),Z6095,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3247 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z690,Z4635,Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5454,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6227 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R Z7126 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7324,(R u65 Z127 65)⟩,⟨Z935,Z4880,Z935,Z935⟩,⟨Z1959,Z5744,Z1959,Z1959⟩,⟨(R u127 Z2852 127),Z6627,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4016 u38 38),(R Z7639 u94 94),(R u15 Z308 15)⟩,⟨Z1280,(R (R (R Z5039 u42 42) u76 76) u106 106),Z1280,Z1280⟩,⟨Z2229,(R (R Z5846 u42 42) u106 106),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z6786 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4444 u42 42) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1464,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1464,Z1464⟩,⟨(R Z2400 u106 106),Z6130,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3266 63),(R Z6994 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4690,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1770,(R (R Z5491 u42 42) u106 106),Z1770,Z1770⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6346,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3517,Z7165,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R Z7222 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),Z4764,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1822,(R (R Z5635 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2719 49),Z6490,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3813,(R Z7381 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1048 u22 22),(R Z4920 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2024 u104 104),(R (R Z5771 u42 42) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),Z6687,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4098 u76 76),Z7681,(R Z374 u24 24)⟩,⟨(R u26 Z1303 26),(R (R Z5120 u42 42) u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u124 Z2276 124),(R Z5988 u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3196,(R Z6834 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z585,(R (R Z4528 u42 42) u106 106),Z585,Z585⟩,⟨(R u26 Z1512 26),(R (R Z5268 u38 38) u84 84),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2502 u104 104),(R Z6182 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3325,Z7067,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R (R Z7243 u82 82) u94 94),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),(R (R Z4842 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u116 Z1858 116),(R (R Z5692 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6527 u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R Z7567 u94 94),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R Z5001 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2052 u38 38),(R (R (R Z5798 u38 38) u42 42) u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z3031 63),Z6735,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4162 u42 42) u106 106),(R (R Z7716 u94 94) u104 104),(R u1 Z424 1)⟩,⟨Z1366,Z5151,Z1366,Z1366⟩,⟨Z2342,Z6028,Z2342,Z2342⟩,⟨(R Z3227 u94 94),(R Z6868 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4596 u38 38) u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),(R Z5289 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),(R (R Z6206 u82 82) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z7112,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3699,(R (R Z7277 u82 82) u104 104),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4867,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1906,(R Z5724 u38 38),Z1906,Z1906⟩,⟨(R u63 Z2814 63),Z6588,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3931,(R Z7617 u104 104),(R u86 Z285 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5020 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5822 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z6762 u82 82),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨Z470,(R Z4250 u84 84),(R Z7781 u104 104),Z470⟩,⟨Z1399,(R (R Z5175 u42 42) u106 106),Z1399,Z1399⟩,⟨Z2382,(R Z6102 u82 82),Z2382,Z2382⟩,⟨(R u127 Z3251 127),Z6928,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z695,Z4646,Z695,Z695⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5464 u38 38),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6242,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3463,Z7136,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3746,Z7333,Z139⟩,⟨(R Z964 u84 84),(R (R Z4885 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1969,Z5751,Z1969,Z1969⟩,⟨Z2873,(R Z6638 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u15 Z320 15),Z4034,(R Z7645 u104 104),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),(R Z5053 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2237,Z5853,Z2237,Z2237⟩,⟨(R u127 Z3151 127),Z6817,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4460,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,(R Z5237 u84 84),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6143 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7038 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4710,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1789,(R Z5599 u38 38),Z1789,Z1789⟩,⟨(R u113 Z2632 113),(R Z6408 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,(R Z7176 u82 82),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7228 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),(R Z4774 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1829,Z5653,Z1829,Z1829⟩,⟨(R u113 Z2733 113),(R Z6495 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3826,Z7422,(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1057 86),(R (R Z4929 u76 76) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2029,Z5779,Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6700,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4108 u76 76),(R Z7688 u94 94),(R Z379 u24 24)⟩,⟨(R u26 Z1307 26),Z5134,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2300,Z5998,Z2300,Z2300⟩,⟨Z3201,Z6839,Z3201,Z3201⟩⟩,⟨⟨Z589,Z4542,Z589,Z589⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5272 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,Z7095,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R Z7248 u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),(R (R Z4852 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1866 u104 104),(R Z5708 u38 38),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u86 Z2788 86),(R Z6543 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z244,Z3878,Z7573,Z244⟩,⟨(R u88 Z1158 88),(R (R (R Z5005 u42 42) u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2095,(R Z5803 u38 38),Z2095,Z2095⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6741 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4186,(R Z7726 u94 94),(R u65 Z437 65)⟩,⟨Z1375,Z5156,Z1375,Z1375⟩,⟨Z2347,(R Z6036 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R Z6884 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4604 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1655 u94 94),(R (R (R Z5294 u42 42) u84 84) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6212 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3408,Z7117,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R Z7292 u82 82),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4871 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1919,Z5731,Z1919,Z1919⟩,⟨(R u127 Z2834 127),(R Z6602 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z289 86),Z3979,Z7629,(R u86 Z289 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5025 u38 38) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2189,Z5834,Z2189,Z2189⟩,⟨(R u124 Z3113 124),(R Z6768 u94 94),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4341 u42 42) u106 106),(R Z7825 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1406 26),Z5183,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2389,Z6108,Z2389,Z2389⟩,⟨(R u127 Z3255 127),Z6972,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z704,(R (R Z4660 u42 42) u106 106),Z704,Z704⟩,⟨Z1750,(R (R (R Z5474 u38 38) u42 42) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2573 113),Z6280,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,Z7151,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z153,Z3759,Z7342,Z153⟩,⟨Z969,Z4894,Z969,Z969⟩,⟨(R Z1974 u104 104),(R Z5756 u38 38),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6647 u104 104),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4050 u76 76),(R Z7653 u104 104),(R u79 Z335 79)⟩,⟨(R u26 Z1291 26),(R Z5063 u84 84),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2242,Z5915,Z2242,Z2242⟩,⟨(R u127 Z3162 127),Z6821,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4478 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R Z5247 u84 84),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6151,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7043 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4733 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1799,Z5607,Z1799,Z1799⟩,⟨(R u113 Z2636 113),Z6430,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,(R Z7183 u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7234 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R Z4780 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1843 u52 52),Z5659,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2744 113),(R (R Z6507 u94 94) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R Z7434 u94 94),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4959 u42 42) u76 76) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2038,(R (R (R Z5789 u38 38) u42 42) u106 106),Z2038,Z2038⟩,⟨Z2961,Z6713,Z2961,Z2961⟩⟩,⟨⟨(R u88 Z391 88),(R Z4122 u84 84),(R Z7696 u94 94),(R u88 Z391 88)⟩,⟨(R u26 Z1314 26),Z5140,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2326,Z6007,Z2326,Z2326⟩,⟨Z3211,Z6846,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4564 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5277 u38 38) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6195 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3365,(R Z7100 u104 104),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R Z7256 u82 82),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),Z4858,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),Z5712,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2795 86),Z6567,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3882,(R Z7583 u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 Z1165 88),(R Z5009 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2107 u42 42),(R Z5810 u38 38),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6749 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4218 u38 38) u84 84),Z7736,(R u65 Z447 65)⟩,⟨Z1389,(R Z5161 u38 38),Z1389,Z1389⟩,⟨Z2358,(R Z6074 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3239 63),Z6900,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,(R Z4612 u38 38),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5303 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6218 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R (R Z7121 u94 94) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R Z7300 u104 104),(R u65 Z116 65)⟩,⟨Z917,(R (R Z4876 u42 42) u106 106),Z917,Z917⟩,⟨Z1955,(R (R Z5735 u42 42) u106 106),Z1955,Z1955⟩,⟨(R u127 Z2846 127),Z6612,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z295,Z4002,(R Z7635 u94 94),Z295⟩,⟨Z1261,(R Z5033 u76 76),Z1261,Z1261⟩,⟨Z2205,(R (R Z5840 u42 42) u106 106),Z2205,Z2205⟩,⟨(R u124 Z3120 124),Z6777,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4422,(R Z7832 u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5211 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2396 u106 106),Z6124,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3259 127),Z6981,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z712,(R (R Z4670 u42 42) u106 106),Z712,Z712⟩,⟨Z1761,Z5487,Z1761,Z1761⟩,⟨(R u49 Z2608 49),Z6302,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3498,(R Z7157 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3763,(R Z7349 u94 94),Z160⟩,⟨Z984,(R (R Z4904 u76 76) u84 84),Z984,Z984⟩,⟨Z1983,Z5762,Z1983,Z1983⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6656,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4070 u76 76),Z7662,(R u79 Z344 79)⟩,⟨(R u26 Z1295 26),(R Z5069 u84 84),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2260,Z5959,Z2260,Z2260⟩,⟨(R u127 Z3166 127),Z6825,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4494,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1497 u94 94),(R Z5258 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2467,Z6163,Z2467,Z2467⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7048 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4742 u38 38) u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1812,Z5613,Z1812,Z1812⟩,⟨(R u124 (R u116 Z2687 116) 124),(R Z6450 u94 94),(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩,⟨Z3579,(R Z7194 u82 82),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7217 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4757,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,Z5629,Z1818,Z1818⟩,⟨(R u49 Z2707 49),(R Z6467 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z165,Z3787,(R Z7363 u104 104),Z165⟩,⟨Z1038,(R Z4915 u76 76),Z1038,Z1038⟩,⟨Z2016,(R (R Z5768 u42 42) u106 106),Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z6676,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z360,(R (R Z4086 u38 38) u76 76),Z7677,Z360⟩,⟨(R u26 Z1300 26),(R (R Z5095 u42 42) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R Z2268 u42 42) u60 60),Z5982,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3188,(R Z6831 u94 94),Z3188,Z3188⟩⟩,⟨⟨Z580,(R Z4518 u38 38),Z580,Z580⟩,⟨(R u26 Z1506 26),(R Z5264 u84 84),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2479,(R Z6170 u82 82),Z2479,Z2479⟩,⟨Z3320,(R Z7057 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R (R Z7240 u82 82) u94 94),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4828,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u116 Z1852 116),(R Z5679 u38 38),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2764,(R Z6519 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),Z3854,Z7448,(R u65 Z221 65)⟩,⟨Z1141,(R Z4991 u76 76),Z1141,Z1141⟩,⟨Z2049,(R Z5795 u38 38),Z2049,Z2049⟩,⟨(R u124 Z2992 124),(R Z6724 u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4154 u38 38),(R Z7711 u94 94),(R u1 Z414 1)⟩,⟨Z1362,Z5147,Z1362,Z1362⟩,⟨Z2331,Z6023,Z2331,Z2331⟩,⟨Z3224,Z6858,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),(R Z4590 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),(R (R Z5284 u38 38) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2528 113),(R Z6202 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,Z7109,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3692,(R (R Z7273 u82 82) u104 104),(R u65 Z63 65)⟩,⟨Z811,Z4863,Z811,Z811⟩,⟨Z1900,(R (R (R Z5718 u38 38) u42 42) u106 106),Z1900,Z1900⟩,⟨Z2800,Z6579,Z2800,Z2800⟩⟩,⟨⟨Z277,Z3903,Z7596,Z277⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5016 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2125,(R (R Z5818 u42 42) u106 106),Z2125,Z2125⟩,⟨(R u124 Z3101 124),(R Z6755 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z459,(R Z4234 u84 84),Z7761,Z459⟩,⟨(R u26 Z1395 26),(R (R Z5172 u42 42) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2376,Z6098,Z2376,Z2376⟩,⟨(R u127 Z3248 127),(R Z6912 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z691,Z4636,Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5457 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6230 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z7127 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R Z7325 u104 104),(R u65 Z128 65)⟩,⟨Z940,Z4882,Z940,Z940⟩,⟨Z1960,Z5746,Z1960,Z1960⟩,⟨Z2855,(R Z6631 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z4018,(R Z7641 u94 94),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),(R (R (R Z5041 u42 42) u76 76) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2230,(R (R Z5847 u42 42) u106 106),Z2230,Z2230⟩,⟨(R u63 Z3128 63),Z6806,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4450,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,(R Z5217 u84 84),Z1465,Z1465⟩,⟨Z2401,Z6135,Z2401,Z2401⟩,⟨(R u63 Z3267 63),(R Z7017 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4694,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1786,(R (R Z5493 u42 42) u106 106),Z1786,Z1786⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6402,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3521,Z7166,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7223 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z4765,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1823,(R (R Z5637 u42 42) u106 106),Z1823,Z1823⟩,⟨(R u113 Z2727 113),Z6491,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3816,(R Z7382 u104 104),(R Z189 u76 76)⟩,⟨(R u86 Z1051 86),(R (R Z4926 u76 76) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2025 u104 104),(R (R Z5773 u42 42) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),Z6688,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4100 u76 76),Z7683,(R Z376 u24 24)⟩,⟨(R u26 Z1304 26),Z5126,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u124 Z2285 124),Z5991,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3197,(R Z6835 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z586,Z4530,Z586,Z586⟩,⟨(R u26 Z1513 26),(R Z5269 u84 84),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2503,(R Z6184 u82 82),Z2503,Z2503⟩,⟨Z3326,Z7070,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R (R Z7244 u82 82) u94 94),Z35⟩,⟨(R u15 Z764 15),Z4849,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1859,Z5697,Z1859,Z1859⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6530 u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,Z7568,(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R Z5002 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2053 u38 38),(R (R (R Z5799 u38 38) u42 42) u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 Z3036 63),Z6736,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4170,(R (R Z7717 u94 94) u104 104),(R u1 Z426 1)⟩,⟨Z1369,Z5152,Z1369,Z1369⟩,⟨Z2343,Z6030,Z2343,Z2343⟩,⟨(R Z3228 u94 94),Z6874,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4598 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),(R Z5291 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2532 113),(R (R Z6207 u82 82) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,Z7113,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,(R Z7283 u82 82),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4868 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R (R Z5725 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6595,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z286,(R Z3939 u38 38),Z7622,Z286⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5021 u38 38) u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2133 u106 106),Z5824,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3110 124),(R Z6763 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4331,Z7787,(R u26 Z471 26)⟩,⟨Z1400,(R (R Z5177 u42 42) u106 106),Z1400,Z1400⟩,⟨Z2383,(R Z6103 u82 82),Z2383,Z2383⟩,⟨(R u127 Z3252 127),(R Z6960 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z696,(R (R Z4652 u42 42) u106 106),Z696,Z696⟩,⟨(R Z1735 u38 38),(R (R Z5466 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6243,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3464,Z7140,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3747,(R Z7336 u104 104),Z141⟩,⟨(R Z965 u84 84),(R (R Z4886 u42 42) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1971 u104 104),(R Z5753 u38 38),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6639 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z328 79),Z4038,Z7647,(R u79 Z328 79)⟩,⟨Z1287,(R Z5058 u84 84),Z1287,Z1287⟩,⟨Z2238,Z5857,Z2238,Z2238⟩,⟨(R u127 Z3152 127),(R Z6818 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4466,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1473,(R (R Z5238 u38 38) u84 84),Z1473,Z1473⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6147,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7040 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4712,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1796,(R (R Z5601 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2633 113),Z6410,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,(R (R Z7177 u82 82) u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7229 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R (R Z4775 u38 38) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1831,(R Z5654 u38 38),Z1831,Z1831⟩,⟨(R u113 Z2738 113),(R Z6496 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3827,(R Z7423 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨(R u86 Z1058 86),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2035,Z5783,Z2035,Z2035⟩,⟨(R u113 Z2955 113),Z6710,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4110 u76 76),(R (R Z7690 u94 94) u104 104),(R u88 Z382 88)⟩,⟨(R u26 Z1308 26),Z5135,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2316,Z5999,Z2316,Z2316⟩,⟨Z3203,Z6840,Z3203,Z3203⟩⟩,⟨⟨Z590,Z4550,Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5273 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z6191 u82 82) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3353,(R Z7096 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R (R Z7250 u82 82) u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),Z4854,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z5709,Z1871,Z1871⟩,⟨(R u86 Z2789 86),Z6551,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨Z247,Z3879,Z7577,Z247⟩,⟨(R u88 Z1159 88),(R Z5006 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2096,(R Z5804 u38 38),Z2096,Z2096⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6743,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4206 u84 84),(R Z7729 u94 94),(R u65 Z440 65)⟩,⟨Z1381,(R (R (R Z5158 u38 38) u42 42) u106 106),Z1381,Z1381⟩,⟨Z2348,(R Z6060 u94 94),Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z6889,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4606 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2536 113),(R Z6214 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R Z7118 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,Z7294,(R u1 Z92 1)⟩,⟨(R u26 Z878 26),(R Z4872 u38 38),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1920,(R (R Z5732 u42 42) u106 106),Z1920,Z1920⟩,⟨(R u127 Z2837 127),(R Z6603 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3982 u84 84),Z7632,(R u86 Z290 86)⟩,⟨Z1235,(R (R Z5026 u38 38) u76 76),Z1235,Z1235⟩,⟨Z2191,Z5836,Z2191,Z2191⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6770,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4342 u42 42) u106 106),(R Z7826 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1408 26),Z5187,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2390,Z6118,Z2390,Z2390⟩,⟨(R u127 Z3256 127),(R Z6975 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z706,(R (R Z4662 u42 42) u106 106),Z706,Z706⟩,⟨Z1751,(R Z5477 u38 38),Z1751,Z1751⟩,⟨(R u113 Z2575 113),Z6290,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R Z7153 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z155,Z3760,(R Z7345 u94 94),Z155⟩,⟨Z972,Z4898,Z972,Z972⟩,⟨(R Z1976 u104 104),(R Z5757 u38 38),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6651 u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4054 u76 76) u84 84),Z7655,(R u79 Z340 79)⟩,⟨(R u26 Z1292 26),(R (R Z5064 u38 38) u84 84),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2247,Z5935,Z2247,Z2247⟩,⟨(R u127 Z3163 127),(R Z6822 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4480 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1494 u94 94),(R (R (R Z5251 u42 42) u84 84) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6152,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7044 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4734 u76 76) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1800,(R Z5608 u38 38),Z1800,Z1800⟩,⟨(R u124 (R u116 Z2678 116) 124),Z6436,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3572,(R Z7186 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7236 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R Z4781 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1844 u52 52),Z5660,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2745 113),(R (R Z6508 u94 94) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3832,(R Z7436 u94 94),(R u1 Z201 1)⟩,⟨(R u86 Z1112 86),(R Z4981 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2039,(R Z5790 u38 38),Z2039,Z2039⟩,⟨Z2965,(R Z6714 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z393 88),Z4138,(R (R Z7698 u94 94) u104 104),(R u88 Z393 88)⟩,⟨Z1341,(R (R Z5141 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2327,Z6011,Z2327,Z2327⟩,⟨Z3214,Z6847,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z620 15),Z4568,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6196 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z7102,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R (R Z7258 u82 82) u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z792 79),(R Z4859 u38 38),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1894 u38 38),Z5713,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2796,Z6568,Z2796,Z2796⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3883,(R Z7584 u94 94),(R (R Z271 u22 22) u38 38)⟩,⟨Z1168,(R Z5011 u76 76),Z1168,Z1168⟩,⟨(R Z2108 u42 42),(R Z5811 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6751 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4222 u84 84),Z7743,(R u65 Z449 65)⟩,⟨Z1390,(R Z5164 u38 38),Z1390,Z1390⟩,⟨Z2364,(R Z6075 u104 104),Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R Z6905 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z676,(R Z4618 u38 38),Z676,Z676⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,(R Z6219 u82 82),Z2541,Z2541⟩,⟨Z3436,(R Z7122 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7320,(R u65 Z117 65)⟩,⟨Z922,Z4877,Z922,Z922⟩,⟨Z1956,(R (R Z5737 u42 42) u106 106),Z1956,Z1956⟩,⟨(R u127 Z2847 127),Z6616,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z4006,(R (R Z7636 u94 94) u104 104),Z300⟩,⟨Z1273,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1273,Z1273⟩,⟨Z2214,(R (R Z5842 u42 42) u106 106),Z2214,Z2214⟩,⟨Z3124,Z6778,Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4426,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1447,(R Z5212 u84 84),Z1447,Z1447⟩,⟨(R Z2397 u106 106),(R Z6126 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3260 127),(R Z6982 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z715,Z4678,Z715,Z715⟩,⟨(R Z1762 u106 106),(R (R Z5488 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2609 49),(R Z6322 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3505,Z7158,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z161,Z3764,(R Z7351 u94 94),Z161⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4909 u76 76),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1998,Z5763,Z1998,Z1998⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6660,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4072 u76 76),(R Z7668 u104 104),(R u79 Z346 79)⟩,⟨(R u26 Z1296 26),(R Z5070 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2263 u42 42) u60 60),Z5960,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3175,Z6827,Z3175,Z3175⟩⟩,⟨⟨(R Z562 u76 76),Z4498,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1499,(R (R Z5259 u38 38) u84 84),Z1499,Z1499⟩,⟨Z2471,Z6165,Z2471,Z2471⟩,⟨(R u127 Z3298 127),(R Z7049 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1813,Z5614,Z1813,Z1813⟩,⟨(R u124 (R u116 Z2690 116) 124),(R Z6452 u94 94),(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,⟨Z3589,(R (R Z7195 u82 82) u104 104),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7218 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4758,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1819,(R (R Z5633 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u49 Z2712 49),Z6480,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z174,Z3791,(R Z7378 u104 104),Z174⟩,⟨(R Z1045 u22 22),(R Z4917 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2019,(R (R Z5769 u42 42) u106 106),Z2019,Z2019⟩,⟨Z2935,Z6683,Z2935,Z2935⟩⟩,⟨⟨Z366,(R Z4092 u76 76),Z7678,Z366⟩,⟨(R u26 Z1301 26),Z5096,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2273,Z5984,Z2273,Z2273⟩,⟨Z3194,(R (R Z6832 u94 94) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z581,Z4522,Z581,Z581⟩,⟨(R u26 Z1507 26),(R Z5265 u84 84),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2492,(R Z6172 u82 82),Z2492,Z2492⟩,⟨Z3321,Z7063,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z761 15),(R (R Z4831 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1853,(R (R Z5689 u42 42) u106 106),Z1853,Z1853⟩,⟨(R Z2774 u38 38),(R Z6520 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,Z7467,(R u65 Z225 65)⟩,⟨Z1142,(R Z4992 u76 76),Z1142,Z1142⟩,⟨Z2050,(R (R (R Z5796 u38 38) u42 42) u106 106),Z2050,Z2050⟩,⟨(R u124 Z3002 124),Z6727,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4156 u38 38),(R (R Z7713 u94 94) u104 104),(R u1 Z415 1)⟩,⟨Z1363,Z5149,Z1363,Z1363⟩,⟨Z2338,Z6026,Z2338,Z2338⟩,⟨(R Z3225 u94 94),(R Z6864 u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4592 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5285 u42 42) u84 84) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2529 113),(R Z6203 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,Z7110,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R (R Z7274 u82 82) u104 104),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4864,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1901,(R Z5721 u38 38),Z1901,Z1901⟩,⟨Z2806,Z6583,Z2806,Z2806⟩⟩,⟨⟨(R u86 Z281 86),(R Z3907 u84 84),Z7604,(R u86 Z281 86)⟩,⟨(R u88 Z1216 88),(R Z5017 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2128,(R (R Z5819 u42 42) u106 106),Z2128,Z2128⟩,⟨(R u124 (R u116 Z3105 116) 124),(R (R Z6757 u82 82) u104 104),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4238 u84 84),Z7768,(R u26 Z462 26)⟩,⟨(R u26 Z1396 26),(R (R Z5173 u42 42) u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2377,Z6099,Z2377,Z2377⟩,⟨(R u127 Z3249 127),Z6920,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z692,Z4638,Z692,Z692⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R Z6231 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z7130 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,Z7331,(R u65 Z129 65)⟩,⟨Z941,(R (R Z4883 u42 42) u106 106),Z941,Z941⟩,⟨Z1967,Z5747,Z1967,Z1967⟩,⟨Z2859,(R Z6632 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4022 u42 42) u106 106),(R Z7642 u94 94),(R u15 Z314 15)⟩,⟨(R Z1283 u90 90),(R Z5046 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2235,(R (R Z5849 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u63 Z3137 63),(R Z6807 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4454,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1467,(R Z5218 u84 84),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7018 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4698,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1787,(R (R Z5591 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6404,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3524,Z7172,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7226 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4767,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1825,Z5639,Z1825,Z1825⟩,⟨(R u113 Z2731 113),Z6492,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3817,Z7388,(R Z190 u84 84)⟩,⟨(R u86 Z1052 86),(R (R Z4927 u76 76) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2027 u104 104),Z5775,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),Z6695,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4102 u76 76),Z7684,(R Z377 u24 24)⟩,⟨(R u26 Z1305 26),Z5128,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5994,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3199,(R Z6837 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z587,Z4534,Z587,Z587⟩,⟨Z1516,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1516,Z1516⟩,⟨(R Z2504 u104 104),(R Z6186 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3327,(R Z7071 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R (R Z7246 u82 82) u94 94),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R Z4850 u38 38),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u116 Z1860 116),Z5704,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6532 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,Z7569,(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R (R Z5003 u38 38) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2054 u38 38),(R (R (R Z5801 u38 38) u42 42) u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z3037 63),(R Z6737 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z429,Z4174,(R Z7723 u94 94),Z429⟩,⟨Z1370,Z5153,Z1370,Z1370⟩,⟨Z2344,(R Z6034 u82 82),Z2344,Z2344⟩,⟨(R Z3229 u94 94),Z6876,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4600 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1649 88),(R (R (R Z5292 u42 42) u84 84) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2533 113),(R Z6210 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,Z7114,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3703,(R Z7286 u82 82),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4869 u38 38) u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,Z5728,Z1912,Z1912⟩,⟨(R u63 Z2824 63),Z6599,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z3976 u76 76),Z7623,(R u86 Z287 86)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R (R Z5022 u38 38) u42 42) u76 76) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2134 u106 106),Z5828,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 (R u116 Z3111 116) 124),Z6764,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u26 Z476 26),Z4332,Z7808,(R u26 Z476 26)⟩,⟨Z1402,Z5179,Z1402,Z1402⟩,⟨Z2384,(R Z6104 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3253 127),Z6970,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z697,(R (R Z4654 u42 42) u106 106),Z697,Z697⟩,⟨(R Z1736 u42 42),Z5469,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6246,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3465,Z7144,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z147,Z3756,Z7338,Z147⟩,⟨(R Z966 u84 84),(R (R Z4888 u42 42) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1972 u104 104),(R (R (R Z5754 u38 38) u42 42) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6640 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z331 79),Z4040,Z7650,(R u79 Z331 79)⟩,⟨(R u26 Z1289 26),(R Z5061 u84 84),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2240,Z5859,Z2240,Z2240⟩,⟨(R u127 Z3153 127),Z6819,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4470,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1490,(R Z5239 u84 84),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6148,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7041 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4718,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1797,Z5604,Z1797,Z1797⟩,⟨(R u113 Z2634 113),(R Z6423 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,(R Z7178 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R Z7231 u82 82) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),(R Z4776 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1833,Z5655,Z1833,Z1833⟩,⟨(R u113 Z2739 113),(R Z6500 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z194,Z3829,Z7426,Z194⟩,⟨Z1075,(R (R Z4931 u76 76) u84 84),Z1075,Z1075⟩,⟨Z2036,Z5785,Z2036,Z2036⟩,⟨(R u113 Z2956 113),Z6711,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4112 u76 76),(R Z7692 u94 94),(R u88 Z385 88)⟩,⟨(R u26 Z1309 26),Z5137,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2318,(R Z6002 u104 104),Z2318,Z2318⟩,⟨Z3208,(R Z6841 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z591,(R Z4554 u38 38),Z591,Z591⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5274 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z7097,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R Z7252 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4855,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,(R (R Z5710 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u86 Z2792 86),Z6556,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z258,Z3880,(R Z7578 u94 94),Z258⟩,⟨(R u88 Z1161 88),(R Z5007 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2104 u42 42),(R Z5807 u38 38),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6744,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4210 u84 84),(R Z7732 u94 94),(R u65 Z441 65)⟩,⟨Z1382,(R Z5159 u38 38),Z1382,Z1382⟩,⟨Z2351,Z6066,Z2351,Z2351⟩,⟨(R u63 Z3235 63),(R Z6890 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4608 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6215 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,(R Z7119 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3725,(R Z7296 u94 94),(R u1 Z104 1)⟩,⟨(R u26 Z879 26),(R Z4873 u38 38),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1922,(R (R Z5733 u42 42) u106 106),Z1922,Z1922⟩,⟨(R u127 Z2840 127),(R Z6604 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z3984 u84 84),(R Z7633 u94 94),(R u86 Z292 86)⟩,⟨(R u26 Z1236 26),(R (R (R Z5029 u42 42) u76 76) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2197,(R (R Z5838 u42 42) u106 106),Z2197,Z2197⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z6772 u104 104),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4356,(R Z7828 u104 104),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1411,Z5189,Z1411,Z1411⟩,⟨Z2394,Z6120,Z2394,Z2394⟩,⟨(R u127 Z3257 127),Z6977,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,(R (R Z4663 u42 42) u106 106),Z708,Z708⟩,⟨(R Z1759 u106 106),(R (R Z5481 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2594,Z6291,Z2594,Z2594⟩,⟨Z3495,(R Z7154 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3761,(R (R Z7346 u94 94) u104 104),Z158⟩,⟨Z973,Z4900,Z973,Z973⟩,⟨Z1977,(R Z5758 u38 38),Z1977,Z1977⟩,⟨(R u116 Z2886 116),(R Z6652 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4056 u76 76) u84 84),Z7659,(R u79 Z341 79)⟩,⟨(R u26 Z1293 26),(R Z5065 u84 84),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2249,Z5938,Z2249,Z2249⟩,⟨(R u127 Z3164 127),Z6823,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4482,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),(R Z5254 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,Z6156,Z2454,Z2454⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7045 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4740 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,Z5609,Z1808,Z1808⟩,⟨(R u124 (R u116 Z2681 116) 124),Z6446,(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,⟨Z3575,(R Z7187 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7237 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z757 79),(R Z4783 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1846,Z5671,Z1846,Z1846⟩,⟨Z2750,(R Z6512 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z211 1),Z3837,(R (R Z7437 u94 94) u104 104),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z4984 u42 42) u76 76) u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2040,(R Z5791 u38 38),Z2040,Z2040⟩,⟨(R u26 Z2972 26),Z6719,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u88 Z396 88),Z4142,(R Z7700 u94 94),(R u88 Z396 88)⟩,⟨Z1343,Z5143,Z1343,Z1343⟩,⟨Z2328,Z6014,Z2328,Z2328⟩,⟨Z3215,(R Z6849 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z621 15),Z4574,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5279 u38 38) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6198 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,Z7106,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R Z7260 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z793 79),Z4860,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1896 u38 38),Z5714,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2797 86),Z6570,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3885,(R Z7586 u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1181,(R (R Z5012 u38 38) u76 76),Z1181,Z1181⟩,⟨Z2109,(R Z5813 u38 38),Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z6752 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4224 u84 84),(R Z7749 u104 104),(R u65 Z450 65)⟩,⟨Z1392,Z5166,Z1392,Z1392⟩,⟨(R (R Z2369 u38 38) u42 42),Z6088,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3242 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z688,(R Z4620 u38 38),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6220 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,(R Z7123 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7321 u94 94),(R u65 Z118 65)⟩,⟨Z923,Z4878,Z923,Z923⟩,⟨Z1957,Z5739,Z1957,Z1957⟩,⟨(R u127 Z2849 127),Z6622,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4012,(R Z7637 u94 94),(R u15 Z302 15)⟩,⟨Z1274,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1274,Z1274⟩,⟨Z2217,(R (R Z5843 u42 42) u106 106),Z2217,Z2217⟩,⟨(R u63 Z3125 63),Z6781,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,Z4432,Z512,Z512⟩,⟨Z1452,(R (R Z5213 u38 38) u84 84),Z1452,Z1452⟩,⟨Z2398,(R Z6127 u94 94),Z2398,Z2398⟩,⟨(R u127 Z3261 127),(R (R Z6985 u94 94) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4680,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1763 u106 106),(R (R Z5489 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2610 49),Z6336,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3508,Z7162,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z162,Z3765,(R Z7352 u94 94),Z162⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4910 u76 76),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2001,Z5764,Z2001,Z2001⟩,⟨Z2912,Z6667,Z2912,Z2912⟩⟩,⟨⟨Z349,(R Z4074 u76 76),(R Z7669 u104 104),Z349⟩,⟨(R u26 Z1297 26),(R Z5072 u84 84),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2264 u42 42),(R Z5962 u82 82),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3177,Z6828,Z3177,Z3177⟩⟩,⟨⟨Z569,Z4502,Z569,Z569⟩,⟨(R u26 Z1501 26),(R Z5260 u84 84),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2475,Z6166,Z2475,Z2475⟩,⟨(R u127 Z3300 127),(R Z7051 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4747 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1814,(R (R (R Z5618 u38 38) u42 42) u106 106),Z1814,Z1814⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6458,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3591,(R Z7197 u82 82),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R (R Z7220 u82 82) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R (R Z4761 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1820,(R (R Z5634 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u49 Z2717 49),Z6486,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z180,Z3810,(R Z7379 u104 104),Z180⟩,⟨(R Z1046 u22 22),(R Z4918 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2022,(R (R Z5770 u42 42) u106 106),Z2022,Z2022⟩,⟨(R u113 Z2940 113),Z6686,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z368,(R (R (R Z4096 u42 42) u76 76) u106 106),Z7680,Z368⟩,⟨(R u26 Z1302 26),Z5116,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u124 Z2274 124),(R Z5986 u94 94),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3195,(R Z6833 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z583,(R (R Z4526 u42 42) u106 106),Z583,Z583⟩,⟨Z1510,(R Z5267 u84 84),Z1510,Z1510⟩,⟨(R Z2501 u104 104),(R Z6174 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3324,Z7064,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R (R Z7242 u82 82) u94 94),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z4838,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u116 Z1854 116),(R (R Z5690 u42 42) u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6526 u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,Z7479,(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),(R (R (R Z4995 u42 42) u76 76) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2051 u38 38),(R (R (R Z5797 u38 38) u42 42) u106 106),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6731 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4158,(R (R Z7714 u94 94) u104 104),(R u1 Z420 1)⟩,⟨Z1364,(R (R Z5150 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2339,Z6027,Z2339,Z2339⟩,⟨(R Z3226 u94 94),(R Z6867 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4594 u38 38) u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,(R Z5288 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R Z6204 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R Z7111 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,(R (R Z7276 u82 82) u104 104),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4865,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1905,(R Z5722 u38 38),Z1905,Z1905⟩,⟨(R u63 Z2808 63),Z6587,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u86 Z283 86),Z3927,Z7611,(R u86 Z283 86)⟩,⟨(R u88 Z1218 88),(R Z5018 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2130 u106 106),(R (R Z5820 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z6759 u82 82),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4242 u84 84),(R Z7777 u104 104),(R u26 Z465 26)⟩,⟨(R u26 Z1397 26),(R (R Z5174 u42 42) u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2378,Z6100,Z2378,Z2378⟩,⟨(R u127 Z3250 127),(R Z6921 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,Z4640,Z694,Z694⟩,⟨(R (R Z1733 u38 38) u42 42),Z5461,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2551 49),(R Z6232 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z7132,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3743,(R Z7332 u94 94),(R u65 Z130 65)⟩,⟨Z943,(R (R Z4884 u42 42) u106 106),Z943,Z943⟩,⟨Z1968,Z5749,Z1968,Z1968⟩,⟨Z2862,(R Z6635 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4024 u42 42) u106 106),Z7643,(R u15 Z317 15)⟩,⟨(R Z1285 u90 90),(R Z5051 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2236,(R (R Z5851 u42 42) u106 106),Z2236,Z2236⟩,⟨(R u63 Z3140 63),Z6808,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4458,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,(R Z5236 u84 84),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6142 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7021 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4706,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1788,Z5598,Z1788,Z1788⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6406 u94 94),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3536,(R Z7175 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R Z7227 u82 82) u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),(R Z4773 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1827,Z5647,Z1827,Z1827⟩,⟨(R u113 Z2732 113),(R Z6494 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3823,(R Z7412 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1053 86),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2028 u104 104),Z5778,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),Z6696,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4106 u76 76),Z7687,(R Z378 u24 24)⟩,⟨(R u26 Z1306 26),(R (R Z5131 u42 42) u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2295,Z5995,Z2295,Z2295⟩,⟨Z3200,(R Z6838 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z588,Z4538,Z588,Z588⟩,⟨(R u26 Z1519 26),(R Z5271 u84 84),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2505 u104 104),(R Z6188 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3351,Z7081,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R (R Z7247 u82 82) u94 94),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z4851,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u116 Z1864 116),Z5706,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2787,Z6535,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R Z7571 u104 104),(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),(R Z5004 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,(R Z5802 u38 38),Z2083,Z2083⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6738,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4178,(R Z7725 u94 94),(R u65 Z434 65)⟩,⟨Z1371,Z5154,Z1371,Z1371⟩,⟨Z2345,(R Z6035 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3232 63),Z6877,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4602 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1650 88),(R (R (R Z5293 u42 42) u84 84) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2534 113),(R Z6211 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3405,Z7116,Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z88,Z3706,(R Z7289 u82 82),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4870 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1918,Z5729,Z1918,Z1918⟩,⟨(R u63 Z2826 63),Z6600,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z288,Z3978,Z7626,Z288⟩,⟨(R u88 Z1228 88),(R (R Z5023 u38 38) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2135,Z5832,Z2135,Z2135⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6767,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4336 u38 38),(R Z7823 u104 104),(R Z481 u42 42)⟩,⟨(R u26 Z1405 26),Z5180,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2388,Z6106,Z2388,Z2388⟩,⟨(R u127 Z3254 127),(R Z6971 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z702,(R (R Z4658 u42 42) u106 106),Z702,Z702⟩,⟨(R (R Z1737 u38 38) u42 42),Z5472,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2572 113),(R Z6252 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,Z7147,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z149,Z3758,Z7341,Z149⟩,⟨(R Z967 u84 84),Z4890,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1973 u104 104),(R Z5755 u38 38),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2883 u24 24),(R Z6646 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z4046,Z7651,(R u79 Z334 79)⟩,⟨(R u26 Z1290 26),(R Z5062 u84 84),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2241,Z5870,Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z6820,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4474,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6150,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4726,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1798,Z5605,Z1798,Z1798⟩,⟨(R u113 Z2635 113),(R Z6424 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R Z7181 u82 82) u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7233 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1836,(R (R Z5656 u42 42) u106 106),Z1836,Z1836⟩,⟨(R u113 Z2743 113),(R (R Z6506 u94 94) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3830,Z7429,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4933 u76 76) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2037,Z5787,Z2037,Z2037⟩,⟨(R u113 Z2958 113),Z6712,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z390,(R Z4118 u76 76),(R Z7693 u94 94),Z390⟩,⟨(R u26 Z1311 26),Z5138,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2319,(R Z6003 u104 104),Z2319,Z2319⟩,⟨Z3209,Z6843,Z3209,Z3209⟩⟩,⟨⟨Z618,Z4560,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5276 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),(R Z6194 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z7098,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R Z7255 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),Z4856,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),Z5711,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2794 86),Z6566,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z269 u38 38),Z3881,(R (R Z7581 u94 94) u104 104),(R Z269 u38 38)⟩,⟨(R u88 Z1162 88),(R Z5008 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2105 u42 42),(R Z5808 u38 38),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3056 127),Z6747,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4216 u84 84),(R Z7734 u104 104),(R u65 Z446 65)⟩,⟨Z1388,(R Z5160 u38 38),Z1388,Z1388⟩,⟨Z2352,Z6070,Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R Z6894 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,(R Z4610 u38 38),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5299 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6216 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3433,(R Z7120 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,Z7299,(R u65 Z115 65)⟩,⟨(R Z887 u22 22),(R Z4875 u38 38),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1923,(R (R Z5734 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2841 127),Z6611,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z293 86),Z3998,(R Z7634 u94 94),(R u86 Z293 86)⟩,⟨(R u26 Z1241 26),(R Z5032 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2198,(R (R Z5839 u42 42) u106 106),Z2198,Z2198⟩,⟨(R u124 (R u116 Z3117 116) 124),Z6774,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4360,(R Z7829 u104 104),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u124 Z1427 124),Z5191,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2395 u106 106),Z6122,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3258 127),Z6978,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z710,(R (R Z4664 u42 42) u106 106),Z710,Z710⟩,⟨(R Z1760 u106 106),Z5484,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2607 49),Z6292,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3496,(R Z7156 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z159,Z3762,(R Z7348 u94 94),Z159⟩,⟨Z978,Z4902,Z978,Z978⟩,⟨Z1978,(R (R Z5761 u42 42) u106 106),Z1978,Z1978⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6655,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4064 u76 76),(R Z7660 u104 104),(R u79 Z343 79)⟩,⟨(R u26 Z1294 26),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2251,Z5958,Z2251,Z2251⟩,⟨(R u127 Z3165 127),Z6824,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4486 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1496 u94 94),(R Z5257 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2465,Z6162,Z2465,Z2465⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7046 u82 82) u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4741 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,(R (R Z5610 u42 42) u106 106),Z1809,Z1809⟩,⟨(R u124 (R u116 Z2684 116) 124),Z6448,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3577,(R (R Z7191 u82 82) u94 94),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z7238 u82 82) u94 94),(R u65 Z27 65)⟩,⟨Z758,Z4803,Z758,Z758⟩,⟨(R u116 Z1847 116),(R (R (R Z5673 u38 38) u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2753,(R Z6514 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3847,(R Z7442 u94 94),(R u1 Z213 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4987 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2047,(R Z5792 u38 38),Z2047,Z2047⟩,⟨(R u26 Z2983 26),(R Z6720 u94 94),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z401 u104 104),Z4146,(R Z7704 u94 94),(R Z401 u104 104)⟩,⟨Z1355,Z5144,Z1355,Z1355⟩,⟨Z2329,Z6016,Z2329,Z2329⟩,⟨Z3217,Z6851,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z622 15),Z4576,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5281 u38 38) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6199 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z7107 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R Z7264 u82 82),(R u1 Z45 1)⟩,⟨(R u79 Z794 79),(R (R Z4861 u42 42) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1897,Z5716,Z1897,Z1897⟩,⟨(R u86 Z2798 86),Z6571,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3886,(R Z7587 u94 94),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5013 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2121,(R Z5815 u38 38),Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4228 u42 42) u84 84) u106 106),(R Z7752 u104 104),(R u65 Z452 65)⟩,⟨Z1393,Z5168,Z1393,Z1393⟩,⟨(R (R Z2370 u38 38) u42 42),Z6094,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3244 63),(R Z6907 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z689,Z4634,Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5436 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6226 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R Z7124 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7322,(R u65 Z126 65)⟩,⟨Z924,Z4879,Z924,Z924⟩,⟨Z1958,Z5740,Z1958,Z1958⟩,⟨(R u127 Z2850 127),Z6623,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4014 u38 38),(R Z7638 u94 94),(R u15 Z305 15)⟩,⟨Z1277,(R (R (R Z5038 u42 42) u76 76) u106 106),Z1277,Z1277⟩,⟨Z2224,(R (R Z5844 u42 42) u106 106),Z2224,Z2224⟩,⟨(R u63 Z3126 63),(R Z6782 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4434 u38 38),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1455,(R Z5214 u84 84),Z1455,Z1455⟩,⟨(R Z2399 u106 106),(R Z6128 u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3263 127),(R Z6991 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4684,Z719,Z719⟩,⟨Z1765,(R (R Z5490 u42 42) u106 106),Z1765,Z1765⟩,⟨(R Z2619 u52 52),Z6343,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3510,Z7163,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z163,Z3769,Z7357,Z163⟩,⟨Z1023,(R Z4911 u76 76),Z1023,Z1023⟩,⟨Z2002,Z5765,Z2002,Z2002⟩,⟨(R u49 Z2920 49),Z6671,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,(R Z4078 u76 76),(R Z7671 u104 104),Z353⟩,⟨(R u26 Z1298 26),Z5091,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2265 u42 42) u60 60),(R Z5963 u82 82),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨Z3182,(R Z6829 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z574,Z4510,Z574,Z574⟩,⟨Z1503,(R (R (R Z5261 u42 42) u84 84) u106 106),Z1503,Z1503⟩,⟨Z2477,Z6167,Z2477,Z2477⟩,⟨Z3317,(R Z7052 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),(R Z4751 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1815,(R Z5621 u38 38),Z1815,Z1815⟩,⟨Z2700,Z6462,Z2700,Z2700⟩,⟨Z3593,(R Z7215 u82 82),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33496 ok33496)
