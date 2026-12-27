import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s28576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 8265042144118633463824) (lf 12282290311) (lf 12282290311)) (node (lf 12249124504285601103884) (lf 9150566962934502342742) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200723052) (lf 129755928952906) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731907717) (lf 1080971123154092056) (lf 9731907717) (lf 9731907717)) (node (lf 100617462112403) (lf 8043708241229526974488) (lf 100617462112403) (lf 100617462112403)) (node (lf 7986667543) (lf 97865930522636) (lf 7986667543) (lf 7986667543)) (lf 1153058410315284712)) (node (node (lf 720655664502898824) (lf 1008913531129298998) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35738222026781) (lf 1117012562409111580) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 129753513033766) (lf 942183) (lf 942183)) (lf 3227907)) (node (node (lf 6107144219) (lf 113260637421646) (lf 6107144219) (lf 6107144219)) (node (lf 118210990497927) (lf 7379562422871689527354) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712016103) (lf 129754989428796) (lf 16712016103) (lf 16712016103)) (lf 3178821))) (node (node (node (lf 1597579) (lf 10939293724) (lf 1597579) (lf 1597579)) (node (lf 129205167022219) (lf 900803493189877784) (lf 129205167022219) (lf 129205167022219)) (node (lf 1062970472097415308) (lf 76974940848136) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7718199347)) (node (node (lf 13624270987) (lf 113260637044764) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 1080947481775046680) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510157849) (lf 7305793435686459179020) (lf 6510157849) (lf 6510157849)) (lf 16846119099)) (node (node (lf 1220629) (lf 107214866972730) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 9150485876150976970798) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 134151828045866) (lf 1990819) (lf 1990819)) (lf 3326229)) (node (node (lf 85837127537679366701088780) (lf 1080987068958376032) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259986953) (lf 900825486912454720) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 129756465823826) (lf 7181262891) (lf 7181262891)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 918841536031588368) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 783709906368053272) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668972421186) (lf 103363220307976) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 13724918087124272316468)) (node (node (lf 918813498284261508) (lf 878307492130979886) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633159703) (lf 900819985864507420) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126020867820241098) (lf 127552744914956) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1007727)) (node (node (lf 810731505810817156) (lf 105564056027200) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140750441906336) (lf 8855301945472603127860) (lf 140750441906336) (lf 140750441906336)) (node (lf 15906676933) (lf 134151828045866) (lf 15906676933) (lf 15906676933)) (lf 3326245)) (node (node (lf 1269903) (lf 7600743184681767469072) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 918844283468480584) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389533805) (lf 7748542341442337062972) (lf 8389533805) (lf 8389533805)) (lf 3375457))) (node (node (node (lf 11208417415) (lf 878297595049787416) (lf 11208417415) (lf 11208417415)) (node (lf 1974447) (lf 864774699660869656) (lf 1974447) (lf 1974447)) (node (lf 16443482309) (lf 129751499767816) (lf 16443482309) (lf 16443482309)) (lf 113038991888536552793096246)) (node (node (lf 13892706443) (lf 963877534721294388) (lf 13892706443) (lf 13892706443)) (node (lf 11585104750433446215706) (lf 981894675969933340) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12839492372788972978204) (lf 7305757411287486660628) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 8658034785)) (node (node (lf 7896026202252887867526) (lf 927853684363739212) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13758963909) (lf 9150512901047276126260) (lf 13758963909) (lf 13758963909)) (node (lf 16040911015) (lf 7305793456577180106802) (lf 16040911015) (lf 16040911015)) (lf 3506487)) (node (node (lf 15100813465) (lf 7084360451406527102992) (lf 15100813465) (lf 15100813465)) (node (lf 8634004080183119200394) (lf 1008916276016054344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960495) (lf 8707773037675025088580) (lf 7449960495) (lf 7449960495)) (lf 3441009)))) (node (node (node (node (lf 9518817189505810874372) (lf 3375485) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1368201) (lf 7896125277042280857616) (lf 1368201) (lf 1368201)) (node (lf 130306960629963) (lf 9150666042126304673878) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194349) (lf 9003074068540780544074) (lf 16175194349) (lf 16175194349))) (node (node (lf 110511187435657) (lf 107212585271320) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816619585683) (lf 8265105198911463276568) (lf 102816619585683) (lf 102816619585683)) (node (lf 135254360342726) (lf 1146892) (lf 135254360342726) (lf 135254360342726)) (lf 140754200477928)) (node (node (lf 5570256915) (lf 100066497888310) (lf 5570256915) (lf 5570256915)) (node (lf 68723570860085) (lf 123153624596508) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 8707709970787567370278) (lf 1925349) (lf 1925349)) (lf 3326211)) (node (node (lf 12550627475) (lf 1080981571400237142) (lf 12550627475) (lf 12550627475)) (node (lf 127008023044231) (lf 8855337977568157040698) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712016101) (lf 120959433146436) (lf 16712016101) (lf 16712016101)) (lf 3342661))) (node (node (node (lf 1089541) (lf 89619861569552) (lf 1089541) (lf 1089541)) (node (lf 1053944578863022218) (lf 1008889885857382424) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1504262753983447054) (lf 8559919828922833928200) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 16443662547)) (node (node (lf 7453250302387237781643) (lf 123156241842204) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716799950764785684) (lf 918829986595848220) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 51133398278219) (lf 8117450174931155845132) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366109)) (node (node (lf 29139004497941) (lf 918841539252813888) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565801365684) (lf 9150593962542034059310) (lf 105565801365684) (lf 105565801365684)) (node (lf 7047258181) (lf 8117414162626811232298) (lf 7047258181) (lf 7047258181)) (lf 3473693)) (node (node (lf 85837127663781805736230924) (lf 123158389555296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7047028745) (lf 9150548936441364922432) (lf 7047028745) (lf 7047028745)) (node (lf 15906726059) (lf 134156257230956) (lf 15906726059) (lf 15906726059)) (lf 3490127))) (node (node (node (lf 13221666949) (lf 963877532305375248) (lf 13221666949) (lf 13221666949)) (node (lf 11142328842320922066958) (lf 7896017195049270280216) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16309215443) (lf 134149546344456) (lf 16309215443) (lf 16309215443)) (lf 136905641320629)) (node (node (lf 1171471) (lf 981880387217866798) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 918836583665713180) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020317460381850) (lf 8707854071681992327180) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105591)) (node (node (lf 3691175955) (lf 927851485340483656) (lf 3691175955) (lf 3691175955)) (node (lf 614467) (lf 7600959377255090946100) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 107764085456946) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 2214830105) (lf 8855121781696298680336) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 927851482723237960) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057823949) (lf 129754989428796) (lf 132507057823949) (lf 132507057823949)) (lf 3514795))) (node (node (node (lf 1122313) (lf 864780748853870616) (lf 1122313) (lf 1122313)) (node (lf 1581201) (lf 8043681219631762702360) (lf 1581201) (lf 1581201)) (node (lf 134155184259268) (lf 6936723446222775697420) (lf 134155184259268) (lf 134155184259268)) (lf 16712130743)) (node (node (lf 7600842263877932630150) (lf 1008913530995081268) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399583387) (lf 109959484866588) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305037) (lf 115458653700116) (lf 15101305037) (lf 15101305037)) (lf 8657838145)) (node (node (lf 10330320810210796666888) (lf 1008918479804039244) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 13490495621) (lf 8265123228703135580212) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266164902) (lf 7453376416366379712562) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440955)) (node (node (lf 1008911880453030032) (lf 8043591143241168617488) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 51132458688581) (lf 8265105227498765598796) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 134153572876356) (lf 16175194319) (lf 16175194319)) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 15570616456) (lf 8265105194513416765456) (lf 15570616456) (lf 15570616456)) (node (lf 121509793800333) (lf 1008926171620704346) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248952553) (lf 129757136912476) (lf 17248952553) (lf 17248952553))) (node (node (lf 1138699) (lf 100066497314844) (lf 1138699) (lf 1138699)) (node (lf 8929061901273753084066) (lf 8265123213309972791320) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108003719927611542) (lf 129751768203276) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389615723)) (node (node (lf 12013707411) (lf 918841538850160698) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 7379508373079091216430) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 6936777505910978658346) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 14698373275) (lf 1008926174237950042) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 8265123232001670463546) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 1622086) (lf 16175145161) (lf 16175145161)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 878300893047848976) (lf 4630585349) (lf 4630585349)) (node (lf 892971) (lf 6641611576436974796824) (lf 892971) (lf 892971)) (node (lf 130855776895174) (lf 81372987424776) (lf 130855776895174) (lf 130855776895174)) (lf 16846315731)) (node (node (lf 1946296333) (lf 136350381572124) (lf 1946296333) (lf 1946296333)) (node (lf 134702859460757) (lf 900818886352863260) (lf 134702859460757) (lf 134702859460757)) (node (lf 12765696388745191309338) (lf 7748524300655548481548) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 114852675792889672658419772)) (node (node (lf 10182836931262867980292) (lf 981890282822516800) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1581121) (lf 7527109350565335220276) (lf 1581121) (lf 1581121)) (node (lf 893029) (lf 7748515309948968140842) (lf 893029) (lf 893029)) (lf 3408159)) (node (node (lf 221207) (lf 131954482577520) (lf 221207) (lf 221207)) (node (lf 128106595131529) (lf 1008911877969543232) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 8117450201319434911804) (lf 16846250155) (lf 16846250155)) (lf 3293523))) (node (node (node (lf 2617434119) (lf 1008913528579162128) (lf 2617434119) (lf 2617434119)) (node (lf 11745419407) (lf 7896026202248525037592) (lf 11745419407) (lf 11745419407)) (node (lf 16309182611) (lf 8707709954294892953608) (lf 16309182611) (lf 16309182611)) (lf 16712114357)) (node (node (lf 5301739535) (lf 1116999921649516590) (lf 5301739535) (lf 5301739535)) (node (lf 100617260679318) (lf 900825483422728220) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332555816989) (lf 7305712375291212873748) (lf 53332555816989) (lf 53332555816989)) (lf 2023663)) (node (node (lf 10268893319) (lf 981894683016511560) (lf 10268893319) (lf 10268893319)) (node (lf 1663171) (lf 8855337974269622157364) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 115460666966066) (lf 7986798663) (lf 7986798663)) (lf 3522863)) (node (node (lf 2214797329) (lf 864770297587531792) (lf 2214797329) (lf 2214797329)) (node (lf 129207314784459) (lf 9150548940839411433544) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957302051020) (lf 9003002003250161090620) (lf 131957302051020) (lf 131957302051020)) (lf 3309923))) (node (node (node (lf 9740205138888510980100) (lf 918823944382414872) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131954281660560) (lf 900803496679899160) (lf 131954281660560) (lf 131954281660560)) (node (lf 1098999269451923604) (lf 7305676342096147333132) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16577781943)) (node (node (lf 1224996691971784716) (lf 107214464319540) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 846779546229620890) (lf 1008918473160097820) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 17181712604) (lf 93469628776486) (lf 17181712604) (lf 17181712604)) (lf 17248952545)) (node (node (lf 720660063086346376) (lf 112161125793868) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630279) (lf 9150593965840568942644) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 120958225186866) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 160535408967684) (lf 810727106085814288) (lf 160535408967684) (lf 160535408967684)) (node (lf 51132458688525) (lf 9150566957436944203852) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 9003056050843736145988) (lf 16040911023) (lf 16040911023)) (lf 3228021)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 32438747488267) (lf 1116971880747565072) (lf 32438747488267) (lf 32438747488267)) (node (lf 990904631520952460) (lf 1080987064193646688) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679251) (lf 9003074085033454960744) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403029131) (lf 107215269134364) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 8855446045267516456984) (lf 1482805) (lf 1482805)) (node (lf 8120885321) (lf 103363488743436) (lf 8120885321) (lf 8120885321)) (lf 16846315739)) (node (node (lf 12013756563) (lf 1008908582051905594) (lf 12013756563) (lf 12013756563)) (node (lf 8389140541) (lf 810743598760230958) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 1392682) (lf 1990891) (lf 1990891)) (lf 3490065)) (node (node (lf 51129237020685) (lf 1117012567442522202) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259987013) (lf 7896107289032050409536) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 1802332) (lf 7449976939) (lf 7449976939)) (lf 3244363))) (node (node (node (lf 172037) (lf 878307490117713936) (lf 172037) (lf 172037)) (node (lf 892989) (lf 7895990173451506008088) (lf 892989) (lf 892989)) (node (lf 1071970524325265550) (lf 7305676339897124077576) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2007157)) (node (node (lf 112709673787531) (lf 878300895061114926) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675319574676) (lf 1008905279020367900) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003542139083) (lf 7748542315054057996300) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792886373586534460)) (node (node (lf 99516071190661) (lf 1008913531800387648) (lf 99516071190661) (lf 99516071190661)) (node (lf 1441222253865304096) (lf 7600923348458071916596) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 15906709733) (lf 8707755008982864412714) (lf 15906709733) (lf 15906709733)) (lf 3178789)) (node (node (lf 1319067) (lf 6641512492847125954576) (lf 1319067) (lf 1319067)) (node (lf 1044945627757707400) (lf 8043699260418551283784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 7453376421863937851452) (lf 68727060930667) (lf 68727060930667)) (lf 3539291))) (node (node (node (lf 10134560903) (lf 89619862355984) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 7896071238244798824472) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832787605) (lf 108860778528776) (lf 14832787605) (lf 14832787605)) (lf 8121147507)) (node (node (lf 9731956871) (lf 900818886352986164) (lf 9731956871) (lf 9731956871)) (node (lf 1107986125593821334) (lf 105561438289948) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057741) (lf 107762072190996) (lf 68725987057741) (lf 68725987057741)) (lf 8658067569)) (node (node (lf 14429642899) (lf 1117002669690388552) (lf 14429642899) (lf 14429642899)) (node (lf 11953832472922519257092) (lf 8855355988668131672116) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577798375) (lf 134152364916786) (lf 16577798375) (lf 16577798375)) (lf 3424565)) (node (node (lf 6509830161) (lf 1116971880478375952) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 9150566955237920948296) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211051) (lf 8707755023276515573828) (lf 7584211051) (lf 7584211051)) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 963877532842246168) (lf 84122371432583) (lf 84122371432583)) (node (lf 32439150206995) (lf 8265060162915189489688) (lf 32439150206995) (lf 32439150206995)) (node (lf 7986667603) (lf 9002776796880513089548) (lf 7986667603) (lf 7986667603)) (lf 8121131113)) (node (node (lf 88520417976457) (lf 918841538581725238) (lf 88520417976457) (lf 88520417976457)) (node (lf 1126002723126591642) (lf 1008923970718318620) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17181712544) (lf 103365233573926) (lf 17181712544) (lf 17181712544)) (lf 3162371)) (node (node (lf 87971199090824) (lf 1008919577168183374) (lf 87971199090824) (lf 87971199090824)) (node (lf 118211393167559) (lf 1116991671956865076) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044872) (lf 1540156) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3473729)) (node (node (lf 1324114369164140550) (lf 9150449830861283524624) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 59928551661581) (lf 1008918475039309900) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 120959567364166) (lf 62129856946281) (lf 62129856946281)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 15503646887) (lf 8855337954478412857360) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849541) (lf 8855446079352376918102) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200723048) (lf 134153975529546) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268778629) (lf 1116982327987077144) (lf 10268778629) (lf 10268778629)) (node (lf 133602945179827) (lf 8855364980474223640600) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116164807) (lf 103363488743436) (lf 135804116164807) (lf 135804116164807)) (lf 1153058410315284712)) (node (node (lf 3422724115) (lf 1080963977066709046) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311931) (lf 119855089664028) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 7231970444888118886438) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 6107127827) (lf 981902379597906006) (lf 6107127827) (lf 6107127827)) (node (lf 127008023109831) (lf 9150449853951027707962) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 134153036005436) (lf 15638257865) (lf 15638257865)) (lf 3195205))) (node (node (node (lf 1335443) (lf 131952334995523) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 918817891967795224) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 7231754255613330292744) (lf 1695823) (lf 1695823)) (lf 111830139851395719213236274)) (node (node (lf 11476885643) (lf 117660831105052) (lf 11476885643) (lf 11476885643)) (node (lf 4094074901) (lf 1116976278794076184) (lf 4094074901) (lf 4094074901)) (node (lf 8120967193) (lf 7453367388276404027404) (lf 8120967193) (lf 8120967193)) (lf 1130536563082215610)) (node (node (lf 15944596496403) (lf 900825489529700416) (lf 15944596496403) (lf 15944596496403)) (node (lf 8389107741) (lf 900815591307804718) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 7231970447087142141994) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424537)) (node (node (lf 85837127663781805736280084) (lf 1117015863829921888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047028805) (lf 9150503900445091135552) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 129757136912476) (lf 16040960235) (lf 16040960235)) (lf 3359055))) (node (node (node (lf 13221568645) (lf 927831143100301328) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 7084360455804573614104) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512451469747699730) (lf 107761266884616) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 13724936101522781798452)) (node (node (lf 112159850864778) (lf 900827139535339566) (lf 112159850864778) (lf 112159850864778)) (node (lf 1396180759362289702) (lf 918834384642424860) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 990912328639266970) (lf 129751768203276) (lf 990912328639266970) (lf 990912328639266970)) (lf 974959)) (node (node (lf 1237015) (lf 107215269625920) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 9150449850652492824628) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 8707809052178392956970) (lf 16443547845) (lf 16443547845)) (lf 3162407)) (node (node (lf 1237135) (lf 7895891089861657165840) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 8265069196502723313736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 9002920938456868274236) (lf 7584194637) (lf 7584194637)) (lf 3408225))) (node (node (node (lf 13355901063) (lf 878300893584719896) (lf 13355901063) (lf 13355901063)) (node (lf 12953444497) (lf 7527172385566955733016) (lf 12953444497) (lf 12953444497)) (node (lf 14832672917) (lf 8707908112678497615880) (lf 14832672917) (lf 14832672917)) (lf 16712130803)) (node (node (lf 11745222791) (lf 981883685752750132) (lf 11745222791) (lf 11745222791)) (node (lf 103916399648939) (lf 1008916274136809500) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305051) (lf 103364025614356) (lf 15101305051) (lf 15101305051)) (lf 8658034753)) (node (node (lf 1253401) (lf 927853686511222860) (lf 1253401) (lf 1253401)) (node (lf 125907840344261) (lf 927840487606960180) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 7453367409167124955186) (lf 16577781959) (lf 16577781959)) (lf 3522871)) (node (node (lf 12953329809) (lf 7379508356586416799760) (lf 12953329809) (lf 12953329809)) (node (lf 8634058123378647646346) (lf 9150666034429723279432) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449731119) (lf 120959433146436) (lf 7449731119) (lf 7449731119)) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 1908903) (lf 8265060158517142978576) (lf 1908903) (lf 1908903)) (node (lf 121509793849485) (lf 1117010363654537302) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194345) (lf 120960372670546) (lf 16175194345) (lf 16175194345))) (node (node (lf 13490069641) (lf 95668450738204) (lf 13490069641) (lf 13490069641)) (node (lf 133603213631667) (lf 8855401009271242670104) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211594469526) (lf 115458116829196) (lf 118211594469526) (lf 118211594469526)) (lf 140754200461544)) (node (node (lf 5570453523) (lf 107214598537270) (lf 5570453523) (lf 5570453523)) (node (lf 4094124061) (lf 1117024657037197340) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 120957419880486) (lf 1990885) (lf 1990885)) (lf 3178761)) (node (node (lf 14698111123) (lf 1117010366271782998) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 9150485882748046737466) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638241481) (lf 127556503011396) (lf 15638241481) (lf 15638241481)) (lf 3162439))) (node (node (node (lf 872488965) (lf 107212047613968) (lf 872488965) (lf 872488965)) (node (lf 8633913991695749628042) (lf 1080947480969052184) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717255) (lf 8707493781512778776584) (lf 131405532717255) (lf 131405532717255)) (lf 16443662515)) (node (node (lf 1155085) (lf 123158389325852) (lf 1155085) (lf 1155085)) (node (lf 103915996995733) (lf 1116988373152940060) (lf 103915996995733) (lf 103915996995733)) (node (lf 67626206978123) (lf 8560172032700990390284) (lf 67626206978123) (lf 67626206978123)) (lf 68727329366077)) (node (node (lf 29139004465157) (lf 927847087293972544) (lf 29139004465157) (lf 29139004465157)) (node (lf 12886450362) (lf 1116988373421981742) (lf 12886450362) (lf 12886450362)) (node (lf 860261) (lf 8707709972986590625834) (lf 860261) (lf 860261)) (lf 3490077)) (node (node (lf 270363) (lf 1117024659922944112) (lf 270363) (lf 270363)) (node (lf 128106595147973) (lf 8265123235300205346880) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 7305793462074738245692) (lf 16040943819) (lf 16040943819)) (lf 3539279))) (node (node (node (lf 882786900221427845) (lf 981874338628845584) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11745452199) (lf 8264952076524132401176) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 7231970428395444469768) (lf 14430134419) (lf 14430134419)) (lf 16443662517)) (node (node (lf 1140973579) (lf 1008901984982138926) (lf 1140973579) (lf 1140973579)) (node (lf 135801968418983) (lf 1008908577555300380) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 9003074034455920082956) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 3691175943) (lf 927851487487967304) (lf 3691175943) (lf 3691175943)) (node (lf 680003) (lf 7896107282434980642868) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 108863597101106) (lf 7986815079) (lf 7986815079)) (lf 3408175)) (node (node (lf 2214830097) (lf 9150269686876188377104) (lf 2214830097) (lf 2214830097)) (node (lf 120410416455883) (lf 8043744296414825070664) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080994218402152652) (lf 134153036005436) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539297))) (node (node (node (lf 13745036271623) (lf 878307490654584856) (lf 13745036271623) (lf 13745036271623)) (node (lf 1974465) (lf 8265042148516679974936) (lf 1974465) (lf 1974465)) (node (lf 120960373522580) (lf 91268860657676) (lf 120960373522580) (lf 120960373522580)) (lf 16577880279)) (node (node (lf 1187857) (lf 1080962877555081268) (lf 1187857) (lf 1187857)) (node (lf 138001394393259) (lf 927853678659469340) (lf 138001394393259) (lf 138001394393259)) (node (lf 123160135155916) (lf 120956211920916) (lf 123160135155916) (lf 123160135155916)) (lf 17249018097)) (node (node (lf 84122774184073) (lf 1080976071694614604) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369609413) (lf 9150566944242804670516) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 7748524321546269409330) (lf 1908841) (lf 1908841)) (lf 3473723)) (node (node (lf 1368227) (lf 8264952072126085890064) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 8855401037858544992332) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 8707809066472044118084) (lf 16040943823) (lf 16040943823)) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 9150548910053085855760) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1080983765658763354) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011731837160) (lf 134155183489116) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5033271307) (lf 107214597963804) (lf 5033271307) (lf 5033271307)) (node (lf 8929043885775664726162) (lf 8855419023669752184856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510272585) (lf 134149814779916) (lf 6510272585) (lf 6510272585)) (lf 8389615707)) (node (node (lf 14161191059) (lf 927843788759089210) (lf 14161191059) (lf 14161191059)) (node (lf 35738221977629) (lf 7527082325669036064814) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990887) (lf 103365502009386) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 981886983751221386) (lf 1008926176385433690) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8486466157489704943750) (lf 1116994970491748410) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016073) (lf 1654858) (lf 16712016073) (lf 16712016073)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 878301992559493136) (lf 1409392645) (lf 1409392645)) (node (lf 4093992973) (lf 7379481339386699038744) (lf 4093992973) (lf 4093992973)) (node (lf 113813011087502) (lf 93467615510536) (lf 113813011087502) (lf 113813011087502)) (lf 16846315699)) (node (node (lf 42333143965709) (lf 136352529055772) (lf 42333143965709) (lf 42333143965709)) (node (lf 103366241173652) (lf 918833285130780700) (lf 103366241173652) (lf 103366241173652)) (node (lf 121510733439179) (lf 8560181039900245147660) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658288700)) (node (node (lf 99516071190675) (lf 981891934036115520) (lf 99516071190675) (lf 99516071190675)) (node (lf 175926223011872) (lf 837768495059386420) (lf 175926223011872) (lf 175926223011872)) (node (lf 7852564549) (lf 8560172049193664806954) (lf 7852564549) (lf 7852564549)) (lf 3473695)) (node (node (lf 221199) (lf 136350381604984) (lf 221199) (lf 221199)) (node (lf 127556839325892) (lf 1116998269026631744) (lf 127556839325892) (lf 127556839325892)) (node (lf 15772246187) (lf 8560172059089269456956) (lf 15772246187) (lf 15772246187)) (lf 3359067))) (node (node (node (lf 4764917767) (lf 1080953530431176720) (lf 4764917767) (lf 4764917767)) (node (lf 16040452263) (lf 9150404799263056248856) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 7305793433487435923464) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16443547829)) (node (node (lf 5301723147) (lf 95668451377198) (lf 5301723147) (lf 5301723147)) (node (lf 135252212596902) (lf 918839882200645660) (lf 135252212596902) (lf 135252212596902)) (node (lf 68725718605901) (lf 97866467393556) (lf 68725718605901) (lf 68725718605901)) (lf 140754267586798)) (node (node (lf 12282175639) (lf 1008916278633300040) (lf 12282175639) (lf 12282175639)) (node (lf 1728707) (lf 900818889842688052) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 120958225186866) (lf 7986798631) (lf 7986798631)) (lf 3162419)) (node (node (lf 4362346521) (lf 900799095143366672) (lf 4362346521) (lf 4362346521)) (node (lf 120410282221707) (lf 963880279742267464) (lf 120410282221707) (lf 120410282221707)) (node (lf 130307833233612) (lf 8707908141265799938108) (lf 130307833233612) (lf 130307833233612)) (lf 3178857))) (node (node (node (lf 9740205143286557491204) (lf 918841536568459288) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466419) (lf 7600977376260437671960) (lf 1466419) (lf 1466419)) (node (lf 134155184144532) (lf 93467883945996) (lf 134155184144532) (lf 134155184144532)) (lf 16577650871)) (node (node (lf 1224996691971784712) (lf 837769597188259894) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1126003273486450858) (lf 1080976068271767580) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101296800) (lf 6936741474914936373286) (lf 15101296800) (lf 15101296800)) (lf 17248952513)) (node (node (lf 87971199107220) (lf 112163273277516) (lf 87971199107220) (lf 87971199107220)) (node (lf 47834058006599) (lf 1008905280899776564) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044900) (lf 134152364916786) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375425)) (node (node (lf 1368103) (lf 7379562399781945344016) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 981896877275037772) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 9003074065242245660740) (lf 16040714415) (lf 16040714415)) (lf 3277173)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 783709901133414424) (lf 102816082649227) (lf 102816082649227)) (node (lf 1062962225558880396) (lf 1117015861212676192) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7852679219)) (node (node (lf 11476770955) (lf 109964249595932) (lf 11476770955) (lf 11476770955)) (node (lf 4094074931) (lf 9150593950447406153752) (lf 4094074931) (lf 4094074931)) (node (lf 5839069209) (lf 7748479264659274694668) (lf 5839069209) (lf 5839069209)) (lf 16846315707)) (node (node (lf 14161240211) (lf 1008913531397734458) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 7600959373956556062766) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 115460130095146) (lf 1925315) (lf 1925315)) (lf 3522833)) (node (node (lf 51131384569877) (lf 119857707188314) (lf 51131384569877) (lf 51131384569877)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 1900648) (lf 7315742795) (lf 7315742795)) (lf 3293515))) (node (node (node (lf 4630683653) (lf 900809545336029200) (lf 4630683653) (lf 4630683653)) (node (lf 892941) (lf 8264925054926368129048) (lf 892941) (lf 892941)) (node (lf 1728595) (lf 93467615510536) (lf 1728595) (lf 1728595)) (lf 68727597867061)) (node (node (lf 112709673787525) (lf 878301994572759086) (lf 112709673787525) (lf 112709673787525)) (node (lf 134153036538004) (lf 1080962874132037660) (lf 134153036538004) (lf 134153036538004)) (node (lf 121510733373595) (lf 8117477196528920117260) (lf 121510733373595) (lf 121510733373595)) (lf 1056891)) (node (node (lf 10268876933) (lf 1080969474624847936) (lf 10268876933) (lf 10268876933)) (node (lf 175930450911264) (lf 7896071253637961613364) (lf 175930450911264) (lf 175930450911264)) (node (lf 16443580645) (lf 120957688315946) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 1319063) (lf 7084234350616960499728) (lf 1319063) (lf 1319063)) (node (lf 127556839325832) (lf 8265060189303468556360) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584194667) (lf 108864268189756) (lf 7584194667) (lf 7584194667)) (lf 3178845))) (node (node (node (lf 13355786375) (lf 107212048400400) (lf 13355786375) (lf 13355786375)) (node (lf 1071952929991475342) (lf 8265006119719660945432) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443400389) (lf 8707754990291166740488) (lf 16443400389) (lf 16443400389)) (lf 8121147479)) (node (node (lf 11745239183) (lf 900827139937992756) (lf 11745239183) (lf 11745239183)) (node (lf 1531963) (lf 918844280247222300) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 1212436) (lf 53332555702301) (lf 53332555702301)) (lf 8658067553)) (node (node (lf 12282159239) (lf 1117002671837872200) (lf 12282159239) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 9150503893848021368884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 103366038880306) (lf 15638257863) (lf 15638257863)) (lf 3359031)) (node (node (lf 6510092321) (lf 79173158928400) (lf 6510092321) (lf 6510092321)) (node (lf 129206509461643) (lf 981894678251782216) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211047) (lf 111063828348996) (lf 7584211047) (lf 7584211047)) (lf 3285391))) (node (node (node (lf 9731907719) (lf 981891931351760920) (lf 9731907719) (lf 9731907719)) (node (lf 11289920813158069854226) (lf 8855355973274968883224) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 5839151127) (lf 97865930522636) (lf 5839151127) (lf 5839151127)) (lf 13872528070710259515496)) (node (node (lf 9731940489) (lf 963870386754863158) (lf 9731940489) (lf 9731940489)) (node (lf 1548349) (lf 1117010363385823260) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 107763280150566) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 1269787) (lf 1008919579315667022) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 8265042165009354391606) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860028488) (lf 115461338054716) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3506497)) (node (node (lf 12282355879) (lf 864770301614358544) (lf 12282355879) (lf 12282355879)) (node (lf 59929625468941) (lf 9150666036628746534988) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242088) (lf 127556637229126) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277175))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 15503515783) (lf 9150485859658302554128) (lf 15503515783) (lf 15503515783)) (node (lf 130305886871749) (lf 9150593984532266614870) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657395039200706664) (lf 8707809069770579001418) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13490004101) (lf 1116999920173121560) (lf 13490004101) (lf 13490004101)) (node (lf 102816485367955) (lf 9150512885654113337368) (lf 102816485367955) (lf 102816485367955)) (node (lf 118211661586583) (lf 107761535320076) (lf 118211661586583) (lf 118211661586583)) (lf 140754200477940)) (node (node (lf 5570207763) (lf 1080971125167358006) (lf 5570207763) (lf 5570207763)) (node (lf 4094124085) (lf 1080987063388209180) (lf 4094124085) (lf 4094124085)) (node (lf 13060808272824844976194) (lf 103365233573926) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3293443)) (node (node (lf 3959644171) (lf 1008923975214694486) (lf 3959644171) (lf 3959644171)) (node (lf 118211393151111) (lf 864793391358541882) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175145189) (lf 1605700) (lf 16175145189) (lf 16175145189)) (lf 3260741))) (node (node (node (lf 1597587) (lf 734170311808974864) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422562) (lf 963853888912588824) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 43435743043599) (lf 7305541231908302716936) (lf 43435743043599) (lf 43435743043599)) (lf 16577896691)) (node (node (lf 13624369291) (lf 119857706909724) (lf 13624369291) (lf 13624369291)) (node (lf 7852236853) (lf 810743593928343580) (lf 7852236853) (lf 7852236853)) (node (lf 8120770585) (lf 107761535320076) (lf 8120770585) (lf 8120770585)) (lf 68727732084829)) (node (node (lf 29139004465171) (lf 900827140743299136) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115557187765) (lf 8265105211006091182126) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315726437) (lf 7453331375972059414570) (lf 7315726437) (lf 7315726437)) (lf 3375389)) (node (node (lf 85837127663781805736280076) (lf 1117015865977405536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4899512329) (lf 918839885421969472) (lf 4899512329) (lf 4899512329)) (node (lf 16846266603) (lf 134155183489116) (lf 16846266603) (lf 16846266603)) (lf 3408207))) (node (node (node (lf 10000375941) (lf 927848735286345744) (lf 10000375941) (lf 10000375941)) (node (lf 1360147563759878158) (lf 7379508360984463310872) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 12470512453668770955282) (lf 1114120) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 13724936103172250566708)) (node (node (lf 112159649513604) (lf 918841538044854318) (lf 112159649513604) (lf 112159649513604)) (node (lf 1396180759362289686) (lf 864793387331960860) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1126020867820241050) (lf 134149814779916) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1720445434587955310)) (node (node (lf 3691192343) (lf 918844286085726280) (lf 3691192343) (lf 3691192343)) (node (lf 565315) (lf 864790092823658548) (lf 565315) (lf 565315)) (node (lf 1099008067021611204) (lf 8707854088174666743850) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3309863)) (node (node (lf 87971266216078) (lf 8043465042451602014224) (lf 87971266216078) (lf 87971266216078)) (node (lf 99740291179273090748661770) (lf 8855365006862502707272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501005) (lf 115461338054716) (lf 8389501005) (lf 8389501005)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 819744752580083736) (lf 13356032135) (lf 13356032135)) (node (lf 16174817455) (lf 7600959361861928157208) (lf 16174817455) (lf 16174817455)) (node (lf 16443482261) (lf 81373255860236) (lf 16443482261) (lf 16443482261)) (lf 16712130791)) (node (node (lf 13892706439) (lf 981891933230809140) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648923) (lf 1080973869248479260) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890977997) (lf 7748479269057321205780) (lf 123709890977997) (lf 123709890977997)) (lf 8657969249)) (node (node (lf 13745439023113) (lf 963882483530252364) (lf 13745439023113) (lf 13745439023113)) (node (lf 112713432342661) (lf 8265105214304626065460) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 107764085456946) (lf 16577781927) (lf 16577781927)) (lf 3359035)) (node (node (lf 15100813457) (lf 7527082309176361648144) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 1080973870054113352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 127556503011396) (lf 16175194347) (lf 16175194347)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 15637733513) (lf 9150503874056812068880) (lf 15637733513) (lf 15637733513)) (node (lf 130305886871693) (lf 8855446081551400173658) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177961) (lf 134154512400466) (lf 16175177961) (lf 16175177961))) (node (node (lf 13490135177) (lf 98966985670684) (lf 13490135177) (lf 13490135177)) (node (lf 133603213598867) (lf 9150548914451132366872) (lf 133603213598867) (lf 133603213598867)) (node (lf 135254360342678) (lf 120955675049996) (lf 135254360342678) (lf 135254360342678)) (lf 2056315)) (node (node (lf 10134659219) (lf 864793393975787578) (lf 10134659219) (lf 10134659219)) (node (lf 8389107771) (lf 131949717749788) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 129753513033766) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 12550627467) (lf 1117010368419266646) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 900822188377571386) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 129755526299716) (lf 136905372803273) (lf 136905372803273)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 783715955024183312) (lf 1409359877) (lf 1409359877)) (node (lf 499755) (lf 1116976278524887064) (lf 499755) (lf 499755)) (node (lf 113813078204559) (lf 81372987424776) (lf 113813078204559) (lf 113813078204559)) (lf 16577880275)) (node (node (lf 15944059559947) (lf 131952334995484) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702859460787) (lf 837768490630152220) (lf 134702859460787) (lf 134702859460787)) (node (lf 51133398212635) (lf 8707745985290935238668) (lf 51133398212635) (lf 51133398212635)) (lf 68727329235005)) (node (node (lf 10182728842672787832836) (lf 927848738507571264) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685099188) (lf 8264961099116549947444) (lf 12685099188) (lf 12685099188)) (node (lf 7852630117) (lf 7305793452179133595690) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 270359) (lf 1117024662070427760) (lf 270359) (lf 270359)) (node (lf 110514274869385) (lf 8855446067257749012544) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 107764756545596) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 2617319431) (lf 981891930814890000) (lf 2617319431) (lf 2617319431)) (node (lf 11745452175) (lf 8855247886883911794712) (lf 11745452175) (lf 11745452175)) (node (lf 16309248211) (lf 103363220307976) (lf 16309248211) (lf 16309248211)) (lf 16712114405)) (node (node (lf 1140973575) (lf 1008913530592428078) (lf 1140973575) (lf 1140973575)) (node (lf 135801968418967) (lf 1116994970222805020) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555817037) (lf 93468420816916) (lf 53332555817037) (lf 53332555817037)) (lf 2056439)) (node (node (lf 5838921751) (lf 963880282359513160) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 8043681235024925491252) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 111062620389426) (lf 7047274567) (lf 7047274567)) (lf 3457327)) (node (node (lf 4362346525) (lf 684626316519211024) (lf 4362346525) (lf 4362346525)) (node (lf 129206509478091) (lf 8265105225299742343240) (lf 129206509478091) (lf 129206509478091)) (node (lf 131957302051044) (lf 9002956967253887303740) (lf 131957302051044) (lf 131957302051044)) (lf 3162467))) (node (node (node (lf 40133852274697) (lf 900809545872900120) (lf 40133852274697) (lf 40133852274697)) (node (lf 1974417) (lf 8855337958876459368472) (lf 1974417) (lf 1974417)) (node (lf 134155184259220) (lf 6936741460621285212172) (lf 134155184259220) (lf 134155184259220)) (lf 16577880247)) (node (node (lf 10035172900632860393480) (lf 98966986260532) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001394393243) (lf 963882476215304220) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 127553281785876) (lf 1843297) (lf 1843297)) (lf 17249018081)) (node (node (lf 88520954912905) (lf 1080976073842098252) (lf 88520954912905) (lf 88520954912905)) (node (lf 13758931077) (lf 981883683135504436) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642343) (lf 9002902918560800620594) (lf 66528037642343) (lf 66528037642343)) (lf 3506491)) (node (node (lf 1400995) (lf 8855247882485865283600) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 9150548943038434689100) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 8707854102468317904964) (lf 16040943791) (lf 16040943791)) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 9150593946049359642640) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629901) (lf 1117012562677792858) (lf 130306960629901) (lf 130306960629901)) (node (lf 1990771) (lf 129757942218856) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 102265520603164) (lf 5033517067) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 9150566928849641881624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120967255) (lf 7305757406889440149516) (lf 8120967255) (lf 8120967255)) (lf 8389615675)) (node (node (lf 12013723795) (lf 963877535123947578) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311925) (lf 8264952088618760306734) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892547) (lf 107763548586026) (lf 1892547) (lf 1892547)) (lf 3408145)) (node (node (lf 51129237069837) (lf 1080983768276009050) (lf 51129237069837) (lf 51129237069837)) (node (lf 1646665) (lf 7527172407557188288576) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 129755928952906) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162443))) (node (node (node (lf 106501) (lf 837759150552727568) (lf 106501) (lf 106501)) (node (lf 7315218445) (lf 7527055291976643887128) (lf 7315218445) (lf 7315218445)) (node (lf 130855776895118) (lf 6936741458422261956616) (lf 130855776895118) (lf 130855776895118)) (lf 16309182643)) (node (node (lf 5167521805) (lf 10939760668) (lf 5167521805) (lf 5167521805)) (node (lf 134153036538034) (lf 927840484519739420) (lf 134153036538034) (lf 134153036538034)) (node (lf 138003542139091) (lf 8707754992490189996044) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672121417788)) (node (node (lf 10268876947) (lf 1008911880586788928) (lf 10268876947) (lf 10268876947)) (node (lf 175930450911292) (lf 7379562419573154644020) (lf 175930450911292) (lf 175930450911292)) (node (lf 958565) (lf 8707746001783609655338) (lf 958565) (lf 958565)) (lf 3490079)) (node (node (lf 188431) (lf 136352529088632) (lf 188431) (lf 188431)) (node (lf 110514207752328) (lf 7600977402648716738632) (lf 110514207752328) (lf 110514207752328)) (node (lf 9224444023324234301610) (lf 8707746011679214305340) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 1116982327450206224) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 7379562404179991855128) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832787653) (lf 107761266884616) (lf 14832787653) (lf 14832787653)) (lf 1117027414004498612)) (node (node (lf 5301723143) (lf 837768497676632116) (lf 5301723143) (lf 5301723143)) (node (lf 135252212596886) (lf 1008911876090232860) (lf 135252212596886) (lf 135252212596886)) (node (lf 51133398229021) (lf 7748434233061047418900) (lf 51133398229021) (lf 51133398229021)) (lf 2105473)) (node (node (lf 14429659287) (lf 1008916280780783688) (lf 14429659287) (lf 14429659287)) (node (lf 1613893) (lf 8043699249423435006004) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 127555295051826) (lf 6912794663) (lf 6912794663)) (lf 3309875)) (node (node (lf 6509830169) (lf 918813493921284112) (lf 6509830169) (lf 6509830169)) (node (lf 129206375243915) (lf 8265123239698251857992) (lf 129206375243915) (lf 129206375243915)) (node (lf 131957302001868) (lf 7453376426261984362564) (lf 131957302001868) (lf 131957302001868)) (lf 3211625))) (node (node (node (lf 9740205143287027277830) (lf 927848735823216664) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 32439284441139) (lf 7896125281440327368728) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 7748398199865981878284) (lf 1761367) (lf 1761367)) (lf 9150697582724241866934)) (node (node (lf 1224996691971768328) (lf 864791194952532022) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1126003273486450842) (lf 1117004865827602460) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589652128) (lf 8707628905994274553894) (lf 140752589652128) (lf 140752589652128)) (lf 17248821441)) (node (node (lf 84122707067016) (lf 963883583041880142) (lf 84122707067016) (lf 84122707067016)) (node (lf 98531217785703672605851654) (lf 9150666023434607001652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 107764756545596) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408193)) (node (node (lf 30239724199943) (lf 7527136352371890192400) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625468997) (lf 8855446073854818779212) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855513644349823500462) (lf 8707773038774536716358) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 810731499300290584) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472097464460) (lf 1117024657305698416) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7986896979)) (node (node (lf 13624254603) (lf 112161125400604) (lf 13624254603) (lf 13624254603)) (node (lf 3557187605) (lf 1008889887736987672) (lf 3557187605) (lf 3557187605)) (node (lf 8120885273) (lf 8707709956493916209164) (lf 8120885273) (lf 8120885273)) (lf 16846250203)) (node (node (lf 14161436819) (lf 1080966176089964602) (lf 14161436819) (lf 14161436819)) (node (lf 4094074909) (lf 8265042160611307880494) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 127554758180906) (lf 1925283) (lf 1925283)) (lf 3178773)) (node (node (lf 51131384569869) (lf 119859854671962) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028807) (lf 8855337980866691924032) (lf 7047028807) (lf 7047028807)) (node (lf 7449960523) (lf 1933420) (lf 7449960523) (lf 7449960523)) (lf 3342667))) (node (node (node (lf 565253) (lf 900827137522073616) (lf 565253) (lf 565253)) (node (lf 1351139265865924620) (lf 8855220865286147522584) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 63227757748243) (lf 8560054936911655288840) (lf 63227757748243) (lf 63227757748243)) (lf 13724936103172250681444)) (node (node (lf 79174300680324) (lf 837765199141748782) (lf 79174300680324) (lf 79174300680324)) (node (lf 30239992635415) (lf 1116991671687872540) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 8707773006888699510796) (lf 138003407855819) (lf 138003407855819)) (lf 1056879)) (node (node (lf 12147957909) (lf 1080971125838446656) (lf 12147957909) (lf 12147957909)) (node (lf 12953559201) (lf 8043645206227906461748) (lf 12953559201) (lf 12953559201)) (node (lf 15638241477) (lf 127554758180906) (lf 15638241477) (lf 15638241477)) (lf 3260709)) (node (node (lf 1319055) (lf 7379382255796850196496) (lf 1319055) (lf 1319055)) (node (lf 127556839309448) (lf 8855355999663247949896) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584194661) (lf 7748524327043827548220) (lf 7584194661) (lf 7584194661)) (lf 3244381))) (node (node (node (lf 11208351879) (lf 89620398440472) (lf 11208351879) (lf 11208351879)) (node (lf 1581231) (lf 8855301930079440338968) (lf 1581231) (lf 1581231)) (node (lf 14161584277) (lf 120955406614536) (lf 14161584277) (lf 14161584277)) (lf 8121147447)) (node (node (lf 13892722831) (lf 918841538447507508) (lf 13892722831) (lf 13892722831)) (node (lf 11585104750433446281258) (lf 927851479636181020) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 68725987057693) (lf 127553281785876) (lf 68725987057693) (lf 68725987057693)) (lf 8658067521)) (node (node (lf 14429642887) (lf 109959484866627) (lf 14429642887) (lf 14429642887)) (node (lf 11953940559313576148996) (lf 918833288352202804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 8117414167024857743410) (lf 15638257831) (lf 15638257831)) (lf 3408183)) (node (node (lf 10805780625) (lf 6641611572038928285712) (lf 10805780625) (lf 10805780625)) (node (lf 8634058124478226456770) (lf 8855446071655795523656) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211023) (lf 7748542345840383574084) (lf 7584211023) (lf 7584211023)) (lf 3375473))) (node (node (node (lf 10268778631) (lf 1008895936929988632) (lf 10268778631) (lf 10268778631)) (node (lf 11289920815357093109778) (lf 9150503878454858579992) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 7986667591) (lf 6936777489418304241676) (lf 7986667591) (lf 7986667591)) (lf 136905775554793)) (node (node (lf 10805715085) (lf 963877534855512118) (lf 10805715085) (lf 10805715085)) (node (lf 35738222026805) (lf 1008926169741606940) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 1359910) (lf 876645) (lf 876645)) (lf 3195139)) (node (node (lf 1946378259) (lf 1080977171206242382) (lf 1946378259) (lf 1946378259)) (node (lf 113812943986823) (lf 900819989354315830) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175145191) (lf 120958896275516) (lf 16175145191) (lf 16175145191)) (lf 3522881)) (node (node (lf 11745419399) (lf 7527172381168909221904) (lf 11745419399) (lf 11745419399)) (node (lf 12249124496039062568972) (lf 1117004866096398412) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577380161132323242088) (lf 8707908146763358076998) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375481))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 900799098633388048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 1008923972597448790) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107241) (lf 8707854105766852788298) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268844169) (lf 89620399226904) (lf 10268844169) (lf 10268844169)) (node (lf 133603213615283) (lf 8043744270026546003992) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116066455) (lf 108861046964236) (lf 135804116066455) (lf 135804116066455)) (lf 136905708437736)) (node (node (lf 3422773267) (lf 1116999922186387510) (lf 3422773267) (lf 3422773267)) (node (lf 33539064504349) (lf 1117015860944044060) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 8117414160427787976742) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 6107389979) (lf 1008923977362178134) (lf 6107389979) (lf 6107389979)) (node (lf 127007486173319) (lf 8265042167208377647162) (lf 127007486173319) (lf 127007486173319)) (node (lf 136904835899593) (lf 115461874925636) (lf 136904835899593) (lf 136904835899593)) (lf 3293509))) (node (node (node (lf 7158066364012550996100) (lf 878285499884830736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 981868287690506264) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1504262753983479822) (lf 76974940848136) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16846332147)) (node (node (lf 13624500363) (lf 119859854393372) (lf 13624500363) (lf 13624500363)) (node (lf 7852171285) (lf 900815587817930780) (lf 7852171285) (lf 7852171285)) (node (lf 1794139) (lf 7748515293456293724172) (lf 1794139) (lf 1794139)) (lf 70926889558109)) (node (node (lf 15944596496389) (lf 918839888039215168) (lf 15944596496389) (lf 15944596496389)) (node (lf 105565801365684) (lf 9150548926545760272430) (lf 105565801365684) (lf 105565801365684)) (node (lf 7852597349) (lf 103365502009386) (lf 7852597349) (lf 7852597349)) (lf 3391773)) (node (node (lf 85837127663780156267462668) (lf 123156242071648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259970569) (lf 8265105220901695832128) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 129757942218856) (lf 15906726091) (lf 15906726091)) (lf 3457359))) (node (node (node (lf 13221601413) (lf 963859940119330832) (lf 13221601413) (lf 13221601413)) (node (lf 1360147563759845390) (lf 7600869289869380583448) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14698602707) (lf 129751499767816) (lf 14698602707) (lf 14698602707)) (lf 16712114419)) (node (node (lf 112159850864772) (lf 963877534318641198) (lf 112159850864772) (lf 112159850864772)) (node (lf 1396180759362191382) (lf 900822184887795740) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1126020867820175514) (lf 8707809035685718540300) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105595)) (node (node (lf 5838675991) (lf 918844288233209928) (lf 5838675991) (lf 5838675991)) (node (lf 581699) (lf 7527172400960118521908) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 103366038880306) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 1318945) (lf 8264825971336519286800) (lf 1318945) (lf 1318945)) (node (lf 99740291233316286277107722) (lf 9150512912042392404040) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507057873101) (lf 120958896275516) (lf 132507057873101) (lf 132507057873101)) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 878301993096364056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174669969) (lf 7896107267041817853976) (lf 16174669969) (lf 16174669969)) (node (lf 16443285653) (lf 81373255860236) (lf 16443285653) (lf 16443285653)) (lf 16712130775)) (node (node (lf 13892968591) (lf 1008905283517022260) (lf 13892968591) (lf 13892968591)) (node (lf 138001394393267) (lf 1117002666804314140) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853197) (lf 111060607123476) (lf 14832853197) (lf 14832853197)) (lf 8657969217)) (node (node (lf 1677893641) (lf 981896882039767116) (lf 1677893641) (lf 1677893641)) (node (lf 15369576645) (lf 963869284625989684) (lf 15369576645) (lf 15369576645)) (node (lf 15503777959) (lf 7748515314347014651954) (lf 15503777959) (lf 15503777959)) (lf 3391803)) (node (node (lf 15101075617) (lf 7896017190651223769104) (lf 15101075617) (lf 15101075617)) (node (lf 1679437) (lf 1117002667073142856) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 129755526299716) (lf 16175194343) (lf 16175194343)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 1908873) (lf 9150512881256066826256) (lf 1908873) (lf 1908873)) (node (lf 130306960629957) (lf 9150593986731289870426) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248952557) (lf 127558113624156) (lf 17248952557) (lf 17248952557))) (node (node (lf 7379382255801213173892) (lf 107214463729692) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6863008549520194945170) (lf 963853891463200792) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135254360244374) (lf 127552744914956) (lf 135254360244374) (lf 135254360244374)) (lf 8389615731)) (node (node (lf 10403094675) (lf 878307492936286266) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 136347764326428) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 97867943788586) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 14698111115) (lf 117660831416406) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 918836586887086138) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712081641) (lf 134153572876356) (lf 16712081641) (lf 16712081641)) (lf 3260743))) (node (node (node (lf 73733) (lf 810737552788455440) (lf 73733) (lf 73733)) (node (lf 352269) (lf 83571205439512) (lf 352269) (lf 352269)) (node (lf 131405532684431) (lf 7231790284410349322248) (lf 131405532684431) (lf 131405532684431)) (lf 16577880243)) (node (node (lf 15944059559941) (lf 131954482479132) (lf 15944059559941) (lf 15944059559941)) (node (lf 134702322573461) (lf 864790088797028380) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765696388745191374874) (lf 7453376395475658784780) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 68726792364093)) (node (node (lf 10182836929063844724740) (lf 963877535526600768) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12886450356) (lf 7379535397975390371892) (lf 12886450356) (lf 12886450356)) (node (lf 7315693637) (lf 107763548586026) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 270351) (lf 131952335093872) (lf 270351) (lf 270351)) (node (lf 128106595147913) (lf 9150593972437638709312) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250187) (lf 7748515319844572790844) (lf 16846250187) (lf 16846250187)) (lf 3277139))) (node (node (node (lf 4764803079) (lf 1008895936393117712) (lf 4764803079) (lf 4764803079)) (node (lf 16040452267) (lf 810731504132325400) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 8560136001704948105224) (lf 14698569875) (lf 14698569875)) (lf 136905641205941)) (node (node (lf 3154255887) (lf 1080959579020197934) (lf 3154255887) (lf 3154255887)) (node (lf 135801968320663) (lf 102262903357468) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 97866467393556) (lf 68725987057755) (lf 68725987057755)) (lf 2056431)) (node (node (lf 10268893331) (lf 963880284506996808) (lf 10268893331) (lf 10268893331)) (node (lf 1630403) (lf 8265042163909842763828) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1458226) (lf 7047274535) (lf 7047274535)) (lf 3506479)) (node (node (lf 6509830173) (lf 810727101253779472) (lf 6509830173) (lf 6509830173)) (node (lf 113813212455051) (lf 8855401035659521736776) (lf 113813212455051) (lf 113813212455051)) (node (lf 1080994218402152652) (lf 8560280145480326545468) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3195235))) (node (node (node (lf 9739988966106397196292) (lf 900827138058944536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16174817425) (lf 9150485864056349065240) (lf 16174817425) (lf 16174817425)) (node (lf 134154513055892) (lf 7231889365801174908940) (lf 134154513055892) (lf 134154513055892)) (lf 16577781975)) (node (node (lf 1224988445433233416) (lf 98964368547892) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 138001260109995) (lf 981896874993221660) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585337444088905760) (lf 134150351650836) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 17249018049)) (node (node (lf 720660063086346376) (lf 1117004870861127756) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8412634141899923931268) (lf 8855446060660679245876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 115460666966066) (lf 66528037642341) (lf 66528037642341)) (lf 3522875)) (node (node (lf 1466531) (lf 9150395787665754980368) (lf 1466531) (lf 1466531)) (node (lf 59929625469003) (lf 8265123241897275113548) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 8707908145663846449220) (lf 16040911055) (lf 16040911055)) (lf 3195253)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 7181033515) (lf 9150666003643397701648) (lf 7181033515) (lf 7181033515)) (node (lf 1062970472097464516) (lf 9150666047623862812768) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986913395) (lf 134156257230956) (lf 7986913395) (lf 7986913395))) (node (node (lf 9597722763) (lf 105564055535644) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 981868289972715544) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510272537) (lf 7453331359479384997900) (lf 6510272537) (lf 6510272537)) (lf 8255135803)) (node (node (lf 14161207443) (lf 981886984287633466) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 9150395804158429397038) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 108863060230186) (lf 1892515) (lf 1892515)) (lf 3457297)) (node (node (lf 33537050976269) (lf 1080983770423492698) (lf 33537050976269) (lf 33537050976269)) (node (lf 4899528773) (lf 7600959383852160712768) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 1720402) (lf 1925227) (lf 1925227)) (lf 3195211))) (node (node (node (lf 4630618117) (lf 864780748316999696) (lf 4630618117) (lf 4630618117)) (node (lf 499725) (lf 7600842268271616311320) (lf 499725) (lf 499725)) (node (lf 130855776862350) (lf 7231889363602151653384) (lf 130855776862350) (lf 130855776862350)) (lf 9224480056519836713138)) (node (node (lf 5167620109) (lf 13087244316) (lf 5167620109) (lf 5167620109)) (node (lf 134152566751380) (lf 981883680853491740) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733439131) (lf 111060070252556) (lf 121510733439131) (lf 121510733439131)) (lf 114852565098911132447113276)) (node (node (lf 12147925139) (lf 1008911876090257472) (lf 12147925139) (lf 12147925139)) (node (lf 1441222253865304096) (lf 7527136372163099492404) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 827461) (lf 8560181056392919564330) (lf 827461) (lf 827461)) (lf 3522847)) (node (node (lf 1288047087359016974) (lf 684626310076760080) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1044945627757707400) (lf 7896125307828606435400) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 9002893916859104002108) (lf 1941613) (lf 1941613)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 1116999919636250640) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 7527136356769936703512) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482323) (lf 8707745983091911983112) (lf 16443482323) (lf 16443482323)) (lf 2023543)) (node (node (lf 5301985295) (lf 878307492533633076) (lf 5301985295) (lf 5301985295)) (node (lf 135252212498582) (lf 1116998268757737500) (lf 135252212498582) (lf 135252212498582)) (node (lf 68725718605853) (lf 103364025614356) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 12282159251) (lf 1080973874818842696) (lf 12282159251) (lf 12282159251)) (node (lf 11953940561512800755778) (lf 8265060178308352278580) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040927463) (lf 129754318340146) (lf 16040927463) (lf 16040927463)) (lf 3375413)) (node (node (lf 4362346513) (lf 1008885487810871312) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 8855419050058031251528) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999)) (lf 3309929))) (node (node (node (lf 9740205143287027277828) (lf 963859940656201752) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 30240126951443) (lf 8043699234030272217112) (lf 30240126951443) (lf 30240126951443)) (node (lf 5839151175) (lf 8117333081340843999244) (lf 5839151175) (lf 5839151175)) (lf 2039929)) (node (node (lf 9731956877) (lf 878307492667850806) (lf 9731956877) (lf 9731956877)) (node (lf 1126003273486385306) (lf 112158508154908) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140752589652128) (lf 97867675353126) (lf 140752589652128) (lf 140752589652128)) (lf 1157561459784024256)) (node (node (lf 87971199107208) (lf 981897979403911246) (lf 87971199107208) (lf 87971199107208)) (node (lf 98531217821732469624815622) (lf 1080962874937835572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757368004680) (lf 111063291478076) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440961)) (node (node (lf 1324114368627269638) (lf 8265006115321614434320) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 51132458639373) (lf 9150593979034708475980) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 115462009143366) (lf 1974385) (lf 1974385)) (lf 3342709)))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 129204361715851) (lf 864774695634042904) (lf 129204361715851) (lf 129204361715851)) (node (lf 8707854107422429315212) (lf 6272523563778688778248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986896947)) (node (node (lf 11476787339) (lf 112163272884252) (lf 11476787339) (lf 11476787339)) (node (lf 7852171315) (lf 9150666008041444212760) (lf 7852171315) (lf 7852171315)) (node (lf 8120967241) (lf 9002857861673805905932) (lf 8120967241) (lf 8120967241)) (lf 16846250171)) (node (node (lf 7748434236364146507923) (lf 102265521143866) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 8855337970971087274030) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 129753781469226) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 85835946946058649289785356) (lf 1080987066810892384) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4899528713) (lf 9150485886046581620800) (lf 4899528713) (lf 4899528713)) (node (lf 8255266891) (lf 1998964) (lf 8255266891) (lf 8255266891)) (lf 3391821))) (node (node (node (lf 9463472261) (lf 918823943845543952) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 9150368770466037219352) (lf 1433647) (lf 1433647)) (node (lf 63228026183699) (lf 8707628889501600137224) (lf 63228026183699) (lf 63228026183699)) (lf 13724936103172250681396)) (node (node (lf 918813498284261508) (lf 864786796906020910) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633258023) (lf 98964368424988) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 120955675049996) (lf 120410684874907) (lf 120410684874907)) (lf 1007735)) (node (node (lf 12147925125) (lf 1116999922857476160) (lf 12147925125) (lf 12147925125)) (node (lf 17248559293) (lf 8265006135112823734324) (lf 17248559293) (lf 17248559293)) (node (lf 16443613413) (lf 129753781469226) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 1269911) (lf 7526956208386795044880) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 9002902924058358759484) (lf 68727060930637) (lf 68727060930637)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 107212584484888) (lf 13355835527) (lf 13355835527)) (node (lf 1433745) (lf 9150449835259330035736) (lf 1433745) (lf 1433745)) (node (lf 16443400341) (lf 127552476479496) (lf 16443400341) (lf 16443400341)) (lf 7986667575)) (node (node (lf 11745222795) (lf 927848737702264884) (lf 11745222795) (lf 11745222795)) (node (lf 11585104750433446281242) (lf 963880277192015900) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725718491165) (lf 129752305074196) (lf 68725718491165) (lf 68725718491165)) (lf 8658034801)) (node (node (lf 14429905047) (lf 109964250021960) (lf 14429905047) (lf 14429905047)) (node (lf 11953940561512599404548) (lf 8265069185507607035956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 8707709977384637136946) (lf 16040911047) (lf 16040911047)) (lf 3424567)) (node (node (lf 12953329817) (lf 7379481334988652527632) (lf 12953329817) (lf 12953329817)) (node (lf 8043708269824413548682) (lf 9150593976835685220424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 8117477227315245695044) (lf 7584210991) (lf 7584210991)) (lf 3408241))) (node (node (node (lf 13490004103) (lf 1008913529116033048) (lf 13490004103) (lf 13490004103)) (node (lf 102816619602099) (lf 918817895189413912) (lf 102816619602099) (lf 102816619602099)) (node (lf 5839052823) (lf 7305712370893166362636) (lf 5839052823) (lf 5839052823)) (lf 141303956283625)) (node (node (lf 10805715081) (lf 981884785264377910) (lf 10805715081) (lf 10805715081)) (node (lf 4362575931) (lf 1080983764853276700) (lf 4362575931) (lf 4362575931)) (node (lf 942181) (lf 120957419880486) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 3959660571) (lf 1117005970372755534) (lf 3959660571) (lf 3959660571)) (node (lf 127008023060679) (lf 7896125297933001785398) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 127555966140476) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)) (node (node (lf 15503581351) (lf 7896107262643771342864) (lf 15503581351) (lf 15503581351)) (node (lf 12249124504285601153036) (lf 8265123247394833252438) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662171752) (lf 120959835799626) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p28576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efe01f8e5687930d241e447b783ae38b21bbc34706ed0f161a483c486b70d141ad477f80760d62221c34b08850dd61a3837488830d2c220472f8efe1cba3bec77f0ef91dbe3bf876e8ec71dfc3b147518efe1d4238dc77f0e3506de3e481b68e571f2439547a18f921e823d4c7c90f511dc63e487b68e331f2438c40098ee200223a0c7710e811c463b887108e0b1efc38247b18f7e1ec23f1c7e50fc51e9e3f287a68e9b1f943a646239002188a3acc8010eb11f6e406880a8f6b20343da479f901a1e7a3b3c80d0ecd1d1e40687468f9b20643e6470990321c223d9c8190f651e8e40c87a28ecb20643b2475b90321d6a330c7db0cc11fae3ed87f28f7b1fe43de47998ff21e6239bc8050e6d1be640286f88f5b20143d646c5903e1b123e8c81b0d891f3e40e86c48f9b205c36246618ff61982311c7eb0c4514163e785048e6f1f3428247358fa214120dbc735036d1cce39981b68e5f1cdc0db47098e5e06da004c70900111c1638280088e031c0400446fd8dfa002237cc6f900111c9e0e784ef0f862034393817f0346202c34a86b30f8220643b282a105bd0f0e1a483c2878f0d241e3444586961112772c1ed1dc93b3e0f68ece9de707646f44e6f8dd239ba747c3511d1d3a5631a8e949c9b07bc7264e5d868e3972731c34d1cc539161a68e44844707b4111422783da089a112c1ed04490dbe1a6836e87cb0d441f243df86a20f7a1eec35107b9081e0f58206845307b41144e25813e3892147c1ef051d0a4e0f7829288a70d4c2294391869e0e4214bc1ef052d0a460f78290852b07bc14a422b83da08aa1c9c34f07250e3e1a7838e87170d3c1c5438d869e0e321f1c35107c53bc62f48e2a9dc70d3c7714ec583da3b12730c1ef1cc13bbe29d86548e4720043914eed8366067a398c731036d3bae28986548ebf20043af4ee980ba07123fac6410f0e1fd2773c4e916e13b96126809f044d15962b2855d0d053b8e032856707253b8607180df004d0d761a2835c9dbf19a476ec15305a93b6e0e6830102fe068a76cc1cf0f96068c396c77f0e5906860588e8303413b5e2f385e50a453b560a982d08fff20043ff4ed384960892768c353069a11ba767c3510b66148a766c0451c8513d60f084f49d970a5c013821b031a0bda764c5650ac21b4a3ebc7d70e1f1efc38747d583ba05da3a4c7d50e913b1e06782469d8b16cc05382289d871b5c31d86b29d7f17c42f685229d7b1bc427c4cbb9d7a13a475f8ca31976125424c8a6a9d8327f40588ada9d7b3b047618ebd094a2edc05a89fe9d87127424d8ae7016e2efa760cca31976126453180b513793afe65e8ebd09462f362528bcc9d7b2bec0588a12997b127424b849b17bd32ee51280b11385328e51680b1139531960b38c6487df328c1f78ca907d633221f7cca307de0fa465643ef87de328e65e8cbb07ea328a75dc6cd0d8e1a2275cc6d90d653ade0aa848c9bdb0fc41f68dec9d6b06e40df81708f0f1efc3c34eb3837206fc0bb4eb18c22182c3694eaf8a7e1952390c7710e413ab628885130d453aae284850b0d453aa606e84349d4f1bd40f383409d4b1bd427b4ea38bbe033c1224ea18c023a7e405880d0fbd3a7636d81db1d370c6419c4e998bbe17043004e978dba0cda6f4c6e509dd14be37a852e99b3059c66c4753900a1d4a299c5c10b862fe2297c1e709f105e60bc8de70a66385a0bcc52d0a5e37a20bac175037605e274ac11d08a53a4e34587829d2300c41ad4e8f813a0f7a746c7731d1720643a44e898f863a1e40687269d0b077c73fc15502ed031e3ea87a28187030c00680c69c0338046f38e7f1bb5380670083ed07d6330a700ce0107f232da741c1b301e13a060c084b09cff0fcc1f58ca49c73039c71c444d8d3211342624e7d98aa31841fc8c269cf739ec6f383f7198539ee1fa83fb194939e665f8e1107f2378a73bc5391ceb169c2e74e7383b639bc738c4ef0ef61f1e3e487c69cdf076c19d4e6d808a38f40134e6b82a6077c0bb4e698d2e061c16f4e678d3e17943694e658d421b4a731c04906dd398631a811d0525397e29581f09cbb155402a8376900f01c4386c73b0d17201c38646878d161b243434e5b8df61e021abc34506ad0d7e1a2835e9cb3077c0b94e5781f202f272ac1df064d394e339815f05a91e563ca88050f0139463ca88050e71393e0b6816b0389393631986a10529392e339815f09191c7e39e87db0e3d39260db87b5101a1cc2723c67d0cfe1b4a722c04706dd390e04d80bc87c30d442d980a707c1390634f82f29c7f050400e8e3d01fa02f271ec10f021a071271dc4870ce938e62f984349c4707bc1578e229c6f054c0b747918f7e1e423eac8190fb91e2e40287948df71bec3c547af8002153c0fb47978f1a1e5a3cdc15503891c0e38187ae8dff1bfc3ea45018aee140431e478d8dfe1e32383c7070f351d0e40287429c6b03d4719c7c50e2f1f9438b45d582b2057401345d18baa14242e84e3182b6055c0134e2f82a2053c0134e2d819e03ca715c3cb086938a60d9869505c21ad4040c7651032202203dc07b0102009a713c0b101d938960f582550445388e088862b0525388653e8bf7092e2fb270fc2a51b49327e63e829f193d356670f82a50536356270fcd47053e360a70ecd4f053635e270dc05d00c207121acc34506b1) (ReplayFast.packedGroup 6 0x406c5e884a314cd406e24a849714dd381e24f84931519377e1f787e51bbe0fe4703411b8946388208bc11b022e071280cc49514492c0e26c84db099a2c0a80bd01709b21374511501794fe136c5174b7f828a051c5bf501583a6404e18a8e96a0231b7434984d31f253f3e07285e91f9d403e0fd825a96eb089c2f58b749e3f076c3b98f1ea01b17cc07384369fb705347ed4f4b85fe08547a5500b8b2a0842804c2e106721d9c3ba5007813640162d48226a007076c78f500183ae3a8c3738e8b1fff1dcc19d4f898d2e3e227dfc1cb0db202cc7df4fa98f9a3ea2741c1cb0e321cac7414ffd81a2072c7fdcf9b1c6738cc0784fc18dca07647e04ff9826a04ec01347338e6603c27fbc03f01793fd6223848c9fdb3fb40c5828e9fdb39847f682909fe716c41144ff18d261ad27f7cfd103453fb631984c49fd7010404747a78f4e1f127f4c2d10cda0a52734c2751cd13f9e13a82de9fcb04441474fe382be123a7f0cecb0d6538a610a8e289da71b6c7694fdf86a60d442614f89842a3a8c7c482e09fbb18ac7574fdb8cbe0b127ecc3d3031e131a740ce8102ee05d409d8e2e9d0301f40418e2f1d013eee2ee87130e321e8c3f38fba9faf0f2c7eb4e278db2072c2e080b11c4d3f5e36386cb1fab131c0e084349fa73d3c0d24fd18e561db27c4c7670e953d460bf86951ea20692792c5c11e491c9e26e87269edf070426344278852109c2a68707078d05f62238e4a824b04940be4f598dfe1e0a773c0411cf2009a5bcc3171f912dd62d9843496e31dc40c08693036e11ec2574b5b83ce1bd47974b178b52097c1134abd82a605ca4f7cabd16f22c5c5ad8b7913de3dbc19185c51b922d0e13685d0962f2c5c55e89ef1ede0c8c6e384dd16e207947858ea50daa1bc45a18b750b823d647c44b17957a2c5c0e78ee6962f2af458b8f9b1dcd3c3e77b87fa962f27bc3e287cb0fc61df47cf8b4304c62c5c3fd8f0e9f9f0df421b4fcd997e08dc6e34fcb84260bda4f7c9ef16f12d860dc834093df27bc55e80b103963dbc5b08323168632640618fcb16ea1bcc1328b17019e03c438b87c51f362dc40f38f2e9f973dbc4f780b1064632645b08b431ed217045b88dc90dea079c20a84f69f930ce47e3c1a51f8b1cac3bd4b6b81a203c25b0c9ef03963e7c3bd872b0e320c6c7ce80f11d062c5c06884df09ae2d845ad8f3116d53f0e7bc835c9f8317740688e269f7f16fc7d04f9782fe3e5a7dec7490c013e5e1878f969f7710a41ce86028e671c5c39947a58f6a1e927d4c7dd0c011e563ca835c8f570dc421447518bbe033c3d587a30e361d443ee8fa89f73177c06787c10f8a3a2c38b87e31f533a8c7d480f09f6f1b7418c8f8e9f6b19ac3694fb387823ec62f184269f5f1a6c17a8fad8c5e1b4a7d5c5e304893ea611a86008e6b15dc37f873a8e0f1c1c39a4fa78d3e0bda7d2c447098a3e8e366848c9f43033c2ef8e269f3f0c6c74b4f9d819e03c27cdc4dd0db613ba7ccc17f1f2f1a541704f958dba3e4e19c86b51f231f6c3ba4f8f83ae02d47ad4f8d842a0b827c5c36107793e2612f8b169f0f132c2794f8583b639c27c1c4cb09e13e061df84269eff02c47bb4f578dce3d5a7bec1b31eb53dee0f88f798e821e227bbc0cf042a03c47518f759d161c4a7b9ce3105ad3dc606b84289edf2af45bc832f04d2097413589ef162e2dd47b6c1cb0162033c2ef86d91ed717047134f6989ba3c727b3c6a1099105f60be81a29e3b073c0588ef31e3a1f140d9871701e13d9622384c89e37177478d4f6381a210a41d086029ec30efc20e4f5f819e3d6a7aec045017d3d6e19c8f2101e10a3634d8189051a0be27acc5df1eaf3ca47aac7e90c013cce2df86d909be060434983c10d6a3ccc2584f539d0e1cc27a8c6b51e9f1cb440a4f4d847631ca7a5c1870d2e0b827a4cefd01e13d1e1b083b49e8b0a241684171837a070c0b84f4382a60b5a769ced309dd3a0e74181a49e833c8419c4f3f8ab610c279ec5dd084d3cee2b383909e7307040804f378302135c79ac69309613cce3b888129e3b073c78e4f31879638e2792c6d91e4a3bca784c6950ff6177c10a87dd1d161d9478482449c531a5435a8e2910123a2c1224f2f89d213da796c3cb1e57064435084c68c0b0de421b86d1091d17fe30286bd0bfd3ca60e68f269e4b1f0c3e287db0fc63c92793c6e706713c9635a86c10c013c8e0f284f89e431c643bd4f1f8dd20ce278ecef31d120692738c6e91ce20ce278dc0d1084d3c6606e8ef09e2f1f8c3014f1582fe0692789c09d01893c460d28e8909dd3c3e1378b749e1b17741b984288fd31df43f44f0b83ca13da784c1b305c13c1e2778f058f8e1f9a781c7a30e253c062f182469dff03cc6f6cded0c053bf638b87289df71c0c3c24ef98d2612ba77bce9f0d693bd60e181769da71ad4765c7db0f853a667798e3301e53a460f084f89d03009c09a81729cf7027c05384349c6b076405a8e3509dd39e602b805903891c1638287349caf38d47794e3f836e1f3a713c0f10c0237b638d87e8903f17a4309481d86f2123a40dc6931d01206606880f2902f047431a8294901b1acc29686b4901707bc7654805808a38fa0d0c1cb0341200602280bc8a03149c28047fb8db23a623fcce7b1cf11fce0e58e268fcb0fcc6f647c983d63b4a1a2c3451d21)) (q (ReplayFast.packedGroup 6 0x3ce41ad51418146089a13dc29f04f5406e267901a820700e4081508b8bbe422a810c6d9204140a60e790289e130c347844f5f83ae3d7a393c3090e4d449e2ab9126a23f076488f511189a2444289fc0fb1fed44f629f85cca1c700dc8714fb381ae3eca7b4c3231ed139c60ec8e7086af14dc1ab4c5582b6315289dc3171e5142c601e90b0a06b0c3c81a513989d213ca89bc1cd1f3d3e6e0e78f9aa26b078473f4ea583c63a92876c52921d944ce02384071e2544c625983e29ef700f47bd47538a521d4a7f1c6731fc544be2ab85590da50ec629e83b0a25b14f4722512b8cba0b123d3c4ef0f4e10a2894c0630719449e2d185390a45317e2af838e98b3017c0e24c5584020b5a629cc5318aa317c1d08de498ab316462a4c53a24e3164629512798be375a6b9d127053a0a9c6b9512799de0a7c6694c5f874e0e6c6fd4c5998be0e6462c48799f5a0a5243bc87710f2148a892c1cd03ae074c4db4be98cee38845f484a314e9448e13a82a89ec71774068877b0ef21c643d487e31ec603ca890c5eb0a453f5e27283cb1fae13dc0dc81bd098e1b3c21a511f819e38cc7794b79839e1ba45bc4e738dd239ca88ec5c10db2180288dc0d10bba10a288cc0a509760f8a88bc09b045144563288686a227177486c511183024432887c1cf034544360e781a4a21718a422951098c561952883c53f21cd441629f8eaf0a321732881c09b0496088a880c2e30659430e25490c3212d43fe00e800f017943f626b8af8a1f7026c07d8800a19b00e486650f988a611ba3c9c09b044d1c463888792a07f00bc026903ea19f43e48678a4aa1f312542518a48a0df1504023906ea1ef1f4c37d8e5c9caf076472b4c1385260be2586cc13161943d613685cca1e71cb436250f18c321902877c01d0281304e60984d1183109f608881408217042c13e50ed874e0d12875c5a9045110fe37c843f0e6d43a65fb84d115e9409e8138bde8e0f0d243839096a1cf16a42e6462189521882872c62b02220abc14a437580aa15541ba43c58e021e641e250918a0e4242871c3ed06bd42d685a8788a1c3029c2d983e4a1bf18ac14a40d5802a02f2069c0d301aa1be254bc2e3064d0a0e16a82d70506080c2914a27944e437c54884dd152d437e26884d715393eae06b8faaa1af435c27750dd8dce17740eb90db9e2e0cea86cc6e51de6435e7828602a1ab1b9c19a4f179e2e1de2869c1db0dd21a4c2678315202643467c886b2a19f12745b24e9586a63a52866c2a703e1432e02d838c9f931b6c35c4f7d89be02cc0e586d906363df47e4501d8d42064417b4f938dba1a4c7c94f3b80ca3cea513ca27203a28a27acc6eb0d113ce67ac8574942706e479c4a119422284a864c1e5205d07de02a81f6a12f024c1f89096a18f1d9c16f50c5845e30fa861c50308891ec62ad838e8eab1ec43aa50c18dd61a0485fc6d10c2542f62d485d2a177092c80250b98b660f8a85bc2e305290f16049859b07e60f1285ac721025d407e339901ea1670e2c1c9805b077942c601a802f18453bee77d835ea15f129458350ad8a6e1d4e01e81f084f714d430d81f104f61d4c39c50ab9f3e1c243b950a9839a3f22310c10b0c421112853c71f0f9d429629f840d2147169c2e950a18efa200a84fc6e306754276007801d017d41e683c87f6a137142c28c85d2a1330134039509789520f1a84ac54d0ae9424e0f88f7906b50d763c0835ca12314442e9507d844a41f4111508f8a0e14442e7508d82220a5a845d0550e923b1a844c04f00e5421e28c86549f8700f47e181f0845716cc053822a823738845f4811b14e9388623a8e21092a127453c50858776398a221c4430e071c0c3c747358a561cd472f50838a6a0a7c0f84a11893a128c5084a139426272c24b8a148e3f035c0db410382060a7438f50818ace0194103507f8b1a1a0283ec511002a081a83dc015017d3dee14c8f7b06bd41e63a081f0a0ef3f140d145a180b60e4204ac0950b420f1a83ac60d0ba141ce08e8635052d0ec61d8907180860dba837c41306dd41b63158290a0d72abc5568303157d41a604d82228e3f04bc38f8e5ea0cf0e842a69065809e0dda831c4670d09418601e8f50a0bf156c1c8505d8c42042c221505b841e1a2282cc6410fd61cf282bc61b0c8141562ef8600a0a71a543e650518dce3d6e0eb8f5aa09f2ac45a9830f165d3eb63198faca09b1a5435a504b99b60a9c6cf50498166072c0d250478de23c2a822c6c9091d410e0f28ebca08306f421a4fb181ae3ec27f0c4cf0d261b6c0e78f9b06423f8281fc0730e1b1c340f8503d809a00c40398e9306b140ee0c886a1098940e63768684a06f3c8419d503582fe1a5416f503383ce3a92818c6db099e13ba817c6ed09f140b60ec8b6a88e30d84238502b8a821732163c65f029a0b1a7ccc323042a3e62814c4dd03490ae631c82b89ea314dc1ae4ecb9d961ae2736c30f1ea1381e2518497181532f6718802705020b52602c09b03da39b25e6c1450cba0b1a299c533183217145fa4a9b88ae1322544cda70cf236a2535cbcd153629ac24c8a88979b32f45e68c0494cf381c53350258942127c5165023a046409424a8bd9204f133c5f3502595be13745e95023893e124c60084cf1815381e2508e06a043170435c501f82be124280ec4cf145d406e3498ed294cf) (ReplayFast.packedGroup 6 0x201c0f84db59a6a08b46da52459c5e05da617c039185d43b629881f09ba731446e98db5006243b47bc8e5e986708c46194f29846234525c0d27b15a20c2c5c04cbda48a32f278bc6e71e2e3ca293dc31705fe2b1a93cc17f215149de11d8da6a423074c9344cbd997a484293acc9d045e34aa939ccc31b9208cc69f52718022007c062526f8ae2180a936c18109a2443a935c8ad09a22652934c6e70675499e5d3849d14b549962478a669e0b3c142ff4cb3873632ca931c1eb042149862a083bca4bf128c2528b9aa4bb1054080525b8dce17f292cc08b1f15495e0b38cd68e6b153c39a52558dce17f4929c7e91e4d0a0e8e48282a4a306ec0e18100a49f1b9c300524d8946298a925cae309462882924c34f069a0ee2923c34f069a0ed2922ccbd03a607345145243823a11ba90ec6930302135c257519fa33e1ad28dfc1d3039a28b25c9c18b24392b365c9830306362b325c9cb0f06022e4a8a1c3ed1b253c4617b914305e537868d791be8edf06fc0e180a91c5d1d763ae912a8ec7197413a86c50ec61dbc16fd12b036306c416f47e583b23c421f7c3ef1bbe1f941fd83f71bc13c4605984db1e2149060598c9893f727ec19089e0a18f09d43e88767206907e602a81f88ebb431c3ae523f89c640ca8f6d1ed1f2d48f6183830915b11f6639087d8a47746c4533523986423d3a0d4c129035148de0f08f2ea46b0a8c677523383a607244e852319b3619e46cf4ee999ae0a746a3406180c23ba410351f784fe47dc17a5177a2ee13e2917c03f011d276e4ed83150636273a4edc9db062627c287cc4e721f12c9e24b8b26964b128c24e8b249423058c508522d822611a2915c011003e02fa83dc00b20f548a61848ac6a44f06ec16b410b8c36042a124c0d7049101ee0c6807aa44b128c2528952a44725644d184a11105488628b851d0be945ae3718336980745ac60192211531300e251849d1805488624a8a8aa43f157c1c9521d889e132290dc62b0525486606e8432a40f1b843718bac81b30364033406180c2481a90bc44b091932f60ed81cf03aa287a62acc55197948565a98b4f099e2d326d9ce9508d9313e62783a30752312a627cdb3074a313a909cfe314cd468e29e91c494d7468c53c4a6794ce29aa8d8d1b923610bf617e8313062a2b3a908ca5b03922b52906d20d2417482c9088495129d483690689a4a423127c90551d78dc61b9c5f141a98626475c7e281a8a41f124c57d520d931a124c4ad520b930e12644aa4bef89be135c5f75209839a0c4c7e391d6a40f1b3c36591fa999716fc66552058132025c0e25203808e02f2147c11905ca0a3a900c05f071d47fe2d68226a3fb028c0e251fb9d92081a604d1fb1812124c5f151fb893e12545e751f9811a476a8fbc1bf05a947d61a9834d08d147ce0058015018947c627384c0a3df3e648f6c081209947ae00a838e9e9f1a4c26b81811e9d47a61a9903b1339479e0dd82d4a3cb16b411251e389322a3a8f0c5c10b862d72549c7c7154240c454951dfa1660eca83fc6cb0da241fa8eec7a90ef5476e09e8174a3b3021c0a987d4a3af07341898336a3ab144c28c85f49e9f068c7a78ec2a2830bcc8a082f4a3a7473c16c4449889212328e8c6512071473e0df82f8a39b01140a051cb8b4617328e4c1eb03de0b4a829d0530d2a0c3c40486b2a38f40d4187817f1fdd47162ab8594a24317bc89051c3850e0bd28e0c7770eb20aa28dfd1b90a4546f6009802101893a962748ea4a3771b3c36884490c9618da0aec48d091205741c751b986a60d3c24451b783de0d4c31a8522a36b1a5c0c384aea36718d423751b18baa123a8d7c4491d6d46b60f08ebca35703a40e251a9839e27428d3c1551fe9469604f8226a3472eec2528bf68f4b1e947d951a18d260604359919f9e9e068a8cecd9b1b220e646c2519b8eca3e628ccc2e30449465e38c876ca32b007400b80e8a327079c75e519184fe394a697cd3d074e34ba8c7c15f05b13b2e26e8f9b06423b2a76cced909dd46361928297056d3f263ed8fc8a317309c66083a71949462602d8432a30f1b2c368868283ef1d140fb5185837213128c1c4e909e146060df82d8a2ff051489546fd8d161bf278ac1cf06163c52386c15d040d01be386806e86bf00f41af4071809e01c484a517d8942128c5cf517b8ca60dac2a2517982be0b5a6fec017011d318e6318def073637f20fbc55503ed45de0dd848e9ab709d46ad5175837613e28b9cd85188a0e6c6c85151823245428b8c7b50ee945be0c08fd31fe145b68af84c6a1e70b8c15b41a7834e06ac0d45029a1e640a2744c4dd1f363a240d447278db61c9a8b5cc17153e125c604516985c60caa03dc18900f542de15690b6a2cf026405e51658086023a8b1c18d06592fee2e085c317812fae5fd849517d545860c882f8a29701348a5515f83220cb28a8c2e5052938fe32e81451c7d035600580d48f2301148a847458e8a1e4472e515d813203126f9c00d1be5456e24e8e5ca2b31e0437d8376a2af0ba4114515582220a4a8a9ce3d02811f5e1d083a71bb101c63eb8070a2a3050400e80bca29f04f415d514d83f60b5a8a5c03100e20d1674983449c131f142fdc7e30bf5095e12b85f49be700540474ccb9be638241f68ccaa29304541495147807e03028a2c05b071d450e08c82929e73))) (q (q (ReplayFast.packedGroup 6 0x421e2849086a67b0474725533b87d6364a90bc667242d4ce636886cb0d110f6e07083daa66f1bbc7bf533582b21232259c4eb096611ba999cb9309d54cc6294854f1e7118a631492f087b70f6c21a4fc38a6e3f0a90fc5e9243d4cbe06e92f8a65b0554995c66709194ca677183b4a64f073c26884ee9d3f3a7c2fe518f8ce6463a992c1df1c6d10f634f82f88697013c1a586fb0df210f483353238ace394c1035321814e16cc11347118e22422298fc5130a161652986c6691e854a860eb831701624a82970c17f061e0692961c4d722dd48f62f48385086d41ae377930c8457088c070822a85fb41ac17e923d15894b0620485d29f031dec3d485dd01a23e04068877b0ef21c643f180f1258202ac2db841ca56f3eb414b52b1816e42a2898c473226211ba0c5c18b089e130a927c2e5052d47f62e1924e835f010497040ef81de06bc07a4145828a1cba8e1c6dd0302135c854517f81a241428a1c69b23853c167828ef2825b0c240965123844641e604f91fc9eff19a43444e9783963dfa69ac929124e009a439c87310e2009a656c9371c0131be2d383e2981b16042c48522975b147428785d2975732248a18d84974f106495b84208b97147428785ca926f146c28685ca8ffb144428485948ed307b495842a9862a18ec15447638b1e3d623abc66905a90a0614082d08c8702340ba462398de34d41178cac8bf303ec917459983a6075c4e3457586c2299a16fc53520f2190a16ec5390c1a1732161c6dd0b824b0c60641b18c3211120d6c5411ce904b613a86950dae18ec16f88090d6204b43b4823105b904b631d86950dae09d416f88090d621acc265865d0ffa19ec292856b0eae448c01c8121036206b474b875f058645fc8958fdb0a9e050c0a487630bae17e42cc8575263e04b472c826b153104b601c8a5b175a24dc5d393210d923adc7fa843b1756188c26b87370e3a04b2990c5b70c254c7e81992d725be29723ecc1e102e515d626e849f025a1f642ba41ad84ea06b216fc75b0eca0b7a98ec6b10d8217f298dc64d0c8e148a98cc5f10da54c5e2ad838aa607063c98152e7807e4b9a98ac209076d4c2e98586b09fa73f4c359531389d24c460f284f29f231acc7c8916a87af4bec29183d7098d4c3e0c886a105e94c360ef8340a61720543be8338a613156c2d05307a14219ea978c3510a7e4bc240ec6cb0d922072982c6cb08614c0e0c58026a3e30f448f853018da210da97fc37b0bde10da7b3c1911ecd4bf62db841a9fdf08547f752fb8d321a7429152f98bd210d2963d29f258d4bde2ac866b0a454bd62cb85cca5e716942d384c0a5e3169c29152ef8c121b4a976c6eb0c254bae37586809ca339441e45283808a4a0a974c09d1eb94b9e04e802681f302649028e4f01f248ba972c097013a10d2971c41301854b860898026a5bf1bc427847d58de2207a03cc0790fa94b762cd83c6a5b71bb427a4e7b8bd239ec802422ba3ca08ac21a52d98cd21b4a85cc0a721714b4e03292d2a5af078427952d58d9610da699c6f10bd213dc0de84369a5b386c1034c379a5a34cc1d08c36a5a7159c1c74ff385d63fca968cfad05213fbe0bf8fef1f2d4b3e318862d0da5124633586d30c621242966c54106dd020604082e08c4b189c31286d2a597072c19180b103494b260eb8e9a9e03035c78052c78a721652962c6650cc6148a961c6c10d614b062ee8600a57b075c95e4eff83ae034437385dd1dfd1a063338680903b0de440e81c3086d4afe2c68f58a57b40dc07952bb84ee0b12957c27101ce17cc9578e3880ef0de480640758cce123a000c077000201d295cc6ed09e14ade2d383e4a56b158c369512fa25e165258dc5dd0bbe2c6a959c6ed09ed4ac60f5825aa55f3b1412d510b88e6442c23552ad83ae0ce2955c1d70dce3d8c19c47498bbe18043a48246a4df1b7c93752a9a06e03c2805c1eb0a2e143c8054f4183ae3d0407652a780be10c2952d2a5166a0c645a952a586220c7c5d052a38bba30a2950cf4101e94a7e28385110b994a761c5805f8722017c21a529b83960c8c058916ea5330c5436e90d120291d762d285cc835b06b40d5875c83631ddc3b9875f0eca06c416252979ca6205c725500985fe085437385df252e09140d781b320114a5e3a58e8b0ece1dcc17081ab1e4d4a567d58fb10f521d3a7aac1e1205d30363738f5506692c166068c1909ae2c12949cd850746366a12bc5ad04ad48ce0e89232889319ac22452078dbe481a7b8c5e31ee14a460178e5ea35f19ac8d751798ce645e221fc34b087d4a3e6478c8707323212946cd9d19120fe46c2528b991208bc68c50e9a1d22fc293acdfb24e94a267a692809e27102c7894c6f847608c46374dfb847208ec1188c6c98bf016c62f45f5872e0e8c6fd45578aae17d2943c3791fc54a160df84c4996f0fa465b4d27845e349a849c537007a424a941c09d081a0312933d267175d3c1e3728f070c0149fe93f92689c131b9470484ee84af158412b4f4d84623d32940cc91045e347a60fc23b183d30a693f8f26984b30941cc8c28a4ff1fa4927470580aa1c126f7c52b0a6214dc6f752799a0208c467846438c32190a926c30124f1435e37290d6a18b361462283a71b3534be9268bbe987734bc61d4c1f8462307a615d0c51855201e0268806a4fb01342988807805e) (ReplayFast.packedGroup 6 0xcc40ef826705ba05cc1138ebb239d24e6276893891b70d3c1a98d4b08ee3542453c7f50532147c286816319623b4431c865511b6126c24b829902c632c44538d6719a204a463f84e9115533461a7835319aa11dc6684c7f86a204a463d8c7f1a99229e14c816319623b4428f8639099600941a88353052a3d9c6a18129114e22dc45586932532333a6a1c35306a2147c14c8025052a3d9c0b18cb11da2143432a82930cd218e417d84cb1a8622ac4c989a912aa07248d092bf0db226826a1c29902c632c4768851f0a1a195401282930cd218e437686891a86164c4af4d4385f6333c8e09014999f14bc2404cb1804a004c0a048db8fea0a6417d84cb0a3e00941a8835311b60a4c14a86691ece0b9c4c789830d264a6424086ef1efe228c09481c923421b64758898891b71fd445181630532009400981290282333a45cc23b1aad218e20d8964906316dc70047f59a86218c26587f510620aac45c88da98ff0fb444f48db9f860d346a448b9869a22e41cb8d64917322e41a7834d1ac231fc29b83ed1ef522e61a6834f06a2358c1cb8d6890630094009814126c223823fac2fb0a3e0094009835106a61fd4155827d111e0a4c14a8f6711ca20c424c849313de23a433490389063060409088db248e022441881cb1172068c3928d6b0e1211ec1a78353016232c26b5c47f0e111fd63fa8fc31acd1fd66b3834f06a20d4c24c83971ad235ac63f8d6d0a6e18643fa90e29acf0d341a783531ace11dc6b04d4390c63b42698c0b12151218e28f80250a1a119477d86551c9a0a4c14a82e31a624d6c4708477069e321c334935b11c20d3c6a18863092e126c47488db09d24afc117823b0ba234e26a1cabd03ba20c4058888e9a630d4c1a68d431a6208bc6534d438cd237dc46d92bf0a1a146c1a98d4318ea17341188cc69bef0d3c1a983971bed350e286851b06a6236c95f822f047617346a14efb855a39361a68d491c9a0e5c7e14e4d869e352a724c4cb069a0d4c44f896712e611bc0e68181226e048483b4e33807a14dc1f48efb0c41250e16e83b2927f0ac4197493d8cd20b4a496c13d08dd237e29b90e2801300243ce83c89173034449688df26aa22e249cc35106a613ac7b3832c92674b6c32a492f9c9a1302496c0cf01ae20c446b88de924b099c11347638cd21d8a462c5df0bba23149aa8962921f177c2ee897f26aa23421a2c34500e523de36686c70d0907e62aa81f891af0d3c1a89218890312044a148c183b203c244cc479095d21ae2c683b29073076471984ee8f4b0c34714472f83b23c1a240c899125a099c4608481127e23dc36b89250e5e1f443b38f988e5f1cbc0e387a511ae44e449c472f925a0d4c1a8890f1ece24cc0c08481127e1b5c47b87a5124a1b1446b893910721cbc49e892f028e21ac69ac4e925ad24f60a19376925b0d441a9869526ad235e24088d7127d249613388c1069e0d442eb85e3086224b246bc495094624bc9b0886a890320e413388c11e9224e436d81cf09ba4d6c49788d712660604349936316e224943f3893d125a178c3e7847909023924257493d869a0d3c1a883b3086215ac2c685d70c0624f241cc26711820d3c1a880cf01ae34d441c48d79e9224e43d2834d06a20d4c7b384e711ae194423448d7921e1c9c46b4f498f4a24a637684e9246e4dc23d2d16f126e46f4886892d0f4a24a441c84e3208d24a61a9835122de24dc886892d0f4a3d9c48782671182035c49484df039602cc7a451bda2de24dc1a7835126a624e40e786db1252137c13388c106a20d4c49684ef0f821f0c3d18e870fb63ecc7d889331ece243c97083f326b11e96499892909be099c46083c10f4a206a8b7c929069a0d448de8e00a21b0d3c1a893529a6b48644964267a6ba098c4a18d3526da099c49e850d0a360cac2e685c11b9134d69b6935d04c6250c133893d0db24d5449685dd1132009400d850d0042146c1a6801306a20d4c7b3893303021a4c26b8f331a6a17342e08ff110262024395841b015644348b7893903921f3443588f71eaa24fa9b6d35d04c6250c191889884cf099c9ae5367a6ce4db445b47058b361c129bbc34f06a6122a9bac5cd083541362e0904ca6e74dcc4d286e513594dce36f86e113414a062e09280a6bb09749ae536da6da26a29b8c025069a004c1a9846b08d219440a0536f8bba3c1c26e936d89a226729b5c49710bd4da64c9891b061e46829b3d36709ae13744c953679156133c4534f499e9202cc97048f7869e0d4c32e865b11ee407c497535d84c24d729b2c27f05694d8e1a9849f0942124c49f886b265a24ba9aed35d107149262c99248a6c30d3c1a9935f82aa122a9aed355125a24f42ee80d11132389c4a1535b8cce46e29acc30f20994d562f99354a6af243c3498f6712654d561a7835101ce10e26efc34d06a2377c20f8968a6a717a42185351a05a3dd47d552eb8b1a4baa9a7c5bf1e0d43ce87982baa69b05540b9534ba696129424f8a4aa6972d3c2518a44a69307540ed8a5ca68f193c343534582a619ce16b85630ce616829a1c1cf09a23b62181c30320994b0626e81cf1da546ae2b186670b413f26281844098bf17a462f4f9f89ba3e7c18d8fc90ee9168e2d185a50da544c690291aa8c53169c898853f0c524b0423553418d8e18da898d131081211ca99fc0b72585)) (q (ReplayFast.packedGroup 6 0xddc0c0849d10fe126433b84cb069e0d4c4d486d706461e3c0a3803706b21e24390810908ca04f4474863b1b9a11dc6df41098d26147c2868ed1021218e432a86b30532204c0978771020a12ba23cc053058a0154265851f0a1a146c28a85032416261c25186e110ee11e44b284e713061d86370898f069a0d3c1a883b5083602242db929b109111e64c381cf09960d441a983e7131e13ac7b38915238e0c3c81a869508f1198633088488a07263c1a6835109d2259428188490b3f410c656450386464904274896480a70b1402a835100a6140c4c686ed09d2138c4b2898f130611ec2ce897507823ccc64b89890166410c424459da6aa3c8c88688c710923efc4c4447b863611ea281c50300a60154274847b063625cc4da86ed088a3c8c059885a8a07014c1628055004a006c01080130eb61e3c0a383ed09d2138c4b7897312ce140c31c84650ca22374084812910e641ac0f08481157a24e447c4109869e0d4c084450389c613a427ece4908f73a9c240410999c211dc6724053858a132c1a8835300a604244c38983039e3d9c48a898f0d2a40d436d830f238e11e63b2812110123b4431c86b28213014c02a837702121e3c222c0210a360d4c2228477062e08b4133822718e91116010851b069e08b418b892518e1042611b8108878f377423b8dd48213124c1a783530eb6024c0a3803707da0d643c087850f161eb43f583c709fa140c2ce859f1b8a073c265847708f2111408281090346338439284650f9a36fc36d863c828f0d341a78353028d0dde1a6834f06a20d4c4c98f6709ce246c4b489a9061e1d6c3c783ed028f36bc23b8daa80a70b1402a834f06a206040298147134a261c4bd837720d612040e68317221a2684373833908f60324219437790fe126c0a28954828f014c162805509960ddc0a38975062e0d3c1a88e71243221220a3c055058a014c0a383768cc302249234147892e19840a38493092e0d341a783510ec203242198875129622ec422478f869e0d4c64a847719351d8637481cf03020ce423dc34f06a61dec3b981b71ad611ec6de4661892e132c0a38e708c3b41dc956455196e21ed21bbc34f06a212041bb849709261544442897f03be4c141a04551a0d6051443743778902147c286851b0a2a263483588770942253c0a2c34d069e034e2c983b280a7060416280550996147c286851b0a2a1d8406981cf0686099c24088b9131a263c463906b0d261b6c81885e301ae21dc3e087cb0f4e12843d987090f9a051425780530aa21874330878f06ed22e628d834d069e0d4424b8493117223449068943083523461a6834f20d621ac43748bb81120ed245cc50d0a360d341a8937491272624137884886870d0c4c7842586361ba40e781811db213bc09087c31da21f6c31c88da8687125c7c2814786360c4c4da888911e219448a740d383020d0c1a6834f134a261c4d48693028e073418d875b0f6a1cac3b88b71034606942578425006604146d580d30f02237a3dac77b226d1cc60db87310f9e1ed444c41478d2606041a6834f04ce1204466906b0bc6035c43f81470936072438f873112aa1ed425784790f9e1b641d9858d13411d8625384ea8eb70d3c1a883531b7211dc6e042c5869e0d441a991b909164d6c9b086570d9a1b440a181bf0386132421c82a9058a1d843ad8773112622144cc897f116607240c0871f11a2099c89b89b491274d8444984a310be4d84251834f06a6122c0e1835123721b4421c8875037e1b34264887b0cae050c15482c50eb61dcc3b081cf03021c7c3fa88609127218c8dc8657069e0d4c9b0848b02860aa4162875b0ee61d840e183510da210e40df86cd099221fc4c9897b115607240c087f50e3e2332433c4e9113d218e8dc86c9069e0d4c8ba848a8feb427c13342a9869e0d4c24581bb23721b249b0935b203e219c48384a312023af479184e9120a20cc44988f912163df47df8267117501563fa829900aa4d6c9b08cb10a3e143415447598caa11ba19bc6690d0901563fa82990a3e1434431867700aa0aa632a8ed080ab218c3fa8299004a0d34009835108ca050402a88a3092a22ac27481e11d7a227c45b8937115e18ec66540558fea218c00d851505520cc41338337040e147c14c802505260d341a7835106a633dc6a48c7b1a9a352c6a880550aaa0e5c46f847722b10cde14c8013004a050409082fb0a3e0d441a98e6b066e0a5445c898f1ece260c7a781cb010e212219bc2091da90aa614c812105f6132c24086e3039a0cdc3bb877b0eb21cac1548c87114e2672645c35106a63b6c64389151ece260a643c1cd0302068a49cc4cb11b6203c40a875f0efa3f6c89b88a291b71a4c36e86b2914f0d441a98f670651218e3fa829905f6147c012850d0a3614541a88353114e218c14982951ece22e44c688770cd2236c55e81df065d236e4c1898f0d26228c0c084cb069a0d4409084650d0a40e436a898709d6073c97e919e9173147c14c8025052a0b8c1a788b9190e08bc68b48b988ee0d4c645822f1a35218e46d87f5131a146c28a88a70a1a147c43b88b908ca1a1c28d82dd18f6228c1a68351016e218a45cc8b91eaa261a45cced1131e18e476f88fd11460a6417d84cb039e1b6c49c84e713061a4c0c086b31fa6202445c87650b6e39a448a8c7f1f3e120263fc0210a36) (ReplayFast.packedGroup 6 0x264c0e58b7084cf05140a683430ad601549aa826712f61b9c12f885101a2180c77f87e700d21ea49238f0d12a90d0e2ee85df12f64d54466414d8ad60aa402a803704e6132c1a683510686053497e8f04829b1b9424b849509960d3c1a8882710ae3b7c273883310b620ac426814d0cbe073c34981810782211421984310192175c39843c18dca17743b0434380aa124c24b84950ad60aa423a84cb078221bc273808704d2226c4a891db09020cbc1a143c180aa125c154814509960d341a7835111ae0ed420d80890b6e21d423c81cf0b3d0aa60a28055006e09cc012801b0042004c4b48495092e124c4b78873128e3b7c47c865f069a0d3c154886b12d90aa64b489730db609cc76f88f9118a13ac265834d06a20d4c7b38911113e09d482988dd0c7224b20a2c055028a0a841544147869a0d3c1a9814707d60f1c1f983f9194d051e1a783530872051c1f68cc708ee32d2154c055028a0aa41e0849909d23d544b743c189d2251a154c05507820aa21fcc47719410f1e1a6834f06a20d4c1e343eb87f20fac2ce4439869a0d3c1a98deb08ee37621e0d1ad02890aa61f382a8828b0d3c1a88145221a410c23d84e909c6198421c849b10be21ec43a882706e60f040598cae8873051423d84e90cc2138c821910d12a2226c4a5883d078202cc2ce41458a0610e4376814509d2138c49b86610e4e126c4a8895f12ae226c2df81470782252c9aa8f2311863efc41e47279102217c444887b0b7e051c1e0887526aa3c8c4308fbf104d1986012801b0042004c4a3849b10e505162818145087116761a7835106a632bc23b8cb88a07009400d8021069a004c1a8849d093221bc2748873195a11ee1a6834f08f510e61a6834f110a126c4ad84e9087211ee2c883b2887325bc154c34d06a232b202ac05526b64d8428182a910ce22cc23d885e85530d3c8dc86d106a20d4c24581c3087206fc36684c90552195c9b0935b0996167416284eb0cc21cb439393730eb626944cc89b5135a243c34987618f9e1f1c993475b83920d3c1a884390946264c4bd89a1135206042ee86931c7e1f3406b87730fea2332396c9550946256a393c34f069a0d441d987218c1a106a330c34d069e0d4443f887510de073c1d9841b0ad616dc2cf860d1101167e2ee8e088b3b4d84012801b0042004c2ce84e910e5167615484e903920d3c8dc86d106a20d4c24581c3087206fc36684c903761b249ad896f12ce258c4b981810dae1a4c75e8f2312da210446280d11c7d140e1a7805523720d441a9848b037e1b3426483e709d6218c02a447b894622aa162d35b058a128425289a4858b4d849ad887f093e2212150c08d248d015628f850d0a36145402a82fb054226341628987241a128c43b88a3130e263c36b835106a611ec7b384e7122a25940bf87e50cc113f62df898888f7261c26589830ec213aa162c98f0dae0bec1a6835109d2138c451896513060b1442481cb016620c496142c592ca0d341a8859e854301544c782fb09960a844c386ed1252138c4518965130616740c0897507823ccc40d89890f72410c396904910910a8601b80550a3e143428d834d0a2a0d4c16282a10ca211bc09e88770d0e12842c9894e854312040ed898f05f62384453898308f60a84809877b11461cac936447b9306434c4c742c5931e0bec265851f0a1a146c28a82c510ee075423d8cb111c23b4431c88a303aa1b6c265835106a604a48d089831ece1c9c48a447b8662099c46382fb069a0d4c1928651122a228c23781211fdd0b161a68353058a014c47042c584e63b7c47e898f0db613b417d84cb06a20d4c13a89151ece260c45184eb03020b141509342858b073c36d82fb069a0d448d0812118fe106a02ac98f058a120402a898d114600dc139851f0a1a146c28a847b12ca13f42228877094614bc4c344fd931a147c286834d06a2238432a83210c76327c6db83ed1b8511ee02a898d1146132c28f850d0a36145427484e7130e48344c184a30ec221da222c13d05650b164518055131a263c18d84cb058a260c2718f85130d0b16371913703020c6c0e6877b0eea1cac3ed81a504763fc2097c31b039a1b8c26584a3130e44dc27484e30ef61dd44b289830e561dc43ed8181034a206c1f98ff080ab228c01b84cb00aa12044c782730a3e143428d851506360424470812f11fa3b7c43b8129202a3f14645412f8dba0c6c1a8835304ea245489b8f670ef61dd44c1872b0fb61a4c64382a10d65042632882b480ab1bbc4c7810916c20152084c8a30db61b644c38893125211ec920896480ab228c198898f04ce231c01b82730996008428d822706460bc46fd91ef122900de1628037114600dc45b803700aa04bc23c84451156042424a88b288f34dac4554445899622ac24a88b320d63e142404377837e05ca0a3c34f06a20d4c0a3412f89d204bc42f849d093622cc0a2889a828f381423b8df4825f1d6c44f4109869a0d4c8358481062a223c029c651125900de222805308f201543c78147006e0ddc24c83590f121c84097849d0cee132c27484e312e6259c36b81810212119427e4445825e014c23c849d00aa111428180b30f0a2224413831b1e461bd4240478587ce1d6e1a68351235a32b2281c4e908f625ca097c05308f201540978377016e11121bbc75b0f1e0fb40a3412f892a)))) (q (q (q (ReplayFast.packedGroup 6 0xc5457b447989d6442a21ccc5d073e37e21fccc991b8e066467143eb839e07340e589f6878f07bc0f686a105f10dce0e681cb106d0d4e26e86b486a3004c0e180e101ca05dc0d78172869f1b9c86d434d9ec649a21a2cc33188d0d0e375858f0d050b162e692888553307c61542a1874e34da13ac593222909be0c090aa8357082c7bf41a98cd20b5a0c1c0cf1ea64b2a0a6c0310689051e348868f0a0905160c084d5062e4ac2040c1ab010101ce37e8072825f16dc7ca40d3840e0842029ce87259500de0c18ef8804b09ac2e6402185e20bcc0dc86c70681006e2f190a6802700941a68013069e0d441a98037003646e424593610d921b340dd84f7098211a4235814105624d9c0108d7d06820c6424040218042006c9b0935b1112128c4da4021869e0d4c00d848b037600dc8dc86c909ee26a401b8353069a006c9b0834f091606ec8dc86c909ee21fc9ad89a508d2407c2358e23024218e41a886cd098206fc28f850d0dae4d9c32a88ab0562072417a9368803700dc010834d00260d4c00d812f029a4b6c455846908d6014c31c812111d226a419080d3134205149b389930d26051c395881311b61adc24085b704de02f46ef41478302321c0d18481039609bc4284145825e00dc00d814d25b6034c4d0835306a213042c78eba81a704bc01b801b029a4b6c4d4805311d222ac069851f004a0d441a983430db205147b384c112360a543468edf1202197c8634145825e00dc00d814d25b626a436c83431156014c474832106a60d34234863901a64d9c4c981810d263ae440988090ee222643e6412f803613b40a280d30926006c0a3812f1135051e00d814705f60fe483584810626006c02988f0828f034c2498037069a0d4c0a3846908d618e409081a912be051c01b8353069a11a431c846b024206a42688181221e3a1c3e181cf069e37a443589b0835313440e786db2341051e00d803704ea06a40a386e90db6120483591e9065909d601b91f4828f051c0d4c0530035051e31c80d30926006c01b834d06a611ac090814703521374097895e828f073c0698037069a0d444ce88e51d123b2c05585b7083e051c4b341a9824218e41a883531ece3f7c26090e502f61a3476f910f0e4a1cac3b288130d6623c44908fe71215034e00d8037069a0d441a988a308d211ac31c8121027a23840698987039e05344c784dd0db60c848d089831ece245487291c71dbe09d447e414d8036034c0a2c2a12419034e1a98037069a11ac09e84690a3e1434499401b806e034c00d898720661204012834d00260d441a988a308d211ac0a082b1055e263c18d8d751aee351c6be8e331af5006e01b9371055200dc8198481069e0d4400d849d0936074c4ad89b5116611ec0a286dd063626b442b8f7d067225bc8c18f810d9610c44bf401b806e40cc240802500360084009834f06a22214444885f09321b8c0e6831b10de11ec0a28881104e3df419c887323063e04365843110e9034e1a6834f058a05341b980d303510dce01b851f0a1a146c28a887709464dc44c642c58a3e143428d85150926128443b414d929e125c43740558b1e084201bc037029a0152154c87f093a26920d4c495092e22120a6c34f06a6364423b8d96828b0d341a7808b076902fe18d91c2806f0d3c1a9848b037646e4364803700420d3427c80bf227e0ed205fc2c526c24d6c396886e80ab228c05f8987039e0154240803701560d3c1a8898f028a03ac449814d09ce48644ba85c126dd05364c3898f0db6228c0e784cb06a20d4c4b284eb0b7e3d9c7368914828b00dc0108013017902fe6678055931e228c02a851b0a2a143428f814510ee074c01b80ab09960d341a986dd063606a447080bf130e194423781211d1102fe451831b0dba146c28a850d0a3e051443b81d3006e228c0558021002613a42718965017e260c82184fd258501560a28055131d05160a68145130e2384265898f062a3e120a6c14511c23d544c680370156132c4c788a3062a18ec371835106a607349048f9102f6060434684c91305051601b80ab0996051409e805309c63b444c6898f130618e445186e303021a4c0e6831b1fa5051602991f9241904be04692488113164c34340558a3e143428d851510ee228c097898c806f015401b814707ce143428d85d280a70d341a98052806f00dc154834d06a2106c3068089078e0aa2044c0370552051402a808912aa0534886897b06e60d341a785f51bad05361a683510e41022601b82a9028a0154265834d069e0d441d9841b076a16342db89a51352127436b887f09ce022445589932536214201bc2a9028a015401b834d069e0fac0a683c707660d0c23a827309962554906849b10fe3b7c2738901135222ac4c9865f0db21a4c3e887db07f23ae4212c6390d0d0fe617d831b20d612021e3c05509260514265834d069e0d441d9841b0b6e139c4af889b078e25421f5c14500aa132c1a683511342139c4d888af132e106c2db83c78d26073c23a84251da6120417d88b887830dcc7b842678dce180a0a6c145029a099c466856b055201541a6834f06a2106c1e0921912f6035c1f587e7078d0fae1a78351243225ec265834d0f523c344aa83b5011221fc23c84e7039226a45b88992878f16dc1a185fd0db226a21e0c5b70ad6214406784cb0bfe139c3f389a91156) (ReplayFast.packedGroup 6 0x3c4c99742bf821209041998183057e03d444b88a5112a1a4c10a8f4b030e40243b6876b0eca22b43b8874d0ee612c47d58851077e4cbc45042bf83060ccc120810901ea0afc49889170dba08548f6823b24990afe0c183330482042407a869303020afc48682151f321db43b587650e561dc43a68809259612c42cf8837077e24ec99783539f5624aa15fc1810666090436e81cd215208ec7c94183857e07bc0f682f30d8e0c04120818309963c2c121c35309ba090a0c1c1ef03da1e3c05582bf03060904179868d06020ccc3dc826d0fa11ee636e86b5102a1df419a478f90be0afe0c182410dba07bc0f682f103720bcc363868d06020ccc00f8011017a21446fd87750fb61ad426584f7057e0d4e45284cf11510afe35a83530487135c4c8418383de07b4178817b0f720c041998241021203d400f81eb002224c447a889709ae090c41b80bd06e602c40c18c69057a31f2121c10903de07b444b8241060224c426b87b911ea0bcc346833303d6217c15f878f0666090408481ed048634ac2e0826d1275090e08480f5066609040f7824304da24ec36c85c10d6a357c4268808857f07bc0f682f124e202ac084889704820c0449884d70f7223d40dc817b05e61b1c346833301ea07ac20a84f71aba34a46838935057e090c36d902890bf0ccc287851d03da43d493a43338482042418c8323112d0906084894104820c5c45a424181ea04244a081ef03da217c10a891f05e21ee40bd8909116a0734120877b0665217e0f68d12848303d40f781eb03da351c67c8d13057a09040db485ba0064ab442748578ee63a2c3bd80cf03ae3b1c16081b690a31b7495691371051213615f87cc857307bc0d3851f02420ae2424c65b0f9920f636c883c908b1ea47d848418de2460a3f2c4cb099e13dc45447cf83de07ac49e47b983de07ac0f682f305e21b348c0478f99e608c4684430581ea07ac0f68215061a33ca084c269060a04243e78ea704d61e3c287801f0a3a07b400885cd017a49d419187b90fc90c16135878f060a2104475430584d614840f7850f003e14740f680111ab21954377834103720bc42e680bd060a49d2420c82f1d4e239c7b4888c8f1f210429081ef0a1e1e3c3e786551ab223b23c7c8411d4e1e3c4d3484183de008c0f680110dde41ac0848341110e23b445a8141037204a4178830519ad20f674f8ff090672254058883490632eb493a47e5864622a23e7c1ef088904260f781088f73217425188b08f1f221c25189b2860b0c1446a830d11d90c1618f8305123d1da60aa80748dfb1b942ee8ded2059107e1b0841e87f715ac10841e586c20ee207ac83103ca03d412f825d106e098442983fb106a0c043c7884b05f63e14268882887f71cb442185dd03b6007c0f6801105fe1bf461440f581ea03ac41881e50e5a007c0f6801104c2097449d892b07f61bf605e8f4c87f703442ee86e503b218047e087e7016a1c643d4892701e6446c034839f06e23d1c49140f59062079437e87b90f9e0764374872d1f0a400c1fd87790fc61dec38c81ed106603243b485d71852180c2e18f4d0ad6258405580f500d21f92419c1d90dd23e1480183fb0ef21f8c3bd871903da41440798f8f015601a44b08f4d0bfe15ac3f2c3a91f1625223e7c1e506621f3a3dcc2db066220f413087b901a21ba47ad80b111591bf641881e510661bf417d878f04c2247237ec1e5106220cc7c282610dfa247418087e4907b1cb4130897c90671ba40ec872d10663e1480183fb12260c044bb84d111410fee3bc87e30ef61ea438c84cb0bba45fc95592a31f02206488d860307f601a41b8856b07762512419c72d05f61e3c489823704723f02418c6fd03ca1cb44bc8261133e097412f8935109e20c417d82ff0f1e2462418c1d70bba45fc11d8c28905b38441188d3a90570c0c7c98760904f1b74964481b81a24af235bc93b0dd226bc48e850f0a3a17340f6832b115a49d426e86b68feb496c3f490d48fcb49ac4cf47d18fa222b44d791c313291f4637385c1116a266c0c090a8869b075c373834c8f9f0bec3c787cf112e0c2c48647cf85fe0c5c44a47b583ae49a237ec1e50dfa07ac0f687b50d96096c0de91388f7324ec17f891c8f6b460c37e478f83de07b417882f303821b3c3b44789837a3cba3c2c1d725451d86425830110691bf60f2825f03ca48ac13086fc8e5b039c2f987688dfb147428785cf0bf91ae65d692888bfb07b494441e58bfa222c46981e506560c0446485fd117e1ae436e818109ae34c4416872d1f26170437e475b86020caa396c5fd117e073444541e5803e0044445872d015602f40f288d28e6309b42e7472d8d7207b469386b919311c9e6938c988e4309b405e41e58d7217f445f86dd2386232418088bd249a079426e88ca8dfb09b446746b98bfa22fc18c88d28d6f02ac926469183de374414f8d5c8d1f164c108466189b63e122fec26b119e09a4287801f0a3a07b400888d30b9a02f494045f58db21704358459f8db241321e3c1ef027a0ada180c191078d07960e6830106721dcc3b2817f11a61a547cb81e5215208d47ca41e583ca3e1a2cec5ed04b5163637192bc8a3f1ae435d86b68a371b34364832516c20bd228ac2f505e214362d887928a0717741a744fd97c22b8c26b8bd48903153c295857688f71b748688334862b)) (q (ReplayFast.packedGroup 6 0x22547c28301048622d210cc1d900120bec07a80b11f3a1c5c3e287791f36400c4a0412b81ea033c00482fb115224d443b86dd134d014600d801900120bec414884f106a0c04425818109a201441928859105e1b6c7f082a72685014600482fb1f0a20da00dc01b0032002417d80f51052210c42781cf02fe085494a8fab077e1d3c3a587c70f521c7c3b38f711f1a1aec346869709de212c265847f0982111c423401b803203d400d8979115208540e580b11f563dd47ce401b81ea033c00d800905f609ac09588a100a224aa095c00905f603d410a93511f5602c47458f1f112d0496135801b915a214c00c899f12fa006c4d740518dd221da00dc0b11ff9006600f80f5047e00640748353244225f44d78853115a072c07a85e300120bec00d8051132a0c0448e869502fe02c47c691971f39014642988ad039603d4067800905f6143c28e81810d26135c028893b0dba2144137877302861f3432b88570506240a028c00905f603d4192891d01623e34741876c803726bc42988ad039603d406788230a42008c00f851d11d604940f386f506e6247434a817f00a202cc4b5812b132a064c35181c50da6050c32b81b700361db436b859913564b64481412b89ca40ca028c17f039603d4067800905f603c439987130e2a3a2c3b287a31d0e3eac78090351f624b840cf821900a209e426b84df02561c043cc809486e7072c07a8301132a060426b80b125963bf47ce412591d626bc42988ad039603d42f1882300120bec194893b06021b7442889951ebe1dec3b987750d26135c05680af0e561dc43d48e8b0fb61f3435986b5024a203479b8f711e02154c30b870486a709ac1a9882906e620dc42c800905f6007c0f68011017a0cac180884b0d26135c7a68f9486a70c0c004801f002209ac05e832b0602211444781ed1e9a0d4c4c088a10dba21fa422c0f5019e225c4a08931039602c40c084d701e23bf4965435383da3d3400482fb01ea075c4478353030222d44288f930ef612b4422488f81ea033c00482fb13362294445c6dd10ed0d4e0eb80f50bc6002417d850f0a3a222c45a86dd10a21a4c3bd87730e3e3a2c3e681431f56195c42b828306a5222e0eb80f5019e002417d81ef03d607b40588877017e31cc3998c8118d61b8c15e89b30f9e0d4a181c26b0605222607a8f9d1eee1c6448f87e70ff5221629c85cc9103018c62c487f89ae4a6a43dc0b31d0521de0588f5a887f34441188d5e86bb10fc1ae487581ca009a439c3171f0921be0c08ef922e244da435c1d91d311d162448fe30cd60a4a398c09d008e101c06085410b4e1cc2124c5e3049115ee27184f703763fd22bcc4d9269d07e63a281f889f715ec27d85788abf157c95a44518416096a0d7c4510c56047a009c013035d219e0098c0c90c7004c98d486180264b9a1ebc01307ad217e00992fa909b004c97b483380264c0a418c013258920860098f72902b004c922476f80261dba141c013050501ee009807a9017004c62a4809802644823e8c013224d1ee60098ff88f1f004c602476b80263afa3a6c0131dcd1c860098e808d6f004c76b46918026202a2f0c0131c6117560098e2e8b3f004c2ea40278026009a291c0130a4516661848e688ac3433c4f744b18026391c2d8931a894f129c4ac8953092a2532253c4a7093e124c4c544a7934612644c2435380120bec07a821511e624241808325112223fc1a988f487b713445bc4353839a135c05f82351f250cce3338f5884cf177c133430580ca4c8a0a4c14925750c0e197800885c31bb48c142bf81ca48f215cc119249d01e60a880788503076c2cc427b82ae0a020d6c4050359090620a80c283eb17ac1ed4187802608fc07a8ee0830b43e423940618ac201820c1c1871f11042607a8107847e09c2040c5df0dca3ef4751400981ea07bc00f81ed0022042412083330306020415f82b9017a37ec258824306060d4c25386dd10a2085418286950ee61dd46888c6d1d161d943ed80351f563e6417086b1104222840d98107030a09ec1e5824503ea34942f080088963042415c8011003e02f415f8333048203d40f684b1042a31b42cf8897016220da2cfc0f5042a21443b98e8b0eca3eac7a58f99114a3f5c45044b186660ae40848183048203d4486883510661b747af42b9857e4c4c0408183048203d41a9821504da0ae21a9c89509ba2462181c89709ba24d215fc33303da49c441842b983060ccc12081090a1e14740f685cd1a56170435b899e8103060c1998241021203d400f81ed00220ae444b8895042a1a5480488ad01021c846fd40818d2a1b7418180811f290ae615f81830666090408480f503da0ae4486821502fe3e64694876d0ed61d94395874d10124b2c2cf883712761e3c1a942b9848203d489b87730eea3a2c3b287471f3212c411880f5048244dc3b98e8b0eea1d1c3b28f9909621f6c3bd872b039a060c19981ef003e004428f86390d221ee405e88330572327c46a46918666090428f863903061a4411782b911a91ee612083331f2a1b040c181ef0a1e14740f6826d0b9a247493a8d5f24aa49c407d829f0ad60f9c2088dd28f1f0ccc0f6801101ba4cbc7788f13106112c615f8183066603d4287851d03da34a47d58913096234ac11e85cd175a3c6441944b18306090400f81ed002217046fd891d017a) (ReplayFast.packedGroup 6 0x1db676785a908351d9e22391f08ecb111c273903a8ec348147ae475b83c24d320c3c18704b51d4612593208e9f01048a9474b8b261ec23a2cbfb177a17145f247338cce1a2238fc8310d091c56440838e842b2c0c10a4705813644fa381c62b216d1c065a7849516951ae6208912c8d2f00bc7a88e93005e42621cec39d0aa51a564e389c3092a272a327c041011a09f20a1c2ab028519261d38fc28c2f07cc10846018f161eb48614019803213742678ab6807700ec85a877e8bfb083c1da45998ab60e4a2a9c47708fa1c0c82e45218c1a4b1a256c041028112ae5f0835f14e111fe2c1852288fb11dc72e440b97b613445744373893e12545e9435f892e12845e94301a15a14dc7bc835e818f17743728f1b018e180215ec0d10bba3daa121c261155108560db8af7099e2bba0dbc4d109ba2fca0d3c26d0185069600c8b72825f04bc30941a38c1e4bba0c1c5c70b92148a0bfc64f0c92148a0bdc0e101ca1ee20a1c111239904ae14b8293055a4072084c74502b2122a02ac40b018500960c886a1203a0bd49908e611ecd006655c84d716d100460088859002204ac47680110032072c45a4019802203d411f80090032247c180832504e2266c45a81810162250407a80cf00120bec01287f300d201543bd872b036e06940cf911109aa05944d38971110e1bc491b405580120bec0f592ad0dc601544d94025933622d40c080b11282002417d87150e2e3a1c3bc81a522224ab426a89a70dc625c417089b28033004400c817f1169006607a8215019e00940f781eb036e050c00c82d1121100660f581ed00320af4678402581ea085400482fb0e9e1db412286c11f1900660f781ed1a1d0046012801901ea08fc1388019021220fc42985c10db203d42ef812b105e002417d8325106a0044714410990a6170436c80f50bbe04ac417800905f608fc1388325106a20a426f8e28803300641358109107e05ec915847c82f7042441f826b106e1b7400482fb109e216c26c81db0eea1f6c2e2882a821309ac41b8009021205ec0c1875b1095060e00482fb0dba216c3ba87db109e076c267823b105505ee095882f04d620dc36e801900120bec0f78fd71052214442581cd0ef61dd434984d703021cac3ed81a3024212b2084c26b106e0064084884f1fae20a405f884a821309ac41b801900120bec07a86db1d3a076c3ba87470fb604240bd88550dd6163c40f85b7047a20ac10a84cf0ec105ee24f883a821304ac4178591021221548fc84a3104904260959115105d0096084826b06e604ac00c800901ea0044012832502f61b64456891d039602c47cc8fd125c105ee07a818302f63f5c0d388ad123a267c0588f991fa23c520d3c00905f603d42ef85c11e4a38a448c418381ea060c43f81810b824b2c48e919b0e49060e00482fb01ea22b40c1889482f7002417d80f5132a245c2ef85c11c51009600488eb065a223436c85c1060221fc4714011803e004405e80190a1e1474265903304860f2c012841c82130024084817b034e0cac1808242834f04240bd800905f6069c44b8f851151069e004832b0602211407a80cf00120bec445417b86e6006400f8011017a1bc47eb85e902f6225c498818109ae4b2c39287b31e6e0efc3c4843482f70024195832f05f607bc0f681d70dba0ce43bd87750e561f6c23f88a5016212ac69881a7024212b40bd868d05f112b63598639056d12ae3788f8288ff075c00482fb0de211fc7c18f9288ff07b47a6447d975a0024287801f0a3a0044378881f0b220dbc700875b07c50dce0f6922b0d710d4e0588ffa83f313647c2412b83f204aa162c26b065d0b06649829f18f504ae00f8011017a04ac160850f0a3a17341628da9046a324a181c20f0d0d0b663338684858b04ac16081ef003e0044117829f017a31ea160c1ef03da343c14f8d2085071a4c26b847a84f30be4196421981564a22095c12b03f30a64181412b8a3a44f400f8011017a17f204ac06902e9020626b886e80a306f427c401b87c610d200cc0f50032006c095805103b21b943a840518032014409589811e36446c040801b0256076400c86e501ea07b47dc84ef095612b404a80ab1e9a0dc407a85df03de07ac84586011f521f9c32b847d0e3e050c16082d9091e23ea04ac1d901ea033c37285df205a1ccc3898fbb08fe3a2c3e68247058207e2040c12b0032014400d808101ea1d3c75186e50fce08c482a408183b203d4067871901e2020405888a081030764067871901e203cc37287c709de3c6c88d809307e20e7c10c847f036e065427087bb0f164b7404a80808433033c2ef82190fba3a2c7518247012a1e5c72e42198bbe415430192dd0f2e419a095c05110b10496223848a80a3006400d805101ea20a47cd87c5020f1f8c3fd40518036076400c86e501ea17047d080ab0bee143c28e81ed0589006e028801b1152006400d88b50db21bd40f3800905f603d478485c10ff622543ef83010fb622943f28ff080a303d400c85f7020d006e00c801b00a220d407a8f0910b1014600d8019039602c4444401b8032006c42c81cb01ea033c180800905f602c47ce90510e261e8c4d389411302266c7d98b5b12e1006e00c830101ea177c00d80cf1c4d006e36c800905f603d4425869309ae1704787401980a2006c00c800905f604940958219112e))) (q (q (ReplayFast.packedGroup 6 0x1a6c4d146338c6626623b3c69d0ecd0f4e0c783d29367055c7a241839366060a4dac3af261105660ac9216936709b400849b1810a01fc0458011004d18760e5861c8aa3135c2a8486d90da48ea161c319058503e600a80f8935f0c5c69849ada67636724d5c64b13511ade13680110d6d26a615b907308dd028e04f80a31c9d178616a91c90bc1269e2648455098d0fb66ff8cbf07da378a124ce8b0f4609247d88213077e16d24d2c4eb096e11ba43ec4c908b20412410d1c910410fd66ce8d8507ea3662436d223244a21f424f886c93470a1c17949a1803a063460942f1825a2ac2142c28505e104b60968ae691ab23545f0499f9452126c57c41af835e3aba4cec5190b621564369492b8b3e123235bc6b7125524e68be893914a904b65638ae9025a2b024cdc4b508dd237646e86d293330b9c14843df814a0f7a1f2c3e50a45244629c85d2866b1b8c19a41398d9a2442099c1390266009a4cbc79722a23b5223dc69308f524062af88f08fbf101485144fd8c26179c480440b89fa1f7c2054995837e02a42f04993863a2abc18c8abe9323313c1168c3a908b11841d942b985722112176c2ed0655225e73c8896931f0cbc195827f1db926361178d3a93170eec90949899cf640144c3c0150725222601e8888930b19bc2b449839a2a08bc64249818a8241c24bfccc5045e3502037c02f00dd25f6118823919e525ae4b58c3e92f7344c1188d8092f31b2485f41179c7a045c237497786560cbc13f82f880e314ac0384975846208e461a4071805e01c24b9c2ad221125c666182371b9125be3ee832a92db3eac7468e9c9247248c40a496b845a31424b4c4072259259e29b914a92cb0d8408d4963808e0d8406249618b3e17842ac495f8702009a4adcd1f045a36024acccf5045a34224abc5d5004e38f40b949439cc6118c20e42ff92860bfc562830d15b1255611d8c8c92a708e411d8c8292a308ec6c6494f9912253611d8d9c87df11941f7494b8a860dba4a4c22302c2448a4a3ca6724264b4c8c7494597762f0456d84dd17763e145ca431f91fa157c18f82e90e290bf64a182fc8ab3156433a42ff85fe0c645674943862e0c8c1858b84863f0894111851123d50c76188831d063e2b624a0c5a50ba524f652d925f175d24ee5388a55144202fc5344939893e297a49bd205100124d63368edc9267103c23646a38b4a1a8a498c0a322ad24b617182910a32445a495c5b50a4524a629c8906924f0d84237492594762c945944923808a05d2490c2f90d36233a48fc53b0c4a195248ec27f0655246e2e0901a92332c3426e84cf15fd245e36886cb0d091a7e34d869f10cd245699e8e5292271b4c46fce6711bd24462da884c921f04dc013475598c20e946f3410b9a92363c085875520b9243662283a51b09241636689049217365c6a78d931b3e366408587550c4122b645691228067336c6cb8c891b2600cc6cc49098a7e241e2d185cc8acb15943418669040d23f62d888fc920b16d433646a18d424582481c6251d5d147628e850f0b9924062f2886320fd058600a816091ff130c35148fd85d6089247dc2f9065523e61e7843491ab2e1c5bd88d5169d23d6848838e91e7141c69648f191020e42476cec91a5923ae37a8e9091cf239c61283a7196523a600588c8916f22dc66f48e7994232ac1d08c228213398408448e59ece13aa471c11f004d23862d288df8d36148a46ecfb50cde148a46bc4dd156523560968bde91a7150485e48d183aa26ea146c28d05f2233e34f8522919b319461048cb8cf2323a464c55f071d231e6228d9b07423642336c6710cda148a462c23f01ea086c17485d503891a565088694918720cc26348bf8cba294245ec519052d22ee43191868b5f16bc36948b988c21a1a45bc29d1aad22d633a86d291670d842e84161803a0582458c6d305f23eb433a48af85d2028c87548ad85d20712422c845038922ae1918a608faf027c074439998c61f5c62b839918b50a8661b88ab054230e2455c399073630f2454c0b7016a274a453c43525a6314a452cd830cf235fa451c5a30ba5228692b8c40913f3eb416585a30a45226e0e285e11a59222e44d888b15a1226e18c831715d1226657283171739225e0b081c4912b14fc2e948938c960aea448c54d11111c7638e8dca911f36ec626839b1b5922364e98323140d222e1918ba0911314a479c40c1a40a0302443c58f0dd63aec3b191fa90df3d64343853f1061216e088802690b303f407b81c490af015c8c4483fa1be0a440ab883e90ab1944197485388b6122a144c2890442009a428c32f22d20ada427d34b13dd212e41984c4908f217c26047f38fe641ca422c11502c1210e83982b6907f06a416b85590b291abe35786ad1c2d20ee29a90cc906f12a47e49096906b167c245482f8c324162415c66702b920a638089ee904b218c38f4823814a028472743e5889a0f92406cd9f1b321aa46ce471d854e338a300cfad052506660cc8cb5045e34e20ccc231047631c2098c49b180d041642f84c6806704140cc80330c021c7409847fb902e1fce7958e948e031c0424f849916c91f9666d829d1a9d0f4e1e984c28fbf13742678ae08fbb06340c480268f771a1433182928ec305ac0b6876087c702941f1479989e613c40dd90448f2f054c0e24789865e0bca3bfc6510575) (ReplayFast.packedGroup 6 0xc86252849914490c1e827830724522ba2183c321060e2e32658cbe506362b92657cbe706422b9a4cfc99f0942124c512430995ee0c245644cad954613745164b8f86420c1c5c742df8d5a0b7a43ac0e110e932ae1ba92b6994f1b2c2b44ca18152167a64fc5370a6a14ac6f84c9582aa12345b4c6c916d12cc605980ee861f2d74559830f16612da636686d111b90f8e2d383e28e3b0dd414943ed87da1c724a2cb69128930fe18583231719132642f84c880ab08442c7805487ef0fdc00a8017187d2ec664a8bb106462b5264ac319062e2c221a9c1d906a5015602a82109903033c7db46119102071404f802685e719b47a1405580aa184474882f298ff0cac15586a096e30cbc3de42f384d6325419782f293533ebc4d442f3990232542be858500aa164430687bd02ea1844306860b04da004406180d521fe31fc400838f013a0f54179841710f211646ac8b711051320602a826d002232043068952992b476c02a4c498d424c847b34975993222ee4548ec0915722ac4ba8a1e91570c5c45545e58c2617942f388ba987b0f9c0d3498783ea261a02ac2110c1a0152517c0cf10ed27ee990928880ab27ec2c8826b034e09b402a86f109e2138c946890d1d822b6c5ca8bc1017e2ee24fdc84100a90e661cc82310541276e21a8ba501ca0e424e8c6dd261525d618c8a2e92d725d44b543598f020d624d6c9db13f62742085c10b1b0d265616982d10cda070c2d38994814302840e249ab86fe238446e497b84c24c824adc1d9039e26da49ec4d7181d21368498d848edb3ca46c64759a12636221c2c95b047225ea02ac055064f1834108431f951e2a7424a8aa280ab08442c7859114ce45e42c7859104d624e4533826d121a0c7c1938c950c8a0e142be85910b0a09ac13687590c22182c1368011122626b4366866b00aa1db494443278b1e1644308860b1356213c48f904a863f24342c7859104d624e45338327063e0e16427831104da0cbc1c2431f84da15f42c885850c22182c1358261002207a418f89130eb349ec1958385927a3b344bd431f826e04fc308826d00221b343358487109a01549448953063e448c1108385004d0156305826d07aa0152193c26d0b1e09ac2c8893914ce15f42c286110c1600444d5884f06221d64489832725a23ba23acc66b09061d624d5c26d0b1e09ac2c88a670afa1614308860b002230f448989ab18920cac1594c3d85322434008884d193e30f4061928c987b30f45314c9f87ce1d9c61e893b137a02c45104c3da12630f2624c29720e64cd2616cc49054e30b264dd28d1d1e1ada64bc2b5211a0aea64ac3e70d6e4ba49464c93933e2b8a647c1c32655017e02f931696e304e424449ad8a46213496784888d6f26b46c242f384da004448986cd0d6e3eb41794acd959a2dc2646cc4502ce336a645c461206531b69698c6c984b30946a74c8182ea3b3404d81dd12451bce0ef86f3068131fe2f4826d25ca200263ecdf908ee382a258c1ed096131ee19f88fd0da531d60de8ef498e3156c478421f843e096a16bc66d05ad31b68bc838b2252158c16b4c698be6039c12d4c6586c2030a4d4cfa70a4519166978bba87ab030c232864510010156136860d00aa0aec15a8137027e0a5c766916705ed015613683d5056e01542da82e320e626a435c846c80ab01544b4847287ab09b409f88010186390c1ea86b69287250c20d4c638da6157c33a4c5b8cda0b4a62cc4590831315e29d867d0cfe241a62ac5c1154516c62d685b11c8d314653685c114e1311e19f833d11fa41f48f28e250da60b3c4564c4386ea0a5a61fc1931101031604d80c486cb0d9405d804a8c8b027420b463f9836127460344ff8c8a13fc31f4c3d99b2310a61cc5c10db221fa61bc7790fc6308a487c13f121d232e4658c92854b0a946bc407780ee2d7a402c0f7100930d604d8c33849e47fa615cd1904623672612c29f1b3d292624984a11491308e2e085fe81b7036c8d24c2182320bda49ecc830476360249cc93912791fee3fd93212039307e5ab8b5910d627925d2c80908612e0e934833b240e305a5b8cc2117060c3c5d944bf8e32206225bc4b7097e1062567c519159d2da65e08b9506362b6a1fbcc1f07210fb61529234830b0fb41fb8b70822f045c0c24971a4ee33024a9c95312e11fc629a8e188f7b37ec93943158f7a1fc2189c313166e2acc18d8b5c81032ae45b48b3f01022dca189c313174a0c84569431386260c52610cacd15ad307e756855e98270f3c71c43f787ee32da606c0b70479301652c849514bd2fee1bd83cd0a450a360c4828c920b1b444824bf38a0e3baa5d7c48507652eb60c185e70ad12e9e3768f7e86530b941944b8799ba0a746aa4b859e56205a5bdd21b06eb046408a81c486af0dd41ab45afa3aa18922d5c5ab0b5d2de622b8ba696e332941f88dda96c30c8c18b8b44969704449214b0d8dde0b62581c4db15d12bfe3608f94832f371c65f819719d52be628885090a321db2570d1b30309247615d891d056d2b66795832a86eb396c1ba4acf8a161732562d2f1083129464048436896b12f425a8418942315042029070939719b4410491989da2462144c1ed051121de18b887686a306f41a8426f839a09ba07cc09701f1268e2b18e3a80e30e8403841b789b606da095c62b025511462f984509333)) (q (ReplayFast.packedGroup 6 0x228c3094d81841e05d26bfc0c91de135ee23290329aef11741da4d6d8416015240ec58f0d0101461bc881d00a210da6b5c3790d961b448bb4363879610647ea8cb906c6217a694cbaf08d1321669483bc989f462c11b8c4e92a325446424d698c8e294260acff31829359e883859d2279099e92982668fd3099c3f490029acb1cf43f5864120ae18646b746b58dba1ad26b1c01d200935860228079028115ee27184470af613dc36691849abf28140588ae681d3015c0744afb89362bea08fc1c1023d35761c188609aab492c5734d5186d2012a402c0791009353636493409a97012464f4d498a82421264fc53d06dd2ece64f8c4f21262eca6a3c09b16e9350e2758d03836e371a625d29f21ce18ba06cc38101b12ece681880718952b5e5878bb306462b5a6a0c9fb083934e694f85410a3a439c4904d2b95ce2e7c5ec80bf17cd34365ce8ae517ae02fc5f24d058c5a11ba669ce17199708ec66244cd95ce2b7c24e8a20861f133466940d98b3e0362184c309061d18b624185630c5a19d261fc23b1a191afe35f867a94b7157c1c8499981264b724cbc26d0ffa097c3c94993a31a0aea473c1eb00ca009a3c7c2311a8118be0048cca878f38dc75a8d2c85430ab44904233989e0a8411988e6810f3b547a186c90c5e265c1a04079a3b2021c07d807883bb39044cc4079810e077452d8009124605d409e8c7500f21e3c7598e7f078e09a461f8395077a0ed42c1839325ca1b3c17b8fe505fa264a61fc26903ba01e473f83c711ae222c0ee8e7f14b601e41e388d704be058c61f820b1a0a36b434b8c4c987f05d409e8211040e144c8aa89939b5a38747e1431d863a264a46bd0c520be45ca26dc8d71a56136a46bcb5d11ae2d5a52dc26914b604f41974623987e2ba41868ac689771a84196439b923a0cba043c0871a710aa6134832e83330aa4311839b03310f7e25d83de9a7b13ac51f4d3b967e0c5c55c4d238d9a1b1c48443c7810e0f1a45ad0cb228a19bc75b43c79a7207740bb815302aa05440e18d23078e0d9c321808908c61e3c96b8269116923ce0db882c916b09b445a8c2a878f34e402381dd02ee054c0df8d2304d2097c1e385d5017244b472288f304210f1e00483c7065d34e60ee925102ed034e289850b0b2a034a587c319062e2c3a45ec2e3117a466226dcabf09b62dca69bd03b1d8a08a434e84c0933326642914c0d8b8a30323f8c1f121da1fc2698ce15046234f2691c46714b7021c0ba44a782aa129c46883d30ba922d68e5929f11692346205893d2046126460390fd17fd133627684cd21d10a0614088d093ef0a0452d81d113ed047e0e1811f10e931e699087bc902f08c463c47fb9d2a1fec40b4a5b8502234452d4ca78462348a45fc65b117d112e00e844b1255303e87b909482133f8c0844b618b260ef2584c52f065d264e5b089929523303c548849d17fd23460ec88d088a712d422946718ce24c6257ed125143d282e7598c7501511f5e3eb82f29413282c24a8a08820733ac70781031ae1134e08f81b902e508563648ca6836f06dc10a8af11612134c57e40ed83ae40dc0764d2f945240645164d2b89b2137c55c4935a4620a944f747d7913e24d2051c0a30f71095612a87d69a5316641da457f90621a242bf88249a4f18344374d2597d63eb46ac4d219942122a51cc20b19c90af636c82bc90c32da46f0428da0f621820dbc1b71471008e011828c96cf19bc5b34d1f8dda1cca68dc6dd1d35087e06f821e88a3039c22842598b5a096242dc1ef10b520fe315883e90fb217c43e48a7872a229a09cc6d1027126762d6899c913707ac44d489f83de227a2a8c1cd0aa125964b28a66916b2b3c3ae86f71169345e1528d10960317441b08b0091f317cc1bec37d11f12c062e883e7072a0a94426493d927a2c1c58784cf160133c61f6827d1ab12fae67883ec86fb0df45f54d158d964102650c1bf03863282689c8f9072534468498dac9a1302c455c4cf7a29a070c8074cf5801a43ba60acc330da524f649e84dd09a23052610c5a71109066e1498c210521065e0cd819699e716a47724487890e0712678d1551ab1256e0ea895a99cb08241de4ce183f609c266fc0c318e731cc3934cdd816a273a1f1cfc31909096612c91a481430f8c0508c6e99b3082c9184c73846e08b46394cd784124ca266ad23113dd334e58384d5181d0a961528d9e99a307648d44ccf9c3e35f2266c4db099a2c02665c8e105ed331e1059178998322944f74bef876e42041084a3997de28e25b3c37f091128de2ee85df146d0e861d08df8803300645b34cb986f617bc2184c93886a10cc2f783908c6b18d408e8cb8933f267c6498adf092e2882319ce130cf2383a147c633051e23b265cc875196f202421a479998ce11543cc4c678912122c364917487f300e401a8c668337066c1fc4c119c96299a5fcd2d31c722e32570cb4b15c12fd60078dfc97d721d421b4b2790661322535ca6b093e128453e48f9804e21d447c4b25860236b2430c011213a218251fc469171e114a51ccbf909aa3042492c925164a28e451f4b25924a2c94593419b833606746334b8fa45a11ca151cbeb17e90a6e77482a30536334a49ec93d18350c265c78308947312542518a38996b13a42394cb3837a40ba248c5130e1a12425c6cf3b1c964202512c49b17d9) (ReplayFast.packedGroup 6 0x1e4008864d131e157446785230b5a3e9c1068eb2931f06ac835930d0cd201e47ac8ce0919f15744678e468357263c37781ab2619263e334898e868719a498680790686338246fc6cd11bd29ae0ea81c915e127ee12e8b1293eb072c0e68a5700f227d24abc6890b12209245ed07912ad19160ba808312ad0ec653586448067164429e89fb06de003c1d8846125be116c233858f0c1a09840ba8a671c96254c94488bd26421f9401949fb88c2183420e860d04c227ea5fdcbfb196d36d68408e4b1dc535b630685d1082a1184306853b21ce4a7c3ae91cb1c8e44142ca839505323f0c4c142a185420caa12cd00d264209626aecf3b02b2239a221c003088535566ae8c9299a32c148404cbb809209f265cc5e900be4d4a35ac4d70d261dd43ed85c10d6930e653b8a7b144626fc61c8a7e8d771aec3584ca780fa020c3ee43c59aaa40948578a2886930d2404983c495fb14c481f4101820248cc57e4c7980fa020c013444388864192370cc791b6913de27b86e096d32da449543598df20d6263fc1cd213d31e611c8ca68f9f479463d46bfa23a170436c8ef6848f177c12346bb8d761afa243c4110185087e3e78486803f007c10f4c6d8a724982618c1c11975155e2d68556810f077c0434c0d8646303260fc08b1e8d27de0218dba850b083c6b6418983120a12140c9f709da0a0212ac05d04a9036e13680da83b7076c2768cbd00f233424edc80913b52e0e7378b82907f14ec41f4bb398fe0cba308c1ed0c2126a600489a88c6b07bc31a4491a102124202fc55b00bd2c5e13680db1c8217324c6c3bf1e6d24c627192b28f9331b47f144878cd2202a23fd079044d078e2c5847e82c31b7c36c8be6820307240e581cd1375036e06d93130ba1036e87391070202083c34385d10a8216a40f1893104d21bdc04580db07ce01e42db8b170172029c20c84cb01fe082412f88fd23321f240b0868705f648c449a919d090e175c65e89391f0a30a460b4935984a21323e4c20f0d0e022c03c917914cd078e1348101220e078c10782638d0e24d20f1c101041e022c2e881e3111601e49a38a5883c70a642a083e7164904062d480db0ba20f9c88380eb03c60a6413190e70a0e150429c83bd218a04044458bb32176092c3e4801526ca081a131c5a9220e01e412f82272332005444290e7253e49841088687040e394c53341e38552441c2d4888521ce498412f8079044e33d41f68687109d040613181e3200e0402437cc7908351f7e2a087de8f1f263465f457f8dd615fa2c3c64d0b0e1a1a370c4cb083a06da309c78f1c2d00e601780391861145e28b86e10dc62e6a28bcbdf0dd22e7a23cc2d70bde10c42ad856704210b5e16b85110a0e17346e882d70bde10c42ad85170a2221ba1c3c52b0a6e379216bc5ef086a03840e181bd08620e1c7548cb905ae11e491742d78bde10c41c38435037a070c07082d708f305cc28b87b885af32e428385ef1d5210c41c38435037a03846eb90711c02159c2ad85110386145c16b8dd100d203241c185630a263fac5fa902f08f2132c309911505261f9460f44798a0e41c42ad8ebb0382131c23c4dd78a2e106c0218dd69ba317bc2188cb9070610d40de80e11ba2145c3908a669bb3278c0588ab09baf1c840474dd5857604ce0998fea9ba741c40218d35011d37462f78ea9086a38e40de8ebd0a5e09c26e6cebb267216d26dbc2b721e641ca1ebc44d07ad2c0e58184df09b22b8a581cb0317c134ae6af8d2a960b394c44f917892332464582492982b60b42303c6cb0da2181c49444339c461eea12cc43104b210ca6d6c24b0421155e1278556997706fc4564487890e1b4a0c8c10f0281063e0c8818f1b59300677183ba97db11a42418a3e97a7078c1a04bcb853244041f64b99a0962132587c3ed13dd24ee544848091d30acc23382b4919736dc98848c99b82086c13f86d10d9e474a10fc5230ed6087a0b0c16120f10cde37783368037006c30686f10a5e13e40de86872122426c13682410c1a004423092f125f22a1c45d888b10aa320a00dc93b0de213e40de801b0a820dbc3ef87991282002c97c88c8803709b400d88bb0a5e138c69586f10036424484d826d048224ec27c81bd0022232c22b92f118ce2fe497c914500a9232e13688bb0c1a232a00dc93b09c6424437884f9037a46b44748609003523a684886f109f206f430685d31282169c97c8a8706de23a43cc4a87a33a4514862401b8c1a09b42848541233a43148a28df30035296645584a515ad24ee37884f9038e46b429784cb04da16dc2718cbb1276296445584a509362c3c5d44a5994b2129424d8b9917d929665438a591f26478c5514a5994b2126452f4a87950e126454a4b99894a126c6008ba92022302a49dc88b1a5624ec24e8bb717962f4c8088b989b8b2da42444dc3837a070c0b949ff940a27fc24a8a009b830074006821b030d36fe1828f3a9b7b0a643244dbb80b60eb40474791900a1e426dcc241082a2d0a6dbc40f0ba136be207898092bf00fc8b38801012e393c6f948dd91ba296a460c0f1118227da225d1b10896257a6d6c02704020a5a6d5c6e30cf536360ff825a9b1307f41384d8784e234761288210983708bc68e4b079836389c583475988161d62187c30f21d1360e18e88a49ad7398481d8fec80a335ac02846138dd6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb43998ba715da2b0c90887770ebe3f6c1398af70ba24454559810d0b8222da2facaf71eaa288c2978ad30dda17ec5549211069a126c3ba8aeb15da1f6c2f9866705b21b4c8e886390d1a0c4c2fa45fb9eaa288c036852f15a61b9c06792bc8b0b16144758af08b0b2bd42c281df011a39fc24a8aec8b23163c576826d1d7a4b7c37889d5038e079c26584e315a62bbc36e8319104e1a4c7c987730eea16dc3ed88db0c7200cc09790c10bae212457a458f8b1e2bcc13691ad23263af496f86f113aa040456981bb0996138c41386dd06322bbc3bd87730eea1a4c3b887db0d6618e49758af51d862acc2c887cd0bae00cc0974591a5d62bd426586570cba1234561843b236a4644564458f80a22bac2978ad30486288c2e081d306321e144ea93110996138c7c98aee8b1b1b642c687ff0d7619ec40886c30bf5163636c87e1101e4c722c2cadb0afb127c2978af084870234569824315ea4cb42be92eb08be05d2121cad30dc619dc03c89d503ae0cec3bd87a90b0a0dc41bc824315d6446c5794585a6be35dc0ba424395ea1b8c03c89d503ae0cec3bd87a906e20de45758f710485129e8d6913500d21d6c57986e300f227543da84a70eee1de457587ff0fc6014456d926f0ae21b0c33d813d15ee18ec559457d95e63d542be87cb0efa01e44ea81d71a362bda2bec07913aa2bc43338ef3234e06da253c1d701a2206c40c858d0d7a1c4c57a87a30f561da2203caf700f227543da87790fc6101c2b58c22880f01e44ea87b50eea1f6c57b81698d0e18e4161410d8b26288c3438465021a2b4c37790330e662bc424b8aec821b164c3438121144648443bb872303a6119c5b08069095a08240b4810d02b206a45bf437783720dda201c0410f2203ec4009167012e393a1c5c1df15790a165a985c116a1019e53392130e1a4992019c2850066019c2c2857d0b2218342c7826d0022398c22e80491082299c201840707163b3409c4403806616442c28e630c1a09842018942857f0afc2528a24857f29f424c8a7480670afc0194403880635021c5c26d0022057449583cf02ba12340e192f8857f1834142804704da390c615417186322a8a033c285041e16442c280671cc605d2033c28506da019c10785850afa1644306826d02e20e3c00a82bf017a250c0ba42bf8afa1644033817107161614136801110c21d9c142820f23b609ac20390e10c1a2dc20b8c285041e476c2c8858504d646b42be858f02e220a465c8403079623440ba846713f905c6136801110c20afc0fa83cd0f7205c497c4067841e129c0dd8066894f05d4142859108ba04f402484630b0a398c13591ad0b1e05dc2538439254a0cbc6be406782ea0a142c8813d0b1e161413591ad08ba4d7c414846708c6398c105826d002206f403387b907a623444fec32f199d15465ca8bc113fa2edc56d8bb9176a03442a849d3801a0054411808e908f05b445e40338c1a083c105826b0066211a4bece4f03d21d3a4bdc02f185d237e136801111be22c2423d28910a2254a3dfcdf3007e48bc8b387bf1cf10b3e16781c487a30f444234959897a21e400e873506e924464a9838501363fda40ec97d12b11dae1388187010608423b2c21104c247ea338c671003d00ce108803300a91cd6126822281eb08fc07a876a897b093c8f244b9a4ce301424b84a317510f7602c8fea87b3369414f8d52851b1d9413687df0b4e24441d9805b051a22548488011010a0f641ee83931a5212e425e8483034512e67d1884a87b31f7c2d3891107662254848909b06f20f645c7834287b30f6451f428d84d61f7c2d3891107662254343828d2232068c4bd832b065e0be44bb82ab1a090a361368765051a1f7c2d38911112a0e5425c84eb0a5e0cbc104829907c6366c6cf80351f8619e439a8cfa8ecb1f7c2d3891107790d0e4d885a0825b222c1368b03081604b45f08a0115c62e6c5dd80b10dba3d6c06480d11de22f0a096c40b1606222c136812d09ba281c5d08bc101621ba47ad80c901a23bc45e4412d83b6102c581826d15d2274c5688adb1a361dec38c8add01e601a409683430dd619448ed881d133d0d0e8ed83c4825b222c2058ad116062b6c57486db03b6346c3bd87191afe132c136832f156204b41a181ab02fa267a1a1cab104da274c6b58ac1261e356c1a1412d96062b6c2058d5f092a2b7c0be876502592b7613689d3019203447788adc9aff09b44e9902d1eb635fc56e49af97c228045718b9b0dba21dc0d989ae9bcb09b40088d270b8e030a6f1c55b10564c5a2bdc57b0d92378a3fed13d18ae1ff26f1c6c7158d37868f08b590b8a2dda6efc95321d631ca050c7f9014206126eec7b523ba446a440c1d725510e36440838c9bb7198c3424c37986e209a491c03f1245375e4338eba8d1f02343474dbb9046004a1b2c08b06c936362e08f0698ff1b8c9838c7e86430c84266425384a609c23f8ce5f0fe133de67b82709a1f278c59a8b5122fe2d2267bc5f11b192bee57d8a2c999b33dc1384b8b93c62d2459a90dd16a10b5e16b85a126a52c4e2e887f887b706041ed4ac79fea111c942498f840e34b407e80d4919f2b9c5c58be3140a3a5c59045ad999a0a74687434381622b1a106c0b115c906ae9868edf068606ac872898f041a05d21a1c5ad035706ac83583428b5b3b7c14581ab261a) (ReplayFast.packedGroup 6 0x13ee39e873b0fd61bfc28084fb0aee1a9c35285490a963ea2407c55b01891ffe21a8c8f13b51f8641187b88f9739ac1048f428f57054c8a4476983be0e2c6e18b7a8ec7016c8ce475b803a370414a47238a720312386c2cb23f5198618b86608d7b337408646bb83b60fac56a46b9881a39da23dc46719b50a0e8b9884c825313cc22b84f90d923adc232852f050644e42bd805102160e5464d812906270a64426428388c213ca094c4cb0626043431c857b050611ec09486b888f72cdc5ae847b16a91ae61978ce28507295c53f828314ed15ee271857a8d67144428480c48d5705547d2468f951e124c54e465f8dc61b7460e44cd953e2f8c0368a1686430c8457d84cc874331741d08e0e8caf1b4c17388788b2b12a46734591814e34dc85c44ffa0e2141c2d0424185564552085c59525be13a42ca8ebd09fe06f40dc92df0216164484d90910482004429f92f1217a18bc0548dde8b2316442ca8ebd03ce13fc0428657235a4b7c120810b07620e5432f82990d1e08dc1f1468f821635e232fc687063a33c466046578b2a3af40f392df02160ec423084630d0e18ee1f682bb1b0627ba2cac59109fe042c7538209010a09c4459859509d217422cac4ff002213c43658b010bea0b6e2e8929f159e2b12085c4ff002214bc31d85d121223af40dc832f021614fc85e82a082171654297863b0ba23af4195832f0372182437890910b220ec4343810b0a820eb423188d30f32247446f410b87621654297863b0ba23af419582db065e0a6414681bd25f242441ca83b323be11d432b846f05563f0c085465788b2120c15b82e7034518ee27485948bf7260c4448c1a8b2b13fc297859100224b7c138807f04122c2427884f30d9606f4195825b1ace370448788508b230ec41dd8c6d077a22cc96f840f1d7a06f437888a304c21f7c97c852d84e6084227fc3b104da022c46583bc876341d4989907509d20ec222ac08d1d650ec630685390b9a439c29784f3037a0ae6138820b0b3909ce77184831b690316019859480730ec407b80fd00720d8413683ab008e0314139859104d24574899927123e6160c03c853d06562484143827f057204e424484550f323cac4794273876213fc988827289ff118c15d42738072258c04c8361076244cc29e80090b0609a408282731a050ec6632803992d200e401985fb0762245c75443b1807225a401985fb008e004448b8616807300cc31d853d1c8a00e41d880470d72083c36686c709fe480c29683250a5e00543d8801d0b2a4c7c756865713264c94909452d8066087c2ca44ff84da01e405c8f0b0b2a156c43643b1807218ec107853d1c8a25a435c80470066402c89785950d92156c19f821f23b646c41d8931110d90ec68b38801098e36cc15b421f8172026c04b8cf6807313fc1078d9f20de14f44b486b90b020ec401c852d11ee09a43778ecd0b6a209201cc677008e0a6415b8039236e23dc2da809b043e36da296c6b90c7625a414c845d055614b21d8c63b12d21ae414c81ef00220ec4134845d0a5b0cac16d890a89ff1b2c368853d00661a148e240398072367427f87f70e8243b227fc52d09fe190435486191c15195e22e83d3100118ee8378d9d047235e230bc431086a017c0ac88748bf714f48d18f3f0b2917d687f8e43030d164620985d08b1f116c47f44fd8dd613f22c2c8bf14a6197c54643b183de002400882b705510cee2a085a706760ec433690808afb15f46de91048afb18243078dbd1205055e1719117125a146414a9151001e055c42c8e42894f426c7574499818622ec197888b1905101e1b08ae0878331cc06d8952876310142a081ad1282068a19dc261035909ce17f831d031a450c29182211f4d099670886ab1c250806100892884872fa494383b0847b17dc2e885c1021a295c89b87750e8e0c8c12189bf018602c411e82132511090e2e0810d13ea295c19182431f2a1b047ab4243899613749888a78821b04341218aed04ca1254578426584ca2b4c08686e304e6288c03c89d503ae0cec3ba87db04862bb424c8adb23f22bdc55983130c764b5c26584e311b62bba139c10d048612745764265821a090c57686770b0a12745114243821a090c56d826504e62b4c08684a71446090c2528ada84e7090c56d857d0219099624f8af0848704341328af104e6090c2518a2284e7043433b82730b0a288a139c10d04ca128c57842658b1e2bda086c3c115a609cc511826515e60434908877b0f8e128456d84ed14d61b9457a889d092e2bb4333858709de132c0db8ac7088e2d9c42f43c195ea1bbc1398a23021a125c576866709421a242c98ada858f1a7c75d427395ea06ac0868af504e62b4c37781df04ba0b1c56d849315da0b64996845f26990b1e04685930d1e3acc75d88ec84e72bd4132840715e50996135826515d62bd43b180330dd604343448ebb0cce2bb4249849715b6288c7e7808d0ec9099613689d5021a2b4c374881b00d22bd43b18ac315a6043473787770ebe00cc375873315da185c163410d95ea2bc4086803304da27541398adb0b222bac7aa8a2300da074440c87130f46034457b85f515a6099455483c11a3e2bb22fac6dd25791646376889d1d7a06f497c8033103e169c69342738b222bda086caf515e243245788af515e627542fa8adb0b263d54511852f15a6)) (q (ReplayFast.packedGroup 6 0x4dc08c82b290f3156c39148718b3e2162437c4df10f51af65fd8a508d4b083c88a4095812a2cc2342c6670ca21bbc34246598d7a1964352486d867a09c20c2c3e701860612430ca8b0b822a3a424cc55153d211633a8906906320c4344484189964b5a41dd13722e23cda417d069070920a626f913706363f1a412ca591115208e2888986903f292c404ca1d09ba293a16fc02f05bd0f761ee8231047631da3ffcfe91e851ff630687fc8ff3092c62347e78c1a315a0c3c00d030d197e373865e89ff0eb427f4735813e1cd2318c03d12f5182e0e489f48b5f06e461845578c16155a0f7c5af0a45063e0f7818e88a718c422940d980160362261d15f09851f361988b828b0f35b44224133802204ca2bfc5870afd1f2e1ca8a868edf0e5446b476185322faa051c1ed01451cb639688f88e9f09fc168474d865e0cac17382b68de71804165865685e30bc450246f18b423cec02a46a7966a278c7388b4e8d4b02c44f24659816e1af2301c0b5016e27621a9caff1851014e1a98f9b0366014c3e145e581623c6c15fcf03205908f62e0858c845f08bc53d8a7f047a179453c8a7f045e29ec13482bf137d073e19181cf09ba17046c686c12581179608685e5045e17444df860314f629fc61c80c30b8202c4314c4e31991180e53f84cb206608bc11e8a7a8bcb043453f852f14ae0c6c89b822f14f64c4435a84e314ed13f632c87cc845f09ac1178a7914ae39bc3bd87c70dd209b44df81d7202e13ba117c26d137e00cc27e8a7304c228d406787d51cf6295c1178a7d0dc617940618c7305f63d6a2f2c26d137e02c408644fd84da26fc0688a57045e29f43718877021908be27e803310e208bc37885e489fb00cc438810b09f908be6f2824314c609b44df826104d628d452b822f00d21edc38b8a7f0ef2209a117c60d2316314c1178c3b1cf6401400a88f48bdf48c456645eb901211e43ff42bf9ed20432139ca091419090e2e8826d057e15042e985a50fbe09ac30685b70216090c22e846708c613049188687141a2fdc5f88bfd1746076418c901a84870afc08585d10c1e15042e985a3217a09841ca860d0bee190c1218209075a09cc6f2928a84e738846cd8d9119fa14ac60742438c860eec1088c8d210209cc0328887048629f215fc5d10c1e1824306854120e2398c1b7800b04c208442e99091040e169496c8b0502ea323415f8a6287f7026c9014187803a026c0c341dda53e439c0ee42478bbe1c4c38c8e8b0fce091c30181f307f513de0e681d7139d10b6232864d0ff239d40c243dd999208bc6a2437b8dda1624723871e810302042778e730f822cf45a28aaf0f664872184c03d006a3292087c3ab1bc500a6014802f006a309a07fc03d006a32a206ec16b07b9029643a8027014a10d2014c0dd011600441fc80290b2601fc88a858701123aec232864708be119c95c884b07660dec43181f51362216c08780ff0dde09ac12e8309065a0cf421e8d63264213dc314430986820bd40de8bfb162606dc1848d7c81ff119c232897d10aa0c7421684191a0503761fc80290bd6083c06e911500f203fc3a745eb802217ac072817b011d17ae00885eb00b6023c35280a30fc2193420845eb802210dc36886cb0bd617bc4ab46a58d0e004448b8435086e274c02d91ab136a004c75b808e8c5300d465f45cf863a0cbc6bc450f813a103494187310a1e09b400890910c51143e20685a70b9e143c84787312506027431440a5814a0712329c6d31d7612c434246458cd22082311c6471012391a2bbc27104b60704150454ba63e3bba247c1bd25a9112603e87e0882315243b7843519261124404438d916a27da122d2e318e5085615d88a50d0e2c3a089c82f1075041656b888b093e2ec2012c1df0012044c2228245091e044c0ef8079004a05ac49b4025891e044c104906b041e077c1a086cb1d4e01e40048dc306ee19143cd809b013a4b941c68215004a030c8ce836b0826104408288d11059123e75381df02ee05440ba8e8520d6009409e88d71052119c1524445801a248a089c02503be0024089800b088a01040248e8511ad1116006800b1b861912089c6f3088a00940ef8009048a044a222c5d112a5091600a807d1029044e3798113048a142463990e712a50916379902b12a5044e379906b02261acc442825d10dd044e0ef800918e6467457c8ee504ba22f49908155192644a2012c24503be0d04364906b004a3adc0aa8e7f091e05cc1078209268a044c353907308be356415a8cc0804b077c1a086c90de601e43e58025027a476c6e18377229e111444986531886312c48842f197ce2f7c5738f6917c500960ef83410d920024753906b0e421f2c00e807913fe097412286f305e21a9c012857708162f9c5ef8f2517c50bc64ff82f111aa30247b48373119d09162a581df06821b1c3798ea700f2002412e862323b601a46538fcb0489152e83586a50a9509163a68761111a0914571832317c11d865f2832315c909160ec82448e9b2a9c1918b22848b177c0678e2d1eea0912353c1df06821b1c004817302ee329c727874d013e0bda352c1df06821b1c00483070aee05cc0bb808300fa329c72782f505ee027c42d457783be0d0436386f320d606fc0a9814f05ea486c149931f2461152e65789ee8a9305ec6e1418b831624ba280c0790ec1) (ReplayFast.packedGroup 6 0x421a1d7c2670a76156c06283af188a15640048273085a0fd46bc846519b6059c455442d84ce14ec2ad80c5075e311410583950012107413983ef085a35d45928cf90d2e0a643c888a0885b22ac56b81670946336c5d8846526223b32004c3d504ce116c3f18009083a011c41a846104e610b4988896314cd10b61ea9203083910ae6c88d9d1b2e11dc419441d8ab2254a1fec3850f26254a1f7c55907090f9632e8c7e87ab15641cfcd9d185608ec04d8c88844b148c0f786270c560cfc8a0822507090bd627884f30d92489a133c03303da19442ac827304ce1e4494441ed8b0219f433f81ed0b62255a133c267041e3232133c2730ad60e7c17a826904be0f542768cbd11560fbc3f483e504cd0fbe53081cf143d0f5652e8a2b10e6137455042f58022160433e867f05ea16ac4ab42f5873e00441f7842d0ca211341ea820b0b261564139853b05ea20fc21543d584e615ac40490d92226177c52383d514610bd60ec855904e614ec2b5869f1c8e188c2eb83fd05ea15e426584cf045e3cac540841d01561bf2226c39f0ca2164c2ac82730a7626f44dc84930856270c6638159243510b632880110b0219f433f8957073e09cc4ad83ef002213b410585930ab219f433f853b0ad616ac527842b107e1a7c723862307fa0bd42658f2b144d10ae3f284670f22250c216822e87df09cc550839f04e627240298a2a87cb073c50d43d58b0219f433f84510be6194a1cfc65104e60f541f28a99153a0fbc13489c7073e28a21f7c32f07a90f96297885484cf2a841338a4087ab16042ac867d0cfe0e144a98c350ca50e7e12e8f6d14750bd651b90d685470e7c6c842739b0209cc2ac846700f20f52139c53b054609cc2ad80c5041e05d433e867f00f20044431864708be16ac99689db262d0a8e1518559041630fc63542a384e607cc107817508ce0154151813d0a950a8e1078c7500f2004429d8d69041e05d40f9930d1c4619f433f827308ce015415191731d6601e4008853b0ab2160417a8e470aae24841f2883108350f9623383e5085a25121f2c02505620cb217ac5810ab21b3c25892888547119496b42738c86119c139820b07c909ce32182f50b26083c742845f03be05dc0a88c7508aa160c12e8559006601e4008853b0ad63b3499084c907de1194819841f190a043421a85d7036e0a8c13990d9016214cc66443e58c860bd41078e6b1c4611542c1855900f2004429d892107ca01e41f380c3027a0cb43de43e59cd6388c03c801112420e540b1813d065a2074370903d12d50bd6321893f0a76190c2c9888508aa160c1078559006601e400882f5099604f432a9087089a210437b81b7123e0ed42108417085602741f248418c86164c29d888510820bd2442c2af22110bd62c9864305ea11946be42f588aa14ec09e865505fa189c17a487b9b56428484f48598cb631fa1abcd851b220d5c67e4833980616fc6058a8f0946301a418c5ab10c5205e1df80c68b1316249a3416f98f205ba26cc4d91c69203e0558f608967266c4d284b31ec9202e49c880b09461a647c98bd4901729c47c98a688d1f20ec90e84a91f2512ae6518a2d14be2a5405f8aa2826312ac347835f026120163ee82f688ff16a423f43a19c1e0e8484a8df88ffb016c52d47fb9322104c63947e79a720caa3f1c53d0756203a3eaca4b09362d923d0c5a11d6623c238fc7d126711c4637788308dc71bbc38f45eda0f231e22acc7fd0ab200cc2e883e70b860e5418945c3806622cc3fe45598ffa00cc2c9910488fb0e7c388847c827304e4482855887fb17b448b85f110c5014e26e8052811f2fd46f98011011e202c43a805b2601051689d87790fc61dec3d08719062e02c48bf86e70b8605148fe8f8f166217fc2ec80cb0c924a4472883fc8c6f198c31b469d97421a74067826116451aae9508ae88d3b1b8c43b8ae88d33128c5f046818412314a303c5090a32169c5d244718faa1024699427f8d321a746eb419b9c2e08ec40b40d997ea12b205dc6ef0d0102e624f920e811720cc3554027804e49645a140278116009c154408b8c0e09b404585390eba097c013888501722b3c2e880db0176312c58b81b90382284c0cd925d041620148bc87fb08e102ee13685390b26174405d890704d24c4c37b40bb8d922f4c013860704da221405c82fd0ba20f9c1ca83611a2d02e62d285191c8e3aba013c26904da174404585390b2609fc9898027055a4a7c3f380b901762b3c28e80db05421bdc4b789070402082c06c855884ff09a404587e7021609b429c85930ba2104c0138db918422b3c19586f71e5609fc48347e7804e1f9c04480270fce022c509860704da14e4442826904da1d7494f85d101b64c4c1b0832b12ee1bdc21e88b1120e0aac2378483183d1f9e0458a1304da14e43ae80db055a09a447d402784da30842e880270fce22cc6b684188fcf14e406d826d253e022c0138a130c5e17441f3839504d20bfc60f83ab1a2d009e1368c210ba2105420980bb0172009c15d82b510b609b42e883e7159e022c1ca83b504d20e0451f8f2b05fe345a13fcbed0769009e13687e70ba2105498880b901762b3c28e88850a72022c10582690dee241c4b0885910f6009c06c855905a209fc136851d0116174405c8413082a4a7c1ca82ff03260f4422f8c4119f235d4450869690f7))) (q (q (ReplayFast.packedGroup 6 0x2a6233820b0d0d024e087806508ba119c02480930d0e164c6ae87b1193e0f3c5fc409388c6119c04980a9101a2f9a0a9c0c3251102a602481eb08c6117408780650ace0d9c0dd80a902a606420ddc85f1095064623181091b31054e2b3806508ba118c0f580490a5e13c427986c90d8e06e40dd826705aa212c246908107223b8c71c8361217223ea087c0a908ba118c233809304120bec10586870776043c29784f109e61e641b2931125be04045cf86d50d8e06e45738bc7140a2f8c5f38f27098a3df47c08550821f0eec5378bdf14ce0754244848b0d9a25e40df8be317ce131448d8bd8821306dc1b0840a8153082409e845d08c6119c10580a902123a1419741098ace0194233868708c64b5c75981eb07223b8c1b3836107ae0c3c6cc40a9a5ae4d7c34383bb15ce2f7c5e88c7d09ba2f9a049c2090092118c049845d0416119c0f78687022202a43ef8bf9098604245ec8bd118fa09f496b9026815311742a081eb00920eec013833b11ce0d8485e80c314160644054825110ea36d2049c20b0562367c6cd829908c616dc1048527188a366427d9290806b119c34340059b0a33f42338029021e024c0a98211000a334c87d8612800b0aac14c852b000a186430d8278800b48c4320854f0fda1fdc3f787430e821bfc3f88573000a00d43d78737047e085c2cb85bb1a7e1e4c6614153812600a41088403129d024e087854f08ce00a42318687246208443ef815308ba100c26180931c26380c7068cc509520fc45f8897f06c2036c67988af1c9e0362049c54105461e2c3d68d971b32364c64486190952024c1f88bf1078611041b0842308ea11dc8658d908547149c3e985730bee365c6cc8d931912186497a870682a7118c6cc82ab02a6353a13cc45d1add054e14c8d9f0a4e415c3f687ad08ba365c3108d92821f00a46cd408781f6257a014c08705320ac41558039041e367c0a987e30cee117408780290a6a35940f84153988a054c017853503e21cf43f5853520ae353a0a9ccfd188a353c1518d91005e420c29a8739207e1bec8ad40878092117413c8467026a083c1d580870fc64c3421986ef065d021e13c8467041e31d403c8011026a012422e83ab006614f41e682f3010e054c3ff82e305710f3613c8467041e012422e83ab02c6090430a8c4519fa365c1518d9108ee1554221847c87570eac62282a308390eae03c80110fc60eac08788f7122e327c30b83cd0c6e219a20eccfd1b2e353c2a98d9084f31e4413c894e882309f46124279801200cc29e8b091976309487380330092064422e929f082223dc13c4411835a1f8c391856106c2172c69043ef827a098a177c2ef05d60ad21f2c25d1a590f7e14986010dd62b3a1ead2d31c7236fa1d7c23b18c108ae34385ee823f047c65b4221882215245ba822b044235521b2c4f1091e13ca19ac4f109e61b248f3431389be0d4a169d19d041e45ca139c23b116d099e1558cba847b0aec15b832520e508764638f3b235e05d409a91db052607be3439231184a27ba0b5c64700f200440b5871f20d60c7422f813508ca05b4959864d0012078c0f782090ed507be69385c725e6340a0f1c5a91a4e439a0b5c13502da05ac03c80110bda01e40b6816b126e1ef20e3c23918c104e600486ef1d4e41ac2c982d90262267c1918d78825316cc2ce402d8482370c38e4009841e002409481ef06560ba41f785830ad618e413982670a7600cc105802d22f2311419782b119b6059c0e3855912e60f5432582d303c63b3c4b1821d0d6e09c4117836510e104a62b5863904e6099c0f7820b005a45e46228009065e0ac466d8167038e0a641f78559047a06fc32581391fea04a209cc1bf0382181429d8267041645e42ac839502720c4c22d862d07690c4e13381bf09161f8c235822507bd08f62b5863904e6099c0f7820b005a45e46228009065e0ac466d8167038e08f41f742d39aa2167c22582d30702120c47142d390a60ed211ec53b0b060a820e3c85d10d2220c1f288648253336c0b38395037204a451381c708c213ac112c3e71099071e67f8afd1b4500b662281ef07de0e5400482670a7625cc17d8033041609cc31c856b065e0a641588cdb02ce00b454f8a2b1516216452e402d8c72059c189802d044a071c08084f901d61b54364800105a61a2c2c2873b047a19ec401877d21da163419a8a60847b46fc52f4225847a08943fa83af14bd089611285c114c10ebe3fa858d14c108f636186c1075e21ec11e8a60875f2a8c52f884913a10c4e65e84b9180634bc32f913b0eea1f6c11287f50d861b0463f86b11545089642488610cb621ea0f7c3ef0ab20024133853b12e60f54134833f0b0609741d7822503de30ac6198c150456146c48f41ef802214ec1338033041616640f780d512522674944422584ce00cc00483af04d20fbc12e8583002215641ea853b062608948438325044630aa1d7c269002214bc1f7855907aa00cc1338273076a116c1d7836910690ebe2ba83ae87df002401982670a960ac429d80c50ab60bec13986390ad6323462282a314da29bc11e8a70875f10ac08d43138ab60de406240098012099c1398313075e083c1da88251af10ebe00483ef07aa099c107825d076a1acc1134313801210741ea82670a76156c06283950ab20ebc134825d01860f9c1c282270626) (ReplayFast.packedGroup 6 0x1f7c1f3832f046f0a640fa421d84c208dc30682111e7608745c6423798da08dc0fe8326846f31b430683bd04220d5409790a30ace0194771921f1c724204307889f01260422009c4830c1a3d64136801300aa117422d826b088e05d49188c8d0955004e241848504da004c22e89f708b639643a681a28027120c11b826b07120e0c848826d0346004c9178df3040a12d45bc4013890618340d1860f046e179c135909107ce0e24242826d002246b4128801301f236ec62c425189060cac197874d1cca0a6422b92930eb108de241860d04da0044108805b18be4514307826b03464b3c2d18183112a0bb411b8feb0e9908de1a88e4f0e990876241826103fa068c8408dbf05ce05f4755421785321b1c36786250306151c1f385f70bf60f8a102c6cf0d8e1b342e483e704da0044197832b0e9a0a64489869b00660814104856705050816097826d00aa2eb402d8df3026504be1b0860d04c209ac10b821d046e0dfc2b380550c1e157c75d80690216081417d86090b6e09b4140868d124a1a540c884b9019e1b7409789d11e82132c31c80ab171e114c2344205872a0d84306826b042e081410e82370c1e157c1bf8ebb02160a641f3819109720c64688423786c218341d9421d86c218341d98361043a015403f826b042e081430786090b8e172413680110a4618947d682b5010a25bc130832b135623844c482f8843b0d8451c421786c2098430786090c1a171c2e4826d0022023402a83b717de159c3eb42058b8e172413680110c1a15fc307860912060d84135820500aa021419782170cda208467a863a842f171c1b086090c1e09ac13680110afe240c19783e71a4a0c7459242058b8e172413680110c1a15fc307860912060d841358261072a0f9c10483b717de159c336889f12260cbc17e8d591a2107f62b386090c1e098466841a5a5a621e4108416f860a3b8a084c109023e0adc30681ee8213174420781ad0a821d7408f82b70826439c459810903fa31cc8b6929f0a3a0cb469c8023037206fc8b1816f20661e3c20581a50942207a0fec32f18e5047e03d88b3020701ec1b0826b04c21824307862500f6183401380110a82116c1b487df023e174c2d1815d020644542e7415d8a5a0eea081c6090c1e189475782b30a8201ec0138011212242f41b4826b00fe25bc150407b8fbe01ec30786090c4a1834136801108c2150496f81030b8e060c693847908b605741c68209130a15a436684c111a237e46858e0b1c1e0e746b8415d84da00440ba821107aa3714533410380f6118496f815d058a1f7c306860f0c1215044c0836f2122250432881750422002c08189470ec9057603d826d002241bc2a082b30c12183c48181e318e501ee004845b00f61184102910511d207f447482170a8200440d68acf0ba20db408f83e7253e439c837833f067a241c0ae87151a4219d455e896482bb0cf400881bf06ee09740ae821105a227dc690867482bb05744b241fd8ba20db42a091cb253e439c00882710fce15dc0fe896e842f40cc27981b90fcd08162a081ad0012116c03d801108c219443238ebb0bd6042495c81ad09821504873906f253e31cc415832f067a00643c7921514921f5203dc20511d209a428e906f0fce0cac03d8a12840b036c83782a918e504263f284671ab2019e1aa806682074a9c2188e390609013e027820080330064321804f003300641008d808033006410b820502c61a1c23381028033085c10292db222a1a1c75d845b08ce4cb41bb84c502121f9400c84930349085e10b8201009e085a089c5350225085e10b862b02e619443d54217860605d2102c46302ea083c45c420186aa043a0fac3011b0907ae1888d3a83ab494c2ff41bb89ce3caa0cec5810d0d04c64cf8131144e102c26e84d709362ffa0c8c31f1c0e18fa0aecb8d0912392c245866f037e34b20a9c0270a820d8485e8244809f164c01a40378b3615341a385250e6e013c1a3878b0df20d2c01b92dc821f024c6c280498092119c231810f02a605746e38c990d5241bc6e4415d82ba1ab48378cbe82a7043c2318049015635e43568fcc821f118c02484671b960574837810e8093118c233815320de0124087cdcb046e3312024c153009215041b7840507ce11748378467021e48c46bc8d991b36365c6448d930a4e18640ce84a90c7a0c54270410f88ba119c107810f1af1054e6bc846702a60644107845d021f0a94087415382a615ac10883850e0a254a0c8c2391c290576357826482a7119c231845d054a08246bc810f988a367c6cb82df1b31019e033800481530ebc6134093800a3614033c46719b202a41048093072a043c22e8463037627bc155806702a60cd4608406793de07ac0338201121d019e1ca89ef02ba07ac024846308ba04dc48788e7040a07f441a867500ce14bc98892df1b11054e22e8093021e06ec4f7839503220aac0ae815303aa3cec4634153872a064400a85070a82081c6d6825f06d6054a0eac39503d601241b7846303aa14442b38dc483ab0f4c1ca81eb0a4607d4969843918ce24f20aec46703d6012428985190a160dbc22e84631a9a13c453391bb0cd605745b48c13092106ee233804905321042087c093072a02a408781918a7a1574062410f821e0e54104845d171a231a087c395041207fc08781fb08ce0872087c53d0189)) (q (ReplayFast.packedGroup 6 0x3b603c8a0301664034076806901fe44d479d40ff98d2084c6068be481cb20a45f240a181662daa04fc3310646028450180791d4a29b48648745177a072404f933e8143135c0c081cb2596083439287290f661c5c79a83bf1f3a03c458f80d11c722f1204fc161013e1b5c5cf826b17c5027e5d0826b17c901c652a89bd14da2994628878480ab137c314401b8a7e004c883929f0541004e30680550036004c9a980710fbe4c52038c0550036004c9a985f700e20f9c2028471081a10241e5919d1b0a0e1c184835b0f061bfc104840b074101c600d80a10036004c9a9826d0a1e22ec64440558036004c8068e7b0026006c9a9842300aa0f9c202919d06ad015600d809f002617a421b80e501c209b4008860726a6028403885d30fbe14fc02a8d851912010442d8c25212622a41468c72813f004c2f4935304da1cc404f80548143004c9a987df233901c600d801326a601c429f8c89209609b445d8659051a0aea038c013003609b400886070ba5006e136801101fe14fc00d8de503c64a2a00dc0ff0a7e1834009826d003604bc1d990bd08ce040c4b9824480370284038806904da0414135801b02361a74503401ba5be13a400d411b80e2028407f826b00d218e42db826d111604b44d7851f1f0a076c4098b97097e27ca082c26d178e28140828be681ff183405092310d0e046c07f826d025e030a07fc60d0d0e48c4050801301fe0ecc08dcbe704da183434380a1246228145e3807100d20416082826b173d04160eb88271e42206207fc60d0d0e48c4050807100d209b4135826101fe090c0978b9f17ce281459087b71e42209a07fc07107ce2604097860d0d0e48c413682430c063222060c9950b52316a01ecd9b1b2236646c9803d07d22242050c26d00221834009919d0a820e5403890710b8e349c1aa810f021236bc96f8a110086182430782091f5a02840c1898514ce1fcc23689731af20094082407180e200cc00988c680e301c4060812f04d6183c1aa810f081e171c1368011191a05d469384f1137a299452a851701a221dc51040c1806601c4009826d048609ac1308d49077632340ba8a71137a28cc6408a5480e318346c2805504da0044307860900e20f9c2e39093053202946938902814b0a648258c25054a0444379407184da030c6c290b11b36322400985f7188a364403880b51121028600882f31be6272a04fd2e5228d004e04f80c1025e183484880131dc60e4c02d82108027030409790910c12042c009860d0c1e028463683bd04d642f44a087df25f207044d489a705fe350a050c0c1025e182404f801309fe0284097810b128214fc84d860f0d9a35e469e8e6504d60bfa050c0c1025e027c307909b0c12004c306826d0022068c05085090a7e349c631826b0c7601047e7826d02161834008826b011a07a41318137056a0b3405240a1818204bc04f84ff0c1e424413680c30c12042c1ca80130c1a17dc85e85d30b4e208c97c81c1037a070c10489a906820bfc4d88b93266606dc0508d0701fe36c49988dce813f04ac060812f21360de41c0860d0216004c1368011018606240d385410a7e31b4020826b03d231cc1f0809f095a046c8a9409f921e0ad483c809f175e057c62188e508d1069e0608013025e09b411041898c1a0ccc09e84a704c504ce15d826282570304097812b021613ac0db8d98825703041c0837f0c1a0ccc097801304da00440be84470c8604ac63685d30b4e030c6a88b268257426c085801113ee11bc235853f094e4bc485e8941266604ac15940c1802609b400886090c1e09840608f3b034e171c693821d00aa1bc402d90cb0ffa144c73d82d7079e10241e58ead147e240c0998189221508761368011034e171c69380c10c121f7c94e821d1ba2432a10ec0c11e760c9a0d3c0c11e7618340d389810421069e06090910de10306009860d04da004419980c122f20c9c02d81a70a16172429f821d0ec208ac6f98dd5109d08ae13583ef0c75069e00980c1064e016c130826d034e03747f5816d08fe24dc63941a7802609b40d38221a17a337a10ec01b25bd069e009826b0c1a0ccc060832700b6069c009860d0666183c304826b0c76240c102c29903fb0f9c0fa41a784da374c0828d7881831834130860f0c12004c135826d0022019410481fd25a642045c685c90a8214fc0af8915218a030422c84f1034e003405281e923b612620d3d0c5018209b47ae81a7232208ac4ba41a784da1262060c2bb254a0852009c21d00260214097860d04da0044146909b040a030419991790442268c0d38ca104c223f40d14221802604bc13680c300260874046810b04da088413581e88443004c10e80c106f2021402d826d002209ac4b781c502361844945411b84da09848ca40c1802604bc848828d043a021404683ad0216016c306826d07264be413581bd0386030408d821790aa1a1a08dcbab02350816104821c80270874104821d00b609b4008826104a2004c102854120de1f7c4fb804304420e32102c2610c1e08741028251002609ac02d88f51cf609b41328217235a13e42bd8df3037a31bc97c426588d224fc235421786560cbc2758c4917660ab4259420584a2004c306833304c2183c10e8c5f04d6016c13680110b92171c46e8c9511fa48bc10289032526085a128c21d04d6432c2d082d72122) (ReplayFast.packedGroup 6 0x5fa0bdc01102f50b5600083ea85a3000489842c58022217a154c01125e10a8e00092ae853f004440a428d802246c2144c00122cd0a060008df284fb00443e8427980022002138c0110f7109be008872084db0004766426b8002328a134c0011c85099e00885d4817b000405e40c38002030a132c00104e107a600081e884c300044e4425f800227c2128c00113c1092600089e2848b00044f3422d800227aa115c0011371088e0088522844300044ee421d8002283a10bc0011381084e00089cc841b000450a41f98002281a0e6c00113bd07260008a00834f00044f64181800227920b2c001139d057e00089c682bb000450c4159800226da0a6c00113b1050e00089d681fb000450b40fb800226ea07bc00113f103ce00089e881d700044e2401180020042072c0090d11036e2a189730211035e54d84c6807b00f400886632356294205fc0330009027e6d4829f1aad01e65f3869914e101be8498d8a80d71bbc333905b1d0900160008ae514062f94002805317b9013607580b301863222002cbe500d62e74572804d17ae135c002806514da34d45de406b809a2f5c572809f17c901960e680bf10760c6c1f98f92800b00140358bc4809b2f940268a6d01b62ef403c8ae500de02cc0328b9c809b036c5de80d709c64b6c91f804d1739036e06b8d3501ae15ec5e782e101b501be03780d681b72f8c24e8a6c81af2f745f2807900a62b9203cc001140501be572809f247e2f5a002cae50392135c0c086dd063644dc002877b14061c64068861d10320594137406b800a280c0e986dd0662226419c877b0e322b943b887c71f362f744378bbd00de03cc0358065015e1cac2118fd717ae3cdc34784d7190e048c1a4406f81a2033c5e28b1f1fae38e44c68bd680cb2b940e986dd0662226419c877b000a280c4378bbd1eb601940688bc480cb074c36e833111320ce43bd872b15ca34347eb8bdd09ba4b842738f2d171101360728ae4806300241084001807a31140188001009a0ea46cd404d807a31140188001074a00f4622803100020e541058cfd009a0024075810f2096323403740318a5614dc29885351b3636146ce85c31b3d00060008d79047208b46ce80db1a310006134832f007a3114018806519fa082c6cd8079005e03ac14c81f10e7e1c3c646800080f301e40498dbd0f21019601e8c4500f203ac0f98807042200c414c80090f22412a018cc8900622532031c299212500f607d8c89047603ec6ce803181b64a2a013c79119110016134800501f60f0410782170061001600280db251600c4136803d0012245c2c08005004e4324134825f00f2069c35c8d851d5201945368a5d147a2a645419173072e4d2437485e301ae4c5c1c780630f4e199c7fa891880cb00140d38d8503f209b407b80fd191a38f400281a71b0a00c401e8009122e009c8648bdd092e2f3c7e18cc705320f7c612403d800a009c01890c904da498c10886870286323423390c517ba125c5e7911508ca05646b082da800b097c018800507820e141fe80f7013641a46a3803d16c2164c1dd815d008e084484080650512178201ec26d000a0e1412f83c101ee351c2868c3507fa00c48648269007a084434381f325a6050c4638b1f173a2f745e281d30dd209247ff403d84da00141c2821304be0f0407b8d470a1a00c4864826900120a9401e8c8d0092043c0af814d1739057e13684a10eaa30642e28300829b32c40af403d80f209b452e8a3d15322a0c4b68aa0800b00c4864826d04d201e417d803d029a002447b800514da297454c934909263e148018a8b09961dec3338ac715250016018826d001223dc10582fb219209a4646800502be07e61d28c4482bf2e745ee81d31f0a400c24b84cb0ef62f3c3e38667158e2f948188bd6829b00f4018807904221a1c0a18c8d05621e444a7414384da097c03c8a6d218a231c22d8b8c807b0bec01890c904da09a403c8b610b260d540498c8d14ba2a6455081f91f1608ba018c03d04be03ac6ce8143188a00c41ca820d1b0a0e7c4a68c2b029a30cc64493210a2208e475480fd01ee1adc6bc89670b5e22b467e8d2d02be335a106c031072a00f40a18c451b3a097c0758355129a0e7c615814d1912088c288823901fa03dc0238d7905c6024c2d787e5113649f467e4031807a050c0188d9d04be25341cf8c2b029a322411189970a2208e407e80f7008e084444d82e91af1050e07d894e8063361401e825f188a00c44a6839f185632246199321132e3aa435b8d9b218a084496988911b2100f61368079004e036c68c928b045a069c07d8d791b0a3114963850f1b72366c86282111b26366401e857d07aa0fa40a18b98829b0e7c1138c2a800f001c0a641a7804e41ba0d1c645210d0626008803f1c8620120c1c01101ba03fa097c2e31caa04b6171895881ff0104423403381fe00cc6cd40ff84c203fa095c01101aa230a07fc0ff002630aa08dc3a31b0903fe2b5826d01fe046c095820907f64312095c56b01fe1c14108411b8ad603fc009809b0f2630d4976850904da046c1fd826d1b0a424c4008299209644243f2411b987a03fa082c54312e5040e1d1897081ff004c4a740ed80261742072c0e50cc22f72072c31723ae01e450180b31ebe3d6c58f80d1178a01e450180b323ae2f8c0e6909f0eea1d1c07681b301c9)))) (q (q (q (ReplayFast.packedGroup 6 0x2b3c0168291002e003c12e820b02320444009832f063a312c29f8214802f00b4007801700264a7c103400f801e03a408a83e7259a047208ac111022a03a408b802d1cc20474121840f006211b208ec111022a03a408b821100122d2a08bc0030fb20c7a074c111005a398400980ed01d2022429f81e3116611ac20a928a81d303a4009910481d303b4088802d1cc2249a016c02d01da03a40978117001e007408a811d0222046432281af124d04be009820b0596082499b8c6d1fba241c19f8b00822f00b400980ed01d203fc94f818b22f204bc29f85390a8231b458091df010a0cf40a08317022d04be0168013021603a412e80ff052a062c0d8812f03523f748bc929f0b9a169c580915105d232ec51f84cb05f616dc0d1856b1806064416b89251e4a177c41e8a90836300b407680e901fe0a5409781a91fba45e420341a381fe00b40748295025e06a47ee82110c9e07a2097c01321ce4a7c0df82cd0c5e0cfc48340ff80262b3a074c02d01d2004c13283650a7e18ac01880f5010a1d6c0d1913c81d3004c1978b00805b03b4016852f09d203260d882f4805b00b4001853f0012442499b83ea805b004c01686870a72082c2e681e3019206a419b81c30571032600980ed159e39848aa803d926611ba016c013159e00b4009929f0e46098a016c00300264b1c108832f03e6004c9639151000616dc19e833f04ba0a3c10182c9059607142d180c904461504862800502c21d240e6400381da004c0748acf000600b418f820901b20cbc19e803d01fe45441498e7922f20f5c570403d805a0a040748003065e0974802832d01b20e2418f8013253e083c567853f220a4cdc149807b060a070401e8c890f961f941e940ff841e000c0f7402d81d2000c197833d00262b3c097802d253e083c19680ff220a07ba097c0e90006004c94f8acf041e0cbc19680ff220a0e2c097836301d2000c009929f159e083c197832d01fe441419e81ef2462454449e8e7907420622097c36301d2000c009929f159e083c197832d01fe441419f833d0c6627bc1ec812f0f5605cc043878e86c703a40018013253e2b3c107832f065a03fc882833d01da10541fd820901060dac1b1802d03dd0d8e4d983170f2d03fe19e80130d0e3aec99b853f220e2684016802307bd000e14c820f01d203b41f3800301fe48c2001c29901d203b41f3800301ff0ab4158807b03e9023e5e18be10bba1b64750902080070a64009929f041e03a407683e70d0e000c08783550412023c07f83398f96213207fc0dd201a039c634805b01fe0d8a047c10f06aa004c132832525260df2001c20f01d203b41c6808f0006004c11e8db707e1023e009929f041e1a1c1c582090712023c8bc8c89008616848ce8338871b004c94f820f0d0e03a4076914500060e343e4838b14cd0e36107838d00ae370c1eb83ee8007000c207846e87170e2c1cd438d8026083c11e8db707f217342a083ee83d3412c66a413383d2225a01ec013007a1bbc48340e98026083c56781330a7e348c87385cd07fa195407483f9004a4cdc1408f11227e377a074c1330a7e004c56783fd0caa4a7c154838d041e070402b8dc3189617e41eb831f05020b6c14a84cb08ae0a6c1d780e90f96097444583cc87fb04cc29f838d00262b3c15983fd0382070c6e18c4b063e082414b81a90ce6484a1fec013026614fc8e590e70412096c1328025050244fc63943f984ca08242ce4133871a083c099438d841e004c94f83f907fa021c076804908320e341adc68704c63224918835b0ec60ce21fec08701da004c20483fb1c72215c132802506c50fee076840f0d0e1f2c644923106710fe6043801308ce119416d43f1841231a413243ef81da0f9c8ce8b98839b2c8c58e81cd1ed22a9a1f5c2110363004c1b2418b811a39aa0c4cb850315044e0ba804f0771000e001904b1b3e044c6cb4003a09633bc6758ced19d2149c87887ed0fee1eb43a08e5f0ea6000c1fc8d85036244cc2ca414383ae050a000c0010311060e00081828257000467b401b800204aa008c011003503fe00880fe80e3000403841e38022078a178c00105e1023e000808e87d3004438843e3800234aa1f0c0110dc50f7e0088c7887af00048b242db80220b6a06cc00101b109fe008827e87a700046ec408b8022022a0c2c00103090f46000886c879b000435343c3800213da1e0c01108910eee0088444876f0044689437b80220dea1d7c0110bd50eb600083fa83bb00440ee42c780220b1a1d5c0010d750e8600887e0873b000432c4397800217d215cc00105710e4600092e2871f0004266438d8002274a1c4c0010f7d0e1e00883d0870700045c540dd800203721c0c0011a1d094e000825286ff000466642a180220a821bec001119d0dbe00886bc82030004080436b8022329a1b4c001090d0d9e00887dc86cb000467040c1802203021b1c0011fd50d6e00080111ba90d5e000920286a300046e9434b8002361a1a4c00111810d1e0008d88867700441b140e9800203a219cc0011abd0cd600888c2866700441be43278022316a12ac00104a90c7e0008bf4862f004443a43158022243a188c00111750c3e00090fe861300044ad430580222482181c01113b50bce00089ac85db00445d240d580020352174c01110f90b7e008896e85af000434a417f8022) (ReplayFast.packedGroup 6 0x3a062c0131a450306009910680f7004c94f40498532012202dc52f0005008e2a080130006042c03d8043041e008c88a8355021e36bc27886c906a2005402d828d035a1b1c27981b9098e3a54236839125ae0c844b9819681030454040408f801e3802042c31b0d6901fe150832e80eb2f2c6b9406380260b6a01ec511070d007e2f985f10f95001600280ec802f19e41808d8e800703b4001800586c20e5400782990449000e009929f003e005c03f80030a720b7403180c50386480403a40038026005c00f800f0006476c07685b704224454969803d118e14fc2e682f10ece102c002825d022a222c4054005801e445400980170006084496988c7000a05840f991db00f216dc0e683c52116073c0e4407f802e000c00780130b52439c16e853f268e069401e4017801e000c009929f0532007c07683e7002e10242078e3904ca1a1439190c51099005e0018013001e0a6407683e7002e101461083cb218a1d6200bc07f00264a7c567800f003e03b471c841904ca150403d836d0d0a0bb431a8bf9002d01fe007800300264a7c14c801f01da0f9c2878413082a035471c82650d0a1c8c00b90c5040e05f43ac40638012031458682b8807b000c01e401f803e003a01ec0132462231c34382f0803f03fc00f806301da004c01e836100fe31b48e5875d010a023c06f80ec810b31b41b08137027e0ccc0428089147e038420a833f055628e41da80c118c502160048c01006101fe076803d00264a7c1b08085026e04fc03f80090a7e472c19991de80ff03b400f80ff007a004c94f91f9010a018c09f813706c228fc26580e105f60c9412e807f041e02241d983b70bae018c00985b703220b5c60189251e4a1b643d28b9110fe2b2a042c0ed007a0d8404280df95c203a2042c03d002603b4031929f00fe02141b0853f2396037c00e910b06660e4c2c340df802614fc873803d227a03b4031801f01fe4a7c107911504120d844d8827b0cea168c19f82b31d2a11ac20a8c72807b000c8ed80df003e045c192833f00c60cf41fb800301da0f9c004803d00f6038a01ece95055600f208bc01f01be04e429040dfa22a299a00fc01304ca037c00f829900c603b41f381f50ca20d54207807b021e36ca06fc275003f004c37b80df003e2b3c94f80090a7e348c07a90e7120e19d40fd827b201e19c44d88d1c81bf004c37b829901da0f9c00180df1e762b3c94f83650cea047c48340df80264a7c00b401f823a004c94f8acf0dee007c66b83650a82211200fc013159e1bdc03180df0d46007c875811704f60cac64b411780264a7c56789b1042214e416e8907057219d40e089771601007e08e8013253e2b3c08b801e81bf04740098acf025e00740c68dc101be232413e8211011a04ca097c013253e2b3c37b812f0cea241c08bc541022d04be3a7891d02b60c5208ec013253e2b3c37b80ed01ce17cc806836f086a14e41e7811d054631a410882ef068609ec631411d81da039c0098acf06de150451c411585aa045208bc53923bd03860098b0080c7018c08b80ed06c203842fe83b281c30d84009929f023a1b3c3ae853918da42cc715833b01c244fa08ec36100264a7c08e853918da42cc042807f07960cd208ec013253e472c2e685a708323f5406a839280c703b408b80630a72004c097929f058a3f649638009001e308416e84c1023a0cdc11e827908ba045c26080ed096e131a097c0630a72045c0098521027216042e682c503c6169c7b782b880c703b40098117025e169c56785a5098e4bcc22780030422018c1b6818f00f5018e00182111e76018c007412f801e004c00185cd0a82084479d806381da0f9c6c2919d00c5047e2a08282823b169c56c411789ce03b208ac1db02860eaa074c2b7001d00b619f8656804340cc27480ec801f003c010802301da0f9c0168395041603a449a8029021103a6016802101da0f9c007839502a624d2024c021001e3092016c023009221e4007802d01da01ec00183e70042038e8b989348093003c024807b86aa043c08440498042012437782d9004614e40ce80ff0446169c016807b122e000c02fc05f22e5012601185390042067407f82230b4e00b403d801321ce000c00782b904ca0cbc18e8e3901c601243a5888e80f7004c5678021001e01ec12e8c25002600140118539005a439c2b5800f0b6e09245a98b4f16223c247828b2f0d42485203dc0230a7200840ce82230b4e004c007856b04ca0cbc71c8d59070500b60118021005901260248108805b004c085820b0a5e099429088f7122e0dec2d48cb30b39008e010800f03dd0086007802d01d200241d9802d022a01ec010801300fe441419f89090cce14fc0079107253e03b404291cb076e008c1964115801e00b4074808f80120ef2016c07b0a5e008401680030012003c19f8013220a2424333825d022a314c002853f227a441c08b8b1b05f618e42db832d087a1a84759840b011e0c2478341178b4e004c567929f060504566df821080430454016800f00f614fc009852f21ce008408a8003001243141838d78822b003c074807b002603b4004853f220a4a7c56786ef0e660d040de836f23bd03a6233811e80f7004c88280091d76003c29f801321ce0cbc3c482fd1af100b6007846700f5003e009802d001e2b3c149401780061c8c108400f8026)) (q (ReplayFast.packedGroup 6 0x27bc5b98c370b820c642b58c290d8210944e840a7814e2d7a055c0271889023619b8009266d01960c0806501e501ee421846c804f00146ce806902520e540138cdb047208ec7e1823105320a746448d4f1af2055c68c402780d204a403d808d072a08ec7e18299004d01ee0468069025200141ca90610f021e0c3c587ad0dfe01ec7e18299001208246d38d010902117c6d0806902520d542328da307ea1e446489289084216441178d95093a20da03dc395000a01a409490610f061bfc104820f1a0224ec6d3407186ce0be2010c4510101004e001810b002636e401080950a7e03a463940138046003c00180211d4e13cc27881b90d8e01c400982f7019202aa009c021001e000c27886c90d8e1b2c03882b5057601ec96b80230b52004c16e828106b502ae15a907308d101ee08880031d4e09b406a8045010203fc0ed869080e3000c27886c709e606e4011804900423a9c004853f01d20bdc63990a5030a053c03d82ff0f963442011c00f000600841aa83910fbe008c0878c8d02ea0aec00484612572053c0cb81a5118e2882010c0030042000c085809500060ec407a80c100f603b41f380e501fe003c04082fb0a7e0ac405580310552036c0708c8d09d234740a788a700e103d6001800f0d0e40bc077c1b90021039600183b100920204104802318d20ce2060c0c101290316040809b03f60cac197830505ce0a1c07a81428157003c02d80c50182037c158832b06ee0be204ac005002d023e10985c1034501ce01585c1017d0056684822c8017002c00a807d053d00ae0158be100e629c469a8079174207e405f87b50ef61c640158be100e629c4574808f012a2f0203cc02b0a5e2f82039c02b17c214bc5748073053207e405f8ba10f6a1dec39581d112ba02c403c81b3019603340558167024e048c094814506b101e605f86e710ee07e2039c32f254a35e2015c02b00e629c41af80790cce1bbc07282d880f302fc37281f917421aac0fc81d900e629c45d08e6f0ef61c64395816709da01e41a481b301572ba4445819e80f302ac0fc407383f201e403480bf00e6395c055c0b115d101ce03c8073005613b400184cb08162c0c5e080ab0d4a2d4c6b58421009e1f92055cae900f201a40fc80bf015603bc38b8779022e077c89d8ba0822f00ac03c84cb09da102c5818bc1007e045c0438172822f099c13f8fd880f3045c03c84cb00e613b40ba840b027a2d4c6b5826d0976387208bc079099600ac276800316062f040ba804f084101e60fc81d9017e37a43e287170f863a1c0ba8ae902420682039c1ab00572f9c01583731c96111c5ed811715d100ae5be8155164600ac12e8ba080572f9c32e80bf0dca07e40ec84ed036201e425187770ee61d7c01581b522561aac0fc80cd01962574034802f23b601cc13b8b52805707e405f8e730dca07644ae92bd110201a401591db15d22d4c056819502921c240a5807282ab02fc37281f903b2177c06781551742220493f8235200105560fc80cf17ce13b405f837300f205540ef8e5902ee04ec034807d10d6132c045840a822f02fc37281f903b2134499387c50e2e02c478e8f9d1116097459140338066045a08ec0330239029e01980a680e300cc038421f80660bc210ac03307a1080e019884883bb00cc0ee41fb8066087a0fac033071d07ce019828483df00cc1c041e98066094a0f1c0331bc1076e019837e839300cc1b241c380660d2a0e0c033068d06f6019931e81a700cc06941b180661f320d7c03304ad06b601991a2834f00cc37b41a3806609820cec0331575064601981a6831f00cc526418d80662dba07ec03301f9062e0198b7682fb00cc60b417b80662c2a0adc03316b1054e0198c1c82a32d4c1b08b5c829f13cc68a84f0828716d4111414184aa386c16791fa827f08ec70b406f8772314c05f401781da000c00b83550046103c097810f02ea0ec495c8c8d246209aa00bc0030762016c00780ed07ce000c09f8fd70d0e0a64949806f002e0f8a09fc0ed001e0a641f3807b067104de969920104b504be1c88c888027004c001805b04ca0ec46d6412b92aa368a094cd85021b3114086802304760e7c89f8c88824b0a9c66d410d988a008c6ce40e787e62662047c13d011e44d409081e11eaa05dc007852f25ae0544231876f01ce030c94640e7821a2f045df8b470c16138c91c8bb8811f04f40f084f308c607840738e4f041e140422c817b08ca22d481783c12462023c8ce8bbe81cf3a4437a820f03c213cc09e846503de0ca413140b38f42156c2b1868880a316043328688809b2d14557825100662d0402680d10bba389a026c051009a0b840598aae814f17cc07381fb201e38e497f82a30252029c4d989b1024a162c6d6412584460a2c19340b3806604ba040c03304c9014659c89ef0256020452184a3093a2cfc0288b3a810304ac0198b4113de1b7c55780b3167e125459d837902aa4d7c092843b167a1344040412b93de2cd42528a4313de2cd409b80b3816634d459b40b3955e094405983e7025504de24f8b3e809b2cdc128804d155d04ce15f911a825f2d145a08b3f1ed20942095c0c31911047e06180b5191104761a5812a822f36b41324115829e134a032c4d500c902860e580a081f31b6c26c403d8a1200f2074c01321cd038e06e80f881c3004c8e540df855a) (ReplayFast.packedGroup 6 0x9741038361072a0f9c622876d207a49e2032c25d01a500b60008325005a01568258014805b000406a830f01860c9402a82e512e6486c29d825d0ed2019410882c905960cf401682d1038a2d6c217898a80cb000419280550ed2009c1c4405580020c943f2801480030004136804c8003097418780370012000437783410372145402a9337243501563bf8001806e000412e850d009b3a9c026403787da0aec00a40019d4e097406a8009000201343c980370422421c364870d0a3501360018384806f03543c982110a22421c8fb8206805f00ac1f3811e80570564015822f018602dc644402b8056084c0d180fb005e03ac0ac8085226d00ae0ac81a316b600ac0af402f805e00dc2729033034600bc01b8fd7042e17740ac82130646023c07d8101185100de017808f0426056411780c301da02dc02a402f82be05640d1802b839e084a00ac02b009a14bc00a402b805600bc1f3839506c22132015c02b005f003c198831d065e078c1ce80c3193900ae00a802b05c227ba015c065005e075c198806b005601dc5a485dd01a202240b18ab1254a44dc7be8f170f0a07bc3bd80af015a1c643b887a910323cf421490890e161e2c01b84d701cd0226032806b00ee2d2401785dd11b200ac37381d7148a1ed440d834f1bba49fc3b9856f0ada16e424e90670f1a051c27e850480ef00bc015807700c900ae0358065005e00ac1a68b6280d70cc418e806b005e00ac2528a4f0ae2019401781d703aa005469a91e080d700bc032806b00ef15c461b406b80ca00bc00a8ab11efa2d1c2748fd7169a20ec1df814e805f02fc01789ef00d612940c7406b805e27bc00a818b033a01940eb831b22d61dec4378d3502b500be00a818b00ca01ac96d802f033a44dc3bd886f09d2056a035c18b0dba02fc032818f00da4a840ce4065802a14bc026806503a6064412f806b030216fc0b282f3062501ae03582e1002901960358015045614bc0b281e1009a1bb412f8931246e0192035c01500d6132c03b92d7045501de4f7801500d6097c0b284d7012101ae4f7806b0112064400a825f04ba08842ef80770d7e08ac349809181e615ec24e8244811301ac17d8ea7002901de475801480d7064412f804d0b820c641e18352809f3aec00488f6805f062c18d819c802b00bc0c880150316014c0ce402f805e01ac12f804f23c100be017806b04be013c26d402f80ee00bc035804f16b901de035825e805f0054035825f0dca3bcc3978f05016a38d43e087c30d8217742ed85d910721ecc3cf81b30196033401783ff08020e9c2948089095e0f2403b879c81130d743ca83c880ef1d04948406b802a1b942e0806b00ee076404484db1de63c143e18fb90f3e27ec05a80f90c921002044c01500ee01ac026831909b63c9203bc015039e0592035c015039e0594027c01503b2000c03b8abf0b8201ac04484cb009e2ad415e880f018d013e00a8077157e01ac04484cb0b82013c0018f2d155a0c346e44089957e1b940ec8ef31b1a3ee42ee8aa51e622ad2035c077157e170400a86e503b22adc818901b1f7201ac18e4077802a02c47b4808916da0f6c268804d223e01da044c089002a3da41e5809103762cca048c089002a3da474b8f311631022600a8f6911de02c437283e7009e000c5b185dd0bca03447e0902d0dfa04cc7dd83bf107216f42dd81f30e261c6c2b58371099613443d1815116da062420f83b91e5600fc89f87051666006c048830b0d1a109c21f861f0d89013e00a82fb009e02240e7825f065a3c7426584db09a22db47968f2b16c60efc2f24089809e00540c880530315013e0ce8abf0112013c17d80150b82406c0b28f2509962adc1968f2d09b5022600a81d902c9013e0b2801503b2013c0ce8ab50bba02242658d8d157d022600a819d157e0cb42e088171e5501de12e8b18809f00540ec804e80d70974552404f85f6067455b891b157d005605580a7009e292c03b825d015601ac050804d002a164c0448687266e42040184015845a2c5406780ab009e292c0e8818d13de1b7c00a824701e102860278a4b066201da027c18d045a013c55c89ef0dbe02cc02680a1145e2c52050c0b3009a01ac055822d031a1ed43bd8719157204ec09a80c90ad603045af8ddd01420dc40f28b5681830634060822c819308b40e5818d0a062d7c060c72d028a2d5a059cab904ba06341168b150bbe033c7138b7280d708b40558c45169e01b4525804f13de01ac742870080d708b455c81cb0242063402686e70f6a1dec39581eb002a3bb443b404f809e01aa055c069004e04a41aa80b3015601ac06c40b3804e06344f786df00d208b4380884f157202cc9a681df25420132059c027109e000c0b6800b04e2028c07192888157063400180a700d2009c0948b4f074602ac6d385c116e502ae10780a799b631140ba8167149501ae053806b009a02ac116818d009a1ed43ba87db02d22dca035cb4f0dde01ac0ef80b305a502ae116818d0ad630dc5b940a78b26009c1de40898d0e02ac01381130772292c0b3847a80ef03041ca804d02c606341168081047e029c59687b50eee1d7c04489ef0ac22f3424e807703ee3772044c22d031a1ed43ba87db011218e41618b72814f0304026818d0dce08b405388771571029e040822d01a2029a060c04d031a08b40e88b4f094a))) (q (q (ReplayFast.packedGroup 6 0x11401d8080808b1bbc8358001266e0c7c95b402b800e0844006800b000e002409c8037122e020402283968037001c018400b8036001c108801b001605d40118201009a45ca005c00b00460144015805300da03dc18c815c80a705c452f402b802600ac011805103ea014c6e44051803600ac6268013038d00ae00d802300a200ac00980a900260b4c1d683448057002c040802305f601440fa900d00ba03dc015821d03a617740298c2880bb01b452f92ab1509016e0098d3107520d12029c5c1040601b40ae40518036001c108804d8fc6006c48680228037006c1c4804b8026253a00dc20f001602040118013000e020c025913f0e0a0e5c04e86cb0d9e007c1b4801b09ea24f4416404b80264a24005807d010209340c1804d0096083c0058023000e014c1718ed500a1014e025800b06550146040824d01060b8c175821b118a0f7c0f081150102093c0d386d30c5a4672026c3550096002c04080132512043c19582e3043601941ef845b0229012e0058081007f003401dc08700ea00dc315803f000e44fc18780d5072e0a0436886cf1e861a42006c01312a5002e12e852f0076002c106814d039e0572005c0230a5e00ec02585df019e2c1c37281d909423ee424984ef099632b449e81df001609bc006808b0172073c605404b80762ca455581cf165500ee0be80fd02f6014c0a94033824a36a2011c0730026367200bc007042100466468050800f001c31c809500b60132003c011002e001c94480230022018c0978e39012a002400292d30d02004400780ed025e0a641f38017000e424c4c1402380d600ca00bc033000e092c01d80810dea079c753820911fa01747648015058235ec1e38b5b119a0142008c033000e004400b802303361ef41588d7b065d008e0088033049602046bd813f002f00cc00780170496017402540178022008c019800f000e018c1058209002e0ac4157853f08ce3a9c0ee80811c724b4c1198b810e4d005e0088017004700cc02d810b0045016e019824b00d5008e003819b0012119c6724011802200ec10c8005002200ec003897f002200ec019800700c60024315805b0412150c645811d0446018401187bc80c3037c6e6810480b70024008803b000e016c06f928880b7004401d8033000e3a9c1048c4f11161c9a01dc033049600ec025cea7010100ee02e82e30ff22a5a008c0110532003c139801180ca01d40038015041200ec025805d009a016c0e082df002101761258081064a1fe201dc109007602041258218807714bc019c05d0006001c4a9824b01021fe417180330006001c031841b00760d841ea403380c2019c02e824b11fa16bc04090810ff20c94171806f0da230cc76e8cf500660192037c06100ce017412580810ff20b8c0b79081064a005419f88fd00c610d496c8ee5210e0292033c0070006254a030c003000e254c01d805d8006013600392888077092c12c88fd0b5e020410a81af067e050463d40338006001c03180d7036e13ac095402f846216b2003c00700c228e2003c05d009a00bc0048209000e092c019800120d100be00180c3082a016c00780ef09e5001e104805d0012018c0038dcd005e16240bf83e9023900be026832f000e0174004825d266e00ea003c209000e00bc01680010a5e09740ba803b252e299a01dc001005a0054104806100ba00248369081116e0e64039402f800e0cbc0264007809a01741588cdb04120174004804d00ce070c0f482b100c237bc03188a702ea0a641a2876d02ce00bc003803a80cf0134104805d056205d4156806100120cfc297825d1b7e03541cc806f00f201cc0b081cd2426013417d805d0c7247ec34686b1020e2042026c0670002440c026806680eb0acc14d801480cf0204125805d041201d400480c31af200143fd888a80c30e44030806700eb0204125838480cf01841c8800104ba20ba030c0c3008e0a24030805d0012018c1f3806700020cfc19e852f1c3601d4104817500ee4cdc0828e5312c901de230820723f61444289858e80eb0974033c047051201742a1808103fe092c03f406188ce017602e8037005a0204125809507090176030806700c202540228289041609e4061805d00c61514062406180ca0174040824b03fe07a41058063065e0cac3a6828700c236e41b4807480c3017419780630102092c0ff81c903d2082c239839100c101d62da85450445018603280c322f601ec23691b705ce16d202ec25d067e0184105805d0aca025c10480c306ae2d6c00190c5147201cc544821e80c300b4032833d067e000412e8075038a0b240308caa80eb00b4032833d06ea000404c81930186139c061809906ae018c20b90330005019615b8d730029018e0328075081a10243ef8063012901d63a88c2a80d714bc040406581da1d44061928880a300bc117402d80b601141cf80bc80030004192830f01aa005401686ef00ca4734163806b00a20be4046921b0f75014637780510e0a01d401881ed1b5a4cdc4c7406b8dde0c9400a81bf06ce0b9412e8757007e47ec0188d7280cb00b43778001064a06ac0ef830f07760b1c1448269017a0be44d0921b1bb500b60008325005a1e4413c81df0132025c3cb8e4f00ca2fcc1f2803080cb0004192802d002a30943c881df04f2026404b8e4f0f2e030c02d816304da0354120851300ca) (ReplayFast.packedGroup 5 0x43400c800f12a6007c1078019001e00540058dc306ee00340ef833f0ed21e6c45b8007251209cc47e8901251e01ca005c019001e002c140801f001a09749448021a10e089a00fc019001e005400ec03319b60a9c6654019804e083c00c801d0086252c9188000803b00640618019041e32240108310803301a40868204802300dc1368384801719dc000400580320d5400286430012024c005914f0029001600c800506aa002400580150072004404989528023006410783610021006600e8003001200644a7401d8a5e003200cc35500720054005c00b0549003600380808017024c8254007801600640118013000e084403481030251002e00c80132512083c00c8023001600340098c45074a2542006c00d000e00a2005c00d000219dc3598009037a0974032800b05c608a400e80010cee06f40048065123a0a5a00cc00d000219dc00c86b30012007c136911705c6019200fc019000219dc003801f008e06b41cb401f80321144107802322e603543d840198046001c00c802b227e007c0c3402b8046431400cc02300320eb402d401980d20432006c03f002e004c4a9800d001209b401b400d80260e12005c24f000e0b8c3ad822880030004006832f0032002c35291da8043004c01540198016008432880188057046c4b84019801a001c00c821107124a2c010831f0e06005406c87e4804300ac00cc0010102002c0118009041e160448b801900424a2c09b803122e6412c01c801480330004004800d003200d41558850806b00240118035074a003404980648033005400c8c24806b083c6224031800e09e448b81868033000454b800c80030004016928b0032002c3778023000e00c4004804f0d1208448ce86670ff900c600580310dde004c34186630cca00642a28ecf0046461c05d929d233900c6107800b0dde0b6448b801900460974990805e80330004016800d067a002c377852f0032119c01a853d1a96418c1f0846308ba198c3348667007a090412e803112920c9400a813107b100c6009813107b90006006833d00161bbc000803100ca0b8c39a84bd066e32aa018c04500350006022803b0016001c01886ef00ca4a2c0008687122e0cdc01c92d0808b003419e800b0076006400983d70712016402b825d115a4a2201dc0450076002400586ef009a46ac344404d801246740114045803600ee0058055001a0c9419e82990056008c0098007007601148bc8669041e31c4026819904ba1f3a026c1fd0185011602a823d08dd00ee00680650016015419286ef000e06fc08c81a9122e4ada015c68700150036006802b010e00dc004800d0056021c00580752672)) (q (ReplayFast.packedGroup 3 0xe000801b001a002c0018019002a055c0034019800605e40008631053207c439f878720c23612006c0010032005461683a5001900660058d8505320c041f380c2801b04946c7400b80160a64007801c8017002c001c003196a03b2005cd8500160e947e1400b800239f41804001804e00040438019001e00541c4913f0136002c0068769005e22da005c019002a001e66d82a70c250006003801901b20004012800c8003002c003801901b205b406e800f065e0974000928920f20082000c20f0032003c0008c8904762a22005c0070082082406e8019009e06a406c820f0d0e05ac711832d00fa028c038400780d2) (ReplayFast.packedGroup 2 0x80c30095000600283e7046e00540058003001e173c01680010036001a001c0031ae600245c3400b800215ac00b400780060b0411d809e8007000c002c005000d000e00980070012000c00889528007000c155800b067a0cfc0968003005a000c155801500924a22005c00305560cba003c001002d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28576 : (runProg 6 (evenMask 217) (s28576,get4 s28576 0) p28576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h78 h82 h84 h86 h88 h92 h104 h106 h108 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have u18 := (R (R (R (R (R Z7231 u28 28) u40 40) u82 82) u92 92) u104 104)
  have u44 := (R (R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z951 84),Z4864,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1950 u40 40),Z5855,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7801 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z179 84),Z4112,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1264,Z5031,Z1264,Z1264⟩,⟨(R u44 Z2199 44),(R (R Z6964 u40 40) u104 104),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z3118 u108 108)⟩,⟨⟨(R Z401 u104 104),Z4456,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1503,(R Z5185 u78 78),Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R (R Z7341 u28 28) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3321⟩,⟨⟨(R u15 Z622 15),(R Z4646 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1800,Z5653,Z1800,Z1800⟩,⟨(R u84 Z2682 84),(R (R Z7641 u28 28) u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3903 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1069,(R Z4911 u78 78),Z1069,Z1069⟩,⟨(R Z1976 u104 104),(R (R Z6719 u28 28) u92 92),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u49 Z2932 49)⟩,⟨⟨(R u65 Z233 65),(R Z4158 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1298,(R Z5055 u126 126),Z1298,Z1298⟩,⟨(R u44 Z2260 44),Z6992,(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u127 Z3166 127)⟩,⟨⟨Z459,(R Z4512 u126 126),Z459,Z459⟩,⟨Z1519,Z5471,Z1519,Z1519⟩,⟨(R u113 Z2538 113),(R (R Z7433 u28 28) u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3420⟩,⟨⟨Z693,Z4712,Z693,Z693⟩,⟨Z1828,(R Z5716 u126 126),Z1828,Z1828⟩,⟨(R u49 Z2719 49),(R (R Z7676 u28 28) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1141,(R Z4965 u126 126),Z1141,Z1141⟩,⟨(R Z2104 u42 42),(R (R Z6818 u28 28) u92 92),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R Z2989 u42 42)⟩,⟨⟨(R Z296 u86 86),Z4328,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1361,(R Z5117 u78 78),Z1361,Z1361⟩,⟨(R Z2342 u111 111),(R (R Z7019 u40 40) u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z506 u78 78),(R Z4550 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1655 u92 92) u95 95),Z5539,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u113 Z2573 113),(R (R Z7473 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3496⟩,⟨⟨(R u79 Z748 79),Z4743,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,(R Z5760 u126 126),Z1873,Z1873⟩,⟨(R u22 Z2768 22),Z7706,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5011 u126 126),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2179 106),(R (R Z6867 u40 40) u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3042⟩,⟨⟨(R u79 Z341 79),Z4400,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1471 u31 31),(R Z5152 u78 78),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2373 u42 42),Z7119,(R Z2373 u42 42),(R Z2373 u42 42)⟩,(R u63 Z3270 63)⟩,⟨⟨Z562,Z4590,Z562,Z562⟩,⟨(R u106 Z1749 106),Z5564,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2633 113),Z7588,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3578⟩,⟨⟨(R u79 Z791 79),Z4815,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1920,(R Z5785 u126 126),Z1920,Z1920⟩,⟨(R u63 Z2821 63),Z7746,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3873,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4870,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1958,Z5860,Z1958,Z1958⟩,⟨(R u88 Z2889 88),Z7817,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z185,(R Z4120 u126 126),Z185,Z185⟩,⟨Z1273,Z5043,Z1273,Z1273⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R (R Z3122 u92 92) u108 108)⟩,⟨⟨(R u1 Z424 1),(R Z4466 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1507,(R (R Z5189 u78 78) u126 126),Z1507,Z1507⟩,⟨(R u113 Z2526 113),Z7351,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3327⟩,⟨⟨(R u79 Z656 79),Z4684,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1811,Z5669,Z1811,Z1811⟩,⟨(R u84 Z2688 84),(R (R Z7648 u28 28) u92 92),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3641⟩⟩,⟨⟨⟨Z35,(R Z3978 u78 78),Z35,Z35⟩,⟨(R Z1074 u86 86),(R Z4917 u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6728,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u113 Z2946 113)⟩,⟨⟨Z244,(R Z4174 u78 78),Z244,Z244⟩,⟨(R Z1311 u28 28),(R Z5093 u78 78),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2300,Z6997,Z2300,Z2300⟩,Z3194⟩,⟨⟨Z471,Z4520,Z471,Z471⟩,⟨(R (R Z1549 u78 78) u126 126),Z5504,(R (R Z1549 u78 78) u126 126),(R (R Z1549 u78 78) u126 126)⟩,⟨(R u49 Z2544 49),Z7440,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3455⟩,⟨⟨Z697,(R Z4720 u126 126),Z697,Z697⟩,⟨(R u44 Z1838 44),Z5741,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2733 113),(R (R Z7687 u28 28) u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1155 u31 31),Z4973,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2112 106),(R (R Z6828 u28 28) u92 92),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z2995⟩,⟨⟨Z300,Z4350,Z300,Z300⟩,⟨Z1381,(R Z5129 u78 78),Z1381,Z1381⟩,⟨(R Z2347 u111 111),Z7032,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z524 15),Z4558,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5543,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z7568 u28 28) u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3536⟩,⟨⟨(R u15 Z759 15),Z4748,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,(R Z5767 u126 126),Z1897,Z1897⟩,⟨Z2791,(R (R Z7716 u40 40) u104 104),Z2791,Z2791⟩,Z3763⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5016,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6921,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u127 Z3051 127)⟩,⟨⟨Z349,Z4408,Z349,Z349⟩,⟨Z1481,(R (R Z5156 u78 78) u126 126),Z1481,Z1481⟩,⟨(R u106 Z2385 106),(R (R Z7152 u40 40) u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z586 u28 28),Z4608,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u106 Z1753 106),Z5577,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2645,Z7597,Z2645,Z2645⟩,Z3593⟩,⟨⟨(R Z810 u78 78),Z4821,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1929,Z5803,Z1929,Z1929⟩,⟨(R u127 Z2840 127),(R (R Z7753 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4890,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1968,(R Z5865 u126 126),Z1968,Z1968⟩,⟨(R u88 Z2903 88),(R (R Z7828 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z194,(R Z4138 u78 78),Z194,Z194⟩,⟨Z1283,Z5047,Z1283,Z1283⟩,⟨(R Z2241 u111 111),(R (R Z6980 u28 28) u92 92),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u65 Z440 65),Z4480,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1511 22),Z5421,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2530 113),Z7412,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3359⟩,⟨⟨(R u79 Z660 79),Z4694,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,Z5698,Z1815,Z1815⟩,⟨(R u84 Z2692 84),(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3996,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z4952,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6741 u40 40) u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u22 Z261 22),(R Z4182 u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1333,(R Z5105 u78 78),Z1333,Z1333⟩,⟨(R Z2319 u47 47),Z7003,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3199⟩,⟨⟨(R Z484 u42 42),Z4534,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1606,Z5523,Z1606,Z1606⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7447,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3462⟩,⟨⟨(R u15 Z731 15),(R Z4728 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1860,(R Z5749 u126 126),Z1860,Z1860⟩,⟨(R u113 Z2744 113),Z7693,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1161 88),Z4985,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2119 106),Z6837,(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u106 Z3007 106)⟩,⟨⟨(R u15 Z309 15),Z4364,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5138 u78 78),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2352,Z7098,Z2352,Z2352⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z543 79),Z4572,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5548,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2608 49),(R (R Z7572 u28 28) u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3543⟩,⟨⟨(R u15 Z763 15),(R Z4757 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1905,Z5777,Z1905,Z1905⟩,⟨(R (R Z2803 u86 86) u126 126),Z7729,(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,Z3773⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4086,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5020 u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2187 106),Z6937,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u127 Z3062 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4420 u126 126),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1494 u95 95),(R Z5161 u78 78),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R Z7295 u28 28) u92 92),(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z613 u108 108),(R Z4618 u126 126),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1765,Z5582,Z1765,Z1765⟩,⟨Z2664,(R (R Z7614 u40 40) u104 104),Z2664,Z2664⟩,Z3613⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z4825 u126 126),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1933,Z5809,Z1933,Z1933⟩,⟨(R u127 Z2850 127),Z7767,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1037,(R Z4903 u126 126),Z1037,Z1037⟩,⟨(R Z1972 u104 104),(R Z5870 u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2920 49),Z7852,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4148 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1288,Z5051,Z1288,Z1288⟩,⟨(R u44 Z2250 44),(R (R Z6985 u40 40) u104 104),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z449 65),Z4498,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1515 22),(R Z5430 u126 126),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2534 113),(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3397⟩,⟨⟨Z689,Z4704,Z689,Z689⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨(R u49 Z2701 49),(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4008,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z4960,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R Z2029 u111 111),Z6784,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z2965⟩,⟨⟨Z277,Z4316,Z277,Z277⟩,⟨(R Z1339 u82 82),(R Z5111 u78 78),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2329,Z7010,Z2329,Z2329⟩,Z3203⟩,⟨⟨Z499,Z4540,Z499,Z499⟩,⟨(R (R Z1630 u24 24) u31 31),Z5534,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u113 Z2568 113),Z7459,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3488⟩,⟨⟨(R u79 Z742 79),Z4737,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1868 u108 108),Z5756,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2755,Z7697,Z2755,Z2755⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4046 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,Z5006,Z1171,Z1171⟩,⟨(R u106 Z2169 106),(R (R Z6849 u40 40) u104 104),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 Z3019 63)⟩,⟨⟨(R u79 Z331 79),Z4383,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1393 u95 95),(R (R Z5147 u78 78) u126 126),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2362,(R (R Z7108 u28 28) u92 92),Z2362,Z2362⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z551 79),Z4582,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1734 u42 42),Z5556,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2622 113),(R (R Z7577 u28 28) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3566⟩,⟨⟨(R u15 Z767 15),(R Z4766 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,Z5781,Z1912,Z1912⟩,⟨(R u63 Z2808 63),Z7739,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3800⟩⟩,⟨⟨⟨Z172,Z4100,Z172,Z172⟩,⟨Z1241,Z5025,Z1241,Z1241⟩,⟨(R u44 Z2192 44),Z6945,(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u44 Z3085 44)⟩,⟨⟨Z390,Z4436,Z390,Z390⟩,⟨(R Z1499 u95 95),(R Z5179 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R Z7332 u28 28) u92 92),(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,Z3317⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4634,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1796,(R Z5586 u126 126),Z1796,Z1796⟩,⟨(R Z2672 u20 20),(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3617⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z4857,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1943,(R Z5813 u126 126),Z1943,Z1943⟩,⟨Z2860,(R (R Z7778 u40 40) u104 104),Z2860,Z2860⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z952 84),Z4865,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1955,Z5857,Z1955,Z1955⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7802 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z181 84),Z4114,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1265,Z5033,Z1265,Z1265⟩,⟨Z2229,(R (R Z6971 u28 28) u92 92),Z2229,Z2229⟩,(R Z3119 u92 92)⟩,⟨⟨(R u1 Z414 1),Z4458,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1504,(R (R Z5186 u78 78) u126 126),Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z7343,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3324⟩,⟨⟨(R u15 Z631 15),Z4676,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1808,Z5661,Z1808,Z1808⟩,⟨(R u84 Z2683 84),(R (R Z7642 u28 28) u92 92),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z4912 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z6721,Z1977,Z1977⟩,Z2935⟩,⟨⟨(R u65 Z237 65),(R Z4168 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1305 18),(R Z5056 u126 126),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u44 Z2261 44),Z6993,(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R Z3175 u126 126)⟩,⟨⟨Z460,Z4514,Z460,Z460⟩,⟨(R u22 Z1520 22),(R Z5472 u126 126),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2540 113),Z7434,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3434⟩,⟨⟨Z694,Z4714,Z694,Z694⟩,⟨(R u44 Z1832 44),Z5723,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2727 113),(R (R Z7683 u28 28) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1142,Z4968,Z1142,Z1142⟩,⟨(R Z2107 u42 42),(R (R Z6819 u28 28) u92 92),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z2990 u42 42)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4332,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5118 u78 78),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2343 u111 111),(R (R Z7020 u40 40) u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3241 63)⟩,⟨⟨Z512,(R Z4552 u126 126),Z512,Z512⟩,⟨Z1659,Z5540,Z1659,Z1659⟩,⟨(R u113 Z2575 113),Z7477,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3498⟩,⟨⟨(R u79 Z751 79),Z4745,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,Z5764,Z1893,Z1893⟩,⟨(R u22 Z2769 22),Z7711,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4068,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1216 88),Z5012,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2180 106),Z6881,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 Z343 79),Z4402,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1478,(R Z5153 u78 78),Z1478,Z1478⟩,⟨(R u106 Z2375 106),(R (R Z7121 u40 40) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3271 63)⟩,⟨⟨Z565,Z4592,Z565,Z565⟩,⟨Z1750,(R Z5565 u126 126),Z1750,Z1750⟩,⟨(R u113 Z2634 113),Z7589,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3579⟩,⟨⟨(R u79 Z792 79),Z4816,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1922,Z5786,Z1922,Z1922⟩,⟨(R u63 Z2826 63),(R (R Z7750 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4872,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1959,(R Z5862 u126 126),Z1959,Z1959⟩,⟨(R u88 Z2892 88),(R (R Z7819 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4130 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1274,Z5044,Z1274,Z1274⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6976 u28 28) u92 92),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨(R u1 Z426 1),(R Z4468 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u22 Z1508 22),(R Z5190 u78 78),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2527 113),(R (R Z7379 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3351⟩,⟨⟨(R u79 Z657 79),Z4686,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,Z5670,Z1812,Z1812⟩,⟨(R u84 Z2689 84),(R (R Z7649 u28 28) u92 92),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3980 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1075,(R Z4918 u78 78),Z1075,Z1075⟩,⟨Z2015,Z6729,Z2015,Z2015⟩,(R u113 Z2947 113)⟩,⟨⟨Z247,(R Z4176 u78 78),Z247,Z247⟩,⟨Z1320,(R Z5100 u78 78),Z1320,Z1320⟩,⟨Z2303,Z6998,Z2303,Z2303⟩,Z3195⟩,⟨⟨Z476,Z4522,Z476,Z476⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R Z5508 u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7442,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3456⟩,⟨⟨(R u15 Z726 15),Z4722,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1847,Z5743,Z1847,Z1847⟩,⟨(R u113 Z2738 113),Z7688,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3688⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4030,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1156 88),Z4975,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2113 106),Z6829,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u106 Z3001 106)⟩,⟨⟨(R u15 Z302 15),Z4354,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1382,(R Z5134 u78 78),Z1382,Z1382⟩,⟨Z2348,Z7036,Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z529 15),Z4560,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5545,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),(R (R Z7569 u28 28) u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3538⟩,⟨⟨(R u15 Z760 15),Z4749,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1899,Z5774,Z1899,Z1899⟩,⟨(R Z2800 u126 126),(R (R Z7717 u40 40) u104 104),(R Z2800 u126 126),(R Z2800 u126 126)⟩,Z3764⟩⟩,⟨⟨⟨Z146,Z4080,Z146,Z146⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5017,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6925 u40 40) u104 104),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R u127 Z3056 127)⟩,⟨⟨Z353,Z4410,Z353,Z353⟩,⟨Z1482,(R Z5157 u78 78),Z1482,Z1482⟩,⟨(R (R Z2398 u78 78) u126 126),(R (R Z7154 u40 40) u104 104),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,(R u127 Z3295 127)⟩,⟨⟨Z593,Z4610,Z593,Z593⟩,⟨(R u106 Z1755 106),Z5579,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,Z7599,Z2647,Z2647⟩,Z3594⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4822,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1930,Z5804,Z1930,Z1930⟩,⟨(R u127 Z2846 127),Z7757,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z4892,Z1023,Z1023⟩,⟨Z1969,(R Z5867 u126 126),Z1969,Z1969⟩,⟨(R Z2906 u104 104),(R (R Z7829 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4140 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1285,Z5048,Z1285,Z1285⟩,⟨(R u44 Z2247 44),(R (R Z6981 u28 28) u92 92),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z441 65),Z4482,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1512,Z5422,Z1512,Z1512⟩,⟨(R u113 Z2531 113),(R (R Z7423 u28 28) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3392⟩,⟨⟨(R Z669 u78 78),Z4696,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1817,(R Z5707 u126 126),Z1817,Z1817⟩,⟨(R u84 Z2693 84),(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4000,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1084 22),Z4956,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6781 u28 28) u92 92),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u113 Z2956 113)⟩,⟨⟨Z262,(R Z4184 u78 78),Z262,Z262⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5106 u78 78),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2326,Z7006,Z2326,Z2326⟩,Z3200⟩,⟨⟨Z488,Z4536,Z488,Z488⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),(R Z5531 u126 126),(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2549 49),Z7450,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3464⟩,⟨⟨(R u15 Z732 15),(R Z4730 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5752 u126 126),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2745 113),Z7694,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4038,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1162 88),Z4989,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,Z6839,Z2135,Z2135⟩,(R u106 Z3011 106)⟩,⟨⟨(R u15 Z315 15),(R Z4366 u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5139 u78 78),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2356,(R (R Z7100 u40 40) u104 104),Z2356,Z2356⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u79 Z544 79),Z4574,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5550 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),(R (R Z7574 u28 28) u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3553⟩,⟨⟨(R u15 Z764 15),(R Z4758 u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1906,(R Z5778 u126 126),Z1906,Z1906⟩,⟨(R (R Z2804 u86 86) u126 126),Z7730,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,Z3793⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4088,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1235,Z5021,Z1235,Z1235⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6939 u40 40) u104 104),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4422,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1495 u95 95),(R Z5162 u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),Z7296,(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4620 u126 126),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1770,(R Z5583 u126 126),Z1770,Z1770⟩,⟨(R Z2669 u20 20),(R (R Z7617 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3614⟩,⟨⟨Z917,Z4849,Z917,Z917⟩,⟨Z1934,(R Z5810 u126 126),Z1934,Z1934⟩,⟨(R u127 Z2852 127),Z7768,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,(R Z4906 u78 78),Z1063,Z1063⟩,⟨(R Z1973 u104 104),(R Z5871 u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u49 Z2921 49)⟩,⟨⟨(R u65 Z226 65),(R Z4152 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u18 Z1293 18),Z5052,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 Z2251 44),Z6986,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z450 65),Z4500,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,Z5465,Z1516,Z1516⟩,⟨(R u113 Z2535 113),(R (R Z7428 u28 28) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3399⟩,⟨⟨Z690,(R Z4706 u126 126),Z690,Z690⟩,⟨Z1822,Z5713,Z1822,Z1822⟩,⟨(R u49 Z2706 49),(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z4962,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2083,(R (R Z6786 u40 40) u104 104),Z2083,Z2083⟩,Z2978⟩,⟨⟨Z286,Z4320,Z286,Z286⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5112 u78 78),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2330,Z7012,Z2330,Z2330⟩,(R u63 Z3232 63)⟩,⟨⟨(R u106 Z500 106),Z4542,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),Z5536,(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨(R u113 Z2569 113),(R (R Z7470 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3489⟩,⟨⟨(R u79 Z743 79),Z4740,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5757,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u22 Z2757 22),(R (R Z7698 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1181 u95 95),Z5008,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2170 106),Z6854,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u79 Z334 79),Z4384,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1447,(R Z5148 u78 78),Z1447,Z1447⟩,⟨Z2363,(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),Z2363,Z2363⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z555 79),Z4584,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨(R u113 Z2623 113),(R (R Z7581 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3572⟩,⟨⟨(R u15 Z768 15),(R (R Z4767 u78 78) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1913,(R Z5782 u126 126),Z1913,Z1913⟩,⟨(R u63 Z2811 63),(R (R Z7741 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4104,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1259 u17 17),Z5026,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u44 Z2193 44),(R (R Z6959 u28 28) u92 92),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R Z3093 u28 28)⟩,⟨⟨(R u88 Z391 88),Z4446,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1500,(R Z5181 u78 78),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R (R Z7333 u28 28) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩,⟨⟨Z618,Z4636,Z618,Z618⟩,⟨Z1797,Z5613,Z1797,Z1797⟩,⟨(R Z2673 u20 20),(R (R Z7637 u28 28) u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3618⟩,⟨⟨(R u84 Z948 84),(R Z4858 u126 126),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1944,Z5814,Z1944,Z1944⟩,⟨(R Z2880 u40 40),(R (R Z7779 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z953 84),Z4866,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1956,Z5858,Z1956,Z1956⟩,⟨(R (R Z2885 u24 24) u40 40),Z7806,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z183 84),Z4116,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1267,Z5034,Z1267,Z1267⟩,⟨Z2230,(R (R Z6972 u28 28) u92 92),Z2230,Z2230⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨(R u1 Z415 1),Z4460,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u22 Z1505 22),(R Z5187 u78 78),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z7346 u40 40) u104 104),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3325⟩,⟨⟨(R u15 Z632 15),Z4678,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1809,(R Z5662 u126 126),Z1809,Z1809⟩,⟨(R u84 Z2686 84),(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1071 u86 86),(R Z4915 u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1990,Z6722,Z1990,Z1990⟩,(R u113 Z2940 113)⟩,⟨⟨(R u65 Z238 65),(R Z4170 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1306 18),(R Z5088 u78 78),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u44 Z2262 44),(R (R Z6994 u40 40) u104 104),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3183⟩,⟨⟨Z465,Z4516,Z465,Z465⟩,⟨Z1527,Z5495,Z1527,Z1527⟩,⟨(R u49 Z2542 49),Z7436,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3451⟩,⟨⟨Z695,Z4716,Z695,Z695⟩,⟨(R u44 Z1833 44),(R Z5724 u126 126),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2731 113),(R (R Z7684 u28 28) u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4969,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2108 u42 42),(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R Z2991 u42 42)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4336,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5127 u78 78),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2344 u111 111),(R (R Z7021 u40 40) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u15 Z518 15),Z4554,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5541 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u82 82),Z7484,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3505⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4746,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1894,Z5765,Z1894,Z1894⟩,⟨(R u22 Z2773 22),(R (R Z7712 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4070,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1217 88),Z5013,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2181 106),(R (R Z6889 u28 28) u92 92),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z344 79),Z4404,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1479,(R Z5154 u78 78),Z1479,Z1479⟩,⟨Z2376,Z7122,Z2376,Z2376⟩,(R u63 Z3272 63)⟩,⟨⟨Z567,Z4600,Z567,Z567⟩,⟨Z1751,Z5573,Z1751,Z1751⟩,⟨(R u113 Z2635 113),(R (R Z7590 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3589⟩,⟨⟨(R u79 Z793 79),Z4817,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,(R Z5787 u126 126),Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R (R Z7751 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1006 84),Z4874,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1960,Z5863,Z1960,Z1960⟩,⟨(R u88 Z2898 88),(R (R Z7822 u40 40) u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4134 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1280,Z5045,Z1280,Z1280⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6978 u28 28) u92 92),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3124⟩,⟨⟨(R u65 Z434 65),Z4470,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u22 Z1509 22),(R (R Z5191 u78 78) u126 126),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2528 113),(R (R Z7381 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3352⟩,⟨⟨(R u79 Z658 79),Z4688,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,(R Z5671 u126 126),Z1813,Z1813⟩,⟨Z2690,(R (R Z7650 u28 28) u92 92),Z2690,Z2690⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z4919 u78 78),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2016,(R (R Z6736 u28 28) u92 92),Z2016,Z2016⟩,(R u113 Z2952 113)⟩,⟨⟨Z249,(R Z4178 u78 78),Z249,Z249⟩,⟨Z1321,(R Z5103 u78 78),Z1321,Z1321⟩,⟨Z2304,Z6999,Z2304,Z2304⟩,Z3196⟩,⟨⟨(R Z481 u42 42),Z4524,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),Z5517,(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨(R u49 Z2546 49),Z7444,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3458⟩,⟨⟨(R u15 Z727 15),Z4724,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1848,Z5747,Z1848,Z1848⟩,⟨(R u113 Z2739 113),(R (R Z7690 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1158 88),Z4976,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2115 106),(R (R Z6832 u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u106 Z3005 106)⟩,⟨⟨(R u15 Z305 15),Z4356,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1383,(R Z5136 u78 78),Z1383,Z1383⟩,⟨Z2350,(R (R Z7070 u28 28) u92 92),Z2350,Z2350⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z531 15),Z4566,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5546,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z7570 u28 28) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3540⟩,⟨⟨(R u15 Z761 15),(R Z4750 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1900,Z5775,Z1900,Z1900⟩,⟨(R (R Z2801 u86 86) u126 126),Z7722,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3765⟩⟩,⟨⟨⟨Z159,Z4082,Z159,Z159⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5018,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6935,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z374 u24 24),(R Z4418 u126 126),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1483,(R Z5159 u78 78),Z1483,Z1483⟩,⟨Z2454,(R (R Z7155 u40 40) u104 104),Z2454,Z2454⟩,(R u127 Z3296 127)⟩,⟨⟨Z602,Z4612,Z602,Z602⟩,⟨(R u106 Z1756 106),(R Z5580 u126 126),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2652,Z7604,Z2652,Z2652⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4823,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,Z5805,Z1931,Z1931⟩,⟨(R u127 Z2847 127),Z7764,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1025 22),Z4899,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1970,(R Z5868 u126 126),Z1970,Z1970⟩,⟨Z2912,(R (R Z7830 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),(R Z4142 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1286,Z5049,Z1286,Z1286⟩,⟨(R u44 Z2248 44),Z6983,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z446 65),Z4492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1513,Z5427,Z1513,Z1513⟩,⟨(R u113 Z2532 113),(R (R Z7424 u28 28) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3393⟩,⟨⟨Z680,Z4698,Z680,Z680⟩,⟨Z1818,Z5708,Z1818,Z1818⟩,⟨Z2694,(R (R Z7665 u28 28) u92 92),Z2694,Z2694⟩,Z3661⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4002,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u22 Z1086 22),Z4957,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6782,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u113 Z2958 113)⟩,⟨⟨(R u22 Z263 22),(R (R Z4186 u78 78) u126 126),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5107 u78 78),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2327,Z7007,Z2327,Z2327⟩,Z3201⟩,⟨⟨(R u106 Z489 106),Z4538,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),Z5532,(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7451,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3465⟩,⟨⟨(R u15 Z735 15),(R Z4732 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5753,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2750,Z7695,Z2750,Z2750⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z5002,Z1167,Z1167⟩,⟨(R u106 Z2167 106),(R (R Z6841 u40 40) u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R Z3013 u126 126)⟩,⟨⟨(R u15 Z318 15),Z4374,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5144 u78 78),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2357,Z7101,Z2357,Z2357⟩,Z3264⟩,⟨⟨(R u79 Z545 79),Z4576,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1712,Z5554,Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R (R Z7575 u28 28) u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3560⟩,⟨⟨(R u15 Z765 15),(R Z4759 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1907,Z5779,Z1907,Z1907⟩,⟨(R (R Z2805 u86 86) u126 126),Z7733,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,Z3794⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4092,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1236,Z5023,Z1236,Z1236⟩,⟨Z2189,Z6940,Z2189,Z2189⟩,Z3068⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4426,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1496 u95 95),(R Z5163 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2503 u108 108) u111 111),Z7305,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4628,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1788,Z5584,Z1788,Z1788⟩,⟨(R Z2670 u20 20),(R (R Z7633 u28 28) u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3615⟩,⟨⟨Z934,Z4850,Z934,Z934⟩,⟨Z1941,Z5811,Z1941,Z1941⟩,⟨Z2855,Z7774,Z2855,Z2855⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,(R Z4907 u78 78),Z1064,Z1064⟩,⟨(R Z1974 u104 104),(R Z5872 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u49 Z2926 49)⟩,⟨⟨(R u65 Z227 65),(R Z4154 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1296 18),(R Z5053 u126 126),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 Z2252 44),Z6990,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z452 65),Z4502,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1517 22),Z5469,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2536 113),(R (R Z7431 u28 28) u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3412⟩,⟨⟨Z691,(R Z4708 u126 126),Z691,Z691⟩,⟨(R u44 Z1826 44),Z5714,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2712 49),(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4012,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4963,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2099,Z6790,Z2099,Z2099⟩,(R Z2986 u42 42)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4322,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1355,(R Z5113 u78 78),Z1355,Z1355⟩,⟨Z2338,Z7014,Z2338,Z2338⟩,(R u63 Z3234 63)⟩,⟨⟨(R u106 Z501 106),Z4544,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u88 Z1646 88),Z5537,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2570 113),(R (R Z7471 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3493⟩,⟨⟨(R u79 Z744 79),Z4741,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5758,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u22 Z2766 22),Z7699,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4050 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5009,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 Z2171 106),(R (R Z6865 u40 40) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u79 Z335 79),Z4388,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1469 u31 31),(R Z5149 u78 78),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2364,(R (R Z7115 u28 28) u92 92),Z2364,Z2364⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z556 79),(R Z4587 u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1736 u42 42),(R Z5558 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2624 113),Z7584,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3574⟩,⟨⟨(R u79 Z789 79),Z4799,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1918,Z5783,Z1918,Z1918⟩,⟨(R u63 Z2814 63),Z7742,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3826⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4106,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1260 u17 17),Z5027,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u44 Z2197 44),Z6960,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3099⟩,⟨⟨(R u88 Z393 88),Z4448,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1501,(R Z5183 u78 78),Z1501,Z1501⟩,⟨(R u49 Z2510 49),(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3319⟩,⟨⟨(R u15 Z619 15),Z4638,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1798,(R Z5616 u126 126),Z1798,Z1798⟩,⟨(R u84 Z2680 84),(R (R Z7639 u28 28) u92 92),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3619⟩,⟨⟨(R u84 Z949 84),Z4859,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1947 u40 40),(R Z5816 u126 126),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2881 u24 24),Z7794,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R Z4867 u126 126),Z969,Z969⟩,⟨Z1957,(R Z5859 u126 126),Z1957,Z1957⟩,⟨Z2886,Z7813,Z2886,Z2886⟩⟩,⟨⟨(R u84 Z184 84),(R Z4118 u126 126),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1268,Z5042,Z1268,Z1268⟩,⟨Z2235,(R (R Z6973 u28 28) u92 92),Z2235,Z2235⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R u1 Z423 1),Z4464,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1506,(R Z5188 u78 78),Z1506,Z1506⟩,⟨(R u113 Z2525 113),Z7349,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3326⟩,⟨⟨(R u15 Z634 15),Z4680,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1810,Z5668,Z1810,Z1810⟩,⟨Z2687,(R (R Z7646 u28 28) u92 92),Z2687,Z2687⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3976,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),(R Z4916 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6724 u40 40) u104 104),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u113 Z2943 113)⟩,⟨⟨(R u65 Z239 65),(R Z4172 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1308 18),(R Z5092 u78 78),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2295,Z6995,Z2295,Z2295⟩,Z3189⟩,⟨⟨Z470,Z4518,Z470,Z470⟩,⟨(R (R Z1547 u78 78) u86 86),Z5497,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u49 Z2543 49),(R (R Z7437 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3452⟩,⟨⟨Z696,(R Z4718 u126 126),Z696,Z696⟩,⟨Z1834,Z5739,Z1834,Z1834⟩,⟨(R u113 Z2732 113),(R (R Z7685 u28 28) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4971,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u106 Z2110 106),(R (R Z6827 u28 28) u92 92),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u106 Z2994 106)⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4348,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5128 u78 78),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2345 u111 111),Z7025,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z519 15),Z4556,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5542,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R (R Z7567 u28 28) u92 92),Z2594,Z2594⟩,Z3528⟩,⟨⟨Z758,Z4747,Z758,Z758⟩,⟨Z1896,Z5766,Z1896,Z1896⟩,⟨Z2782,(R (R Z7714 u40 40) u104 104),Z2782,Z2782⟩,Z3762⟩⟩,⟨⟨⟨Z139,Z4072,Z139,Z139⟩,⟨(R u88 Z1218 88),Z5015,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2182 106),(R (R Z6894 u40 40) u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z346 79),Z4406,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1480,(R Z5155 u78 78),Z1480,Z1480⟩,⟨(R u106 Z2379 106),(R (R Z7145 u40 40) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u44 Z580 44),Z4604,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u106 Z1752 106),(R Z5576 u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2636 113),Z7591,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3591⟩,⟨⟨(R u79 Z794 79),Z4820,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1924,(R Z5788 u126 126),Z1924,Z1924⟩,⟨(R u127 Z2837 127),(R (R Z7752 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4881,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1967,Z5864,Z1967,Z1967⟩,⟨(R u88 Z2900 88),(R (R Z7827 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z189,(R Z4136 u78 78),Z189,Z189⟩,⟨Z1282,(R Z5046 u126 126),Z1282,Z1282⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6979 u28 28) u92 92),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u65 Z437 65),Z4472,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,(R (R Z5192 u78 78) u126 126),Z1510,Z1510⟩,⟨(R u113 Z2529 113),(R (R Z7411 u28 28) u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3357⟩,⟨⟨(R u79 Z659 79),(R Z4692 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,(R Z5679 u126 126),Z1814,Z1814⟩,⟨(R u84 Z2691 84),(R (R Z7651 u28 28) u92 92),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3647⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3994,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R (R Z4920 u78 78) u126 126),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2022,Z6738,Z2022,Z2022⟩,(R u113 Z2953 113)⟩,⟨⟨Z258,(R Z4180 u78 78),Z258,Z258⟩,⟨Z1324,(R Z5104 u78 78),Z1324,Z1324⟩,⟨(R Z2318 u47 47),Z7001,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3197⟩,⟨⟨(R Z483 u42 42),Z4532,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),Z5522,(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,⟨(R u49 Z2547 49),(R (R Z7446 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3460⟩,⟨⟨(R u15 Z728 15),(R Z4726 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1854,Z5748,Z1854,Z1854⟩,⟨(R u113 Z2743 113),Z7691,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4034,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1159 88),(R Z4978 u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2116 106),Z6836,(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3006⟩,⟨⟨(R u15 Z308 15),Z4358,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1387,(R (R Z5137 u78 78) u126 126),Z1387,Z1387⟩,⟨Z2351,(R (R Z7095 u28 28) u92 92),Z2351,Z2351⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z539 79),Z4568,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5547,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3542⟩,⟨⟨(R u15 Z762 15),(R Z4754 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1901,Z5776,Z1901,Z1901⟩,⟨(R Z2802 u86 86),Z7727,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3767⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4084,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1228 88),Z5019,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6936,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u127 Z3061 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4419 u126 126),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1491,(R Z5160 u78 78),Z1491,Z1491⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z7157 u40 40) u104 104),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z612 u92 92),Z4616,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1761,Z5581,Z1761,Z1761⟩,⟨Z2658,(R (R Z7612 u40 40) u104 104),Z2658,Z2658⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4824,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1932,Z5807,Z1932,Z1932⟩,⟨(R u127 Z2849 127),Z7766,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1027 22),Z4901,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1971 u104 104),Z5869,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2914 49),(R (R Z7832 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4146 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1287,(R Z5050 u126 126),Z1287,Z1287⟩,⟨(R u44 Z2249 44),Z6984,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z447 65),Z4494,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1514 22),Z5429,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2533 113),(R (R Z7425 u28 28) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3395⟩,⟨⟨Z688,Z4700,Z688,Z688⟩,⟨(R u44 Z1820 44),Z5709,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2700,(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),Z2700,Z2700⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4006,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 (R u18 Z1093 18) 22),Z4958,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6783,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z2961⟩,⟨⟨(R u22 Z267 22),(R (R Z4188 u78 78) u126 126),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5110 u78 78),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2328,(R (R Z7009 u40 40) u104 104),Z2328,Z2328⟩,Z3202⟩,⟨⟨(R u106 Z495 106),Z4539,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1629 u28 28) u31 31),Z5533,(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7458,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3467⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z4733 u78 78),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z1867 u104 104),Z5755,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2753,Z7696,Z2753,Z2753⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,Z5003,Z1168,Z1168⟩,⟨(R u106 Z2168 106),Z6846,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3018⟩,⟨⟨(R u15 Z320 15),Z4380,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5146 u78 78),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2358,(R (R Z7107 u28 28) u92 92),Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z550 79),Z4580,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1733 u42 42),Z5555,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2621 113),(R (R Z7576 u28 28) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3563⟩,⟨⟨(R u15 Z766 15),(R Z4764 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,Z5780,Z1911,Z1911⟩,⟨Z2806,(R (R Z7734 u40 40) u104 104),Z2806,Z2806⟩,Z3799⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4098,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1238,Z5024,Z1238,Z1238⟩,⟨(R u44 Z2191 44),Z6942,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3071⟩,⟨⟨(R u88 Z382 88),Z4428,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1497 u95 95),(R (R Z5164 u78 78) u126 126),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z7320 u28 28) u92 92),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,(R Z3316 u126 126)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4630,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1789,(R Z5585 u126 126),Z1789,Z1789⟩,⟨(R Z2671 u20 20),(R (R Z7635 u28 28) u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3616⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z4855,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1942,Z5812,Z1942,Z1942⟩,⟨Z2859,(R (R Z7776 u40 40) u104 104),Z2859,Z2859⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,(R Z4910 u78 78),Z1065,Z1065⟩,⟨Z1975,Z6716,Z1975,Z1975⟩,(R u49 Z2927 49)⟩,⟨⟨(R u65 Z232 65),(R Z4156 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1297 18),Z5054,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 Z2259 44),Z6991,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u127 Z3165 127)⟩,⟨⟨Z455,(R Z4510 u126 126),Z455,Z455⟩,⟨(R u22 Z1518 22),Z5470,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2537 113),(R (R Z7432 u28 28) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3417⟩,⟨⟨Z692,Z4710,Z692,Z692⟩,⟨(R u44 Z1827 44),Z5715,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2717 49),(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z4964,Z1129,Z1129⟩,⟨Z2102,Z6791,Z2102,Z2102⟩,(R Z2988 u42 42)⟩,⟨⟨(R Z295 u78 78),Z4326,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1356,(R (R Z5114 u78 78) u126 126),Z1356,Z1356⟩,⟨Z2339,(R (R Z7018 u40 40) u104 104),Z2339,Z2339⟩,(R u63 Z3237 63)⟩,⟨⟨(R u106 Z505 106),Z4548,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u88 Z1647 88),Z5538,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2572 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3495⟩,⟨⟨(R u79 Z747 79),Z4742,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨Z2767,Z7704,Z2767,Z2767⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4052 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5010,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2172 106),(R (R Z6866 u40 40) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z340 79),Z4392,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1470 u31 31),(R Z5151 u78 78),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2368,(R (R Z7116 u28 28) u92 92),Z2368,Z2368⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z557 79),(R Z4588 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1737 u42 42),Z5562,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2632 113),Z7586,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3575⟩,⟨⟨(R u79 Z790 79),Z4803,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1919,Z5784,Z1919,Z1919⟩,⟨(R u63 Z2815 63),Z7744,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3827⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4108,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1262,(R Z5028 u126 126),Z1262,Z1262⟩,⟨(R u44 Z2198 44),Z6962,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3108⟩,⟨⟨(R u88 Z396 88),Z4450,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u22 Z1502 22),(R Z5184 u78 78),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2511 49),(R (R Z7339 u28 28) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨(R u15 Z621 15),Z4644,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1799,Z5619,Z1799,Z1799⟩,⟨Z2681,(R (R Z7640 u28 28) u92 92),Z2681,Z2681⟩,Z3620⟩,⟨⟨(R u84 Z950 84),Z4862,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1948 u40 40),Z5853,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7799 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28576 ok28576)
