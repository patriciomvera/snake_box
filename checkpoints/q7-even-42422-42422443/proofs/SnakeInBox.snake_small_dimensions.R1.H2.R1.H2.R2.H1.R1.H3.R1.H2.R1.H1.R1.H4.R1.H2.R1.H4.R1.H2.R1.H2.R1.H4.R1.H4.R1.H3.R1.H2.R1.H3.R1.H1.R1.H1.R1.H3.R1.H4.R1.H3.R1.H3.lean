import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s18136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150422829054728552500) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 972886380290555912) (lf 1466419) (lf 1466419)) (lf 138003542139083) (lf 810727101253877776)) (node (node (lf 10537279621) (lf 8855365009061525962828) (lf 10537279621) (lf 10537279621)) (node (lf 35737953542185) (lf 972892978165727252) (lf 35737953542185) (lf 35737953542185)) (lf 8389599349) (lf 1080962874132037656)) (node (node (lf 10330428900450345598984) (lf 860280998456541222) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 532543) (lf 120954064437284) (lf 532543) (lf 532543)) (lf 1056889) (lf 8855274910680699322396)) (node (node (lf 10805813393) (lf 122610311331932) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 945857082321043512) (lf 131405532717255) (lf 131405532717255)) (lf 3342661) (lf 927853678659469352))) (node (node (node (lf 4630683653) (lf 9150566944242804670516) (lf 4630683653) (lf 4630683653)) (node (lf 33538661834773) (lf 81368424153108) (lf 33538661834773) (lf 33538661834773)) (lf 1024093) (lf 837748699823554576)) (node (node (lf 13892706443) (lf 945860934235734024) (lf 13892706443) (lf 13892706443)) (node (lf 16644513972) (lf 990883183660941348) (lf 16644513972) (lf 16644513972)) (lf 16712130745) (lf 918844280247222296)) (node (node (lf 51131384569877) (lf 105014769909802) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 972880884745601062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3211529) (lf 9150503880653881835548)) (node (node (lf 56628540203047) (lf 666607519426314248) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716463577138528272) (lf 990893080876646456) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 3490139) (lf 98960341893164))) (node (node (node (lf 13355901063) (lf 1080966172667019322) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 6936741465019331723284) (lf 101716973740181) (lf 101716973740181)) (lf 193522637176864) (lf 8855364976076177129488)) (node (node (lf 14161191059) (lf 105013293121556) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 101159633616932) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 114852675792889672121417788) (lf 85766202261532)) (node (node (lf 12684861589) (lf 105015977476156) (lf 12684861589) (lf 12684861589)) (node (lf 4899512329) (lf 8117396148228301717546) (lf 4899512329) (lf 4899512329)) (lf 3227941) (lf 131948911886376)) (node (node (lf 32438747488267) (lf 747672312182259720) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852498965) (lf 990907372917112900) (lf 7852498965) (lf 7852498965)) (lf 3457393) (lf 113254932676652))) (node (node (node (lf 900799099506311300) (lf 1117024657037197376) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617327796375) (lf 828743702544842772) (lf 100617327796375) (lf 100617327796375)) (lf 68726792233005) (lf 131948911853592)) (node (node (lf 98966046916740) (lf 105015306240036) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723839311925) (lf 111055641018404) (lf 68723839311925) (lf 68723839311925)) (lf 2105567) (lf 981870486713892892)) (node (node (lf 1564827) (lf 14966227012) (lf 1564827) (lf 1564827)) (node (lf 119860459298954) (lf 846774594265645106) (lf 119860459298954) (lf 119860459298954)) (lf 3309875) (lf 927841584031383592)) (node (node (lf 1433647) (lf 8117396129536604045320) (lf 1433647) (lf 1433647)) (lf 9076798002144061472918) (lf 95662008287276) (lf 1135020364117164076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671687970868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816619602099) (lf 909801899304763400) (lf 102816619602099) (lf 102816619602099)) (lf 138003407855771) (lf 927820693310341136)) (node (node (lf 85771571773572) (lf 8855419052257054507084) (lf 85771571773572) (lf 85771571773572)) (node (lf 66524279119913) (lf 118757188796436) (lf 66524279119913) (lf 66524279119913)) (lf 8121147479) (lf 900819985864507416)) (node (node (lf 6107144219) (lf 891817740720455718) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 765703200681836582) (lf 1564859) (lf 1564859)) (lf 1056833) (lf 1080949679992602652)) (node (node (lf 352291) (lf 666607514057605128) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 101162854940728) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3293511) (lf 1135019264605519912))) (node (node (node (lf 1220741) (lf 9297996782744185028662) (lf 1220741) (lf 1220741)) (node (lf 64324987412501) (lf 118757188206612) (lf 64324987412501) (lf 64324987412501)) (lf 8389369885) (lf 1116971880478670864)) (node (node (lf 1187857) (lf 105012488142856) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 846770192460890148) (lf 32439015923739) (lf 32439015923739)) (lf 1153058410315055288) (lf 1117002666804314136)) (node (node (lf 10478164998020239958042) (lf 122610043469874) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 113812943986823) (lf 91266713419814) (lf 113812943986823) (lf 113812943986823)) (lf 3424537) (lf 9298140883638609985564)) (node (node (lf 100617059360903) (lf 846751500763168776) (lf 100617059360903) (lf 100617059360903)) (node (lf 119861130453138) (lf 103361341325372) (lf 119861130453138) (lf 119861130453138)) (lf 3440993) (lf 1135006070465789996))) (node (node (node (lf 22541666230281) (lf 918844280247222336) (lf 22541666230281) (lf 22541666230281)) (node (lf 101167217918100) (lf 6789203541226405904404) (lf 101167217918100) (lf 101167217918100)) (lf 13060808272824844697634) (lf 85766202163224)) (node (node (lf 14161240211) (lf 909832138022010900) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 118759604289572) (lf 1548349) (lf 1548349)) (lf 140754468946108) (lf 1080949679992406044)) (node (node (lf 8117414157133615939732) (lf 105015977869372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118760746303624) (lf 972880885014036522) (lf 118760746303624) (lf 118760746303624)) (lf 3162407) (lf 819754091852234792)) (node (node (lf 102816082649227) (lf 765686708007419912) (lf 102816082649227) (lf 102816082649227)) (node (lf 1540278906820018198) (lf 14496464964) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3424633) (lf 136347495432236))) (node (node (node (lf 5033517067) (lf 8043699260418551283784) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651826838) (lf 7453331363877431509012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13429788191944845393964) (lf 4295327768)) (node (node (lf 3691192343) (lf 105015977410596) (lf 3691192343) (lf 3691192343)) (node (lf 33538661785629) (lf 7248314404) (lf 33538661785629) (lf 33538661785629)) (lf 2056415) (lf 7379481341585722294300)) (node (node (lf 1826967) (lf 118760813355082) (lf 1826967) (lf 1826967)) (node (lf 6241755211) (lf 118759202127922) (lf 6241755211) (lf 6241755211)) (lf 3350935) (lf 109955995140136)) (node (node (lf 11745452199) (lf 7305757404690416893960) (lf 11745452199) (lf 11745452199)) (lf 16644776150) (lf 810727101253746704) (lf 1117024657037197356)))) (node (node (node (node (lf 1138823) (lf 9150485879449511854132) (lf 1138823) (lf 1138823)) (node (lf 100067639189650) (lf 118756383490056) (lf 100067639189650) (lf 100067639189650)) (lf 9224371956382669815962) (lf 900799095143497744)) (node (node (lf 112160656146564) (lf 9150666037728258162766) (lf 112160656146564) (lf 112160656146564)) (node (lf 66524816023577) (lf 81371645968404) (lf 66524816023577) (lf 66524816023577)) (lf 16712130743) (lf 1116992771199516696)) (node (node (lf 14698127515) (lf 1004423674323501094) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 765703203366191142) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 141304157634800) (lf 7600959364060951412764)) (node (node (lf 10773096719422698307588) (lf 6936642379230459625480) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 925775) (lf 909828287046959160) (lf 925775) (lf 925775)) (lf 3244363) (lf 1135039055815114792))) (node (node (node (lf 4765048839) (lf 1080963973643763766) (lf 4765048839) (lf 4765048839)) (node (lf 31339638464533) (lf 6789149498030877360148) (lf 31339638464533) (lf 31339638464533)) (lf 139103053652125) (lf 8043681215233716191248)) (node (node (lf 1319057) (lf 860278798225293332) (lf 1319057) (lf 1319057)) (node (lf 138001394393267) (lf 118758664650788) (lf 138001394393267) (lf 138001394393267)) (lf 16980598971) (lf 1080976068271767576)) (node (node (lf 12684861595) (lf 1004406083345154104) (lf 12684861595) (lf 12684861595)) (node (lf 963883583378350214) (lf 118758396756006) (lf 963883583378350214) (lf 963883583378350214)) (lf 3440925) (lf 100059182366760)) (node (node (lf 31338833174565) (lf 118756382900232) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241804357) (lf 118759873216572) (lf 6241804357) (lf 6241804357)) (lf 3539297) (lf 1135007169977434156))) (node (node (node (lf 79790579942186610048679940) (lf 1117002666804314176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339772796967) (lf 801722105317441556) (lf 31339772796967) (lf 31339772796967)) (lf 2040009) (lf 1134992876326060056)) (node (node (lf 1946361877) (lf 122610043224084) (lf 1946361877) (lf 1946361877)) (node (lf 68723839311931) (lf 103358656905252) (lf 68723839311931) (lf 68723839311931)) (lf 140754468700348) (lf 810733698323677212)) (node (node (lf 221207) (lf 115461539381316) (lf 221207) (lf 221207)) (node (lf 99740291233316286277107722) (lf 93465736675370) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 3424553) (lf 918833285130780712)) (node (node (lf 12483649674) (lf 972870987127537672) (lf 12483649674) (lf 12483649674)) (node (lf 135804250415315) (lf 118761349611602) (lf 135804250415315) (lf 135804250415315)) (lf 3187075) (lf 1080973869248479276))) (node (node (node (lf 1663115) (lf 8043708267617806041160) (lf 1663115) (lf 1663115)) (node (lf 31339772813353) (lf 846758101591228436) (lf 31339772813353) (lf 31339772813353)) (lf 16175194319) (lf 131948911886360)) (node (node (lf 14429642899) (lf 115461539381284) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665309) (lf 111057922768932) (lf 103916399665309) (lf 103916399665309)) (lf 1958111) (lf 7600869292068403839004)) (node (node (lf 2214830105) (lf 118761350226002) (lf 2214830105) (lf 2214830105)) (node (lf 7315497029) (lf 7305757431078695960632) (lf 7315497029) (lf 7315497029)) (lf 3473729) (lf 131948912050216)) (node (node (lf 131403384971407) (lf 846751504521461768) (lf 131403384971407) (lf 131403384971407)) (lf 1794139) (lf 1134986279256260624) (lf 6862999539014284247086)))) (node (node (node (node (lf 1409359877) (lf 9298077846437966217268) (lf 1409359877) (lf 1409359877)) (node (lf 33538930286643) (lf 747678904554389524) (lf 33538930286643) (lf 33538930286643)) (lf 8389369947) (lf 6715425569931664982032)) (node (node (lf 9731956871) (lf 1004384089891045384) (lf 9731956871) (lf 9731956871)) (node (lf 136351858475188) (lf 91264028819492) (lf 136351858475188) (lf 136351858475188)) (lf 1693419988264583224) (lf 113254932676632)) (node (node (lf 14698111115) (lf 105014769516586) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 972878685722312742) (lf 581699) (lf 581699)) (lf 3252619) (lf 7600977378459460927516)) (node (node (lf 30239724216359) (lf 7748299118475156291592) (lf 30239724216359) (lf 30239724216359)) (node (lf 630801) (lf 990910677626093624) (lf 630801) (lf 630801)) (lf 3359063) (lf 95661806960684))) (node (node (node (lf 13355786375) (lf 9150485880549023481910) (lf 13355786375) (lf 13355786375)) (node (lf 64325524299813) (lf 972868788909555732) (lf 64325524299813) (lf 64325524299813)) (lf 138553297830044) (lf 8043699229632225706000)) (node (node (lf 5570453523) (lf 860285395295158292) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 97861098684452) (lf 138001260109995) (lf 138001260109995)) (lf 68727329366109) (lf 1117005965339246616)) (node (node (lf 121506840682645) (lf 1004418177973239864) (lf 121506840682645) (lf 121506840682645)) (node (lf 1646665) (lf 6936804527508742930474) (lf 1646665) (lf 1646665)) (lf 3473695) (lf 112155286667304)) (node (node (lf 1333096278779019300) (lf 6272640657369000624136) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 5570600981) (lf 108858899480644) (lf 5570600981) (lf 5570600981)) (lf 3178861) (lf 1080966172666970156))) (node (node (node (lf 79791760605869320014209030) (lf 1117004865827602496) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 135802102669491) (lf 7453313349478921994260) (lf 135802102669491) (lf 135802102669491)) (lf 7315742763) (lf 4295295000)) (node (node (lf 99516339626117) (lf 122605479559188) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570860077) (lf 990895278289027108) (lf 68723570860077) (lf 68723570860077)) (lf 14093889000144529899582) (lf 900805692213264412)) (node (node (lf 1564833) (lf 122610311200836) (lf 1564833) (lf 1564833)) (node (lf 120410282221707) (lf 118758665191466) (lf 120410282221707) (lf 120410282221707)) (lf 3391789) (lf 837769590141796392)) (node (node (lf 59927477723179) (lf 801715508247674888) (lf 59927477723179) (lf 59927477723179)) (lf 118211661586583) (lf 3539325) (lf 981896874993221676))) (node (node (node (lf 13624500363) (lf 8855419050058031251528) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023607) (lf 81371108769812) (lf 66524816023607) (lf 66524816023607)) (lf 1657395039200723052) (lf 819754091852234776)) (node (node (lf 31337759301641) (lf 120959097602084) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916332548252) (lf 120960775323684) (lf 103916332548252) (lf 103916332548252)) (lf 8658067569) (lf 9297969746852769595420)) (node (node (lf 4362346521) (lf 14497079404) (lf 4362346521) (lf 4362346521)) (node (lf 14765629642) (lf 8117414170323392626744) (lf 14765629642) (lf 14765629642)) (lf 3178821) (lf 927851479636181032)) (node (node (lf 1966254) (lf 118756383162376) (lf 1966254) (lf 1966254)) (lf 12765696388745191309338) (lf 7379400270195359711248) (lf 7527172397661583638574))))) (node (node (node (node (node (lf 90119) (lf 900818886352961588) (lf 90119) (lf 90119)) (node (lf 92487031319406406334308386) (lf 891787500258377736) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 121510733373595) (lf 819734300642836496)) (node (node (lf 13758505093) (lf 9150512914241415659596) (lf 13758505093) (lf 13758505093)) (node (lf 35737953542169) (lf 8117513229723985657876) (lf 35737953542169) (lf 35737953542169)) (lf 8121131061) (lf 1116991671687872536)) (node (node (lf 10330428900450345582600) (lf 860285396503117862) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516155) (lf 7785512996) (lf 516155) (lf 516155)) (lf 8658034753) (lf 9297996768450533867548)) (node (node (lf 10805805200) (lf 120959097798748) (lf 10805805200) (lf 10805805200)) (node (lf 113813078204559) (lf 118759604387896) (lf 113813078204559) (lf 113813078204559)) (lf 3162439) (lf 981896874993221672))) (node (node (node (lf 4630814725) (lf 9150666023434607001652) (lf 4630814725) (lf 4630814725)) (node (lf 64325524299827) (lf 891794094777729044) (lf 64325524299827) (lf 64325524299827)) (lf 761885) (lf 9297996761853464100880)) (node (node (lf 11745222791) (lf 1004418174752014344) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 91266713174052) (lf 1531963) (lf 1531963)) (lf 17249018073) (lf 927851479636181016)) (node (node (lf 10478020867438799962132) (lf 1004406082942500914) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217821732469624815622) (lf 846767996659007526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3293449) (lf 9298077833243826683932)) (node (node (lf 88858040197222780681601030) (lf 747672307484622856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 101162855268408) (lf 1728595) (lf 1728595)) (lf 3318163) (lf 981883680853491756))) (node (node (node (lf 13356032135) (lf 1135009369000771642) (lf 13356032135) (lf 13356032135)) (node (lf 103915996995733) (lf 765693305077186580) (lf 103915996995733) (lf 103915996995733)) (lf 876647) (lf 9298140877041540218896)) (node (node (lf 12013723795) (lf 122605479165972) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 891813885987192868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 139105067049149) (lf 900805692213231644)) (node (node (lf 14832345237) (lf 122608163520572) (lf 14832345237) (lf 14832345237)) (node (lf 14564270279) (lf 828755797172748330) (lf 14564270279) (lf 14564270279)) (lf 3260709) (lf 136347495268392)) (node (node (lf 58827831894059) (lf 747672312719130632) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852302357) (lf 115456506216516) (lf 7852302357) (lf 7852302357)) (lf 3482023) (lf 117653516058668))) (node (node (node (lf 109960357789828) (lf 1135039055815114816) (lf 109960357789828) (lf 109960357789828)) (node (lf 7010591510958326464662) (lf 828743703081713684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13429788193594314408012) (lf 136347495235608)) (node (node (lf 810733704834072708) (lf 122607492284452) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221912093) (lf 115454224400420) (lf 35738221912093) (lf 35738221912093)) (lf 2105535) (lf 1080949679992438812)) (node (node (lf 1826971) (lf 122610043633734) (lf 1826971) (lf 1826971)) (node (lf 119860593516682) (lf 118759201734706) (lf 119860593516682) (lf 119860593516682)) (lf 3326259) (lf 1080963973643681832)) (node (node (lf 25841409253391) (lf 828737105475076104) (lf 25841409253391) (lf 25841409253391)) (lf 9076798001593970114710) (lf 4496818220) (lf 1080981565829988396)))) (node (node (node (node (lf 1106053) (lf 1135006070465888308) (lf 1106053) (lf 1106053)) (node (lf 100617462112403) (lf 8117513223126915891208) (lf 100617462112403) (lf 100617462112403)) (lf 138003407790235) (lf 1080943082922639376)) (node (node (lf 918820095555354756) (lf 9298140910026889052236) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 66524279119897) (lf 118757188861972) (lf 66524279119897) (lf 66524279119897)) (lf 8121147447) (lf 918834384642424856)) (node (node (lf 10537361555) (lf 909832139229970470) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 7305676356389798494246) (lf 1564855) (lf 1564855)) (lf 17249050873) (lf 1116978477548437532)) (node (node (lf 417827) (lf 6124985639985762959368) (lf 417827) (lf 417827)) (node (lf 1071978770998018190) (lf 972886383511781432) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3342663) (lf 1080977167783411752))) (node (node (node (lf 1105927) (lf 900819985864589366) (lf 1105927) (lf 1105927)) (node (lf 33538930286629) (lf 990873288056274964) (lf 33538930286629) (lf 33538930286629)) (lf 8389369885) (lf 1134986279256588304)) (node (node (lf 1187983) (lf 122604674252808) (lf 1187983) (lf 1187983)) (node (lf 94905178124558541550665754) (lf 93463052107812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2056315) (lf 1135017065582231576)) (node (node (lf 10478164998020038606868) (lf 1004423675128807474) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 118210990497927) (lf 91267250290726) (lf 118210990497927) (lf 118210990497927)) (lf 3490073) (lf 9298275991627431346204)) (node (node (lf 12215238823) (lf 74771354386440) (lf 12215238823) (lf 12215238823)) (node (lf 14363025554) (lf 891816087560699964) (lf 14363025554) (lf 14363025554)) (lf 3473761) (lf 837769590141796396))) (node (node (node (lf 40133852274697) (lf 927851479636181056) (lf 40133852274697) (lf 40133852274697)) (node (lf 103366241173652) (lf 6936777493816350752788) (lf 103366241173652) (lf 103366241173652)) (lf 6912794663) (lf 918820090991050776)) (node (node (lf 14161436819) (lf 1004413777510744084) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026805) (lf 990893079265738788) (lf 35738222026805) (lf 35738222026805)) (lf 1153060609606779068) (lf 1116978477548240924)) (node (node (lf 270363) (lf 122608163913788) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 846770195682263082) (lf 1663051) (lf 1663051)) (lf 3211559) (lf 837768490630152232)) (node (node (lf 102266259726474) (lf 7305676339897124077576) (lf 102266259726474) (lf 102266259726474)) (node (lf 1540295949585891350) (lf 120954064437316) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3449251) (lf 138546787123244))) (node (node (node (lf 1171595) (lf 8855355999663247949896) (lf 1171595) (lf 1171595)) (node (lf 9076653868811560468630) (lf 972880883537641492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1957999) (lf 109955994976280)) (node (node (lf 5838675991) (lf 122608163455012) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 7785185316) (lf 68723570810925) (lf 68723570810925)) (lf 2056383) (lf 6862999529118679597084)) (node (node (lf 1564815) (lf 122610043666506) (lf 1564815) (lf 1564815)) (node (lf 7315497035) (lf 990889782341763122) (lf 7315497035) (lf 7315497035)) (lf 3375425) (lf 112155286831144)) (node (node (lf 16040452267) (lf 972880882732335112) (lf 16040452267) (lf 16040452267)) (lf 136354006221000) (lf 79169132363792) (lf 1135039055815114796)))) (node (node (node (node (lf 1204359) (lf 9298059832039456702516) (lf 1204359) (lf 1204359)) (node (lf 102266662445202) (lf 118756383555592) (lf 102266662445202) (lf 102266662445202)) (lf 1810525) (lf 918813493921415184)) (node (node (lf 112160656195716) (lf 9298239990318203011150) (lf 112160656195716) (lf 112160656195716)) (node (lf 66524279021593) (lf 765703198936973348) (lf 66524279021593) (lf 66524279021593)) (lf 16577650871) (lf 918836583665713176)) (node (node (lf 12550627475) (lf 105014501408806) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 801732000922091558) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 3162371) (lf 8043681221830785957916)) (node (node (lf 10773132748219717271556) (lf 666607516205088776) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 647185) (lf 972892980581646392) (lf 647185) (lf 647185)) (lf 3293515) (lf 1135043453861691432))) (node (node (node (lf 9597689991) (lf 1116992771199598646) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 6936723450620822208532) (lf 64325255864357) (lf 64325255864357)) (lf 121510666272924) (lf 8855337954478412857360)) (node (node (lf 1204243) (lf 1004393986301149204) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 93465736462372) (lf 103916399583387) (lf 103916399583387)) (lf 16846119099) (lf 1117004865827602456)) (node (node (lf 14832345243) (lf 105015709040696) (lf 14832345243) (lf 14832345243)) (node (lf 113263121064070) (lf 118758396821542) (lf 113263121064070) (lf 113263121064070)) (lf 3490077) (lf 102258474057768)) (node (node (lf 22542605918217) (lf 990866690986508296) (lf 22542605918217) (lf 22542605918217)) (node (lf 7852499027) (lf 990895279899902012) (lf 7852499027) (lf 7852499027)) (lf 3162467) (lf 102258876825644))) (node (node (node (lf 79791760533807327459983364) (lf 1135017065582231616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 93696104730989123407757334) (lf 6936804515414115024916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16712081609) (lf 2953117720)) (node (node (lf 3556974613) (lf 990896931314827284) (lf 3556974613) (lf 3556974613)) (node (lf 33539064504365) (lf 891816085010481188) (lf 33539064504365) (lf 33539064504365)) (lf 1056887) (lf 819740897712635932)) (node (node (lf 10551816850932691550222) (lf 14497079364) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 99740291233317385788735498) (lf 93466273546282) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3457321) (lf 1080962874132037672)) (node (node (lf 102266259726474) (lf 765686710691774472) (lf 102266259726474) (lf 102266259726474)) (node (lf 119311441748119) (lf 990907374527807570) (lf 119311441748119) (lf 119311441748119)) (lf 3219847) (lf 1117002666804314156))) (node (node (node (lf 11476787339) (lf 8855365006862502707272) (lf 11476787339) (lf 11476787339)) (node (lf 31339772813337) (lf 945837291111743508) (lf 31339772813337) (lf 31339772813337)) (lf 16175194287) (lf 136347495268376)) (node (node (lf 12282159239) (lf 122609640030244) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021045) (lf 111058459639844) (lf 139100906021045) (lf 139100906021045)) (lf 1958079) (lf 8043591149838238384156)) (node (node (lf 4362346525) (lf 122610043732050) (lf 4362346525) (lf 4362346525)) (node (lf 7315628109) (lf 7453331383668640809016) (lf 7315628109) (lf 7315628109)) (lf 3506497) (lf 136347495432232)) (node (node (lf 8781505959233624260750) (lf 891787497708224520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 67626206978131) (lf 702640709660016656) (lf 9150395804158429397038)))) (node (node (node (node (lf 2483101701) (lf 8855364995867386429492) (lf 2483101701) (lf 2483101701)) (node (lf 31339638579237) (lf 801722100888141844) (lf 31339638579237) (lf 31339638579237)) (lf 6241869853) (lf 810727102059282448)) (node (node (lf 11745239183) (lf 860278797419986952) (lf 11745239183) (lf 11745239183)) (node (lf 136351858475188) (lf 891803990382395428) (lf 136351858475188) (lf 136351858475188)) (lf 1693423836756623416) (lf 131948912050200)) (node (node (lf 14698373275) (lf 118760074985514) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 8117396146029278461990) (lf 614467) (lf 614467)) (lf 3318163) (lf 7896125283639350624284)) (node (node (lf 56628003282983) (lf 972858892499451912) (lf 56628003282983) (lf 56628003282983)) (node (lf 925769) (lf 118759604715576) (lf 925769) (lf 925769)) (lf 3424599) (lf 900815587817930796))) (node (node (node (lf 11208351879) (lf 8855355989767643299894) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299797) (lf 747678909252026388) (lf 64325524299797) (lf 64325524299797)) (lf 1827035) (lf 8855355968876922372112)) (node (node (lf 10134659219) (lf 1004400583371014164) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109979) (lf 118759201587236) (lf 138001260109979) (lf 138001260109979)) (lf 68727329366077) (lf 1135026961187029016)) (node (node (lf 12684894365) (lf 118760075100216) (lf 12684894365) (lf 12684894365)) (node (lf 4899528773) (lf 828755794488393770) (lf 4899528773) (lf 4899528773)) (lf 3490079) (lf 113254932512808)) (node (node (lf 1400875) (lf 747672309497905160) (lf 1400875) (lf 1400875)) (node (lf 7852417045) (lf 108859436351556) (lf 7852417045) (lf 7852417045)) (lf 3195245) (lf 1135009369000722476))) (node (node (node (lf 79791760605869320014209028) (lf 1135019264605519936) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101717107859607) (lf 7748461254658811691028) (lf 101717107859607) (lf 101717107859607)) (lf 7181262891) (lf 109955994943512)) (node (node (lf 810733704834072708) (lf 105014500835364) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860061) (lf 103361341259812) (lf 68723570860061) (lf 68723570860061)) (lf 2105595) (lf 918820090991181852)) (node (node (lf 1826977) (lf 12818677828) (lf 1826977) (lf 1826977)) (node (lf 119860593524939) (lf 6936804531906789441586) (lf 119860593524939) (lf 119860593524939)) (lf 3457325) (lf 100059853537320)) (node (node (lf 59927477723173) (lf 6936804508817045258248) (lf 59927477723173) (lf 59927477723173)) (lf 135804116066455) (lf 3359103) (lf 1080976068271767596))) (node (node (node (lf 10537279627) (lf 9150666034429723279432) (lf 10537279627) (lf 10537279627)) (node (lf 31339772715033) (lf 81371645640724) (lf 31339772715033) (lf 31339772715033)) (lf 1974511) (lf 98960341893144)) (node (node (lf 31337759285257) (lf 122610311200804) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551150198940) (lf 14496399396) (lf 138551150198940) (lf 138551150198940)) (lf 1056893) (lf 7527091322972686172188)) (node (node (lf 270361) (lf 14967046252) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 846777892263657528) (lf 1695823) (lf 1695823)) (lf 3195205) (lf 1080973869248479272)) (node (node (lf 16107552912) (lf 990866690986770440) (lf 16107552912) (lf 16107552912)) (lf 121510733439179) (lf 7526974222785304559632) (lf 6863008549512073887796))))) (node (node (node (node (node (lf 155655) (lf 918833285130879028) (lf 155655) (lf 155655)) (node (lf 92487031301390908245950482) (lf 891787500795248648) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 138003407855819) (lf 79169132494864)) (node (node (lf 13758603409) (lf 9298086866831360507980) (lf 13758603409) (lf 13758603409)) (node (lf 66524816023605) (lf 945837293393559572) (lf 66524816023605) (lf 66524816023605)) (lf 8389566517) (lf 1135006070465789976)) (node (node (lf 1269787) (lf 860288695038050342) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 6789167522324991524902) (lf 516151) (lf 516151)) (lf 1056881) (lf 900805692213428252)) (node (node (lf 303139) (lf 122610311397468) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 990893079265837112) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3211591) (lf 1080976068271767592))) (node (node (node (lf 1122437) (lf 9298276004821570879540) (lf 1122437) (lf 1122437)) (node (lf 29140480991253) (lf 909808493555646484) (lf 29140480991253) (lf 29140480991253)) (lf 8389369933) (lf 900799095143661584)) (node (node (lf 13892706439) (lf 122610043125768) (lf 13892706439) (lf 13892706439)) (node (lf 33539064487979) (lf 91267250044964) (lf 33539064487979) (lf 33539064487979)) (lf 17249018041) (lf 981894675969933336)) (node (node (lf 10478164982626875818004) (lf 105015306387506) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768159698950) (lf 945847186716393510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3326217) (lf 8855364982673246896156)) (node (node (lf 88859811084653856798556166) (lf 765686706262540296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107619411) (lf 891816085010546748) (lf 6107619411) (lf 6107619411)) (lf 3375457) (lf 1080962874132037676))) (node (node (node (lf 7305658333200028598407) (lf 9298059835337991585850) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916265447573) (lf 8117333085738890510356) (lf 103916265447573) (lf 103916265447573)) (lf 942183) (lf 85764591550488)) (node (node (lf 14161207443) (lf 891817739512496148) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 909828284765110308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 141304224522429) (lf 918820090991149084)) (node (node (lf 121508719730837) (lf 118760075132988) (lf 121508719730837) (lf 121508719730837)) (node (lf 13490512009) (lf 828755797709619242) (lf 13490512009) (lf 13490512009)) (lf 3309861) (lf 138546786959400)) (node (node (lf 90068884532267570048622626) (lf 6789167505832317108232) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1761367) (lf 120960775323716) (lf 1761367) (lf 1761367)) (lf 3252619) (lf 119852807749676))) (node (node (node (lf 109960827576454) (lf 1135043453861691456) (lf 109960827576454) (lf 109960827576454)) (node (lf 9076653869361651925158) (lf 846758098370002964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13429788193594314407980) (lf 138546786926616)) (node (node (lf 98966516703364) (lf 105015708942372) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723839311917) (lf 14496071716) (lf 68723839311917) (lf 68723839311917)) (lf 2056439) (lf 1116978477548273692)) (node (node (lf 1237135) (lf 1004423676470984774) (lf 1237135) (lf 1237135)) (node (lf 1679437) (lf 97864320057394) (lf 1679437) (lf 1679437)) (lf 3359031) (lf 1116992771199516712)) (node (node (lf 11142328850567594852366) (lf 828737106011947016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 136903762043081) (lf 79167521751056) (lf 1080983764853276716)))) (node (node (node (node (lf 1138821) (lf 7600959377255090946100) (lf 1138821) (lf 1138821)) (node (lf 102816619585683) (lf 945830696323792904) (lf 102816619585683) (lf 102816619585683)) (lf 9224371956933029675162) (lf 1116971880478474256)) (node (node (lf 112159850840196) (lf 9150666036628746534988) (lf 112159850840196) (lf 112159850840196)) (node (lf 35737953443865) (lf 990873289130475540) (lf 35737953443865) (lf 35737953443865)) (lf 7986667575) (lf 927841584031383576)) (node (node (lf 10537361547) (lf 122610043371558) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 7453250308979743342630) (lf 1564847) (lf 1564847)) (lf 17249050865) (lf 1134992876326354972)) (node (node (lf 29140078370853) (lf 6272559592575707807752) (lf 29140078370853) (lf 29140078370853)) (node (lf 647245) (lf 891813888537444408) (lf 647245) (lf 647245)) (lf 3162443) (lf 1135020364117164072))) (node (node (node (lf 2617319431) (lf 918834384642506806) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286613) (lf 81371108507668) (lf 33538930286613) (lf 33538930286613)) (lf 139103053766861) (lf 7527172381168909221904)) (node (node (lf 10805715081) (lf 105013292859412) (lf 10805715081) (lf 10805715081)) (node (lf 103916399648939) (lf 891806189405683748) (lf 103916399648939) (lf 103916399648939)) (lf 8389615707) (lf 927853678659469336)) (node (node (lf 10478164998020239958036) (lf 105015306780722) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 118211393151111) (lf 891803992932794406) (lf 118211393151111) (lf 118211393151111)) (lf 3375389) (lf 95660598984744)) (node (node (lf 11678310534) (lf 891787497707962376) (lf 11678310534) (lf 11678310534)) (node (lf 14631461010) (lf 909830486070214716) (lf 14631461010) (lf 14631461010)) (lf 3490145) (lf 100059853537324))) (node (node (node (lf 40134926016521) (lf 981894675969933376) (lf 40134926016521) (lf 40134926016521)) (node (lf 103366442524820) (lf 801722102096216084) (lf 103366442524820) (lf 103366442524820)) (lf 2040049) (lf 981870486713761816)) (node (node (lf 1220629) (lf 945860935041040404) (lf 1220629) (lf 1220629)) (node (lf 35738222026797) (lf 101162317971492) (lf 35738222026797) (lf 35738222026797)) (lf 1153060609606779068) (lf 1134992876326158364)) (node (node (lf 270359) (lf 122608834625604) (lf 270359) (lf 270359)) (node (lf 99740291233317385855918146) (lf 891806189405896746) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 3326247) (lf 98960341893160)) (node (node (lf 12483674283) (lf 7453250292487068925960) (lf 12483674283) (lf 12483674283)) (node (lf 1540295949585793046) (lf 7785513028) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3506553) (lf 918844280247222316))) (node (node (node (lf 1269899) (lf 9150503904843137646664) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 8117414150532183326740) (lf 1515577) (lf 1515577)) (lf 7584210991) (lf 112155286667288)) (node (node (lf 5838921751) (lf 12818350116) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810909) (lf 108858899480612) (lf 68723570810909) (lf 68723570810909)) (lf 2023663) (lf 810733699129049116)) (node (node (lf 1826959) (lf 1004423676739420234) (lf 1826959) (lf 1826959)) (node (lf 59928551710789) (lf 97864320385074) (lf 59928551710789) (lf 59928551710789)) (lf 3408193) (lf 113254932676648)) (node (node (lf 11745419407) (lf 8117414143935113560072) (lf 11745419407) (lf 11745419407)) (lf 136354006221000) (lf 918813493921251344) (lf 1135043453861691436)))) (node (node (node (node (lf 1204363) (lf 8043699249423435006004) (lf 1204363) (lf 1204363)) (node (lf 102266796662930) (lf 990866692597579784) (lf 102266796662930) (lf 102266796662930)) (lf 761947) (lf 927820693310373904)) (node (node (lf 5301985295) (lf 9298276025712291807322) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297269) (lf 828753594659684388) (lf 136901614297269) (lf 136901614297269)) (lf 136356019486902) (lf 109955995140120)) (node (node (lf 14698111123) (lf 105014501474342) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 6936804525309719674918) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 3187075) (lf 8855337961075482624028)) (node (node (lf 10773132750418740527108) (lf 7305577260705321746440) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 630857) (lf 8117513249515194957880) (lf 630857) (lf 630857)) (lf 3211601) (lf 819750793317302316))) (node (node (node (lf 10134560903) (lf 7527172402059630149686) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 747678906567671828) (lf 64325255864341) (lf 64325255864341)) (lf 138553297944732) (lf 9298059812248247402512)) (node (node (lf 3422724115) (lf 860280997248581652) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393259) (lf 828760191729549348) (lf 138001394393259) (lf 138001394393259)) (lf 138555311210682) (lf 1135019264605519896)) (node (node (lf 121508719730843) (lf 122607895085112) (lf 121508719730843) (lf 121508719730843)) (node (lf 117661167575174) (lf 91267250618406) (lf 117661167575174) (lf 117661167575174)) (lf 3522845) (lf 4295327784)) (node (node (lf 31338833174537) (lf 74774038741000) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241804309) (lf 103361878523964) (lf 6241804309) (lf 6241804309)) (lf 3309923) (lf 900822184887795756))) (node (node (node (lf 79791760605864921497911300) (lf 927853678659469376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101717107957927) (lf 828743699860488212) (lf 101717107957927) (lf 101717107957927)) (lf 16644964552) (lf 98959536488472)) (node (node (lf 83417800140907063963435012) (lf 1004423673115541524) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064504349) (lf 909830483788398628) (lf 33539064504349) (lf 33539064504349)) (lf 1007735) (lf 837755296490553372)) (node (node (lf 1319067) (lf 14967046212) (lf 1319067) (lf 1319067)) (node (lf 120410416455883) (lf 891806191956049962) (lf 120410416455883) (lf 120410416455883)) (lf 3162411) (lf 1116991671687872552)) (node (node (lf 33538124898341) (lf 765686711228645384) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804250415303) (lf 120960775520348) (lf 135804250415303) (lf 135804250415303)) (lf 3391869) (lf 1135017065582231596))) (node (node (node (lf 11476885643) (lf 9150512912042392404040) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558569) (lf 118757188468756) (lf 35737953558569) (lf 35737953558569)) (lf 16040714415) (lf 138546786959384)) (node (node (lf 14429642887) (lf 14497079332) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 990907372917112868) (lf 139100906021021) (lf 139100906021021)) (lf 9445859000902036996286) (lf 8855247889082935050268)) (node (node (lf 270365) (lf 122609640308818) (lf 270365) (lf 270365)) (node (lf 59929625468997) (lf 7748479288848530505784) (lf 59929625468997) (lf 59929625468997)) (lf 3522881) (lf 138546787123240)) (node (node (lf 16174669969) (lf 909801896486141960) (lf 16174669969) (lf 16174669969)) (lf 12765696388745191374922) (lf 6862891436130552741904) (lf 9297996778346138517550)))) (node (node (node (node (lf 4630585349) (lf 9150512901047276126260) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864371) (lf 828743699055018004) (lf 64325255864371) (lf 64325255864371)) (lf 68725718605853) (lf 7379508356586416799760)) (node (node (lf 13892722831) (lf 860280996443275272) (lf 13892722831) (lf 13892722831)) (node (lf 136351858475188) (lf 909818389160312868) (lf 136351858475188) (lf 136351858475188)) (lf 1693423836756607032) (lf 136347495432216)) (node (node (lf 8043618171440365453450) (lf 122610043404330) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953832472922519257092) (lf 828753598149492774) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 3350935) (lf 8043699236229295472668)) (node (node (lf 56628540153895) (lf 8117233999950018412552) (lf 56628540153895) (lf 56628540153895)) (node (lf 598033) (lf 118759604781112) (lf 598033) (lf 598033)) (lf 3490135) (lf 819754091852234796))) (node (node (node (lf 13355835527) (lf 900822184887844922) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 747678909788897300) (lf 64324987297813) (lf 64324987297813)) (lf 1827031) (lf 9298077826646756917264)) (node (node (lf 10403094675) (lf 1004403881905946644) (lf 10403094675) (lf 10403094675)) (node (lf 138001260044443) (lf 97864319909924) (lf 138001260044443) (lf 138001260044443)) (lf 68727329235005) (lf 1117024657037197336)) (node (node (lf 14832378013) (lf 122610043519032) (lf 14832378013) (lf 14832378013)) (node (lf 40136939708425) (lf 7305739408983605051434) (lf 40136939708425) (lf 40136939708425)) (lf 3178789) (lf 117653515894824)) (node (node (lf 32438747504683) (lf 972868788104249352) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852499013) (lf 111057922768964) (lf 7852499013) (lf 7852499013)) (lf 3244397) (lf 109955995140140))) (node (node (node (lf 79174032212100) (lf 1080977167783411776) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669479) (lf 972878684514353172) (lf 135802102669479) (lf 135802102669479)) (lf 68727060930605) (lf 112155286634520)) (node (node (lf 85771907383428) (lf 93462716563492) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738221977645) (lf 103361878130724) (lf 35738221977645) (lf 35738221977645)) (lf 2105591) (lf 927827290380140572)) (node (node (lf 1269911) (lf 14966161476) (lf 1269911) (lf 1269911)) (node (lf 981897982156300426) (lf 972878686527619122) (lf 981897982156300426) (lf 981897982156300426)) (lf 3359023) (lf 900819985864507432)) (node (node (lf 1351112876580225060) (lf 828737102790721544) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 9076798002144061571270) (lf 3383707) (lf 1135019264605519916))) (node (node (node (lf 13758505099) (lf 9298239987019668127816) (lf 13758505099) (lf 13758505099)) (node (lf 66524279136297) (lf 891794097865015316) (lf 66524279136297) (lf 66524279136297)) (lf 2105585) (lf 900818886352863256)) (node (node (lf 10330428900450345598996) (lf 12818743332) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138551150149788) (lf 14496464932) (lf 138551150149788) (lf 138551150149788)) (lf 8658067521) (lf 837755296893321244)) (node (node (lf 270353) (lf 14497079412) (lf 270353) (lf 270353)) (node (lf 5302214727) (lf 846777892800528440) (lf 5302214727) (lf 5302214727)) (lf 3227973) (lf 1117002666804314152)) (node (node (lf 16107552912) (lf 74774039003144) (lf 16107552912) (lf 16107552912)) (lf 138003542139091) (lf 9297861653864642740240) (lf 819754092523339828))))) (node (node (node (node (node (lf 155659) (lf 1080962874132135988) (lf 155659) (lf 155659)) (node (lf 92487031319405306755432466) (lf 909801898767892488) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 120410684874907) (lf 900799095143464976)) (node (node (lf 13758603397) (lf 8855401037858544992332) (lf 13758603397) (lf 13758603397)) (node (lf 31339638497305) (lf 990910675210174484) (lf 31339638497305) (lf 31339638497305)) (lf 2023543) (lf 100059853537304)) (node (node (lf 3959660571) (lf 105014501081126) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 6936741474914936373286) (lf 516143) (lf 516143)) (lf 8657969217) (lf 918820090991345692)) (node (node (lf 319523) (lf 14966227052) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 101162318069816) (lf 999912930287337614) (lf 999912930287337614)) (lf 3227975) (lf 1117004865827602472))) (node (node (node (lf 10000343173) (lf 837769590544482358) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412517) (lf 945837291111481364) (lf 64324987412517) (lf 64324987412517)) (lf 6241755165) (lf 927820693310537744)) (node (node (lf 13892968591) (lf 1004423672310235144) (lf 13892968591) (lf 13892968591)) (node (lf 33539064422427) (lf 828755793682972708) (lf 33539064422427) (lf 33539064422427)) (lf 16711884985) (lf 1080973869248479256)) (node (node (lf 85837127663781805736280084) (lf 118760075051058) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 118758396428326) (lf 118211393167559) (lf 118211393167559)) (lf 3277077) (lf 9150566931048665137180)) (node (node (lf 88859811120682653817520134) (lf 828737101985251336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14631485651) (lf 118759872823356) (lf 14631485651) (lf 14631485651)) (lf 3408225) (lf 1116991671687872556))) (node (node (node (lf 1122313) (lf 9298077849736501100602) (lf 1122313) (lf 1122313)) (node (lf 103366442524850) (lf 765693308298412052) (lf 103366442524850) (lf 103366442524850)) (lf 942187) (lf 85764859985944)) (node (node (lf 12013756563) (lf 1004411578487455764) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 945857082320945188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 140754468946140) (lf 927827290380107804)) (node (node (lf 14832607389) (lf 1004423675799896124) (lf 14832607389) (lf 14832607389)) (node (lf 14564270217) (lf 846770192997908522) (lf 14564270217) (lf 14564270217)) (lf 3326245) (lf 900815587817930792)) (node (node (lf 90068884478223274941366282) (lf 6936741458422261956616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1540295949585891398) (lf 14496399428) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3375481) (lf 131948912050220))) (node (node (node (lf 109960827576452) (lf 7600977402648716738632) (lf 109960827576452) (lf 109960827576452)) (node (lf 9076653869361651925142) (lf 7305757411287486660628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13429734148749316948012) (lf 98959536521240)) (node (node (lf 1237015) (lf 122607894986788) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 120952453627940) (lf 68723839311901) (lf 68723839311901)) (lf 2056431) (lf 1134992876326191132)) (node (node (lf 1564823) (lf 122608835002438) (lf 1564823) (lf 1564823)) (node (lf 5167996997) (lf 909824989048946738) (lf 5167996997) (lf 5167996997)) (lf 3359035) (lf 900822184887795752)) (node (node (lf 11142328850567594819598) (lf 846751501300236296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 14564376776) (lf 79167790186512) (lf 1135026961187029036)))) (node (node (node (node (lf 1204357) (lf 8855337974269622157364) (lf 1204357) (lf 1204357)) (node (lf 102266796671155) (lf 990910674404868104) (lf 102266796671155) (lf 102266796671155)) (lf 9224371956933029609626) (lf 810727101253910544)) (node (node (lf 112160656195722) (lf 9298140911126400680014) (lf 112160656195722) (lf 112160656195722)) (node (lf 66524816023593) (lf 990873289667346452) (lf 66524816023593) (lf 66524816023593)) (lf 16712130775) (lf 1080963973643681816)) (node (node (lf 12550643867) (lf 990896932522786854) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601592) (lf 972870989140803622) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 17249018097) (lf 7527172387765978988572)) (node (node (lf 10773132750418941878306) (lf 6789068426640514777096) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 647241) (lf 972888582535069752) (lf 647241) (lf 647241)) (lf 3195211) (lf 1117024657037197352))) (node (node (node (lf 4764803079) (lf 927841584031465526) (lf 4764803079) (lf 4764803079)) (node (lf 64325524332597) (lf 81371645378580) (lf 64325524332597) (lf 64325524332597)) (lf 139103053766813) (lf 7600959357463881646096)) (node (node (lf 1187977) (lf 122605478903828) (lf 1187977) (lf 1187977)) (node (lf 103916399648923) (lf 909820588183601188) (lf 103916399648923) (lf 103916399648923)) (lf 16980599003) (lf 981896874993221656)) (node (node (lf 10537361557) (lf 122607492825138) (lf 10537361557) (lf 10537361557)) (node (lf 117661570236615) (lf 945847188998209574) (lf 117661570236615) (lf 117661570236615)) (lf 3391773) (lf 98959536521256)) (node (node (lf 12215181446) (lf 909801896485879816) (lf 12215181446) (lf 12215181446)) (node (lf 119861130453138) (lf 118759873151036) (lf 119861130453138) (lf 119861130453138)) (lf 3514795) (lf 1080963973643681836))) (node (node (node (lf 40134926082057) (lf 1080973869248479296) (lf 40134926082057) (lf 40134926082057)) (node (lf 1499191) (lf 972875385979420692) (lf 1499191) (lf 1499191)) (lf 1974473) (lf 1116978477548142616)) (node (node (lf 29139004497941) (lf 118760074805268) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026781) (lf 101162854842404) (lf 35738222026781) (lf 35738222026781)) (lf 139104999932092) (lf 783712100156801052)) (node (node (lf 270351) (lf 122609103093828) (lf 270351) (lf 270351)) (node (lf 99740291179273090748661770) (lf 118758664863786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3375401) (lf 900818886352863272)) (node (node (lf 11678343306) (lf 7748398197666958622728) (lf 11678343306) (lf 11678343306)) (node (lf 119311441748167) (lf 990910679370924114) (lf 119311441748167) (lf 119311441748167)) (lf 3539321) (lf 927851479636181036))) (node (node (node (lf 1400971) (lf 9298077857433082495048) (lf 1400971) (lf 1400971)) (node (lf 35737953558581) (lf 846758101054357524) (lf 35737953558581) (lf 35737953558581)) (lf 7449731119) (lf 113254932512792)) (node (node (lf 12282159251) (lf 14965833764) (lf 12282159251) (lf 12282159251)) (node (lf 68723570745373) (lf 108859436351524) (lf 68723570745373) (lf 68723570745373)) (lf 2023615) (lf 7527082315773431414812)) (node (node (lf 8191210140627507527822) (lf 122609103437898) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241755205) (lf 846777889579302968) (lf 6241755205) (lf 6241755205)) (lf 3440961) (lf 119852807749672)) (node (node (lf 16040452263) (lf 846751503984590856) (lf 16040452263) (lf 16040452263)) (lf 16644776136) (lf 1116971880478343184) (lf 6715425586424339398702)))) (node (node (node (node (lf 80273610948740) (lf 9150503893848021368884) (lf 80273610948740) (lf 80273610948740)) (node (lf 1482805) (lf 74774576201736) (lf 1482805) (lf 1482805)) (lf 6241869901) (lf 1080943082922672144)) (node (node (lf 9731956875) (lf 860268901815189512) (lf 9731956875) (lf 9731956875)) (node (lf 12416630964) (lf 846767993437601828) (lf 12416630964) (lf 12416630964)) (lf 13872528070710259515448) (lf 112155286831128)) (node (node (lf 12550627467) (lf 122606687518758) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 828753595465138214) (lf 565315) (lf 565315)) (lf 3219847) (lf 9298059818845317169180)) (node (node (lf 1368103) (lf 7453151213295266594824) (lf 1368103) (lf 1368103)) (node (lf 925773) (lf 945857084602859576) (lf 925773) (lf 925773)) (lf 3244369) (lf 837765192095219756))) (node (node (node (lf 11208302727) (lf 7896107283534492270646) (lf 11208302727) (lf 11208302727)) (node (lf 33538661720085) (lf 7748380189865518874644) (lf 33538661720085) (lf 33538661720085)) (lf 1135028616763637916) (lf 7600977371862391160848)) (node (node (lf 3422740499) (lf 1004396185324437524) (lf 3422740499) (lf 3422740499)) (node (lf 138001394393243) (lf 846774590507466788) (lf 138001394393243) (lf 138001394393243)) (lf 2072701) (lf 1080977167783411736)) (node (node (lf 10805813397) (lf 945860937456959544) (lf 10805813397) (lf 10805813397)) (node (lf 117661570228358) (lf 801734199945347114) (lf 117661570228358) (lf 117661570228358)) (lf 3359007) (lf 109955994976296)) (node (node (lf 31338833158153) (lf 74774575611912) (lf 31338833158153) (lf 31338833158153)) (node (lf 7852417093) (lf 118760543928388) (lf 7852417093) (lf 7852417093)) (lf 3342691) (lf 918836583665713196))) (node (node (node (lf 79791760605869319544422404) (lf 1080976068271767616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107957911) (lf 7305739396888977145876) (lf 101717107957911) (lf 101717107957911)) (lf 7315742795) (lf 100059182333976)) (node (node (lf 99516339626131) (lf 105013293514772) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064438813) (lf 118759872757796) (lf 33539064438813) (lf 33539064438813)) (lf 1007727) (lf 85766202294300)) (node (node (lf 1319063) (lf 120959097602116) (lf 1319063) (lf 1319063)) (node (lf 113813212455051) (lf 909820590465564714) (lf 113813212455051) (lf 113813212455051)) (lf 3375405) (lf 1135006070465789992)) (node (node (lf 59926403964965) (lf 801715505026449416) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311441649815) (lf 14496465004) (lf 119311441649815) (lf 119311441649815)) (lf 3416479) (lf 927853678659469356))) (node (node (node (lf 13624369291) (lf 9298086864632337252424) (lf 13624369291) (lf 13624369291)) (node (lf 35737953558553) (lf 990873288056537108) (lf 35737953558553) (lf 35737953558553)) (lf 1974385) (lf 918829986595848216)) (node (node (lf 14429905047) (lf 14967046180) (lf 14429905047) (lf 14429905047)) (node (lf 139100905971869) (lf 115456506216484) (lf 139100905971869) (lf 139100905971869)) (lf 8658067577) (lf 9150395794262824747036)) (node (node (lf 2214797329) (lf 120960776134748) (lf 2214797329) (lf 2214797329)) (node (lf 14832738507) (lf 972880885953560632) (lf 14832738507) (lf 14832738507)) (lf 3547567) (lf 918844280247222312)) (node (node (lf 1425552) (lf 945830694041976840) (lf 1425552) (lf 1425552)) (lf 12765696388745191374874) (lf 702640711002193936) (lf 900815587818078254)))) (node (node (node (node (lf 2483200005) (lf 9150548929844295155764) (lf 2483200005) (lf 2483200005)) (node (lf 33538661834789) (lf 846758097832935444) (lf 33538661834789) (lf 33538661834789)) (lf 761933) (lf 9150395787665754980368)) (node (node (lf 11745222795) (lf 122604673859592) (lf 11745222795) (lf 11745222795)) (node (lf 16644513974) (lf 118758396182564) (lf 16644513974) (lf 16644513974)) (lf 16712130777) (lf 138546787123224)) (node (node (lf 1286173) (lf 1004423674591936554) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 828753598686363686) (lf 1630279) (lf 1630279)) (lf 3178761) (lf 8855355975473992138780)) (node (node (lf 30239724199943) (lf 666607518889443336) (lf 30239724199943) (lf 30239724199943)) (node (lf 925713) (lf 990893080339775544) (lf 925713) (lf 925713)) (lf 3359067) (lf 837768490630152236))) (node (node (node (lf 11208417415) (lf 918836583665762362) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447603) (lf 6789167512429386874900) (lf 103916265447603) (lf 103916265447603)) (lf 1827023) (lf 8043708236831480463376)) (node (node (lf 12013707411) (lf 860290892853379092) (lf 12013707411) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 846777889042399268) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 68726792364093) (lf 85764860084252)) (node (node (lf 121508719763613) (lf 122607895478328) (lf 121508719763613) (lf 121508719763613)) (node (lf 4899528713) (lf 972878685990748202) (lf 4899528713) (lf 4899528713)) (lf 3195173) (lf 119852807585832)) (node (node (lf 25841543503883) (lf 8117315064743311228936) (lf 25841543503883) (lf 25841543503883)) (node (lf 6241689621) (lf 118761349333060) (lf 6241689621) (lf 6241689621)) (lf 3285391) (lf 112155286831148))) (node (node (node (lf 900799099506311300) (lf 1117005965339246656) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135802102669463) (lf 8117396136133673811988) (lf 135802102669463) (lf 135802102669463)) (lf 62129722466349) (lf 113254932480024)) (node (node (lf 98966516703378) (lf 105014769303588) (lf 98966516703378) (lf 98966516703378)) (node (lf 35738221977629) (lf 108856349327396) (lf 35738221977629) (lf 35738221977629)) (lf 2105583) (lf 963856087935975452)) (node (node (lf 1269903) (lf 12818743364) (lf 1269903) (lf 1269903)) (node (lf 113263389532298) (lf 828760195756130354) (lf 113263389532298) (lf 113263389532298)) (lf 3162419) (lf 918834384642424872)) (node (node (lf 1351139265865949226) (lf 972878683709046792) (lf 1351139265865949226) (lf 1351139265865949226)) (lf 9076798002144061571222) (lf 85766403620892) (lf 1080977167783411756))) (node (node (node (lf 13758603403) (lf 7896134317226884448332) (lf 13758603403) (lf 13758603403)) (node (lf 66524279136281) (lf 909808496374530068) (lf 66524279136281) (lf 66524279136281)) (lf 7852679219) (lf 918833285130780696)) (node (node (lf 10330428896601853558792) (lf 14966226980) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 120953527566372) (lf 1564735) (lf 1564735)) (lf 8658034801) (lf 7379535384781250838556)) (node (node (lf 532513) (lf 14967046260) (lf 532513) (lf 532513)) (node (lf 5302181903) (lf 909828284765208632) (lf 5302181903) (lf 5302181903)) (lf 3293509) (lf 1135017065582231592)) (node (node (lf 1966224) (lf 74774575874056) (lf 1966224) (lf 1966224)) (lf 121510733439131) (lf 79167790317584) (lf 837768491032854580))))))
set_option maxRecDepth 524288 in
private def p18136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1682295c5af0a55151e2b485468a4b15a429245638ad2158a2d9c5c30b81156e2e1855a8aa7170c2a9459b8b96166a2cfc5d70ba915662eb855889b3177426c43038bba0c0a2ccc5dd0b3d165e2ee85988acf17742b345958b8a165a2c8c5c50b2114ee2e985948893174422440098ba2002226cc5db09b111262d984488a7316dc22445378b6a11220a9c53b02a5144e29c8152860714dc0a940098a260022155c30305550d4618d8350869b0c6c1a64c5982fe3162628c30918a11a26184868898cb14245c945bd863216f25f5c42f17d507ce18681f2870f10fc1c34385887e0e121c5c43f07150996185826484d30c2c134426b861609aa163c309058d0b0618482c0857f0c2415f43e3887a0f8a1f0c43d07c10f7e21e83de84c70c2c13142678616099a1eec43d07b9318e2388be6882310ec208440d88761032207c43b081d150e21e854297170c2c5c54c61828a037a62fc0fd18bb16a4294c5cb0a512cce56083c3159d28e651c8b3298b7108441945518b9615422cec5af0b392cbe17287a6946f28dc59740a380860cda04fc0a3013e005a62cc5090881041e284842301a231342978106964b2c941dd83b714e92c9654083c3177d168e59285a30cb609dc3ae45a3851a168a592c695105609ec3b44a39964e0f0c51c4a3798b228dc1e18b2498b30eec1db8a3498af0b8c62ac4231065041e0b982cf020e049a5e0c3bb1781314e2808423189a05d42d881270a6b15dc29a483382fe20ca628c4b10581313e2d485c98b961722626c17508461102625cc4b189a196413c8656989b0a4413f875a98970a4c13e828f0d0d2f4e0f7847b03f12f2e5478bcb07722f4a3b2c4dd09ca131a348c7650d212cbe51e8b2f07722caa624c0cb075520ce284844117320c4a033c02900cd0b0e18482c28ecb20cc14682770ec920ce3b9827b10651a46348866304ea1a72623c43d07d1311601b81ae840b062c1024c4381820eaa344c4b10585168e34482750d29148e2d1852280c7009c0314c4186860cca162c309058930fe18484b1058930f603c81d08aff168c2bf4c3b88fa11ec27a4a0b941628541db89fa987313f41884c37862e0dc418e4c3580361452619c4bb08d130c62aa853c985f128425284f4985b01a40e3455f8ba2157a58bcb17036e06d454c4b17962e06cc56043af81960eba029c01d063a014c615c51b0af52e4e1808b929853007418e4c27807a029c19b4c23808630560f781ac982709545f4435d80e20d72608c43d17de005c085816e981715ac2aec5dd0ab914be2d380938bae14ba047c08f001a024a1afc07106bd3016257842f09990fe608483f8871310fc053838897ef01c41b04b998ae616b62d785ac972705fc18a4b8f8052134400b4b5d88760c2425984f494bb032c108482d851a09ec41645bd889600c4191458d80aa148629f851b8ba6148209ccac91706061401181390a36308c0ca451b95922e6c5ce8b83004604e428a8b77181624ec49e81d7180a2fdc6098b3f163206cc4ef802518221466057805c8a2b061411c81db032904e65c18b9b06e22e742a2851b0afe14645bb8a5d16ba11fc611853d0a2a16342af8b8317360c5c5648023030a0c7460a8139076e2e645c98b8f075a115c1f88351000e01a41038b3f0546074228cc5410a3216f45c18ac9173a2e6c25d81db184a11a45cc8457171d30965ce8b8317360db45cc8b8e94bb2e0c5ce83c314ba090c0148141182a038a611cac9173a085c11e8239044e29745bb8b5d184302fc6104c0b97062b240118185173a2e6c0c8819303ae30146054bf783ae30145fb8b3e984300a40a080da983f12c427a4c1d8a1a131a604cc0d0a812e661e183bd076e29745cc8b930182302260dc5830af130261db8c089827075c6094c1988ae119a60bc025015e023260ac3c314ba0edc0608b929827074459f4c11806a00cc00580ad056605ba607c57d181b17142de40ad827602b40444c0b83b6089c59f81d116ee0ab45ae4139867204e25c5c49301ee099a09ccb9d07860ef41db8a5d17322e4c09c833b171504e600a83ad02320eac008800d127624f419983d9014205bc09c80dc98132e4c1fd83ac980f16342e88578980b075c0378b3e9807004400680608b7f050c06e4565847a06522a1c49301ee0f7a293c5430b7e149a182c0eb0912040424d852b0b5e1732129c34700c9039618280e90916094c24d85650bba171a06fc0e5001e037a033c06f01110196033800b00c9300624f84a309e92ffe12d8bfd807e06ba5fdc4d101b52fe60378bf783d2073a5fac0db002a1344058808889a302f405d816e871311d41c444cf899e136c268454d887e0e2228ec51d0a9916262d18588955f07a40fd458f8ba216322c1c5150b05161622c8457155d15562e885548a2f163c28b85848b7316342e885b88a97174c2a54bf3817e038a2c9c51b0b2515262e8854897e303040714bef81e203d400b4bed81e603bc00b4beb895e04442064be9808606ba5f3c43b06aa0e22189c30106252f96086811106c12f8e5d0823915952f861de83b1172d0a6e12a829a832306140c84b5b97be2d6c5f08add04362d825efcbdf045e08641158abc97c308741198ab696b72d6c5efcbdf044608e455a4bdf959e087c5af4b5b957e2d6c1138b7c97bb0e7c3164bdb873218ca5ecc02901c5) (ReplayFast.packedGroup 6 0x23a40e588df054a209c41482e50f550866470826d12a223a4123821900c60944184830b0ff61ff4166879c92a32fc4478895105ee09b41248c998052325606080dc92a32fc447888f98612254447c814705f125461df88ad005225425f8c3b711f916fe01488fd076e0ef447888f9018216fa4a8c14117e124de45683c311f9147628e858080a3014447e8051191e23b41db88f08c67325447c405180a218ca485c45908cd2286008808c80a325444858c8f1932018c49b81b1015225440118c8f0462064c2a2852300a20ee405788a0926f25444858c9b191e32741dc8936993b323c648897d077625c264dcc8f193323341db88d699230c2c253829e92a3242c647895111820eec4af4051805a03ec0284c8b861a322a604cc0908cd145e28b834e990f064c2ec831c922b0504048490f8b1214da485c3090616242605f8214920f0fec1d34749990e1d22480c01f01f606dc29048db805e03ec02b41d386120c3403c81d280c7226c03148b188b60d3a0a9c09502a5226e185830d0355018e03189068c670c340fb406380c6243c1de891480c7324445888db0c66085c4808907004606542a2857f00c6241c44d8c9111620d9c48580290286175a44dc90706ca240464888b111b618cc10b8023032a15142bf8063863a0ce419d83411212018c44d4c9787f62fda648cc911229244e034845b06a1240646d81cb1202075c4894c95828e0bea649c2db0f6532461e18906991f0c241858c8d81960852645c0af03ed072e184830d039531fe0a082f897b3050c5ec4c6f805e0c8a482c3cf1885240e1e7834306691fbe06080e08c671fbc31989028fdf236c1858c6f06160c3448287ef06121fec3ce81bd1202072e03781ca920b0c2c14b8c7f120a321e643827504f619ea643c65504ee1d3263fc63312060c2c46d8c6f84360a5c482463386120c2c107462f8c660e7c1c8862e8c6718cc1c98872987f17640c84c39803606dc119852180ae14840c94c2d823612cc2064097812e026400b4129885204a21e5c0eb09120f2a337c3910cdd30a65f680170416099a5c7c06f171d2fd61cd838f0e492e4e1c887148d2305d4084841b0d2211023f3cb2f0fce106c3734b2f883210a4370482581ee0f8a411c4190ca120860bd8100818b0324062816e8aaf155c21284290c95155e35a84270ca11306184810f02dd11b6282845d095a106426041e588ea029c1c5414f88da0b340de81df0aae156c2ae857103ca053c616481f9816079240ec2f5187d205e0bf8bf48fe710b43f94811871a0e641ca862e86b30d6408d81cf058920260128088900312b426045318a6204b23d3c0ef04c51bde07b83e086b30d6408c840e8d0704540b7461f89b6137c207815f0a9914d629a81288bbb00a4044442f8bba10bc30f868310121e9c17282cd104a20042868c7e8d071a0c217861f0bba1bdc0c0881f103a10fc04e84710716021440b839510220ca4193807b0102005c085814909a20fa44a2481f8d060e3461446f798de187e411839f0dee187a031c03900c51bde3418397185110be3418413165e205c643861f187220245c986f7104a10bc4108395071a05fc2848811103a0274238854d07160d2c18f8327103e0e9422085a90b4a166c2cc83c709aa0fd2644c09d08e20c9c1c54c39965e30e2643cb2f0732205a597cb930d0610c441286f7965e202202ecbb114d60f0c5d34027804e00ce019805c8d071bdc21188090a121a0a63cc2e319012e4e2098c788eab14a42b783148d071bdc4048173088216c42ba8b930d061d52642c329070d31760ba80d118ba3132641c3a507e9320618981290a6615ca106c1a9041a005a63fc4b1099530460408c10821b042c08680168d070a343414c3f821e30fa62ecc5d020531f626e84e5099931ee23781e48b27164c29b4c7385ce31ca638c4ed03e531b627e83130982167c2b647f3895e044463645d98a8e1602246cbed04d11046259841081db123407683cc811700a404545318a6214a407e45358a6a17622eecc710fe617740428c6f8c3e0e7422788108fe731c463d82c9102e31bc17a880902fe2fd42b685590f4e20041cc861f03ea1fcc0de883306e6077a637c8170dee109c6374c7b904a10846374c799066202263bc037035931d6075810098e713f41894c719872177404281fe8bbb177437b4c6f90120b244194c6d86aa103a635cc0908d131a61aa838898cf0d5408d84b3081d31561938386989705cc6164c39902e0e5c4114c2d8a0e0c4a614c085102d2fd628483128d2314bc09445dd8592315440445db813a318a2ebc07101211756257840e8ba705c4068812c8a5714ac2b945d1806601822e5c46f03cd00d622084c10b3e169a019c033006a05ba2e2c4710715170e19383e08b8313ec2dbc429088116d60148bf480a70c5c02945af8a021102072c27f01c91686625869086030c0461c4577862e30a22b2c45b18590d4e00f8564815b0094056431586020c520f2c30703c907160c481c4838f06240e3431b86360d4a191c3190645069e0c381a6834b061c0d241a3830e068a0f3c30703cd0d3e18d834e832706140c9418f830a063a0cac1850329081e0c582068407062c101431186020c42187c301061d0c7618b831c86430c64190432586320c922bac5770ae9054e2d781528a6716bc29945698b5e)) (q (ReplayFast.packedGroup 6 0xf7c1ee80f5066532ee13c8cba98bf08a455d44d382f6034462f8c4c893b01041354499893a134c24c4d0b82220eb2684c199146d341e20f84210fb9341630a838f0c210bd617a84c881e30f8407883dc80e701cc0e7482181d22082681cd03072a0e3c3eb4d038f9e0e343e64d0184122e2a67fc0f704d533f61cf83910c2914be297844099f714043c74cf989f610842204cf783023272448c42905ce2e62078c0f10759178e10485e2911b22441c6888c879b12241e6427f891609fc24d4cf5818e05ba679c09d00da01c464e83d7070d12fe25f84bb174133c61e283ec99df03dc1344ced8046064a02fc01300bd33ae240849c9003008c4004ce98036008c4e441a58896069261fc0c50759200661f8bb68a6b042429a8800829b0e343c2414b894e1152096c2ad049104ae095814b0259040e27384df099103fe081814d01fd049e0a8812699930d9c6644ce787221db2672c5050d21338e149869a8ec719843b882770ec533360368ccc99c310b42634cdf93620d045724cdd868226d242ec857071a217266dc11b058d336602181ac99af0e3c42e4cd588ba117c3c44cd3805a32d23fdc7fb06210f5e02083d7066922b600588ac99a30a0c39a4ccf8016332a666c1310111036e01480da999701b4098809099930d7c5784cc7936e0cf45774cc585660742661c0d301f9330605f8210994b051c0474b9998b22e6465240db8282036c65fc015011114c60b88530997b32cc5654cbb8916126a65ac01d196932e61a28039066532de1c987de996b0154615cc2b0aed32ce1bb835e996301bc04640e38286038a657c7dd0f6e0b443df44618e821e142308790995b11fc05a820699571dd417786c0995302d463d4ca78e8a1afc17387348887095422180130429193627b864c920308c4480412982ea04a21acc4b306b1325e0ba8c968b7f0c242df4153860e054a639c50101c9312e1718c4a8acb05cc639418983121592652c509061d171604e85c497d710ec5f54bb780460c7250ccaa514320f0c54c46f7882a3162320c4930ded18fe31f8631072621c2317c6410c5d1036088840c8c7f0e741c7863e9043013c13d8820940328041a0833f176d2806500833b13f119061ce839b071e1902651c4f309da10f407a83e1194300f40b74637872a0e741c786368c770e741cd83950c75327e0c0809902dd327621f809d02dd326e0bc80fc992f106c2204c7982ea142463c4c9180ee100c1b04c8b80de0742640c4df09ce131a341c43b0d0531ee23f8204989f08f411488e298430e443e748db87221b1a2cbc5970b8d006600c88da983f0bd42654bf5828217725f8c38f0f152e4e01280af00c1260e12a82110026110a35dc2410d75255e2a4851e92a701bc0e7492b925630844a3488f8842223a290c02d0a41254601b80250a3125260f481f6926f005400680dc9243085c06f40b98172081a47ec37d11a523e639a88f182fe142418a8b9918b123a621e83e691cb15240d348e1887a10fc48680a312c5237e1bb835c91a700c42258320919b05ec464c5010882313c24d48c581d605ec27d8c5f08812306149830486b710ec21f835a917f10ec21f88b980f20d8a456c0110111225e1c683910d61209e35683970d6d0ebe21e843b075d1aee05f80e08bbf177c20d84290d75209604a8c7a903f0254237881e904710f421d80c107510cc601c83308ff715bc2e4849a858b12cc08d82c48d13010c19a464d884212042d78c4f092d178e17986888bc32fd45c987108bbf208c32645bf8a1a307a0d2c0310349152e1568c3c88cb07a40d6444384aa06ba1a9c4e509ba132218dc4931049070e011819481c700a407181c1802a02420cfc193034e152c29f419d843201442df831b124a230400f8225016a254c0ce819f12be11fc0c982050abe14f20cfc06303623244499419d84320144492819f12be072c48c847f00c6061c186895b03ae11641a985e10a7a11240ce872c833f014449280630396246405a8219044a007c1648187061206640cf895f08fe0f040c989570a7a15040a3855f181a0bec10384b7055207040de81c312b6002423285df115a178a18dc5bf04320144413831b077e0ef446b431b8ff60c6c1e1844313051fc60b985031901110e1e1814712fa3244184824905f10c6e03188d30fe2235c18d81b31916225a18dc8cf076e23340118063032622e429e84430896163c4628343079e0cbc19a837b00260ea41f883fb119201a418d48b980460c5c031818708fe089c1db8193119a14f4224845b0f76232245ac173190122b60b9850719011fc6113822511ad16fe2df8941117e0f0c4a4436d86da115c23445bf843201443f8824b00a2249410f806306120c2c18681cb0b7e2462414c1cb12311fc612587f1104f22e41e1892c8fe31fc43fdc7fb0786072c49047fb839622d23f8c21f00c60c24185830d0b7d1d2e2ba85ce8b7f0a943f8874b0ff50866028821911d223842df822311f916fe184821911d2014447088ed0b7e072c46f82a506161fec031830d0fe21d2e0cc874a8b7f209c2df88ac904f033412547bb86ee325a29cc2070ac614e23cec50306291e5e3cb81990e6518ce17387ba84330144476821911ca2fc447888f9048a24da10cc79d04320c2441388ad077e18ca413c30902820bea3cec21911c2018c12883090616) (q (ReplayFast.packedGroup 6 0x124427a48c182ee01244604d7780f20d826bac0430665355e17b84ce949b355c11e8227149935ce300804b0ca9187633e80490c3935c6027804d0bd135be15a81d09aaf28841148ab895c70ecc5714af5876e2bd2677c3bd078628aa2cac5950af90b1e25882c699330b94189493d81ae036404f45cb812a172a49dc93d127605ba638c50902fe0c542b785c910c505f6284817d0eaa03f2431c4890935170e24783270b8605941c5479381d6122428183150ade14a42cd85c919360f2c1dd8496879b03ac1e6452b8a563532293c50b098d0f6619381e480b70a446324059889e0274238854d0b8a10fc0c0808500b210fc23883d90a1a016a02cc4ef17ca2fdc0b7805917d50f6628684f5095e2fda02dc4eb033a050c0a084cc80b30f6402083348003016c000805881ab120c21784850f250186638826a803f007c0c9852701a900f61978335007a153201cc03900c1126614784989073141427d88629057050c64c4539892633ba0c5c18b0a711d7623a847103f109f63ae883904fa0a3c4154839907209d442848599aae35c46b788589ae30a3c14986968b77118c29d85ba96ff0dac5bf4d6f851a1aca2ebc3770bad2f5e5eb8bc707862a226b6c7d707221f6a6b3c77b072e1dda440c39b072a0e3c4404c87864e1902203c077080e0472603c023190d289e6b387408f031e046038a2e8f030edc1e18a26829b05341cb8780866f02bc19b4831906209ec34d4b21964227ac0d98ad6962b2c544ed81b3157d1d763b4877d04f21d726b5c7690efa0a4432d4c5184123142610cc210fa11d7e32e876b04ee1d7a59ac7350ca60a443a14a3b94760f0c59a4d699ad62b346b489b49ad735ac6b481b1138135ae4f181b3163935a60db81b5154505360a6878a9acf0e4439d478187221e026b2c77907221dea330c78f0ee20a443304d638d461a9a6a5cd4b10d522c603488b09ac327e44cdca130786266a6afc7010f8d28361de83b1141935661c886dc98830f045c44b1f836e06cc58f44f3836a2a92278cc41053d0cde19b84f309ce13c42768c3a9aaf19743c382910ed53526016802f1535296e52a8a63076e296a69ec1c30bb22eda68cc24d1a92091a689c24d188309541254b9786ce0dc4503488d94422bac1e08ae687bb0f741e183b9172d0f765c483bb17010cde26f84e7098e07e423a80b11ab202ac08182f31a320f74276845118820d246898337111a091467785a10271344e27984f10022004c020852f02de10b408e4c41816202ac68c84f309e231040148d12988302c46ac80ab1881345658e81d7160931061ee810305e6114444683e8933331044c98999076e2682620cc4107860ee45064c4193fe0eec4fb4c3f91fa2892603c3b915ed22362768d51049233bc4464b1986e232d20e0c00f03812a0e603834e906f2b8c51083bb15d518860d98d5687bb13cc27384f109da30ec1ee453193be2b240d98b1887bb02c46af8d59010601f404280ab09ce137c2768d61187e115408184c705920bcc209842d150618841ee84a904da0a5441985e10d2a034441b8530987f35846af808300fa021405880ab09ce137c08182f303f207bc22a84c7085a188461f8a008c43129c6208621008a03d41f346219a7a1882620c4f309e231041eb8d149ac311d40fc4d5f89da357c27384f309e230ea6afc4e709be132426382c9082620cc42b4d5d90661dc26adc849051a1a826a8c29f047e33fa651cbf71a5d21ce1c68872987f0cbc1998c3f1aa20ffc6514d5983de07e2684c8351a121fe26abc02d0b19355651480fb1591163600d858d0325354e5a881d517512ebe0ea8bae9aa30ccc61f801307592cb6017802d1659353e00f89929a8f27140eb89a69a7f2cec0eb8ac08dff1bfc38287bd05ae20f242bc857072e0e6c42447b58aba209237fc6ff05c60b3c3da46ff8db20b3437f44998a06126418a43a9818a0ea2380cd3f0dc60b343804c3f89da0f741974a8389e613c461f4a7795060edc53b4cd799ae351c4274cd78736335a6a6c5070629352e1c888669a9302fc06e4d478722212a6a2cb470682271a42bc857072a213a23cc5b308f1350e28384789a830d541c34d3f85c60b3c3dc4d3580fa020c5f6488d9a6a0852441c883111918ae2fa862a9a2b05bc009811c8e970e4c42544998e961262310cd15049117de01881a68b6f13dc2db45f58bea17dc16d86208beb0b4417385f49a7b34d400b4d3b8276060a69cc0cb075918b640886370c5902e623f80b88d470e6c3514d3781ee0faa69ac4f309e2030c67a4d3387de04e2188c503062134c616886fe9a5f02741c34883872e0e4444147fb8a061fea04cc099008934b60bf817502f6192242ec09901e6011241bc0eb01d220da42ac85d07220e5c42a4d2b80da01ac0b74609871e1822694c03d0665349e5eb823315f5349609780908a5f002c0088090825310a429781288d470e443514c5389a605440688c529a37108c68d4d23903a1cca215c39d1a090c0605f8bd8824f03440bc82e708560c042b785730a5214cc0934d21850610ba36ac6d50da20b3c3cf46d585be0b2c36a4d1f85a21eaa68ec26b02ba0b1a68dc171088216a42d385290126049e09380fc9a33139c26f82f70991345e37182e70fd5345627984f11a27134406e4d1185da1b5a687c11b05f5343601480dc87bb) (ReplayFast.packedGroup 6 0x3ec46844cd86fa25aa1b4c369082613a427084c686d30da420a843b08461084394436986d213341e083bf12c1133646c83bd118511be006801501c10da60a0836883cf129c1f44095812a11bc0f34369899a0da40428415087610fc3218393111d190e2108642899b104c27484e109990da6628836918a6222a1b4c43b06d220543c18c7310460ebc3ca4783882a1f640c68782902b105440a488b86d210ec4454c7391e60ec44774c53882613a427082f70999313e20a88889117108420a888a9177313c46c88af044e22ea627cc4f125e089447f4c5186d210ec38ec423082a1c721b4c35b06d20dbc4a748a180162282615c4ed09be12a25d8cd310e092cfe66c8640964b0854108823f058929261bb8ca4922708f452445b9895e3382234c4690b72244a55bc04119412a0e56e8229156d296e052801680c306a40304a4f884623c2526c2831731292e66c83891ae9243e4878320930b28441a08bc6930301b46924411985a32cc20845d98046070c2ec8c368c6f0d544b642c3883631e20c5c0b508fe062a0b0c161058504a60ba812884430b24110462d8c6e18b22e1c3e50b8525f6011819090530a5441447b7818e1eda41cc509107125e61798c5092ef01bc6b7442b867210aa2dbc50118a513de27b8cea82e305c42db49718a0632ea4b6c09d0a99079e40b8c0b03cd0fe620d83f8833306646394969836a2a7a4b2c2ff07d1257e05481fe858f0b1c17c495b85fe0faa377c0d101a61bba4acc081021925161a0862092830f3c344459792a60afa1e6c8630b2e0f32499c1e903f124ae340845d0d09022e0a180710115249e1cf83970c2524961f786408a5705e42958c9a923f2b0c1be8ac492372b245cd81d7167d246620988f09223351c4f145938b260d3247dc2e518b523d62488268919f13ec2204497803a233a245c48b04f2125a476c1791a9923561438293085d0b0e0b184f484cb1244132412989f604a2131c20904ca098c27282c2919f30ac02b44db89ca136c25448bf8a1612a22fbc44b0bed06865928bc915160ee45e8419b8342066a453c25d035d225e104824690c32f3c5e283b717a9211e23883849053082405b410b8216035c0a447f581d614a42cd8c9b076a0f22096c12d04991e26149828f0d3d08861108239033508861108a2f0446286a110c22104762af23adc4f5080a0eb22cac59507411d3644886c28de31b1444887888bff082415045e787221de2101ca4d040514d614182730eb50a2e145874c89d72a2c5148227149d123e119822b1761112665b8616883b0dc41b58ae086db032c2a1429d891e124c14e420788fe081a18bc09d1b010c2618483170bfe013c2f34317809a012c32943098e6e1844024866a85ff124c67f420385fe2baa0e9c3fb1a71072e1938d7e838f10041b0407980f2073a0d0c227047208f4525419b8336089411b8b60833729c410f8a5081ab085c06a416b883a14d20b3c3910de105660ed87a8800f01444bc897d000e072c48d40078342251447a80230786233c1de8977076e25c40608c8f124e20a423f831700c6061c22c81d7032a14f42aa855f0892056463d8007038e066c185873082b3018c0b3816b02b20584128893b048a2f620d0c8f500460edc4b88c8f124e20a423f831700c6061c275830909c60c3416484bb03b61454264853d0a82157c606836d12d2074c48d8459054a080c22481a10fe920a611388f4904f07b40d647b7855e08523d5c18102911e5e44b8826858705741614795915e313c47f420388fe0a94101479387fa0e9a1eec3dd14b51d56684877681cb066407240ff81fe05e43aa475989260faa35ec75d1afd14b60bc879287bf0f7c3ee82d10f6d0f7e17282cd108d0c0e1ef816f0182025a17fca4d16ca089453d42a9851e338a0f1c6bd051a21820cec37d1505063e18580ef19ea02de248826680a3063c05b8759061201440ce81cb124a246415288be831f23b40e5891903ae256a05bc2170eb223b403182ff06160c3402889250f2e1e543d6819d0396033448c82a50552078c4a08245028224cc4af86d3036211fc0b9818f024614f4296855f060602dc102479780a22494031825112661e5c4a0824503391e5e3ac82a510511d660ce875900c60c24186879700c60c24453894100a2050449282f904a209144994759833a0c2c18487ab114e2504476806311aa091449981b10eb1235618583090f56229c45fcc7f1281229e47681db12b511a622c8468823323ec4ac8911117e229c6c381190aee16042a381c3042e261411e8239044e24ac46a4911887610fc1b2836706ba25b245fcd85087e008c08c843b1b1225b445f835d123e0d944c0831d0af215f42c18c0d12160e4421f8cb912ca234c4a889109b13361421f8cb912ca0d9c1be8bb70af2160c2c788d3122200dc0d688b103d2247a6c3c339087a10fc19e832f12c9361621f833b0682259465c88a68233046448f81d713012a0e1b38a83176d251e05781fe8233261408c83c312b1046608c88d5117e01bc014814106f2024208cc94703b6260208ac1190229360e08d84b30585045608a80168c5f02143174411823610426c0c4710a9935fe04e838a9867076c6194d7d828617726bdc0af04a5119601b84649023004c1d5406b80d601c42a6435188ae0d42316c62d10220e4c4334d798616)))) (q (q (ReplayFast.packedGroup 6 0x1e2a386c3410676280c4d681d713951c0e0fa895285b3210c38186fd05b21c3241aca11036e2bea3fcc333199e001215ec30b01ee124c05a82bd0231198e17f8d750c81195632a8659050a198a3bbc8350eee21b43fc81990d41216e0d480168e070b341728702907f0f7c41f82d910b5210e17182ef05ae210a464c8c910a60b6441e44c98a1a1322464c2e5059a2112175c2dd05d20bac386419d80d2116c0ce48c7926e2fd203ac0751989230e156820e917b0604098808106621d2a45dc43f0e9522de27f849a916700a44c048b184120bea457c4af05f51e2e3c589e286db0db45c548ab99ba2ba2452c07b182112ce2598cda84cf099c1a7409186d20242301c60304e617921edcb8b0d11073615a81cc87070f6c1c180b49147000c19a48238986208a133c4e50562099a44fc2fb066e0be244ccacf156a08a450e488f81021d2a445c26904d608fc150474d8ed21d343bf48718a160d3a433c25d0231186e1df843a8a3310ec1e18bca89d713ac28c8c5f15f9186630d85e904ee1862420c0c50755208e26281189037079445c42b3856604c417d4815902a0efc6204815970a0f0c5d0480d877a297a3ecc3c307822f123d5c7ab13d20cec4f347ab867e0d045d2479585de1a7a3c5c341170d1e0e4ed834116dd0f6e02083da8e131c2416b884081f703ec544477b93d603ec53540a380d6028a3adc50b09911d2e0d7810d17da02d2379c10d0f55196e1b886438b2a15da313c38f0c4d0fde32183f70e09190e17282e30e2d04f609e8133016913c627882a08c4b32ac17182e50d99182e5be823d14a5182656a837d15a50fde1778852846b08d456e408d86d202321e4c0b1015602d21e3c5a90b4a166c2cc83c7079213540a883f68c0f0da400b442b885634122f3cbef07c501de03b80b489df08c411a8afc885710ac1c987ce89c701f400b44a989de138c25445d188520e3c36e44f58b7e0c82204c4f5071e13d41cd881a82c310240b045bf88160d8a2dac60707261de22a0c74b0c49148e15b80b48a3313ac11e822516d113d640783911019045e0eb8ac28227045c089801689c30e7430443db87b60cd2268c3310a5d13360cd8a83143d1306260839b0c0e35fc2f344c18ef6182c1c78d7f0f15119606982830a120b7c68d4447813e07ca222c1e900f110fe01f803b016910f61148ca8887710ec21e8a85077a29ca21ec3b1076629ea21dca77151d10ce6aa89b08007000c55b4033800600ca1dcc0030eb50ebe0018c008607000c181418f8006063a1d4c00307510da60018d2a86b7000c2e8434f800635e2198c003193d0c860018c3a8603000c2df4205800613020b7c003171d031600180c4804f000c013416d800630ba0b4c00317f5056e00184d0828b000c2da4119800613d205ac00302dd007e55d8251153d00661c481ce800b000c55b83328007000c00c8005087e0d6c65c801f1196231c1b3833b06fa02d45db85790b06163c47e88b11166119445b40b5800622ba00fc005004a0da408c80af0cb61462001c01907720d6c00c8021003e02d461b857902b605b44b78975000605a205ac15b130d000e05a815b087e001465c896706fa007c0a285830abe163c47e8003122e0c041024003888e11140014301849e31120b6c01906e2261a0adc3c30031000e1a780030641047e1488c70803f0064002843d087e0ce419d83310786259a00cc0051af62552002c0051156227c00c88230786226200cc16d000b006419c88e90009006618083af036e0064002843d087e311c1f384530299006618083af036e05141b28c07003625840c98541181a1514291800506d204644ae835b129e115c3218c33129a250c0178019028e16344618937015235f2002c301075e06dc0a2800506ca1e0c3ec4005860209b41d781b7028a0da408c843b086625fc3c1811f099a056c4688c39000a007a266c82312e60edc4aa43af875e23bc1e188fe875f1384379435b86d2046421d843f11bd0c0618083af06b50d760bd848911910d6e1ae89550f06229447b814506920c7c47081b306b6301a1aec8f7114a20542a2835d12aa051467681c3036624344bd81d7129224721aec8150a8a23dc45287830f2a258c00d8369023210ec21f80a912aa25fc1ad831d0af614ec1ae808506ee25ec4b58c3506fa21c43888ce507410d7621d843f06ba1334433481591ee1e0c2bf8955176e0d6e1b2836706b625aa3eccc0712a91e0e19c87950fb2258a379c8f3104622ba180c301126a0f0c49f465b802235f2290c01b03661482180c8bd104624e449f83b7126905b645588a3076e227a0a2c14502da085c1b481191252196c18088d08cb725fc11e88f6828b05141d7c4a7188d088e00d802d0366015a0b4c3af125d05160b4893f028a24c411c88e6828b05a449f88e7047a051445e421f802a07420b6c16d0446087c47f416d840205b445d814586d204640a2892082db1e0c47541698cb605a405f821706d22f6408c416982d205b4497465b8cb623fc11a88ae8cb708c411988d889c323fc1db88ee843b10a420c86f282db08cc4714169843a086c47f416382c60a1c140869482c7196c141876882b705b40b4815b02c613823ecc33f11491e0e3c1894b043e24ba3cac43d087e0cba3c1c2270472248a321c43d087e0d0c19744e997621c5a270c93b114a) (ReplayFast.packedGroup 6 0x35a4566877d0ed2015413c88e50a3d000600482190e06102c23b80a9015e11ec05880631556232c22c81d915a200045758185033a0dec0358317034e06fc1b2837306c22b9c2018401047b0e0c19041bf8b760e820d3c4b709722b9c0a3837700d20d820cec66315a106165608b171ad50006004840b0e06018c55581d915a2116454c80af119611f405485c515be112c00080b915c20dac02840b986be01c41b180850b7201a617e82fb047e12ca000ca99005a2b0458b827d0efa1da41278291034e255c0004063816208640fa847701520dc403181850cb615dc1bd85790afa0ccc19780050abe163c606801101720a7c15082ff092608fc10483210b7e161423184b7119212d45548ad507e201a41a840b98a7209f43bb8aa7159e021422c81d9077a118c55f8acb096e1edc17e82fb04922ad410b82a3105602e45634185815e08640fa89a5136e07641de89a91366051c0c288430cc60c5c2eb83770f7600a41ea85430ea9061619a88a9065d018e1b880af08ee02a42e280630cb615dc6a48b190af215f42c1855f181a061414f82a1033a08f422c81d908c606fc3048add097232cc56c423d955a2ac467885bc837f085c127823f048a0bfc1f68afd145232a455d419d833a2a7c11f895a833f2a9c0ec8abe833b2a4c0ec8a96830b06140da8acf123e0ef465e418586e22a9454d8a95077a0df46ad8aa106ee2a72031c371135a26944d1845900a226bc65989b3077a26da028c06906fa145c47e40098e0607d4205847701521a0c0cf8009032e06ac66c81ad00c61714005802b002200fc01d847b0792014412e83210b7e1c346a9818503aa2d545ab836706fa16545db418596962eac0ce8bac80a302a40288b87113a2f32028c1f519b202a40288185036e06f65a181d516f506163be8769037a1632028c5c5032e018c23b80a9117a332c1b28bb7196a15ec0db853b171a0e841be886d172100260cf86830e06102c05480ab016200240c2805116a22ca45e681d50c4208f45d48217111629e20c2c703081602a40c287f9036625143be8769037b0b742418bb4830b02a429f4009801202a42058683033e02c40238d690efa1da40c28b29170e0a1431041858816011c6b480a9030a0c5c0de830b0a720cd4451802b196a0d945f2852e837b1df413e8b1d1746120c4a241858efa0ccc197802b0a72163413e848317450026054840b0e061a0c0cf801b030a07d42e28b2d0a36207c5dc8b5116520c640d9874700aa1de40df81bd0a3e0df400487670a922ef405985f700e20d8c1278b250965207e29f87f9036625143b48cb505ba0d941b3835f17591fe658881d5164514fe1508217048a251451d451b965a006c0238d690efa01543b4851f0a4a146c2a485810a7e1fe45dc8b29170e09e42fb47f98aee33b41b28367050a0d7c5c8419f8d061c0c0fa840b08ee02a43fc81d5033e065c63b8cd9035a018c4fe89ef0b8a280c0058011007e00ec05880b5117a332c1b28bb70af614ec1d0837d10da281a0cfc7030d061fe40ea80af13fa27bc40f819e915314bc1bb8316833f102c38187f903aa27bc0cf8a171152278c6b48233180e0d941ea8a10833f008c501819f103f0a8450b82450786267a0cfc9c1089600c44f18d6904fa1df43b4824f050a067a3fcc0af13a51a0e38181f5081602a40eb81db015e33a43fc8683032e06ac66c81ad00c603cc2e2800b0056004401d847b0792207c5a38b53113a2cec12e83210b7e1c3244ec1b70466163240fc683032e018c38181f5035a06ac079840b03ae02bc0ed8ce90ff233642e2800b002200ec1e4847b005602a458c81b71a66097419085bf0e1a0fbc5a4470d832e018c45e870d19951a0e0eb81db08ee102c38180af19d21fe40548683015602c440f805116122d1c5a98621042e08f4521888b805205040b4481f8152196c61b888b06f6160458383330a4a00ac02a81b70cc62c12341c1d703b611dc205870303ea02bc67487f90152171405580b10d062c2431081b30efa1da43a387790a060a1440f830e8d07075c054865b1116018c585889d06fa2c341af807106c60a7c0418d350d06217400b488b805a222a44ec1d71616345401781b71631222e0d98b188ff31c0c0fa840b08ee02a44e4889d138e02ac0588c3706e215e42bd85830a760e841bd87f9035633640d680f31396004421f88bd06fa2734436ccb306c616fc60e8d0e8ff31fe419788430cc70cbc43682a1053e08fc33148439a8e14e413e47f99372272c2de83c507da2742386c2b706f2208c17d440b8e0602bc0fa870d19b2210c20587f915d22d444c281d510da2ea23fcc1f519b21fe466f8aab03b221b456847f983ea33640eb81db168e21b45a7440b90861c0c057870d03ea33641a0840b115626144e981d510da27ba205c34103ea33642058cdf134a076443689a8881707d466c81d703b627444368d4487ab0f5c1e4813101620da423e847b0ff214bc18b833506c20f54205811890db0f5c14f87591115210e38180af0e1a07d466c88d9108623440fa8cd911be075c4368b4e91b31c0c057870d03ea33641a0891111a20d040fa8cd911b2237e4368cde91b3075c4ea89d107860edc4c68905139d23464c2886d8b4214e41f5470d8e1a21b4465833f15be075c5a648cb9392075c4d5486d93fa0cfc5dc48439a7e)) (q (ReplayFast.packedGroup 6 0x3fe0dd87b481cf1b9417387ec81cb0b3c31940cd85ce1b42020c001008219a422787bd085e113420587c90a02033462e86d6819b000402080cd0f96016407f40cd8002010433480cd0dae10a422787bd01ce113414f835d092603dc24140cd80020334000804102421ef4217818109f619a40bd81f50f3211343e4849b01ca0c143d687c3061603dc1988c9d06662492090c0010082114c28b8c8901ff1f0404281cc808300240008041019a246407f41018962132207fc2c9099d0106227800900020104100827f009e142414680ff11e204841c781010dce1b6c36e85db165d01060008041019b11342054041800211341558009089e144c0bc83150ade14a40c081f511e2147c04e85c50202336402080cd065a0a7c249837e808302740c08335010a010410283de82030e5421287d481cf05ec0fa800100120b242e082ed05b60e3c2d487a10f661f0429485c51042336413187ac819b05e40c08009059207d4000809d0b8a0cb466c853901ce040464d804f019a116c0a440e781ce03a41028d1f0f61147e0428d028a2723c4042851286bb0004205835c8a2f0004334817b0f92102c3e184890c9913de00084f68a2719d4212866c89ef23c426ac0851a0d126e0bd81110f8a106446785a90b9213da241c1f500021e6433487c9001205c416d85a50f6615740d3819719b2172c2e287c081b3035c06c80168557140c27e87ec84ff19d4173864684031f5417386d881730b8416f86e68013000405c800904fe000405c84530e6e000405c8735102e14242b98395071e16b439c873b013a021463186bf192e1cfa004c0b904da000439a844d0e86145c2b5855d0906159c2b785c90a060a7c431830b0e7a126c07b849305fe13540d382010e66002415540b9815e113428980b903ea000423b840b16f6276c3c18b6f003a0dc461b857d181a242c60c8b3900f22dca289c44f015e113413680b903ea000428f819719b217143d585128a3f113422780af01720fbc590451b932228cc0d98a1e8a2f140c18745138fa61ef43cd87cf0a06172c605830e88b7104c22d44f58f421ea444886d0890700040fa84f50e590b1e16382fc817302e4000844d090609fe32980010e861cd428181f50e5a0a44187856f0ad617242ae88630e7a09fc398853909eb065c66c85cb0b8a1cea24ecd3504d1120e22680010816120a24ac33f15bd120e226844f017234ca231cb1713b9044e14881128817102c3e4828d0ce5102e14782930cd1044e39a87430ca614b439e410d821a044a13ec1b7036226f20e6c38d0f7d02e60e680b9089e0fba0e6c4a7017309f4286826d000207d422682a1053e08fc205846309ca113c26181cd0906171468180b906f1120e66c849d0669118e263841311e20d72201c2f707071134150431782620f2213ec44f089a0fbc13e844d053e0c5c17e823f089e09b40fa840b00020e0c201838f0fce176c2e887e088b723c43de43838faa316c3de4317810a09f6227827d0002340c0fa831700f201a45fb427d889a0a7c22780011a06060418581f5013a0c5c2e28cd904fa04c41c1837e885f19a4027873488172cfc17f44039732100c33480d10dad100e5cc87c30cd223143e5435d8f861f241ae866880c7018c34a828f0d5110063bf84290d850f5617586ed05ca1be20a4c95902910b5e16b86ec86ff01ec040837e874331240d042bb8576031c10a42cd859a0b8c375437f86162fb400b80b5018e09aa01ac4fb00690d6615b82fb022212d21a8c42308421b32144c41f0e390a16211841f0d8909f60058ccb000509e646a827905020a2434e4279885e0a4c147867a847b1bc43b54219882a1ca20dfcb39157e075c5bd41a784d217fc135419f924a0fb20cec15b1a19061609882af05f5044e08982fa825335441504001889a000207cc1b319a502565d78b5880ab0a4c146870a8003113c000400597de0012015cbed053d002608283c8800b2fb424a400183ea102c23b80a9001208640008c77035633640d685c50056004401f800515d226d457683c9034e190c02a837d159a2bc412e84f480ab32d40318052800b1c0c0fa8001035a00ec01f8011001633642e280090432102c0028aab15be0f240ec810515a2332c45e886d15c20de41be8413109621d43f88710800b1c0c0fa8001035a00ac0d581970012102c23b80a9000a09b412e80550cb62c640dc854f0aa615742b885cb18ca1fda02ac1f5035a00ec01f8011001633642e28c770432269423d83c9064207642df870d135100161b880010e0607d40d6803b007e00440158cd90b8a31dc0048219081611dc05480050cb62c6402985770afa30341e4810500aa067c031c293051a214202accd902f6065c16488bd00aa116423181290dd20254382405591ba2ab469981dd06fe03e42ad8512800b26b44db8d47077a26cc65989af06fa212c3bc828f10e9000600482190816000457480af016201540318185065e0014331819d15b5069e1b28cc8833b0a7c15082ff04121bfc46481331aad061605789b5016211ec23b80a906f601ac18b864306ca0dbc1b08aff0802324411e40639ad235ac56640558012000457480af136a007423e8aa30e062acc0fa840b01521714576844b00aa018c578835f00e232cc1b180b9010a0d6437f8ada80c70d9c028c45b00a1015655189b5005a) (q (ReplayFast.packedGroup 6 0x136e12480dd048d12a60d78bfd035607b421d88ac891f003c65f40a3848600a40ad8b8b0146005a23cc5a103fe07dc0d482610162181a0c2c479049904c61248c2b09b6123c09884a9007e22b40c283c889eb13d44d981b1137d13d60db81b5154113be5f481f883b307640ed8aa6899730ac0fcc1f703fe02ac0f9413183f204ec09881ff03da020403d88ba8953140c0d7448f90e207fc5fe87b7079111e60148d1887c3095c1b5cd0d126e02f405d83c90bb906f60de8acc85a31d6c27288be8563030c10a40dd828200a446380dd015602c40ad428b97fa0f820b8cc8b03e505160db8ae8809b02ac0a2404b8096013201ac45d02f61404214817105de00d42d584d708f109be29a826e839f07ac0e7427184e20a2c33d82750cf10a2e146827b0ff90a0655881d915ad012e228804a84fb199c024860e847309f4140421193ca083658f8ace82c70e44346404b80960b4409c404b8096013613c813880970a2c10682b1041a0134209804b06d61962025c28b027208340b1804b0506084461584db0a6a18144388238841b0a2c09c848f0952132c000820c89970e6c34044a9809e26c413e883503ae2fe44e8448f827201340c6821109de318451442b1873a180400082b086d70b74419428b851604e21a7c97712210c361cd8740809b013409c420d873a17a2026c04d04f1058e50982331361013609c820d09b6149c0268163106a0c340db8d7115fa2be425c8812861b283c50984b90d0a0a3440541638c020e743a7404d89b6149c10682d11a4e058c0c6828713622bf457c84b90be20134355416389b612a40b181ff064212441ce8602841b136c168820d0a4e08e6000823905160ac441a892b051a202c22e880685630e6c3a942398472349a140c969136108e600082fd04720a1c140836b08ba1a6a11cc001010a1182106c239041a0ac211cc279041a08e4158c5c1061908e610682111856136c168828b03fe143c1a786190e92013410eca1113d6076c4d8420d8002083422a4211891e2b5c1178afc841b15ec26d84cb041a020c042821109ea2d6c05c8bf30427182c55f42118af60214106800109b6132c0fb82390422084c34287570562204a109c21d18d21022108cacb16f2076c5cf420d8002136c26584a90af60b441458083010a01f410680b1015605a44c28cdf1256076c3bd420d96b602c405581f70426030c1088491041a123211ccac916ee08e45ce42138186084a2bdc5bf05a20c3400082d105961f342b3c39b0fb50b462bd856705a116fe2df85c195922ddc0ed8b9a8b7f0a2c2ddccdf130a076c153446199aa1182186c30913bd086621184210431095e18681f784ae07da21ecafd157610f45144597987a0e222cac00108a916162c2858f815e01922c6c8f11091033e2a780cf0bc116162278946899b1e0441b42af872221fa12bc00103f1088612b82af016904fe11084cc826b04fc09a80b48ad70e3c3ef449b8ec60e4424d443b827604c405a430b8616030c3d342bd871a1f7a061c0c305790cce38087091abd07360e6843b07820cca137c65704de196229ac2870a69156e2ad856a82c305840b9457b8f42199c146872e8ad719fc14688048acf0a1c140866884e30a1c14082710d0d157634c83910d35156e14382810d2d134e2698bb68aa7359c1cd87848a9f358c351838f0d6d0d764408d4a85a33344329428b85a2058c1ae880284f309e432a828b05223482145c28b0ee514fe43882968a770d3c0d7452d85de0b8c405451f8bda0e7c358420184021ef2265c50b099514663e385178ce20aa6146874083c7198415481e28a271e5c42a828d0299140e12688b1049113ee21184210e2d13de49387da89a7306c46944c987622f4224dc65f0ec209dc3b642e785ce20f2155c2ab0ebd122e38f83910e31018e0318d6a834f13940d342eb82f6330a166c2cd0da902e617580b8859b0b7416644838a06122a22dc5011899022e1bb808a885f0a4c3144237846e08e4531440b81ce1f221efc40b16690dfe1b8836717210cc65e28bc9078229d2165c33105950aae41682aa86d70a04143869e86bb0a3433e4333876a186c5e1433186de0dcc5c3430585221b02176c7ab0e990b86147828d0d710b460b1874e85972e7c1b88b84857b031c05a42b1809e277a155c69704ea1a2a153cba7068227aa13fc2cf108907d60bd8696839b2f2c28c8bc10875054e20f815282e703141d641538842108c39140cd8f5203343d040b9817234443e5414980522452089c2b1041d043e21f81ac81ff01ec040801680b30dac4fa404184fe19a2004c0f5114900060a4800100821cd40048653021e1d1428680590d7e0b3c16f87330e5e25e425885e3066e05540af8871057a044c3a140598082000408787450e6a07d4396800900b21cec0a9872f05960a0c3998c65103a03fc2b541538002010439a815300b611343a14153808200040878745066e143439a817902920c2c2b9856b0b5a15740a980eb0e7a124c08c84af0dee1cfa087c1490002010439a81f500120b2417082e705a21cbc35f8733021e08242cb414980820004398865301d21cd413b81790a1231942b9856b0aba05240a984d30d7d054e00081f500821cb400480590e7620940a981bb054e348a0a4c04100021cd4004874505ce1afc398865304ee13da090c1730629) (ReplayFast.packedGroup 6 0x1b640cc8001085e11c436c86db0d7e0d0c1c283550dc216fc36f83e50dca0a4c20a88f10dad16fe00085f30d7e16fc22986d8833311c435f85c10dbe170c1ec8c870dca1b3c0cc86d28b831afc00085f308a616fe3728501118116ee1cb83990dc616d600085f28b5723c442745978a0a33ea1b5c14306d5144e0008512877735bc1dd455b8ab61dac32e82830ea107d60bf81f48af701940034229845232b22b3c7d1073e1842291c25b0a460e2a197ccd9065d157e21884ce85df02141b542d585aa0bbc3e645538dee1c4a195c32b0db114d61cd871e819f0004067432b87361b8a177c3970fa10266195809881cf039c43282ef0e150b561ca856685a72e643de42cd9a2e1f1a04ccbef013107c616682d305aa07c207dc00101f50f4e1e988408a63324c3e5435d8b720d8a170c35d036e0b82296c4c50a21134626885528a330f7451b81b10999143e2cb82d089fb108c21086e689ef014c0df44e996ea2df41db8b6e89c72d0456581d7173d10e6041843889c313142ea438b83de219a066c715072e1c3a05cc0b90716033216ac7b305aa1b5a169c2d303e1039e07382e505c61caa048c257012113461ca8d66857b35b41cb82bc80b301644fe43d587620de21c5c52d07a908c61728c6c8143002c00980a084570e2c118822f04562c02264c4d1114109ae440826a814b029464244bd89fa3262237c181111d112618c890e831708a40c5442986822c6220cc1cf04290b5e16b872b08321c9a194c21317e62d6a050c32901410ba667e844885a70ba416682d30df90eee0e7811885af10a420d889484772f845c44215842a046211ac4f707320e5c30b41f1859a1ffc16b87a080e707c4039423195b208cc5d94213842608c411d8235143d08ee117822d145d084e1098237846e2b3c11d8a1c87172f8c5bc4231846208ac1198a7086bb12f450542cf8c5617d431182cf0bf9012e1c48cd900950b9e31d82e685832a1c5ea83bb179d03861e080e080bf003c02f406387a60f4403140a181420e2a0d3c209034e0b02197c2ff065d0b9e264839717b50b6e1d381a080430074010898884d70d741cb88728097012c1c340e1877a299205fc46f01c22fb405f826a84ff13a413f82e705460b6c27444db90fa0e4443b40a18142296a264c63b17ba21aa157c2af110d12fe0d989c885c312fc17084c885730ae443044c995c62baa13fc27f10a512fe5808af515cd12f650689f7076627fa15cc4bd077a0ae225ec4c91791119e4b2829e880f2bac4ff81b316550ec6064840685c30ef41d88af685a307945f4817085730ecc5df428f851e193a121c2e110be0a4c121421f85a2119a10ac2b9043e0852254c3930e2112562548495135512a619d8341135910ce1b485dc87ef0fdc219864887ef0b8c3ca420187ee0802128c2510a6111e61b88a6e88c30cec4ca445f87560f7221ec4bf174612f45cf443385ca1942217c5f307261b721dcc33b14090db6226836c84c71164131437f902a29544068a6286eb11c4035436d889e0fbc003430d89c216d2168cc0f06390a2e36382ef0f190a0625882f884df1f5c1c9861283b320fc65741bf9a7e2e1a028cac3154e2a540288ac4837b06f40ec81be84c730240ca425184a20a3421742518bd60a3c2f7424385c21a6211cc24712120932105c641051506b6138826f0e9105861bf8b7f170d04c65538b0503662712051c1a903ed001e0518131000e04e40b081ad051a1ef41cd8518835b0c3439b41618cd60e6c3384131800e028c000830913be11341ef40fb8cde19c206ec1e503ed028e228800707be04e2031c1610169015e1c5804b814a06b200fc08309c5001e025801f17f2028c0318007012a0374098401f8096018c0518139000e082c00f8cdf00ae28440eb89d119160ab426d40578096018c051820b0272007c66f8239042e006c4c281d703260d045a7853d164e254c6458549005a078415681a304a22d8a00fc239042e007c4d88a1113f2015c603401f842e007c5728bc7164e075c0168621169e2404054806f17ea29d200fc239042e007c603836500ae2cc43108521015203ec10ec141011d015e164845f06ea357200fcafb06e22a7c016801d047215dc65a85790b0202a42a4852503f6015c0f084330346090c00f420b8272098c10e85bb05a208e410b820b06ca11840ff8b3115f602a4310426385022b92105c239042e301c54f895f19a5028e03184550672001c025821702720db405480ab01620d241318095077210f45f4804317a6028c0f18249041611e4041839710b110f621e8a11166225145e3443d83ae2c3c31089d0877302a422a833913622b9457d801d186e0dc42bc855f077208e46698a9e877311541a480b10156001c5f4804317a6093c0518859087a020c105847884c702c40558bf9191604b42d0816f04c601d4001436d80c607fa140c50f178d05c623a853480c71134227817117f20004003847d08f6246c04a84a903ee018c0d48a01066a292c249854306da0ee204ac281012a076c0eb8b4885030a0457d4535814e07ca298c5e50c1a0a44302417183ee11cc2278001000e012c10b853100c616840b88a010a7214d469d81f300ea228a298cc250a6105c603185a11402098c29a81708a63277c564853117060d0460345358a72309a287c1db174d140e1bc807106c5))))) (q (q (q (ReplayFast.packedGroup 6 0x7a40a58a410686075c0c481e5196629a2069c3bd01c5022e537808b06e22992045ca65076a095c53780af132215dc2c085470152287c07c8a3317f2038c520808b03ae294c69e80d3027d0ed61da8a64876f159c1cd8616876b0d04057899081c30384071410f9136043a090c50702410ebe5108a351af606cc4c943a593d6284c25d8a1087471e4c0d0438f978e12ec5e4438d85820f041da8bd0870f0cc43ec83bf17a90e161a0846086470c8c1c0c3c5120d0dae61e80791b06206a1b3cd771b0630f21abc37d08ae112219ec07b025e2fb41e442bd857a000413042cf84ae0daa076c17901d905be12b816e849f1084127403b8076209a152c181114909fe12b843280830fdc020424f82f6233a10fc397071a1c9210dc391105d07b607b829e83ab0e6c2b541c5838a136a0e7c00107362fc2067c0cf081107161c7839b1125066e280850910a10656167839d04fd064e0eb8b44832309240968c8c81c72a2c0e28a9114f60e040e78c370af2160c0c98a7f032228bc0eb8a47032a0d0c53e88fd01c628f40548aae832b29ec1c08a910b0a26840e28a2f032a075c52381db14e20dc460381910296298c0cd8c8a839f29ec00e8366838b2a4453d8371070216144d081cf145d064e5488a7b06e20e040c881930686052c0e28a2f1002298c5488a7b06e20e045178c0703ae0d5a0c9ca7d145e16144d08a9114f60dc41c081951002075c0c98a47049e111451e41cf900206560d981b70329038e5488a7b06e20e042c289a1005e28bc07c80e3032b28f40ca8a62838b16144d081c5145d069619e81a50a3a15da0e2c191036e052c531419383ae064c523419b84360ab40264191945e16144d08a7b003a2a441c08c370b02151c1b8819b03220e141c3419b8b0a26840cd8a63036e28ba0cdc5851342065451e81b3145d06562c289a103ee07a40ca8a4708ee2a4422c8a2f00360e1410f8a7a832b06542c289a103d2291c5488a2f0036073a0caca9103ee16144d088d703c207a40f6819b148e1164517801b03ae07142aa853d032a085c4c1813f03fe02c41508297094a148a0cdc1e9148e07b45ff81e1088628bc1528a710496066c0ea42a58b0a2684517801b11ae10ec17c8a91042e11640eb8195186207120e7c1d708b22ffc15181f703da110c02682a5039e0dc453d41cf91ae29c421d82f905f6085c25b8c6b0329064e00d88d703b629c40378bf91ade07dc0e78a3d02da07840d981a50a9214f40c9821705410e1e4d08a3d06da06cc603821707050e160eb8bf9148d0e061a083678b0a26821adc3af02da001a1abc2130436291c2a5804c849f298c011831d0af215240d88801180e17dc0eb82170426086c1278a471186013211dc35704762e821abc357172a0edc5c2435797c20ecc5c043458286133a182c3050d9507ce0ff81f708e607ca15dc43d16fa2de425c8b7a84df0fc469c426184de0e641c6861480e70e14039838684a712fc58440778186098403b801683930e4412140db83ee036c0e4820909da139c68e423380021572071c1b71969036e00a800d0392111a069cbff079209540d582bb03de05b414f408b803608cc0db8192809b01340548b65157a036c589825313b20d0401681b301a6251465a821706ca0dbc0718b6a809b036c589825313b22af40d980d3125a2d941a0808b180e200410b804d16c2076c5b64039815e0d1401c408b86de0d9c5b5808b16cd034e06989d904a702bc1298b6881a72d9406d8b13005a2af40d98a510682034c1b88b6c81a7125c0698c06806f00dc5c940db81b625444ec40db83ee07a459b8abd16da075c06d835b08aa2d9419c8357042e17621adc1f716da2af400d81e9166e11640eb8477043e2d9206dc0db094e2da206dc1f703d22cdc4a889d916da2af45af81b70036075c0c885450afe2af400d8b65068230da026c141009a036a1abc2a104f22d7a10fc3710682087a16dc025199a300c056835a81e303c416d4325864a00bc01889ba8657266426681b3146d045e59e811717190c562588c1e860f0f4c05a41d583aa1e7a175c3ab0571083e52e8c2d041d0a1e2678d6f0a4d06661fe8172822b000403240a58b82029419540ed851a0c52052c0010dc602942dd83910db61b740cc809d082a2f9c37040a5814a0e0437140a587361b64052839f0be5029600086e3014a0e4436e809d064e31542dd86db1a821b8420a8356814b356436f846b08e211d437186cf060e14142dd839f0db617cc04e8647014a1b9435f84890526218c46683cd0b9a171c18f859d09b235041e583f30dc102960bd832b0b761b6c1c086e3073e0e442f986dd013a029419b86e709fa33e41ab85a91a5e31542cd831f0dbe03b43698295068630aa052c3810dc60e7c2f983910dba14142dd86db0656139c3688287082610543708355081e02940418114850f1afc143809d02f611041ab85a918aa14a436f80eb05d50e060008471085d0d5e23886e30a0a191c0bd84410b4a16641c084e709be13b4041837706ae131c373435786aa1b841ab834b095a16fc1fa86df0746179a195c6d906560e742da41998b761b6c2e283550dc206643718505073e17cc6bf81cb0c8e0c7c36f817b08820e941e345c592da17062f9839f0dc6066600085f3073a16ec0cc86468b7f0d2c1aa86e1095a320a0ccc001085e) (ReplayFast.packedGroup 6 0x26c27381ef190203a417c82211a3909e6172866c84df00042f6839d089e1a82134c0f91afe0b9a10ec01500de111a04accb1043a0252131c3db04c9089611282fc84c323c4429425180e200045fa8a49066108e6248848c846b0e341ec82e8845f0f3c4088902845b0ef44f641d582e234a20e9c33307361bfa071c22f045a038a0e5c26106ea08d2077c1cb007e2ffc0d780f701de117a0e5c03f17fe06bc07b8c43059e08ea0e1c34307ad00860118020835b35c46b9417d80f62fb41df40c98192342a09dca0906fa2812046c31702760232073c53f054102b6073840a807318946534033948a28ac0eb8a8c804b2c6c565862113c1007652a8025143a00744c74025804a11dc4a3402594c206b451f803306e22874012898f068220040d98bf9146100960d68a3f143a0dc401980250072295c19d817d1a7900ce0d68a3f00de298450e81db14a600744c78025015e02b46668032835b28740d681d714c106b650e802314c20dc40d68262803b07540e98a3f14aa007453081cb03ae16042a381c306e206b20e9ca55003a2fe451881b303aa074c530404d855a01320eac34114a9074e52a81cb0b02151c1b88a1d14aa25f460381d702fa28fa0e5c31d06e229520d6ca1d03ae038c02683dd06fe06b40e98a58835b12141ee826f08d105f6109804d055a322a0bbc1d506d104ce1e683410771042e021830681e71e2433282910ee903b66bd836c81d711341368001089e0fbc2bd4087810e113402dc08704da07fc07582f7015e001c0d6849f0022016a075c1ff010e142c17a84cf01d209b411c81ac8147021422681fe810f09b42d080a304f210c417b808718fa004403f8c288147028c42c839904a1028e13c85a104da028c074c133010201ec5f6830281470bdc0c0810b18fa03a413480a301fd03a607980fe80b70c5c07780fe8023002c00880a30919012607580e901da00042fd864b02ee016c38d86c5009231d4294856f0f3a1c1a076c71f01d203ac02d871b091222dc2e785750e0e03a4476864a81d30fd4075405b80b61c3c1ce8535000217ea02dc0eb01da17ec383864b05220e7c47883930e3e1c64193884701d2016c37d40e9864e11c4249831b0512054c202850d0231016e07685fb0e0e03ac325805b0ade172414888f101d2120c1e0817c81db000407684df0396087a076c001043e072c27380eb0c9605ec38f84ff01da16bc2098707098e0fda076c64b01d616c42ba805b0e0d03ae32586c501da0ffc18f826d0e0e087c38f839b0e1e23c41db85fb0e4203ac38d8c870b860a5c19b815281d70ffc383821f076e17ec075871e81db0edc2fd83ff0e3e1c1c1cd870f043e03b439043b787fe0e7c38f431f876e1c1c390864b07fe1c7c10f839f0a6a03342fd80ed87ca1c6c36280eb81d61414076828d0ade23c429587f502a61bbc18f83371afd0ede1ff871f073e0edc2fd43ff800217ec1ff839d0e1d0ffe22987208463117411843f782f20a446a685730b5a054c22043f58c960a4c36243f3989214e452e43ed877e123c0c180b505860adc457811c87a728a41e18afc8037006c6a743cd97760cfc4ff421f843e122a1e5c4a90bf10a9605582a4876f02bc00343b38862305a1c6c3b7073a159a17ac4b105e90d160a08344870f0e2c14f433186620e1c0698a8686d310ac0008c2081eb03040148c95025e04dc07f809701ea02d20d2c3ff03490c2e04e82a4855702bc0c0826d0156020403d800706d20aac5f68539061623d400b804506860fb2155c08505360e5c155436980f6020404280ab03020da4665832106b50da6136807b01020214055818106d20d6c459824d014609c214dc0011062000414682750d1d05b614d81ef02d90cf66638aea838f139c0e3854c8503135c6a1422783020364040824b0186005a112c4cf0502131a026c899044e038c112804c844f089c48942c1871a0b0407183b31501095e12b833c8563095c15843c984ae33da03bc25700ed066612b819885df095c17743bb84ae0eea004c2570011088612b8220833b095c0ce438b84ae0e2a1e3c2570831085612b821480c7095c031413d84ae04f2046c2570119030e12b80c2826b095c09a42a584ae0a921dfc257087505ce12b8172862f095c18b43b584ae208a1d4c25711450da612b88ba86b7095c237432184ae10fa188c25709910c1e12b874a8607095c1e4400384ae000a019c25700650b6e12b830285b3095c1d442c384ae0da2139c25719e5088e12b8320818b095c062402784ae009a0b6c25702d905a612b816882b7095c0ad411984ae046205ac257016907a612b884083c3042416141a584ae0c1a0d1c1a30c4e15020d1c39d0a81062612b812f01b204dc00140d3877e034a072c2d9014a0394298410184ae0d6a07cc26b000218b206ac2910621022e2118415014a2fac3d1407984ae0b6a039c1e500f201ca02bc47103ca015a023ca6514d6011c6bd8990808f287c535801d008e29bc23c8341186e15f4606808b08ee035428d8bf91482075c48540d588f229bc603880103ae2904037836d094e038c06a810103a103861808c8a811729bc23c8341003a30dc2bc855501c229b407c880103ae290460385810a4a152404581fb155e0784519802d044606940d18a6704e60d0c0a58a5281f3011c0458a6f036e146c0fd8a5303c2)) (q (ReplayFast.packedGroup 6 0x2b9204fc06506da027c1a38a38813f04541b640658a3206240c8817b00ca06342c7809f01da06c44dd83c31315027e0c6809f080d06360db81b51431027e04f816d8362270a032c519031206440bd801d02ea01940b6417b831a00740bd83c30325064629c8c4904c906360c48519031a0924138418d87e631240c883e50995062628c8455031206342d0819382720d1c231418d8a3206242d0801d078605ea0c4c53918921e9c1d5417b827208341a389e482eb0074057816d88c60f0c10840d9859203643ad4165850600720abc1a50759050e170823a82630914083412589e6083207ec27d0e5d03be0f5821481c32c6c2908aca816b0d2422a407984861db201ec1d7026100de01e80010672113401d803717fe2ff469b857a806f01e401e8001067200dc04780b5099e0ddc5258164816b00f40008079115a143404781af067211ec5fc803701c202d41f6811881c316e419c8d751402055c28140b5816a015c0a182d080f300f401d80e100f103b604f89aa81c303ac0774079877e04f4267403d807a0ce403c847b089a0a840708c8b024a067c14f40e185e603f202ccb9700b101e6076803d88f601e4226833906da28040708353053e0944249803c81c30384092c00103ee07540f94079867200046018079024a133a0b2c3ef1401055e3ac83b48287124c344413787860e12097c29300b5044e146805a820f002406f40e38736100206cc1f1096202e2063c15f02aa056c063824a81af0ff411140bf83262e8a05dc649051e1912033c00900cd016e0ff877100b602fc364405b8176016c3c888fb0e8102fe62b8740817702ec63285730b5a1e1420f8c588177021452786c8816b336402b409f93120f0c4db4095823a0c0a03fc7c70a2e01fc3ed841f11e101fe04a87e90f8e19c403f82a911e101fe04f82c900fe10543f280b50a16301204fc7c70a1219c40bd83130ae616b404f86f70fc9027e3e3883300fe027c05ac4210fd5027e3f9808505d101fe05284230f8e20cc03f88f0812b1f1c04a87e3023e19c204ac671012a08d40fd40958f8e027c3f48095052223c4042841f0fb5027e04a8451012e11441c64097810a0b5204ac0a5012a1f1c3d28a4f020e09b413b87b91a021eba04ac0a508ca1f1a03fc7c701c61e9419982cd00fe0574338829104ee1fa441487ae80ff178c3d782750e81009e0138bf9058e0be40ff82b708fa11341c58298804f0954089816d0355002603f8027013e04bc09b80290942002404f8143012a02ec175409580fe12840148137025e009c05a8095026e04bc05a802901ae24f404b81fc801307fc00482da812b0a5c01d80be80ff0a84097802901ae01fc042807b01fe00ac188407f83fe009e01480270fde027c0a182b8804f00040978137004e027c03f834500020504014809501b2072c0c440d9800228040b2407f81ae04bc09b80290d7605040a1807f01b20624190815682cb0d243ea83090749055e1bc836b02a207da04fc1e7013e030625383ee813f027c1f281ec813f04bc09b80b50052055c060809f03ed055e0978137016a055c49e81f682af055c14e83e282af129c1a183ee82a311cc223414f802230a2092c3b3101103f61a9830081c70b7c16e80a48013055c00440d581c608da006c00d0439016e000805a8037008c00d409982f20352005c00b0131039e03d835a80130594004406380c607a2066c0af00f101360268212814f0d54025400381ce029c07c80cd022203f46bf818100060c2c19a40fd8826029c07380cd0222139c206818101f202741e4800903d10336073800101fa109c1ca80cc81fb108c02440e7814e104c17380e7095e3072073c0e7073a0e64210886e81cf039c21283950c69039e210863c814f039c00080a7072a0e6c62740e7814e0e541ce84150c71029e053841510d1029e1cc8397082e18c4000887881371d0c05386cb0846026c2cb878f014e1b2c0ba80e70b621102073c57518961dca053c0a701361e3a053c47703fe00043c78397010a1e1a049c5a90b4e14a404980fd02a2049204dc0010c1a0e74227877c810f06b430e874e80a709bc35880530d6a1a5c0fa80870092155c2b285710b6619b422e82810461021e02986b50d2e09e404381bb0d2e014c35a826f0d62205c2b685590cda11740ef408784de1ac402986b5010e09bc358809b03ea1a5c02986b504de1ac40538677073e17b40c0808100f6027433682e5029e12f4349856d040a167c5f6846d0d5e0b1425982f1028e083a053c0a708ea05c40738181010201ec0858d7e810f1174336405380a61a84137839b0d61014e13786b100a60e7c2f64053810e1acc336826f0d621a5c0298049189615cc2d6845a81cf09bc28f405380a60bdc19b80e7013a028403d822681cf09bc358809b87221ab2043c09b010e142c02982f70d2e3014357841511e1026e336804918ae1a5a029c0530cfe19b432e818d0d2e07dc2ad82dd157e0a84285826f013601243cb8c0500d711d41c4806b06c1026e336867f0d2e0b7413786b10a0e156c18785730ad21e5c23a838901ce0d2c25584af07f21aba029c2c904de1ac434b85070ab60c3c2b685590ade15440ff80a90cfe19b432e818d015e07740dd809b134e2b041a08053005a06e204dc1f703fe0a8414b850b0922026c0fc83b517fe0c5c112409b8162) (q (ReplayFast.packedGroup 6 0x40e78d64817f0e6c3a7409f815e001c2518083010a085c1128328806f00dc2098086811b05c40fb4087815602c405780070002115425183e7028603d4031837f17a6027a01fc0ab01ce0aac0428081007e02340de4049817e2b3a01bc0c9082602bc0248379010e03342288036819b2c5422281bc806f021c20980c90092021401b80cd01be0dfa066c41300fa1d940418085016202ac179814f0562092464a80d2806f0004209837900fa020c04280af019a0d8c17d8511019e2f4c01b83bd08c5034e209823a819f2d7408d80050605033604280af000e0d0c0558d410431021e20980c9009202140578007068602ac22880cb1a8235fc6408086819700040e481e28193104c057837306de0b2c0a289fc809302c400080b50092032c06484511105032603d8081015e001c1a1800103ea21543fd8487091203145f783e301920c0a065c0af000e0d0c651807303ca04440de8911021e050410683c10039012605a8053016202ac03c8048818b000415740b588a22162056c8db05c61db204bc00100b60e4432f407981a2067400e405583ee000424d8055031e216c11c40558002016c04d839100f2197a020c001012d00d605a8054802b00041ef80ad03c60054020803501e502ce00080b31afe153a05dc001043e293c42a40b5851a09d40b1829a8007000c2c640b3800202a42608d7f01470a3466b408f81560204074817d0de501ae057806b1a8e00bc08b408982720dfc1ee80c502ad01e6148807880d702bc0548d3f08522442023c0af0f16011a01bc03713ca05b44db4037963e0492010c9e713e208b44f389f10786008200dc44f00d6000400d808f085a0ddc209803703ee0e2421581a3079618fc1718109116a11340cd406b8a1a006c0a38c05086207dc227806b01f1006e26780890002023c201801b06d902262678089026207dc2278c1d12ee14342dc850306f207940b8825112820732044c44f099e03341b640878bbe0a4c16b405f810e017c42785ab149e1c540518002810f1a9c089884e80bf21ec353812f1a660176136884f18ca05fc2b985ad00be1c5402e887b19f216bc43e8415000621e43f9862e80bb017c38a826d109e31942b985ad00ba021c40782f70d4e093c43e408784da213c63285730b5a017416486a7149a093c37b887d000621e428585b880bf09b421185aa80bb017c02e887c80bf09b421085aa80bb09b426784130b55016607782d080ab000424d8233053609ec10d4047808e2e1a021c0010a9e010c0b28408808f02bc05489e319a62c72021c001019d00ee0688122806300a412b8bed012100b612b80de804f036405c4023899e13ea010c2cf008d006e08a834701d604e200ac0bb00aa0c12009c24d0171003e2c2801b1472003c00a81ab035e004c01084dd09ca12841c340218342082c1d54015802a0cc412e8641052a0e8c11180b4802b0684016801504ba190401088111829005601681a1035606bc0f7801300420a741d5400f82f635845eb81a10662010c66c8c1317d2229c5ff84eb0076008c000822307fa0eb4007801500ba076c07e4015826a009a007c015001e0cc40008d13026a0222011cbe90662008c252802d0a5a344a016c4a50541008e01d8c2317fe010c4538be9182635840d0833102320ff40cc80231a260ed409a8434804713ac15084510162021a010c1a1066204641fe80f0803700840d98023005a006c2c289f8803706cc0c381971af60ebc195801b080e27f4253822f078227cc4fd844b006201640a5833900be0f141e885bd0b16151c28a812913cd017e624890713ae032c4fa4059836608bc4f9844b063227f40c3805f18920e9c48389d707e227d402c847f08ae0df42c9405f836608bc4f9844b032e0f141e8822307fa34e44eb805f054612d401b84c30b7a279c2c585470a29017e18c818b0452116422b856104a627d42c488b906f60c92016c023032e0f7409c837f00ca05d40c9846300be035a011c0210366065c0118339005a163c4cd402d9af60cac11781370265008e01081b3004616144cd40238046034c0d981971af60cac117802d0786267c4ce899506e230dc225803109a615e41be85830646265a016c023140a285c50a844b00620dc461b84d30af204ec2c18322804313340bd818d1af603b40598339005a35ec0108191186e15e42c1822f0311064651683c3160506260c48191078630fc511419195de23f4579418981a60644580818915dd06461e18cef144606261fd844b18de0f141d3402d81660ce40bd8d7b01da00b4266818715d62234574822f15be112c0c483c518de161c2c887bb15c2107422b837d06ae0d3423f83f11a722ae20c4cc49120e2ae457080cb88fe0d5a059c17b1af603b401684cd030e032c575888d15d208bc0a584a715be125418c844b07d60f141e88c6f0446162c2c483fd0ac634e41d68203157202cc103847f054614dc1ab845915c230f455540cb82f635ec07684cd01a600840658b03160208bc19e8aef186e112c2bc858311fa31bc1c08af2819705ec6bd802101da00b42668187078633bc516822f0296288c0c484950896032c61b8a1b0af211fc2c1835718de0e04512418d9666007204fc06506da000428c809f036205ec1a3805f0312035c446418981a6062406b8b00831333bc06bc3ab075a0f4406b417b87a6) (ReplayFast.packedGroup 6 0x144400282a1048a08fc05880ab039a0cc42338bd300c50066002800307c209b4253800e8007000c142800100b60e5c001800504da23c43b540038002016c002826d0006289c04b88db003a034467381210ae614cc09584130006025c000805b11b6006406882ef144e01f40108287084600ca010c00100b6000c513801d012e236c002826d0b6e026a00ec3910159000e00e81f707120ddc0fb80b10002016c1f08003013a0f6416c81cc803b02743ae8be6803334b400c8001000a09b43ba883918ca15cc2d683510881006625b8351096e000402d801d072e0064010401d8002016c002826d08ba23e200cc00100b6007469684b700720e4403784f900461b043b6816b00320d543b74023800a09b447840038736000a00ec01d03ed0086002826d0479007625b80390002016c1cb839109f212dc002826d047a23c4360876d0d2205c4053876e802b09b40074003800a0004001805c802702ac0418d35060604341598060802301a408d806f0776097c181400b85420012001c00504da0004001854f19ae05e42838d4d0ae616b41c880f9010a31343884003800a09b41cb800b010a000a005c5050002002c42b87050026106c008884c8027001434a87051a5a09b422080d10125002e1cb800504da000c002826d0016293c052400b800a09b400588f1002318dc2098c67113e008a005c00504da31942b985ad0aa600141368c650ae614cc17181e10d4a108c2e9400780f602bc00582a4800b00440578007068603740098005002211440654013800a144c03e808301560152002c001003a05341af800512660074000814d06be00143cb80b1002602ac01f8079043d00160b0801500de05d40088339000a02bc05482cf029208ac012401d816202ac0088339000a02bc1b2808501060074013802102d20b3c10b8bf901c22782013c013015e001c0088343067202a44888117005e13da010c0ab0162022200ec0ab010a02c403c801301560214058819d003a008402483c3037d005600980af000e00441a18339002a014401e806a80430004645804d025a059c37a4015815e35a402340138026005405280b10156008403c80fa804302bc00380bf0021005604280af000e00441a186bd0579004e008845107bd004600980010022153c05180c880230084009801105560054025809d015e001c00084550946021c038852f038e305429d4021802a012c04e801300021154499875d03ee02cc16881a9004e098a008c0130002016c22a801509a200840578d35016e012c04e8007093e0044013c083016201da00ac013015e001c0008455093e005402d84d1093a00861cd85a2802b004c0578005002a0b3c27a401580020192009c0130002115400280af0042009c08084ab002a153c064817719ae05e411885ab009e0d3a013c75d004200042a780f919ae021409385e08043004c0008455002a071407c8cd70042320419b843118c2010a010c0af000e128c2dc849f076a140a00ac013059202bc003800108aa127c002801500420b4c3ae810112da0ed42588c3d09c5008605780070002004c22a849f000a00843ae83b4804302bc4f083411709005605780070002004c22a84a30d7a070c3ae810106b20f2417d82b504ce13ba009c0010026005401086bd0389008601080130002009c016839b00fd00b6010801500020b9435e8cd6804f0004100804105ca021442b4021802a004c0008005015e00845b88b7b067e00b200ac013000200140578027002a00845bd8b6f068200b602f82d308ba0982013c013000a02bc4f082bb170a0d041304015815e001c0e18027010a005407c4027817210e468c4015813a04f2009c00108aa02bc00381030eb612bc2588013045e13a40e981810abe09ac139836112d9004e00084550eb612c4081800504d235fc2af8cd7019e20ca002c013000a00540008027043e03e421380b4804f00dc05780070592104c2678013000a0054016808300fa016424f8027029e00d202cc0370592104c2678013000a0054065802d8002016c513839105150056000808505560532009c00500260aac0464013815e001c01b82c90826133c0028015004e03940fb849f0946091c44b8058800b00dc1648413000200b406684cf057601cc04581bd015601bc64580b1002602041028511000a027a045c00100fe0e443f04013806e0b2420984cf02a600dc1648413099e004c1bc4073815e001c00080cd08aa0d0c01b82c900e606f4045401380fa020c01b82c906c6104464a8012819b033401b82c9030a009a067c00108a2074a066c037059202bc00384a3093e00b42098085013e0b2426782cb03b1027e03d8085062a0aec16588190fba091c10483c7037900b610b80d517be00a40168cc0806f00dc209808b057a0214052807d06f203ec0008a27015e001c04f835d0946032c05580b100f1027e01b809e811702bc003808b068635fc2098c81013f135427e408b882602bc003800108aa05dc16a809d010a0de403e83550fce320429384b11afe070c058809f060604741d880c302b609240454037815600dc046800100b6053404288db012e02c403c8001029a01f4041805581620152046c0af000e023405fc3430d79023606480af000e000422a849f09a201f4041808500b6104c054809f017e038c6408287098202340a78be88193)))) (q (q (ReplayFast.packedGroup 4 0x240088001002a0532008c003030201ec0028009010202740fb875d07120794050810b01fe023c0b880c3052e143c1788366801b014c001800504da0004008888310aa003408f8c65018a15bc47885c9082a25c4444883b022203dc1814011800a000c004829f0eba0284047400d83ea0014000888310aa053415084990902000c002826d11e20e442098d571109000e002826d015e0004001801905420a7c0068455002234d40fb8303018e007c0d4885d06860f84007401180320014150829f001a02c4055852f0022322c0fb826d002613c40b880ba8027001400c829f016207dc136803100e20e2405d40118412092c459816f057d00360028019053e0a8411f800d0022004c0fb401180320014150829f001a34d418181f7015602c41798245047e004426284c3085a0e2c0b98467034100461ea81cc801b001400c82a100220bcc19b829f000207dc00e80210606096c12f81f9001a0eec61e84e080430044002801905420cdc179801d095e07dc12282c9053e34b40008105004209741c583b5039a0ec430f8855043e1e5c44180990ae614cc01d4021800a0a8419b800100ea07e200ec0b1038200741618094803b07dc0028019053e000412d81f9001a0742008c011086e0072008c2fb00020064288800500220a7a00ec0010032) (ReplayFast.packedGroup 3 0x4c125800d00520024000815502ba057c03680bd023a054400b809118c60cbc022401384b2090411184b50742150c1fe8330801b0a8414f826d05fe092c0048003001a0ea459082ec802320a40d340018002019a006c0010329002e000827e800f00041864005800207fa001c183000300041b280030302001407c875d0d7a25b40068be507510016002800106ca0042002c00700060014040807b00560c5a003c003000a0024005829f09e2092c074800718920fa4160400d80060cb41854001800a00342ca84a7000602140068003000a09b40008009001e1342006c00d010a000a006c00d0023001425380050006)) (q (ReplayFast.packedGroup 2 0xdb45ff80030012002e1b68255089a0a7a004c24b0021000e0048003001500461b6826d020e04fc007874e800300040098011000d004e009838306d9004e1b68001048a0052008c1f704a20e22006c2a7071e0d041d24001889a0db4150829f001a036c104824b005200040158010801b0db4150829f0036) (q (ReplayFast.packedGroup 1 0x3040018001000e0944525400786da000c000826d00ae001c098800e800700241b6800117fe006c001800b049604fc1538cdf130a00340ac40098002) (ReplayFast.packedGroup 0 0x142c2844f06da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18136 : (runProg 6 (evenMask 217) (s18136,get4 s18136 0) p18136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h40 h42 h44 h48 h70 h76 h84 h86 h88 h96 h104 h106 h114 h116
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u116 (R u114 (R u113 Z2568 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2569 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2570 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2571 113) 114) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s18136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5530,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,(R Z6851 u44 44),Z1235,Z1235⟩,Z2329,(R Z4770 u84 84)⟩,⟨⟨(R u70 Z284 70),Z5793,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1405,(R Z7158 u44 44),Z1405,Z1405⟩,(R u42 Z2977 42),(R Z4976 u76 76)⟩,⟨⟨(R Z590 u44 44),Z6234,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7289 u82 82) u122 122),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 (R u48 Z3270 48) 63),Z5135⟩,⟨⟨(R u79 Z786 79),(R Z6696 u118 118),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,(R Z7646 u98 98),Z2015,Z2015⟩,Z3641,(R Z5277 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5579,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1294,(R (R Z7043 u82 82) u98 98),Z1294,Z1294⟩,(R u48 (R u42 Z2360 42) 48),(R Z4838 u96 96)⟩,⟨⟨(R u79 Z341 79),Z6006,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z7184 u82 82),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u116 Z3106 116),(R Z5012 u76 76)⟩,⟨⟨Z690,(R Z6346 u122 122),Z690,Z690⟩,⟨Z1788,(R Z7348 u44 44),Z1788,Z1788⟩,Z3352,Z5163⟩,⟨⟨Z935,(R Z6747 u122 122),Z935,Z935⟩,⟨(R u40 Z2053 40),(R Z7684 u122 122),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3739,(R (R Z5329 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5660 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1317,Z7071,Z1317,Z1317⟩,(R u48 (R (R Z2477 u44 44) u47 47) 48),Z4880⟩,⟨⟨(R u65 Z441 65),(R Z6130 u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1495,(R (R Z7228 u82 82) u98 98),Z1495,Z1495⟩,Z3201,(R (R Z5062 u84 84) u96 96)⟩,⟨⟨(R u70 Z714 70),(R Z6494 u98 98),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u40 Z1831 40),Z7430,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3491,(R (R Z5205 u84 84) u86 86)⟩,⟨⟨Z1037,(R Z6777 u118 118),Z1037,Z1037⟩,⟨(R u42 Z2155 42),(R Z7755 u98 98),(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3829,(R (R Z5365 u86 86) u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5750 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1381,(R Z7116 u118 118),Z1381,Z1381⟩,Z2773,(R (R Z4934 u76 76) u84 84)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z6182 u82 82),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1513,(R (R Z7249 u82 82) u98 98),Z1513,Z1513⟩,(R u127 Z3251 127),(R Z5083 u86 86)⟩,⟨⟨(R u79 Z749 79),(R (R Z6568 u98 98) u122 122),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7587 u122 122),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3560,(R Z5239 u84 84)⟩,⟨⟨Z1129,Z6825,Z1129,Z1129⟩,Z2240,(R Z4255 u86 86),(R Z5396 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5540 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1262,(R Z6862 u122 122),Z1262,Z1262⟩,Z2340,(R Z4776 u84 84)⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z5808,(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1409,(R (R Z7165 u44 44) u118 118),Z1409,Z1409⟩,(R u63 Z3024 63),(R Z4981 u76 76)⟩,⟨⟨(R u15 Z622 15),Z6258,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7297 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 (R u48 Z3274 48) 63),(R Z5145 u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6731 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),(R (R Z7651 u98 98) u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3649,(R Z5284 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z5597,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1298,(R (R Z7048 u44 44) u82 82),Z1298,Z1298⟩,(R u48 Z2364 48),(R Z4857 u96 96)⟩,⟨⟨Z353,(R Z6022 u118 118),Z353,Z353⟩,⟨Z1464,(R Z7191 u82 82),Z1464,Z1464⟩,(R Z3120 u122 122),(R Z5019 u76 76)⟩,⟨⟨(R Z695 u6 6),(R Z6432 u44 44),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1798,(R (R Z7360 u98 98) u118 118),Z1798,Z1798⟩,Z3434,Z5186⟩,⟨⟨Z960,(R Z6753 u82 82),Z960,Z960⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z7695 u98 98) u118 118),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3760,(R Z5339 u86 86)⟩⟩,⟨⟨⟨Z158,(R Z5708 u96 96),Z158,Z158⟩,⟨(R (R Z1338 u82 82) u122 122),Z7095,(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,(R (R u49 Z2524 49) u50 50),(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R u65 Z450 65),Z6138,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,(R (R Z7233 u44 44) u82 82),Z1500,Z1500⟩,(R (R Z3225 u118 118) u122 122),(R Z5070 u84 84)⟩,⟨⟨Z720,(R Z6530 u122 122),Z720,Z720⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z7439 u44 44),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,Z3498,(R Z5222 u84 84)⟩,⟨⟨Z1063,(R Z6783 u98 98),Z1063,Z1063⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R (R Z7762 u44 44) u98 98) u122 122),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3860,(R (R Z5371 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5756,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1392,Z7120,Z1392,Z1392⟩,(R Z2778 u50 50),(R (R (R Z4941 u76 76) u86 86) u96 96)⟩,⟨⟨(R u15 Z518 15),(R Z6190 u82 82),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1517,(R (R (R Z7255 u82 82) u98 98) u118 118),Z1517,Z1517⟩,(R u127 Z3255 127),Z5092⟩,⟨⟨(R u79 Z753 79),(R Z6610 u44 44),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1926 40),(R (R Z7626 u44 44) u122 122),(R u40 Z1926 40),(R u40 Z1926 40)⟩,Z3613,(R (R Z5258 u84 84) u96 96)⟩,⟨⟨(R u88 Z1156 88),Z6830,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z4737 u76 76),(R Z5415 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5549,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1285 u81 81) u121 121),(R (R Z6876 u44 44) u118 118),(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩,Z2347,(R Z4789 u86 86)⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z5835,(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1413,(R (R Z7172 u118 118) u122 122),Z1413,Z1413⟩,(R u127 Z3051 127),(R Z4989 u76 76)⟩,⟨⟨(R u79 Z648 79),Z6280,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,(R Z7305 u118 118),Z1629,Z1629⟩,(R (R Z3316 u96 96) u112 112),Z5149⟩,⟨⟨(R Z887 u50 50),Z6737,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z7665 u118 118),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,Z3665,(R Z5311 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5605 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1302,Z7056,Z1302,Z1302⟩,Z2394,Z4863⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z6106,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1480,(R (R Z7197 u44 44) u82 82),Z1480,Z1480⟩,(R u127 Z3154 127),(R Z5026 u76 76)⟩,⟨⟨(R u70 Z705 70),Z6452,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1813 u97 97),(R (R Z7390 u44 44) u118 118),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z3454,(R (R Z5195 u84 84) u86 86)⟩,⟨⟨Z972,(R (R Z6759 u44 44) u82 82),Z972,Z972⟩,⟨(R u42 Z2141 42),(R (R Z7726 u44 44) u122 122),(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3764,(R Z5351 u86 86)⟩⟩,⟨⟨⟨Z162,(R Z5715 u96 96),Z162,Z162⟩,⟨Z1343,(R Z7106 u122 122),Z1343,Z1343⟩,(R u116 (R u114 Z2687 114) 116),(R Z4920 u76 76)⟩,⟨⟨(R u42 Z472 42),(R Z6152 u44 44),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1504,(R (R Z7238 u82 82) u98 98),Z1504,Z1504⟩,(R (R Z3229 u118 118) u122 122),(R Z5074 u86 86)⟩,⟨⟨(R u15 Z731 15),(R Z6546 u98 98),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1896,(R (R Z7451 u98 98) u118 118),Z1896,Z1896⟩,Z3510,(R Z5226 u84 84)⟩,⟨⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R Z6788 u44 44),(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,⟨Z2218,(R (R Z7836 u44 44) u122 122),Z2218,Z2218⟩,Z3866,(R Z5379 u86 86)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5763,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1396,(R Z7127 u122 122),Z1396,Z1396⟩,(R u127 Z2840 127),(R (R Z4949 u76 76) u86 86)⟩,⟨⟨(R u79 Z551 79),(R Z6210 u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1532,(R (R Z7270 u82 82) u118 118),Z1532,Z1532⟩,(R u127 Z3260 127),Z5107⟩,⟨⟨(R u15 Z759 15),(R Z6654 u44 44),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1936 40),Z7634,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z3617,(R (R Z5265 u84 84) u96 96)⟩,⟨⟨Z1171,(R Z6838 u122 122),Z1171,Z1171⟩,Z2295,(R Z4750 u76 76),Z5419⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5558,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1289,(R Z7037 u82 82),Z1289,Z1289⟩,(R u48 Z2351 48),Z4813⟩,⟨⟨(R u79 Z331 79),Z5960,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z7178 u82 82) u98 98),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R (R Z3095 u44 44) u52 52),(R (R Z5004 u76 76) u96 96)⟩,⟨⟨(R u79 Z659 79),(R Z6310 u98 98),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7338 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3322,Z5157⟩,⟨⟨Z922,Z6742,Z922,Z922⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z7678 u44 44),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,Z3716,(R (R Z5316 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5615,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1306,(R Z7063 u44 44),Z1306,Z1306⟩,(R (R Z2400 u106 106) u112 112),Z4871⟩,⟨⟨(R u1 Z426 1),Z6118,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,(R (R Z7217 u82 82) u98 98),Z1491,Z1491⟩,Z3194,(R Z5034 u76 76)⟩,⟨⟨Z710,Z6472,Z710,Z710⟩,⟨Z1818,Z7423,Z1818,Z1818⟩,Z3464,(R (R Z5199 u84 84) u86 86)⟩,⟨⟨(R (R Z992 u24 24) u52 52),Z6764,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u42 Z2145 42),(R (R Z7739 u98 98) u118 118),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3810,(R Z5360 u86 86)⟩⟩,⟨⟨⟨Z166,(R Z5723 u96 96),Z166,Z166⟩,⟨Z1371,Z7110,Z1371,Z1371⟩,(R u49 Z2707 49),(R (R (R Z4926 u76 76) u84 84) u96 96)⟩,⟨⟨Z502,(R Z6168 u122 122),Z502,Z502⟩,⟨Z1509,(R Z7244 u82 82),Z1509,Z1509⟩,(R u63 (R Z3247 u47 47) 63),(R Z5078 u86 86)⟩,⟨⟨(R u79 Z745 79),(R Z6556 u98 98),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1906,(R (R Z7481 u44 44) u118 118),Z1906,Z1906⟩,Z3528,(R Z5235 u84 84)⟩,⟨⟨Z1085,(R Z6817 u122 122),Z1085,Z1085⟩,Z2230,Z3879,(R Z5385 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5780,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,(R (R Z7135 u98 98) u118 118),Z1401,Z1401⟩,(R (R Z2881 u24 24) u52 52),(R Z4966 u76 76)⟩,⟨⟨Z573,(R Z6218 u82 82),Z573,Z573⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z7283 u44 44) u82 82),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,(R u63 Z3266 63),Z5114⟩,⟨⟨(R u15 Z764 15),(R (R Z6682 u44 44) u118 118),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z7639,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,Z3632,(R Z5269 u84 84)⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z6843 u44 44) u98 98),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,(R Z2319 u47 47),Z4758,Z5464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5532 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1257,(R Z6854 u118 118),Z1257,Z1257⟩,Z2330,(R Z4771 u84 84)⟩,⟨⟨(R u70 Z286 70),Z5794,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1406,Z7159,Z1406,Z1406⟩,(R u42 Z2981 42),(R Z4977 u76 76)⟩,⟨⟨(R Z591 u44 44),Z6242,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7292 u82 82) u118 118) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3271 63),Z5137⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z6698 u122 122),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2016,(R (R Z7647 u44 44) u98 98),Z2016,Z2016⟩,Z3642,(R Z5280 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5584,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1295,(R Z7044 u82 82),Z1295,Z1295⟩,(R u48 (R u42 Z2361 42) 48),Z4848⟩,⟨⟨(R u79 Z343 79),Z6008,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,(R (R Z7186 u82 82) u118 118),Z1447,Z1447⟩,(R u116 Z3114 116),(R Z5013 u76 76)⟩,⟨⟨(R Z692 u6 6),Z6408,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1789,(R Z7351 u118 118),Z1789,Z1789⟩,Z3357,Z5164⟩,⟨⟨Z938,(R Z6748 u82 82),Z938,Z938⟩,⟨Z2083,(R (R Z7687 u118 118) u122 122),Z2083,Z2083⟩,Z3756,(R Z5335 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5662 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1320,(R Z7072 u98 98),Z1320,Z1320⟩,(R u49 Z2514 49),Z4897⟩,⟨⟨(R u65 Z446 65),(R Z6132 u98 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,(R Z7229 u82 82),Z1496,Z1496⟩,Z3213,(R Z5063 u84 84)⟩,⟨⟨(R u70 Z715 70),(R Z6496 u98 98),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u116 Z1852 116),(R Z7432 u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3493,(R (R Z5206 u84 84) u86 86)⟩,⟨⟨Z1038,(R Z6778 u122 122),Z1038,Z1038⟩,⟨(R u42 Z2156 42),(R (R Z7758 u98 98) u122 122),(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3830,(R (R Z5367 u86 86) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5751 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1388,(R Z7117 u122 122),Z1388,Z1388⟩,(R Z2774 u50 50),(R (R Z4935 u76 76) u84 84)⟩,⟨⟨(R Z510 u106 106),(R Z6184 u82 82),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1514,(R (R Z7251 u82 82) u98 98),Z1514,Z1514⟩,(R u127 Z3252 127),(R Z5085 u86 86)⟩,⟨⟨(R u79 Z750 79),(R Z6584 u44 44),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7592 u44 44) u98 98),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3561,(R Z5244 u84 84)⟩,⟨⟨Z1141,(R Z6827 u118 118),Z1141,Z1141⟩,Z2241,(R (R Z4271 u86 86) u96 96),(R Z5405 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5541 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1264,Z6870,Z1264,Z1264⟩,Z2341,(R Z4781 u84 84)⟩,⟨⟨(R u70 Z295 70),Z5810,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1410,(R (R Z7166 u44 44) u122 122),Z1410,Z1410⟩,(R u63 Z3025 63),(R Z4982 u76 76)⟩,⟨⟨(R u79 Z645 79),Z6262,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7298,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3291 127),(R Z5146 u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6732,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),(R Z7655 u44 44),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3651,(R Z5289 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5598 u96 96),Z88,Z88⟩,⟨Z1299,(R Z7049 u82 82),Z1299,Z1299⟩,(R u42 Z2367 42),(R Z4858 u96 96)⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z6028 u122 122),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1470,(R (R Z7192 u82 82) u98 98),Z1470,Z1470⟩,Z3124,(R Z5020 u76 76)⟩,⟨⟨(R Z696 u6 6),Z6436,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1800,(R (R Z7361 u98 98) u122 122),Z1800,Z1800⟩,Z3437,Z5192⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R (R Z6754 u82 82) u98 98),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,⟨(R (R (R Z2133 u97 97) u106 106) u121 121),(R Z7703 u118 118),(R (R (R Z2133 u97 97) u106 106) u121 121),(R (R (R Z2133 u97 97) u106 106) u121 121)⟩,Z3761,(R Z5340 u86 86)⟩⟩,⟨⟨⟨Z159,(R Z5709 u96 96),Z159,Z159⟩,⟨(R (R Z1339 u82 82) u122 122),Z7096,(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,(R u49 Z2610 49),(R Z4912 u76 76)⟩,⟨⟨(R u65 Z452 65),Z6140,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1501,(R Z7234 u82 82),Z1501,Z1501⟩,(R Z3226 u122 122),(R Z5071 u84 84)⟩,⟨⟨(R u15 Z726 15),(R Z6532 u122 122),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,(R Z7442 u118 118),Z1871,Z1871⟩,Z3500,(R Z5223 u84 84)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6784,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7765 u98 98) u122 122),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3861,(R (R Z5372 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5758,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1393,(R Z7123 u44 44),Z1393,Z1393⟩,Z2806,(R (R Z4942 u76 76) u86 86)⟩,⟨⟨(R u15 Z519 15),(R Z6192 u82 82),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1518,(R (R (R Z7256 u82 82) u98 98) u122 122),Z1518,Z1518⟩,(R u127 Z3256 127),Z5103⟩,⟨⟨(R u79 Z754 79),(R Z6612 u44 44),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1927 40),(R Z7629 u122 122),(R u40 Z1927 40),(R u40 Z1927 40)⟩,Z3614,(R (R Z5259 u84 84) u96 96)⟩,⟨⟨(R u88 Z1159 88),(R Z6834 u44 44),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R (R Z2292 u76 76) u106 106),(R (R Z4740 u76 76) u96 96),(R Z5416 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1286 u81 81) u121 121),(R (R Z6877 u44 44) u122 122),(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩,Z2348,(R Z4790 u86 86)⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z5836,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1414,(R Z7173 u82 82),Z1414,Z1414⟩,(R u127 Z3063 127),(R Z4993 u76 76)⟩,⟨⟨(R u79 Z656 79),(R Z6286 u118 118),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),(R Z7331 u122 122),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z3317,Z5152⟩,⟨⟨(R Z888 u50 50),(R Z6738 u98 98),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z7673 u44 44),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,Z3668,(R Z5312 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5606 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1303,Z7057,Z1303,Z1303⟩,(R (R Z2396 u106 106) u112 112),Z4865⟩,⟨⟨Z406,Z6108,Z406,Z406⟩,⟨Z1481,(R (R Z7200 u82 82) u118 118),Z1481,Z1481⟩,(R u127 Z3166 127),(R Z5027 u76 76)⟩,⟨⟨(R u70 Z706 70),(R Z6454 u98 98),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7391 u44 44) u122 122),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z3456,(R (R Z5196 u84 84) u86 86)⟩,⟨⟨Z973,(R Z6760 u82 82),Z973,Z973⟩,⟨(R u42 Z2142 42),(R Z7729 u122 122),(R u42 Z2142 42),(R u42 Z2142 42)⟩,Z3765,(R (R Z5352 u86 86) u96 96)⟩⟩,⟨⟨⟨Z163,(R Z5716 u96 96),Z163,Z163⟩,⟨Z1366,Z7107,Z1366,Z1366⟩,(R u116 Z2690 116),(R (R (R Z4921 u76 76) u84 84) u86 86)⟩,⟨⟨(R u42 Z475 42),Z6154,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1505,(R Z7239 u82 82),Z1505,Z1505⟩,(R u63 Z3233 63),(R Z5075 u86 86)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z6550 u44 44) u98 98),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1897,(R (R Z7452 u98 98) u122 122),Z1897,Z1897⟩,Z3512,(R Z5232 u84 84)⟩,⟨⟨(R (R Z1075 u81 81) u117 117),(R Z6791 u118 118),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨Z2219,(R Z7839 u122 122),Z2219,Z2219⟩,Z3868,(R Z5380 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1397,(R Z7131 u98 98),Z1397,Z1397⟩,(R u127 Z2841 127),(R (R Z4950 u76 76) u86 86)⟩,⟨⟨(R u79 Z555 79),(R Z6212 u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1533,(R (R Z7271 u82 82) u122 122),Z1533,Z1533⟩,(R u127 Z3261 127),Z5110⟩,⟨⟨(R u15 Z761 15),(R Z6656 u44 44),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1938 40),Z7635,(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z3618,(R (R Z5266 u84 84) u96 96)⟩,⟨⟨Z1181,(R Z6839 u98 98),Z1181,Z1181⟩,Z2301,(R Z4752 u86 86),Z5429⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1290,(R Z7040 u82 82),Z1290,Z1290⟩,(R u48 Z2352 48),(R Z4815 u96 96)⟩,⟨⟨(R u79 Z334 79),Z5966,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z7179 u82 82),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R (R Z3096 u44 44) u52 52),(R (R Z5009 u76 76) u96 96)⟩,⟨⟨(R u79 Z660 79),(R Z6330 u44 44),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7339,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3326,Z5159⟩,⟨⟨Z924,(R Z6743 u44 44),Z924,Z924⟩,⟨(R u48 (R u40 Z2047 40) 48),(R (R Z7680 u44 44) u118 118),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,Z3719,(R Z5317 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5622,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,(R Z7066 u118 118),Z1307,Z1307⟩,(R u127 (R u79 Z2443 79) 127),Z4873⟩,⟨⟨(R u65 Z434 65),Z6120,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,(R (R Z7222 u44 44) u82 82),Z1492,Z1492⟩,Z3195,(R Z5050 u76 76)⟩,⟨⟨(R u70 Z711 70),(R Z6474 u44 44),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u40 Z1819 40),(R Z7424 u98 98),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z3465,(R (R Z5200 u84 84) u86 86)⟩,⟨⟨Z1023,(R Z6769 u98 98),Z1023,Z1023⟩,⟨(R u42 Z2146 42),(R (R Z7740 u98 98) u122 122),(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3811,(R Z5362 u86 86)⟩⟩,⟨⟨⟨Z167,(R Z5724 u96 96),Z167,Z167⟩,⟨Z1375,Z7112,Z1375,Z1375⟩,(R u49 Z2719 49),(R (R Z4927 u76 76) u84 84)⟩,⟨⟨(R Z506 u76 76),(R Z6170 u82 82),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1510,(R (R Z7246 u82 82) u118 118),Z1510,Z1510⟩,(R u127 Z3248 127),(R Z5079 u86 86)⟩,⟨⟨(R u79 Z746 79),(R (R Z6562 u98 98) u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7567,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3531,(R (R Z5236 u84 84) u96 96)⟩,⟨⟨Z1094,Z6818,Z1094,Z1094⟩,Z2235,Z3880,(R Z5387 u86 86)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z5786,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1402,(R (R Z7136 u98 98) u122 122),Z1402,Z1402⟩,(R u116 (R u88 Z2892 88) 116),(R (R Z4968 u76 76) u96 96)⟩,⟨⟨Z579,(R Z6220 u82 82),Z579,Z579⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R Z7285 u44 44) u82 82) u118 118),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u63 (R u48 Z3267 48) 63),Z5118⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z6684 u44 44) u118 118),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1977,(R Z7641 u118 118),Z1977,Z1977⟩,Z3633,(R Z5274 u84 84)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6844 u98 98),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,Z2326,Z4759,Z5509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5533 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1259,(R Z6855 u122 122),Z1259,Z1259⟩,Z2338,(R (R Z4773 u84 84) u96 96)⟩,⟨⟨(R u70 Z288 70),Z5795,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1407,(R Z7162 u122 122),Z1407,Z1407⟩,(R u42 Z2984 42),(R Z4978 u76 76)⟩,⟨⟨Z618,Z6246,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7295,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 (R u48 Z3272 48) 63),(R Z5138 u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6700 u122 122),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),(R Z7648 u98 98),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3644,(R Z5282 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5586,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1296,(R Z7045 u82 82),Z1296,Z1296⟩,(R u48 Z2362 48),(R Z4849 u96 96)⟩,⟨⟨(R u79 Z344 79),(R Z6012 u44 44),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1452,(R (R Z7187 u82 82) u122 122),Z1452,Z1452⟩,(R u116 Z3115 116),(R Z5016 u76 76)⟩,⟨⟨(R Z693 u6 6),(R Z6410 u98 98),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1791,(R Z7356 u98 98),Z1791,Z1791⟩,Z3359,Z5169⟩,⟨⟨Z940,(R Z6749 u82 82),Z940,Z940⟩,⟨(R u42 Z2084 42),(R Z7688 u98 98),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3758,(R Z5337 u86 86)⟩⟩,⟨⟨⟨Z139,Z5671,Z139,Z139⟩,⟨Z1326,Z7078,Z1326,Z1326⟩,(R u49 Z2515 49),(R (R Z4904 u76 76) u84 84)⟩,⟨⟨(R u65 Z447 65),Z6134,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1497,(R Z7230 u82 82),Z1497,Z1497⟩,Z3219,(R Z5064 u84 84)⟩,⟨⟨Z716,(R Z6514 u44 44),Z716,Z716⟩,⟨(R u116 Z1854 116),(R Z7433 u122 122),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3495,(R (R Z5207 u84 84) u86 86)⟩,⟨⟨Z1045,Z6781,Z1045,Z1045⟩,⟨Z2189,(R (R Z7759 u44 44) u98 98),Z2189,Z2189⟩,Z3854,(R (R Z5368 u86 86) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5752 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1389,(R Z7118 u98 98),Z1389,Z1389⟩,(R Z2775 u50 50),(R (R Z4936 u76 76) u84 84)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z6186 u82 82),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1515,(R (R (R Z7252 u44 44) u82 82) u98 98),Z1515,Z1515⟩,(R u127 Z3253 127),(R Z5086 u86 86)⟩,⟨⟨(R u79 Z751 79),Z6588,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1924,(R (R Z7596 u98 98) u122 122),Z1924,Z1924⟩,Z3572,(R Z5245 u84 84)⟩,⟨⟨(R Z1153 u24 24),(R Z6828 u122 122),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2276,(R (R Z4734 u76 76) u84 84),(R Z5409 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5543,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1273,(R Z6873 u122 122),Z1273,Z1273⟩,Z2344,(R Z4782 u84 84)⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z5814,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1411,(R Z7168 u118 118),Z1411,Z1411⟩,(R u63 Z3037 63),(R Z4983 u76 76)⟩,⟨⟨(R u79 Z646 79),(R Z6276 u44 44),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7299,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3292 127),(R Z5147 u96 96)⟩,⟨⟨Z875,Z6733,Z875,Z875⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z7658 u118 118),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,Z3661,(R Z5291 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5599 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1300,(R (R Z7051 u82 82) u118 118),Z1300,Z1300⟩,Z2382,Z4859⟩,⟨⟨(R u70 Z390 70),(R Z6102 u82 82),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1478,(R Z7193 u82 82),Z1478,Z1478⟩,(R u63 Z3127 63),(R Z5021 u76 76)⟩,⟨⟨(R Z697 u6 6),(R Z6446 u122 122),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1809,(R Z7368 u118 118),Z1809,Z1809⟩,Z3451,(R (R Z5193 u84 84) u86 86)⟩,⟨⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R Z6755 u82 82),(R (R (R Z966 u81 81) u84 84) u115 115),(R (R (R Z966 u81 81) u84 84) u115 115)⟩,⟨(R (R (R Z2134 u97 97) u106 106) u121 121),(R Z7710 u118 118),(R (R (R Z2134 u97 97) u106 106) u121 121),(R (R (R Z2134 u97 97) u106 106) u121 121)⟩,Z3762,(R (R Z5341 u86 86) u96 96)⟩⟩,⟨⟨⟨Z160,(R Z5712 u96 96),Z160,Z160⟩,⟨(R (R Z1340 u82 82) u122 122),(R Z7097 u98 98),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,(R u116 (R u114 Z2684 114) 116),(R Z4916 u76 76)⟩,⟨⟨Z459,Z6146,Z459,Z459⟩,⟨Z1502,(R (R Z7236 u82 82) u118 118),Z1502,Z1502⟩,(R Z3227 u118 118),(R Z5072 u84 84)⟩,⟨⟨(R u15 Z727 15),(R Z6536 u98 98),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1892,(R Z7444 u98 98),Z1892,Z1892⟩,Z3506,(R (R Z5224 u84 84) u96 96)⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),Z6785,(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R (R Z7768 u98 98) u118 118) u122 122),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3863,(R Z5373 u86 86)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5759,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1394,Z7124,Z1394,Z1394⟩,(R u63 Z2815 63),(R (R Z4943 u76 76) u86 86)⟩,⟨⟨(R u15 Z531 15),(R (R Z6194 u82 82) u98 98),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1519,(R (R Z7263 u82 82) u118 118),Z1519,Z1519⟩,(R u127 Z3257 127),(R Z5104 u96 96)⟩,⟨⟨(R u79 Z755 79),Z6616,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1930,(R (R Z7632 u118 118) u122 122),Z1930,Z1930⟩,Z3615,(R (R Z5260 u84 84) u96 96)⟩,⟨⟨(R u88 Z1161 88),Z6835,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R (R Z2293 u76 76) u112 112),(R Z4742 u76 76),(R Z5417 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5554,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z6880 u122 122),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,(R u48 (R u42 Z2349 42) 48),(R Z4791 u86 86)⟩,⟨⟨(R u15 Z320 15),Z5868,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1424,(R Z7176 u82 82),Z1424,Z1424⟩,(R (R Z3068 u115 115) u121 121),(R (R Z5002 u76 76) u96 96)⟩,⟨⟨(R u79 Z657 79),(R Z6290 u122 122),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),Z7332,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z3318,Z5154⟩,⟨⟨(R Z889 u50 50),Z6739,(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z7674,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,Z3690,(R Z5314 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5608,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,(R Z7058 u98 98),Z1304,Z1304⟩,(R (R Z2397 u106 106) u112 112),Z4867⟩,⟨⟨(R u1 Z414 1),Z6110,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1482,(R Z7215 u82 82),Z1482,Z1482⟩,(R (R Z3175 u117 117) u121 121),(R Z5028 u76 76)⟩,⟨⟨Z707,(R Z6456 u98 98),Z707,Z707⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7397 u118 118) u122 122),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z3458,(R (R (R Z5197 u84 84) u86 86) u96 96)⟩,⟨⟨Z978,(R (R Z6762 u82 82) u118 118),Z978,Z978⟩,⟨(R u42 Z2143 42),(R (R Z7732 u118 118) u122 122),(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3773,(R Z5353 u86 86)⟩⟩,⟨⟨⟨Z164,(R Z5717 u96 96),Z164,Z164⟩,⟨Z1369,(R Z7108 u98 98),Z1369,Z1369⟩,(R u116 (R (R Z2698 u84 84) u115 115) 116),(R (R Z4923 u76 76) u84 84)⟩,⟨⟨Z480,Z6156,Z480,Z480⟩,⟨Z1506,(R Z7240 u82 82),Z1506,Z1506⟩,(R u63 Z3237 63),(R Z5076 u86 86)⟩,⟨⟨(R u79 Z742 79),(R (R Z6552 u44 44) u98 98),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1899,(R Z7459 u118 118),Z1899,Z1899⟩,Z3517,(R Z5233 u84 84)⟩,⟨⟨Z1081,(R Z6792 u122 122),Z1081,Z1081⟩,⟨Z2223,(R (R Z7845 u44 44) u122 122),Z2223,Z2223⟩,Z3874,(R Z5381 u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5766,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1399,(R (R Z7132 u44 44) u98 98),Z1399,Z1399⟩,(R u127 Z2852 127),(R (R Z4951 u76 76) u86 86)⟩,⟨⟨(R u79 Z556 79),(R (R Z6214 u44 44) u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1536,(R Z7279 u82 82),Z1536,Z1536⟩,(R u127 Z3263 127),Z5112⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z6672 u122 122),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1941,Z7637,Z1941,Z1941⟩,Z3619,(R (R Z5267 u84 84) u96 96)⟩,⟨⟨(R u88 Z1218 88),(R Z6840 u98 98),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R Z2316 u47 47),Z4756,Z5453⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1292,(R Z7041 u82 82),Z1292,Z1292⟩,Z2358,Z4816⟩,⟨⟨(R u79 Z335 79),Z5970,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z7180 u82 82),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R (R Z3097 u44 44) u52 52),(R (R Z5010 u76 76) u96 96)⟩,⟨⟨Z669,(R Z6332 u44 44),Z669,Z669⟩,⟨(R Z1735 u50 50),(R Z7341 u118 118),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z3328,Z5160⟩,⟨⟨Z926,Z6744,Z926,Z926⟩,⟨(R u48 (R u40 Z2048 40) 48),(R (R Z7681 u44 44) u122 122),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,Z3722,(R Z5327 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5653 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1308,(R Z7067 u122 122),Z1308,Z1308⟩,(R u127 (R u79 Z2446 79) 127),Z4875⟩,⟨⟨(R u65 Z437 65),Z6124,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1493,(R (R Z7226 u82 82) u122 122),Z1493,Z1493⟩,Z3196,(R Z5054 u76 76)⟩,⟨⟨(R u70 Z712 70),(R Z6476 u44 44),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1822,Z7425,Z1822,Z1822⟩,Z3488,(R (R Z5202 u84 84) u86 86)⟩,⟨⟨Z1025,(R Z6774 u44 44),Z1025,Z1025⟩,⟨(R u42 Z2153 42),(R (R Z7746 u98 98) u118 118),(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3813,(R (R Z5363 u86 86) u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5729 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1376,(R Z7113 u44 44),Z1376,Z1376⟩,Z2768,(R (R Z4928 u76 76) u84 84)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6173 u82 82),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1511,(R (R Z7247 u82 82) u122 122),Z1511,Z1511⟩,(R u127 Z3249 127),(R Z5080 u86 86)⟩,⟨⟨(R u79 Z747 79),(R (R Z6564 u98 98) u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u97 97),(R Z7573 u44 44),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3536,(R Z5237 u84 84)⟩,⟨⟨(R (R Z1097 u6 6) u24 24),(R Z6819 u98 98),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,Z2236,Z3881,(R Z5389 u86 86)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z5787,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1403,(R Z7144 u122 122),Z1403,Z1403⟩,(R u116 (R u88 Z2903 88) 116),(R Z4969 u76 76)⟩,⟨⟨(R Z588 u44 44),(R (R Z6230 u82 82) u122 122),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z7286 u44 44) u82 82) u122 122),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,(R u63 Z3268 63),(R Z5127 u96 96)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z6686 u44 44) u122 122),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1978 40),(R Z7642 u122 122),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3635,(R Z5275 u84 84)⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z6846 u98 98) u118 118),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,Z2327,Z4767,(R Z5510 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5539 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1260,(R Z6861 u118 118),Z1260,Z1260⟩,Z2339,(R Z4774 u84 84)⟩,⟨⟨(R u70 Z291 70),Z5804,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1408,(R Z7163 u44 44),Z1408,Z1408⟩,Z3018,(R (R Z4980 u76 76) u96 96)⟩,⟨⟨(R u15 Z621 15),(R Z6254 u98 98),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7296,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3273 63),(R Z5139 u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6712 u118 118) u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),(R (R Z7650 u98 98) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3645,(R Z5283 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5587 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1297,(R Z7047 u82 82),Z1297,Z1297⟩,(R u48 Z2363 48),(R Z4851 u96 96)⟩,⟨⟨(R u79 Z346 79),Z6016,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1455,(R Z7190 u82 82),Z1455,Z1455⟩,(R u116 Z3117 116),(R Z5018 u76 76)⟩,⟨⟨Z694,(R Z6430 u44 44),Z694,Z694⟩,⟨Z1796,(R (R Z7357 u44 44) u98 98),Z1796,Z1796⟩,Z3417,Z5185⟩,⟨⟨Z941,(R Z6752 u82 82),Z941,Z941⟩,⟨(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R Z7692 u44 44) u98 98),(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R (R Z2130 u97 97) u106 106) u121 121)⟩,Z3759,(R Z5338 u86 86)⟩⟩,⟨⟨⟨Z141,Z5679,Z141,Z141⟩,⟨(R (R Z1336 u82 82) u122 122),(R Z7081 u122 122),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,(R u49 Z2518 49),(R (R Z4905 u76 76) u86 86)⟩,⟨⟨(R u65 Z449 65),Z6136,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,(R Z7232 u82 82),Z1499,Z1499⟩,(R (R Z3224 u118 118) u122 122),(R Z5065 u84 84)⟩,⟨⟨(R u70 Z717 70),Z6520,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u116 Z1864 116),(R Z7434 u98 98),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3496,(R Z5212 u84 84)⟩,⟨⟨Z1046,Z6782,Z1046,Z1046⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R (R Z7761 u44 44) u98 98) u118 118),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3858,(R (R Z5370 u86 86) u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5753,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1390,Z7119,Z1390,Z1390⟩,(R Z2776 u50 50),(R (R Z4938 u76 76) u86 86)⟩,⟨⟨Z512,(R Z6188 u82 82),Z512,Z512⟩,⟨Z1516,(R (R Z7253 u82 82) u98 98),Z1516,Z1516⟩,(R u127 Z3254 127),(R Z5087 u86 86)⟩,⟨⟨(R u79 Z752 79),(R Z6600 u122 122),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1925 40),(R Z7611 u122 122),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3589,(R Z5248 u84 84)⟩,⟨⟨(R Z1154 u24 24),(R Z6829 u98 98),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z4735 u76 76) u86 86),(R Z5411 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1283 u81 81) u121 121),(R Z6874 u44 44),(R (R Z1283 u81 81) u121 121),(R (R Z1283 u81 81) u121 121)⟩,Z2345,(R Z4785 u86 86)⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z5831,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1412,(R Z7169 u122 122),Z1412,Z1412⟩,(R u127 Z3050 127),(R Z4988 u76 76)⟩,⟨⟨(R u79 Z647 79),Z6278,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1628 u24 24),(R Z7302 u44 44),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u127 Z3295 127),Z5148⟩,⟨⟨(R Z886 u50 50),Z6736,(R Z886 u50 50),(R Z886 u50 50)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z7662 u44 44),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,Z3663,(R Z5310 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5600 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1301,(R (R Z7052 u82 82) u122 122),Z1301,Z1301⟩,Z2384,Z4860⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z6104 u82 82),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1479,(R Z7194 u82 82),Z1479,Z1479⟩,(R u127 Z3153 127),(R Z5024 u76 76)⟩,⟨⟨(R u70 Z702 70),(R Z6448 u122 122),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7387 u122 122),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z3452,(R (R Z5194 u84 84) u86 86)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u115 115),(R Z6756 u82 82),(R (R (R Z967 u81 81) u84 84) u115 115),(R (R (R Z967 u81 81) u84 84) u115 115)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7725 u44 44) u118 118),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3763,(R Z5349 u86 86)⟩⟩,⟨⟨⟨Z161,(R Z5714 u96 96),Z161,Z161⟩,⟨Z1341,(R Z7102 u44 44),Z1341,Z1341⟩,(R u116 (R u114 Z2685 114) 116),(R Z4919 u76 76)⟩,⟨⟨Z471,(R Z6150 u44 44),Z471,Z471⟩,⟨Z1503,(R (R Z7237 u82 82) u122 122),Z1503,Z1503⟩,(R (R Z3228 u118 118) u122 122),(R Z5073 u86 86)⟩,⟨⟨(R u15 Z728 15),(R Z6540 u98 98),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1894,(R (R Z7448 u44 44) u98 98),Z1894,Z1894⟩,Z3508,(R Z5225 u84 84)⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),Z6787,(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨Z2217,(R Z7833 u44 44),Z2217,Z2217⟩,Z3864,(R Z5374 u86 86)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5760,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1395,(R Z7126 u118 118),Z1395,Z1395⟩,(R u63 Z2826 63),(R (R Z4944 u76 76) u86 86)⟩,⟨⟨(R u79 Z550 79),(R (R Z6196 u82 82) u98 98),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1520,(R (R Z7264 u82 82) u122 122),Z1520,Z1520⟩,(R u127 Z3259 127),Z5106⟩,⟨⟨(R u79 Z757 79),(R Z6628 u122 122),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1935 40),(R Z7633 u98 98),(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3616,(R (R Z5263 u84 84) u96 96)⟩,⟨⟨(R u88 Z1162 88),(R Z6837 u118 118),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z4749 u76 76),Z5418⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5557,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1288,(R (R Z6883 u118 118) u122 122),Z1288,Z1288⟩,(R u48 Z2350 48),(R Z4796 u86 86)⟩,⟨⟨(R u79 Z328 79),Z5958,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z7177 u82 82),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,(R Z3094 u44 44),(R (R Z5003 u76 76) u96 96)⟩,⟨⟨(R u79 Z658 79),(R Z6292 u122 122),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7333 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3320,Z5156⟩,⟨⟨Z917,Z6740,Z917,Z917⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z7677 u122 122),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,Z3691,(R Z5315 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5611,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1305,Z7062,Z1305,Z1305⟩,(R Z2398 u112 112),Z4868⟩,⟨⟨(R u1 Z420 1),Z6112,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1483,(R Z7216 u82 82),Z1483,Z1483⟩,Z3177,(R Z5033 u76 76)⟩,⟨⟨(R u70 Z708 70),Z6470,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7422 u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z3460,(R (R Z5198 u84 84) u86 86)⟩,⟨⟨Z984,(R (R Z6763 u82 82) u122 122),Z984,Z984⟩,⟨(R u42 Z2144 42),(R (R Z7736 u44 44) u98 98),(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3774,(R Z5354 u86 86)⟩⟩,⟨⟨⟨Z165,(R Z5722 u96 96),Z165,Z165⟩,⟨Z1370,Z7109,Z1370,Z1370⟩,(R u49 Z2706 49),(R (R Z4924 u76 76) u84 84)⟩,⟨⟨Z491,(R Z6166 u122 122),Z491,Z491⟩,⟨Z1508,(R (R Z7243 u44 44) u82 82),Z1508,Z1508⟩,(R u63 Z3238 63),(R (R Z5077 u86 86) u96 96)⟩,⟨⟨(R u79 Z743 79),(R Z6554 u98 98),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1901,(R Z7466 u118 118),Z1901,Z1901⟩,Z3527,(R Z5234 u84 84)⟩,⟨⟨Z1083,(R Z6808 u98 98),Z1083,Z1083⟩,⟨Z2224,(R (R (R Z7848 u44 44) u118 118) u122 122),Z2224,Z2224⟩,Z3875,(R Z5382 u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5767,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1400,(R Z7133 u98 98),Z1400,Z1400⟩,Z2859,(R Z4957 u76 76)⟩,⟨⟨(R u79 Z557 79),(R (R Z6216 u44 44) u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1545,(R (R Z7282 u82 82) u122 122),Z1545,Z1545⟩,(R u63 Z3265 63),Z5113⟩,⟨⟨(R u15 Z763 15),(R Z6674 u44 44),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u70 Z1959 70),(R Z7638 u44 44),(R u70 Z1959 70),(R u70 Z1959 70)⟩,Z3620,(R Z5268 u84 84)⟩,⟨⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z6842 u98 98),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,(R Z2318 u47 47),(R Z4757 u96 96),(R Z5454 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1293,(R Z7042 u82 82),Z1293,Z1293⟩,(R u48 (R u42 Z2359 42) 48),Z4824⟩,⟨⟨(R u79 Z340 79),(R Z5992 u98 98),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z7183 u44 44) u82 82),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u116 Z3105 116),(R (R Z5011 u76 76) u96 96)⟩,⟨⟨Z671,Z6336,Z671,Z671⟩,⟨Z1765,(R Z7342 u122 122),Z1765,Z1765⟩,Z3351,Z5162⟩,⟨⟨Z934,(R Z6746 u118 118),Z934,Z934⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z7683 u118 118),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,Z3733,(R Z5328 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5654 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1315,Z7070,Z1315,Z1315⟩,(R u127 (R u79 Z2447 79) 127),Z4878⟩,⟨⟨(R u65 Z440 65),Z6126,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1494,(R Z7227 u82 82),Z1494,Z1494⟩,Z3197,(R (R Z5057 u84 84) u86 86)⟩,⟨⟨Z713,(R Z6492 u122 122),Z713,Z713⟩,⟨(R u40 Z1825 40),(R Z7429 u44 44),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z3489,(R (R Z5203 u84 84) u86 86)⟩,⟨⟨Z1026,Z6775,Z1026,Z1026⟩,⟨(R u42 Z2154 42),(R (R Z7754 u44 44) u98 98),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3823,(R (R Z5364 u86 86) u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5730 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1377,Z7114,Z1377,Z1377⟩,Z2769,(R (R Z4929 u76 76) u84 84)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z6174 u82 82),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1512,(R (R Z7248 u82 82) u98 98),Z1512,Z1512⟩,(R u127 Z3250 127),(R Z5082 u86 86)⟩,⟨⟨(R u79 Z748 79),(R (R Z6566 u98 98) u122 122),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7577 u122 122),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3553,(R Z5238 u84 84)⟩,⟨⟨(R (R Z1100 u6 6) u24 24),(R Z6824 u44 44),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,Z2238,(R Z4127 u86 86),(R Z5394 u86 86)⟩⟩,⟨⟨⟨(R u70 Z282 70),Z5790,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1404,(R Z7151 u122 122),Z1404,Z1404⟩,(R u49 Z2921 49),(R Z4970 u76 76)⟩,⟨⟨(R Z589 u44 44),(R (R Z6232 u82 82) u122 122),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1553,(R (R Z7288 u82 82) u118 118),Z1553,Z1553⟩,(R u63 Z3269 63),Z5128⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z6688 u44 44) u122 122),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z1984 40),(R Z7644 u98 98),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3639,(R Z5276 u84 84)⟩,⟨⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z6847 u98 98) u122 122),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,Z2328,(R (R Z4768 u84 84) u86 86),(R Z5521 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18136 ok18136)
