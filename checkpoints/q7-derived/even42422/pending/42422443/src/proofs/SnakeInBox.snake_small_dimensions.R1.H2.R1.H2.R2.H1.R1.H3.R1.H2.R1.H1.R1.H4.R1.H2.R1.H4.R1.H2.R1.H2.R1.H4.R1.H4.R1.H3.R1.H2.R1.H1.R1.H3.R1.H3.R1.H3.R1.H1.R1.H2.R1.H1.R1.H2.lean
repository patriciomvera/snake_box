import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36426 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3227941) (lf 8707908128071660404772) (lf 90119)) (node (lf 8117414157133615939724) (lf 1080943082923098128) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 131949449314400) (lf 1564855) (lf 1564855)) (node (lf 131957033582820) (lf 8707493781512778776584) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5033517067) (lf 3514795) (lf 891813885987192880) (lf 5033517067)) (node (lf 127005875364007) (lf 837755299040804892) (lf 127005875364007) (lf 127005875364007)) (node (lf 100948774286038799349235726) (lf 1004413776973873164) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419347177) (lf 7305757404690416893960) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 936836693155233928) (lf 963859940656201752) (lf 8560199078488010473528) (lf 936836693155233928)) (node (lf 62126769446959) (lf 138546787385384) (lf 62126769446959) (lf 62126769446959)) (node (lf 134705007206611) (lf 990896932522786854) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615675) (lf 9002812825677532119052) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345598984) (lf 1135014320695902262) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 135801968418983) (lf 9297996778346138517550) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297895580) (lf 1004423676470984774) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105583) (lf 8117414150532183326740) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597587) (lf 3162419) (lf 7305739406784581795878) (lf 1597587)) (node (lf 1826977) (lf 10201071640) (lf 1826977) (lf 1826977)) (node (lf 6912925767) (lf 1004379691844468744) (lf 6912925767) (lf 6912925767)) (node (lf 16040943787) (lf 7674584199774221926408) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206980094371930122) (lf 3506545) (lf 1044943972181000240) (lf 1206980094371930122)) (node (lf 57727112241161) (lf 11677319208) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 860277698713649172) (lf 1712209) (lf 1712209)) (node (lf 8255332403) (lf 9002920909869565952008) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 107212853674012) (lf 8560280145480326545468) (lf 14161240211)) (node (lf 11289920815357025861650) (lf 14228570166) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16577650887) (lf 1098983323848310826) (lf 16577650887) (lf 16577650887)) (node (lf 68727732019261) (lf 8560199054298754662412) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6789122479188201341064) (lf 14228676704) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023577) (lf 100063611715638) (lf 66524816023577) (lf 66524816023577)) (node (lf 1594336947366314018) (lf 1062960569982378058) (lf 1594336947366314018) (lf 1594336947366314018)) (node (lf 8658067521) (lf 9003001981259928535060) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9002947947960004640806) (lf 9597689991)) (node (lf 2214797329) (lf 116558433615896) (lf 2214797329) (lf 2214797329)) (node (lf 860169) (lf 891817738707189768) (lf 860169) (lf 860169)) (node (lf 138554371817700) (lf 7453250292487068925960) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301985295) (lf 3244411) (lf 1062964968028782640) (lf 5301985295)) (node (lf 10994736881380318601250) (lf 95663954444328) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7584096337) (lf 1044916484390510612) (lf 7584096337) (lf 7584096337)) (node (lf 204517485248629) (lf 6936642381429482881036) (lf 204517485248629) (lf 204517485248629))) (node (node (lf 117108525703317) (lf 12215148598) (lf 8117504252211544850506) (lf 117108525703317)) (node (lf 12013838485) (lf 14630469696) (lf 12013838485) (lf 12013838485)) (node (lf 121510733439179) (lf 860290894866645042) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 747678905225494548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111123) (lf 684626312492679184) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 131955623329856) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906709733) (lf 1062964973599031378) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 846766893926055972) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2751668233) (lf 3277139) (lf 8560181056392919564330) (lf 2751668233)) (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 893003) (lf 860268902083624972) (lf 893003) (lf 893003)) (node (lf 8855513644349823500462) (lf 6936777487219280986120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82208726765350394861289480) (lf 89619861864464) (lf 9002956961756329164850) (lf 82208726765350394861289480)) (node (lf 91276186993368266130636814) (lf 6442975272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1522279352254488594) (lf 1004417077119418404) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16577880279) (lf 6936723446222775697420) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893319) (lf 1597536) (lf 9003074085033454960744) (lf 10268893319)) (node (lf 1098979476094877844) (lf 138552827412566) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8389369947) (lf 990896933730746424) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 990873288056373268) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230805) (lf 14228258832) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 117661972037718) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 1099005867393450088) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 8707691955289546227748) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 6936741474914936373286) (lf 1106053)) (node (lf 270351) (lf 6862891440528599253016) (lf 270351) (lf 270351)) (node (lf 96716463925156082222497824) (lf 105014367084580) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16108036324) (lf 6936642379230459625480) (lf 16108036324) (lf 16108036324))) (node (node (lf 11476770955) (lf 3260771) (lf 990893079265738800) (lf 11476770955)) (node (lf 1035923583015338118) (lf 1080949679992602652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405666967755) (lf 990896930777956364) (lf 131405666967755) (lf 131405666967755)) (node (lf 9445818464107210014928) (lf 8117414143935113560072) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1812111379) (lf 89620399194136) (lf 8707800052675719594040) (lf 1812111379)) (node (lf 62125695639569) (lf 11677466670) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832803989) (lf 1098983323579875366) (lf 14832803989) (lf 14832803989)) (node (lf 16980599019) (lf 8117396131735627300876) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094462601) (lf 10939531328) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 927837187193028654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 1062958370959122502) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 7674737328758622568468) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 7305757421183091310630) (lf 11074084997)) (node (lf 1826971) (lf 119856968712216) (lf 1826971) (lf 1826971)) (node (lf 127007486173319) (lf 1004392885984198664) (lf 127007486173319) (lf 127007486173319)) (node (lf 9224444023324234301610) (lf 9002749773083725561864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 702640716170477700) (lf 3277173) (lf 945866977925742640) (lf 702640716170477700)) (node (lf 31338833158153) (lf 13825065000) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510223439) (lf 860285395295158292) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 8560235080896750436360) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243008891927830546) (lf 1335336) (lf 7674755370644922777670) (lf 1243008891927830546)) (node (lf 12550824083) (lf 12214796342) (lf 12550824083) (lf 12550824083)) (node (lf 14430150809) (lf 103360468844592) (lf 14430150809) (lf 14430150809)) (node (lf 68727329366109) (lf 8560226075896518934540) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 119857706958938) (lf 3959660571) (lf 3959660571)) (node (lf 12416639129) (lf 116560447340598) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 945870283775557712) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 747687701318516772) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 846770192460939306) (lf 11208351879)) (node (lf 6509830161) (lf 927825092565123096) (lf 6509830161) (lf 6509830161)) (node (lf 7181295691) (lf 945860934235734024) (lf 7181295691) (lf 7181295691)) (node (lf 7584210991) (lf 9002776794681489833992) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 3383707) (lf 1099005860212703280) (lf 13892722831)) (node (lf 129205167055019) (lf 100059853537320) (lf 129205167055019) (lf 129205167055019)) (node (lf 16107839694) (lf 1062972117538930708) (lf 16107839694) (lf 16107839694)) (node (lf 139104664461525) (lf 8559955859918876213260) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537312389) (lf 524323) (lf 8560235117180634153034) (lf 10537312389)) (node (lf 12685090965) (lf 16912449600) (lf 12685090965) (lf 12685090965)) (node (lf 138003407855819) (lf 945860937054306354) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 6936741465019331723284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 79169132494864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 1135026961187029056) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676901) (lf 1044956066809110620) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 990882084149395492) (lf 3293453) (lf 3293453)))) (node (node (node (lf 684626317392527492) (lf 3424599) (lf 8707908131370195288106) (lf 684626317392527492)) (node (lf 160531382312994) (lf 113260167282716) (lf 160531382312994) (lf 160531382312994)) (node (lf 761937) (lf 1004393985764278284) (lf 761937) (lf 761937)) (node (lf 70926084186161) (lf 7748434226463977652232) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 82209907429036952849072136) (lf 107212048367632) (lf 9003056040948131495986) (lf 82209907429036952849072136)) (node (lf 131403384971431) (lf 116562057609256) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211795902611) (lf 1062954526426628132) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577650871) (lf 9002758782482003574796) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 1335416) (lf 14429642899) (lf 14429642899)) (node (lf 31339772796967) (lf 16107044960) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 891816086688284732) (lf 6510321693) (lf 6510321693)) (node (lf 1056891) (lf 7305712375291212873748) (lf 1056891) (lf 1056891))) (node (node (lf 88521223348365) (lf 9664659472) (lf 88521223348365) (lf 88521223348365)) (node (lf 1423205656265465884) (lf 1135026967092887642) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16577781927) (lf 5460866824533992112136) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 8560136017098110894116) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3506473) (lf 846767993437683750) (lf 1597573)) (node (lf 188431) (lf 10200875032) (lf 188431) (lf 188431)) (node (lf 96718788228421268019740704) (lf 105015306608690) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8255266891) (lf 8559955857719852957704) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476885643) (lf 3391851) (lf 909830483788398640) (lf 11476885643)) (node (lf 31338833174565) (lf 116558702313500) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717255) (lf 1044912086343999500) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731804368) (lf 7674737322161552801800) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570453523) (lf 13087506460) (lf 9003056044246666379320) (lf 5570453523)) (node (lf 11216124826914795094032) (lf 119858445107246) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 860290894329774122) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 7674692288364302270476) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805780629) (lf 138549404860480) (lf 10805780629) (lf 10805780629)) (node (lf 35737953558569) (lf 1080959576134516782) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 1004417079669555274) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 9002902902068126203924) (lf 2023615) (lf 2023615)))) (node (node (node (lf 738671712145571973) (lf 3211577) (lf 8707755006783841157158) (lf 738671712145571973)) (node (lf 1564815) (lf 138548666662936) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 765686709819359240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389533805) (lf 7674593206973476683784) (lf 8389533805) (lf 8389533805))) (node (node (lf 85771571798148) (lf 3375481) (lf 1098989367538040880) (lf 85771571798148)) (node (lf 57728186064937) (lf 786472) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412305) (lf 891817739512496148) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 8707854069482969071624) (lf 16846315731) (lf 16846315731))) (node (node (lf 151734483877909) (lf 10939269160) (lf 8560226107782356140102) (lf 151734483877909)) (node (lf 8929061901273685835922) (lf 14228602938) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14363033752) (lf 114362027737136) (lf 14363033752) (lf 14363033752)) (node (lf 114852675792889672658419804) (lf 8560280119092047478796) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107127819) (lf 1135026965952036954) (lf 6107127819) (lf 6107127819)) (node (lf 33539064487963) (lf 102261024358458) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892547) (lf 1062963874087403600) (lf 1892547) (lf 1892547)) (node (lf 17249042672) (lf 7674593222366639472676) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 990885382684278826) (lf 13356032135)) (node (lf 10805780625) (lf 783712100156768284) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 1044909887320743944) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 891787497708060680) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3539327) (lf 9002857882564526833714) (lf 13892706439)) (node (lf 1053944578863022218) (lf 100063611633704) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131955422773392) (lf 105014366699556) (lf 131955422773392) (lf 131955422773392)) (node (lf 1135041812513980628) (lf 738667307924226060) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237015) (lf 13826023502) (lf 9003056054142271029322) (lf 1237015)) (node (lf 16443187349) (lf 13825409102) (lf 16443187349) (lf 16443187349)) (node (lf 8191345281055680184474) (lf 1062954527366152242) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653501) (lf 8560054943508725055508) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537050976269) (lf 79171279978512) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 131949449314368) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449944167) (lf 1062972122370768988) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 7674647265562168016932) (lf 3178773) (lf 3178773)))) (node (node (node (lf 83572548509830) (lf 3490139) (lf 891810587452260400) (lf 83572548509830)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 761869) (lf 860285394758287372) (lf 761869) (lf 761869)) (node (lf 111225898279995991999184976) (lf 9002812823478508863496) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114908697059465) (lf 13087473688) (lf 8707709980683172020280) (lf 114908697059465)) (node (lf 1071961176664260774) (lf 131955623329832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056162730178) (lf 860285396503117862) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259515496) (lf 891789696731316236) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7896026202252887867526) (lf 100066497396790) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 138554572243056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733455517) (lf 990896933999181884) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007735) (lf 9002812830075578630164) (lf 1007735) (lf 1007735))) (node (node (lf 121508719763613) (lf 954863186224791568) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980091037) (lf 131955623395440) (lf 16980091037) (lf 16980091037)) (node (lf 62129454243881) (lf 6789032397843495747592) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359007) (lf 7674755351953225105444) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 1062940778772693030) (lf 1204363)) (node (lf 1319067) (lf 83570937102360) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 127556167467103) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 738665108900970504) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559947) (lf 3285391) (lf 1044938474622779440) (lf 15944059559947)) (node (lf 26940786663433) (lf 1134992876326617116) (lf 26940786663433) (lf 26940786663433)) (node (lf 8191291231262545068174) (lf 1062972117002059788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679251) (lf 7674755336560062316552) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 963877533110681628) (lf 7674755365147364638780) (lf 14161191059)) (node (lf 63225878470707) (lf 138550143057966) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248573974) (lf 990896932791222314) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 8707754992490189996044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715631349897) (lf 1080977171206242382) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279136297) (lf 837769594302578742) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095471648) (lf 1044946171204288575) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 9002920916466635718676) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3178813) (lf 8707773021182350671910) (lf 4764803079)) (node (lf 2214830105) (lf 819738699360550936) (lf 2214830105) (lf 2214830105)) (node (lf 581641) (lf 860285394489851912) (lf 581641) (lf 581641)) (node (lf 1135039063399416036) (lf 765686706665242632) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154239499) (lf 3506553) (lf 1062963868517138480) (lf 3154239499)) (node (lf 1400875) (lf 819750793317302312) (lf 1400875) (lf 1400875)) (node (lf 663569) (lf 1004417076045676564) (lf 663569) (lf 663569)) (node (lf 2007157) (lf 9003074032256896827400) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 138549404860456) (lf 9003002008747719229510) (lf 10537312403)) (node (lf 16443187379) (lf 12483231802) (lf 16443187379) (lf 16443187379)) (node (lf 51133398278219) (lf 127550328922160) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 9003074034455920082956) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537361547) (lf 138551552344160) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 981886979791339578) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 990907373118521426) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 765702099828031524) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1677795335) (lf 3440975) (lf 9002812842170206535722) (lf 1677795335)) (node (lf 352291) (lf 85768349745180) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 1062972116733624328) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 990866690986606600) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175837705) (lf 878285499884830736) (lf 9002920932959310135346) (lf 26939175837705)) (node (lf 26941189316623) (lf 1080966172666970152) (lf 26941189316623) (lf 26941189316623)) (node (lf 50033618214931) (lf 891817740586237988) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 7674584201973245181964) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 14362894422) (lf 8707908152260916215888) (lf 5838675991)) (node (lf 16443023509) (lf 16107864176) (lf 16443023509) (lf 16443023509)) (node (lf 1810525) (lf 1004411580903374904) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 846758097833033748) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127537679366701088780) (lf 95667175669776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 963883576398102606) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 1062977062656868447) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 7305739405685070168100) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033271307) (lf 3408225) (lf 1044932977064558640) (lf 5033271307)) (node (lf 88859811120685952419553314) (lf 8855220867485170778140) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028331806791) (lf 891817738975625228) (lf 61028331806791) (lf 61028331806791)) (node (lf 111225898279994892218925104) (lf 8117396129536604045320) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114909770817673) (lf 878304192119652376) (lf 8707755016679445807160) (lf 114909770817673)) (node (lf 35737416622121) (lf 119853210615848) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206034056095482002) (lf 909832139229970470) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 1044912086343614476) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 31338296188949) (lf 981891933365026870) (lf 31338296188949) (lf 31338296188949)) (node (lf 135802102669491) (lf 819750796135940142) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510666338460) (lf 1004413780866187334) (lf 121510666338460) (lf 121510666338460)) (node (lf 974943) (lf 7305757411287486660628) (lf 974943) (lf 974943))) (node (node (lf 121508719730829) (lf 116557897007120) (lf 121508719730829) (lf 121508719730829)) (node (lf 516155) (lf 1080983764853325914) (lf 516155) (lf 516155)) (node (lf 7584161833) (lf 7674476113383164837896) (lf 7584161833) (lf 7584161833)) (node (lf 3490079) (lf 8560226089090658467876) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 9003056033251550101540) (lf 155655)) (node (lf 8117414155484147122316) (lf 79172891050000) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 105012488036360) (lf 1564847) (lf 1564847)) (node (lf 131957033582820) (lf 9002641686692668473352) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 80396297311661228071944203) (lf 3539297) (lf 909828284765110320) (lf 80396297311661228071944203)) (node (lf 127005875298439) (lf 837755300651417628) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644900102929465358) (lf 936853735249412108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856721) (lf 7453331357280361742344) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 936836693155217544) (lf 963877532842246168) (lf 8707773031077955321912) (lf 936836693155217544)) (node (lf 62125695688721) (lf 131949449314344) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510330785941) (lf 1044940128051331110) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255135803) (lf 7305739392490930634764) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345582600) (lf 107214866939962) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 135801968320663) (lf 116559910010926) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1044943978019749958) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 8560136008302017871892) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 7674674288259443916838) (lf 7158066364012550996100)) (node (lf 1269911) (lf 113259898847256) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 860268901815189512) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 8117306057544056471560) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 3539313) (lf 1062958370958917680) (lf 86321394720907)) (node (lf 31339370061861) (lf 12214255656) (lf 31339370061861) (lf 31339370061861)) (node (lf 663631) (lf 860278798225293332) (lf 663631) (lf 663631)) (node (lf 7718199347) (lf 8560226073697495678984) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 1134996726765027356) (lf 8707908141265799938108) (lf 14161436819)) (node (lf 12550856883) (lf 119858981978166) (lf 12550856883) (lf 12550856883)) (node (lf 14430036119) (lf 105015306240048) (lf 14430036119) (lf 14430036119)) (node (lf 70926889558125) (lf 8707773006888699510796) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 117658683703382) (lf 1269787) (lf 1269787)) (node (lf 66524279021593) (lf 1135007169977516086) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 1062972121162809418) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 8707908119275567382548) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 8707908129171172032550) (lf 10134560903)) (node (lf 4362346521) (lf 83569326686232) (lf 4362346521) (lf 4362346521)) (node (lf 1477237857751449608) (lf 891787499385962504) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 138554573168868) (lf 7674611221371986198536) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9731956875) (lf 3391869) (lf 1044956066809086000) (lf 9731956875)) (node (lf 10994736874783047434250) (lf 1080959575597105192) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223377) (lf 1044957719029415956) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576213) (lf 7453151215494289850380) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268876933) (lf 13087719478) (lf 8560226109981379395658) (lf 10268876933)) (node (lf 16443138213) (lf 786496) (lf 16443138213) (lf 16443138213)) (node (lf 138003542139083) (lf 891817741525762098) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180253) (lf 6936723450620822208532) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627467) (lf 684626314640162832) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 14228062272) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443580645) (lf 1062964968028889170) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 909817289648767012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061028098951421958) (lf 3293523) (lf 8707755008982864412714) (lf 9740061028098951421958)) (node (lf 1466531) (lf 100066027552796) (lf 1466531) (lf 1466531)) (node (lf 614413) (lf 1004384090159480844) (lf 614413) (lf 614413)) (node (lf 1974385) (lf 7305712368694143107080) (lf 1974385) (lf 1974385))) (node (node (lf 82209907356971112272592904) (lf 927831143100301328) (lf 8560280139982768406578) (lf 82209907356971112272592904)) (node (lf 91277957943850287122137102) (lf 131948912050216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12470512453668972421138) (lf 945860936114782244) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577880247) (lf 7674593209172499939340) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282175639) (lf 16107044899) (lf 12282175639) (lf 12282175639)) (node (lf 1098981675118133396) (lf 14630518874) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6241869853) (lf 1044940129259290680) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513899808129212) (lf 1044916484390125588) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386186381) (lf 117657408552976) (lf 103914386186381) (lf 103914386186381)) (node (lf 1423172670715281436) (lf 119860995293274) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16040911047) (lf 1099008064269221996) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 9002839860469435924516) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 8707628905994274553894) (lf 1138821)) (node (lf 778273) (lf 702645109048705048) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241712) (lf 105014501302310) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 7305577260705321746440) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3309923) (lf 1044936275599491120) (lf 13624254603)) (node (lf 1035927981061849222) (lf 85769960554524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912858300559) (lf 990868890211549196) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731837160) (lf 8560136001704948105224) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422724115) (lf 107212585238552) (lf 8560235107285029503032) (lf 3422724115)) (node (lf 62126769446929) (lf 113261375242286) (lf 62126769446929) (lf 62126769446929)) (node (lf 16443416725) (lf 105014769352746) (lf 16443416725) (lf 16443416725)) (node (lf 16980599003) (lf 8560117989505461846028) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893321) (lf 131952334995520) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651826838) (lf 1080980470479323182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 1062972120894373958) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 7748524305053594992660) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 7453331373773036159014) (lf 10000375941)) (node (lf 1237135) (lf 10201333784) (lf 1237135) (lf 1237135)) (node (lf 1035945575865442498) (lf 860278797419986952) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1941613) (lf 747672308155727880) (lf 1941613) (lf 1941613))) (node (node (lf 79174300680324) (lf 3309941) (lf 990902974870536240) (lf 79174300680324)) (node (lf 57728185999397) (lf 1736744) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965263) (lf 860288693830090772) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 8707809033486695284744) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243008891927830546) (lf 1597480) (lf 7748542346939895201862) (lf 1243008891927830546)) (node (lf 16308986035) (lf 138550679928886) (lf 16308986035) (lf 16308986035)) (node (lf 1753300) (lf 108864469516336) (lf 1753300) (lf 1753300)) (node (lf 68727329366077) (lf 8707800028486463782924) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 119859854442586) (lf 6107144219) (lf 6107144219)) (node (lf 12416630936) (lf 981884780768084022) (lf 12416630936) (lf 12416630936)) (node (lf 1876131) (lf 1004418179583852624) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 6789149506826970382372) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 909820588183650346) (lf 13355835527)) (node (lf 6510092321) (lf 116558434074648) (lf 6510092321) (lf 6510092321)) (node (lf 7181393995) (lf 1004418174752014344) (lf 7181393995) (lf 7181393995)) (node (lf 7449960495) (lf 801715503818473480) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 3441023) (lf 8560118010396182773810) (lf 11745222795)) (node (lf 837765199679471754) (lf 116560446799912) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027440272) (lf 1098983322371915796) (lf 14027440272) (lf 14027440272)) (node (lf 16980549861) (lf 8707529812508821061644) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295474325) (lf 1335360) (lf 8560280153176907939914) (lf 14295474325)) (node (lf 16443220153) (lf 14228766798) (lf 16443220153) (lf 16443220153)) (node (lf 120410684874907) (lf 990896933328093234) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 7453250299084138692628) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 927820693310341136) (lf 1286173) (lf 1286173)) (node (lf 138001260109979) (lf 131948912312384) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547813) (lf 1044957723861254236) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 1044925280483147812) (lf 3457297) (lf 3457297)))) (node (node (node (lf 684626317392527492) (lf 3359067) (lf 9003056036550084984874) (lf 684626317392527492)) (node (lf 19596091426) (lf 117658213859356) (lf 19596091426) (lf 19596091426)) (node (lf 893009) (lf 860280996711710732) (lf 893009) (lf 893009)) (node (lf 62129722499121) (lf 8117369107938839773192) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82209907429036952849055752) (lf 878287699444989976) (lf 9003074055346641010738) (lf 82209907429036952849055752)) (node (lf 131403384971407) (lf 113256140750888) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361361107) (lf 1098983323445657636) (lf 133605361361107) (lf 133605361361107)) (node (lf 1112522164304265398) (lf 801717702841729036) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12282159239) (lf 1597560) (lf 12282159239) (lf 12282159239)) (node (lf 30239992635415) (lf 983136) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 909830485197799484) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 7453286327881157722132) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682645) (lf 138548129792016) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107357) (lf 131955623329888) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 6272523563778688778248) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 8707709969688055742500) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 936839987327270950) (lf 1138823)) (node (lf 516119) (lf 819738698689347608) (lf 516119) (lf 516119)) (node (lf 1630403) (lf 105015709261880) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 8707529810309797806088) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3178861) (lf 936852081955274800) (lf 13624369291)) (node (lf 22542605918217) (lf 981870487116922908) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 1044957718492545036) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011597586640) (lf 8560181037701221892104) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 8560181066288524214332) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 11677728814) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 65426781003847) (lf 846770194809847850) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250203) (lf 8560136003903971360780) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094446217) (lf 981897981551394894) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 9298239972726016966702) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695248) (lf 945866985240674378) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958111) (lf 8117477200926966628372) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1105927) (lf 3359035) (lf 9002902911963730853926) (lf 1105927)) (node (lf 1826959) (lf 6715398552731947221016) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 105012487651336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868458) (lf 8560036922513145774088) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1171471) (lf 3408249) (lf 945870276460675120) (lf 1171471)) (node (lf 57727649128457) (lf 16107044904) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434513) (lf 1004411578487455764) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 9003001974662858768392) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321931657363) (lf 14228414504) (lf 8707800060372300988486) (lf 86321931657363)) (node (lf 12685090995) (lf 117660227125306) (lf 12685090995) (lf 12685090995)) (node (lf 1753240) (lf 115461539381296) (lf 1753240) (lf 1753240)) (node (lf 114852675792889672658419772) (lf 8707854071681992327180) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 131952334995552) (lf 6107389979) (lf 6107389979)) (node (lf 33539064422427) (lf 102262634971194) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892515) (lf 1098992671106433104) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 1044928579018031146) (lf 7305658333200028598407)) (node (lf 88521156264080) (lf 819740897712603164) (lf 88521156264080) (lf 88521156264080)) (node (lf 1053962173398212802) (lf 1044957718224109576) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 909801896485978120) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 107212852977692) (lf 7674737345251296985138) (lf 13892968591)) (node (lf 8633913991695749628042) (lf 1135007169977434152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107839632) (lf 860285396368900132) (lf 16107839632) (lf 16107839632)) (node (lf 2023543) (lf 6789140486433576091660) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 1736867) (lf 9003074068540780544074) (lf 1677910035)) (node (lf 12684927125) (lf 138552290541646) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956933029675162) (lf 1098983324385181746) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 9002776801278559600660) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237020685) (lf 1080943082922639376) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 1135039055815114816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 1098999268176199772) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 8707664933691781955620) (lf 3195157) (lf 3195157)))) (node (node (node (lf 83572548509828) (lf 3539291) (lf 936846584397054000) (lf 83572548509828)) (node (lf 30239724216359) (lf 10469965852) (lf 30239724216359) (lf 30239724216359)) (node (lf 892941) (lf 1004400582834143244) (lf 892941) (lf 892941)) (node (lf 111225344864161882050265136) (lf 6936804508817045258248) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 88520417976457) (lf 878297595049787416) (lf 7674737348549831868472) (lf 88520417976457)) (node (lf 1071961176664260750) (lf 14228062248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8043744303020015894674) (lf 860288695038050342) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955258445950943288) (lf 909804095509233676) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1253401) (lf 107214598045750) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 16912449656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 1044940129527726140) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 6936804515414115024916) (lf 1007727) (lf 1007727))) (node (node (lf 103914386137229) (lf 79171280175120) (lf 103914386137229) (lf 103914386137229)) (node (lf 138551150198940) (lf 1135039061720793200) (lf 138551150198940) (lf 138551150198940)) (node (lf 8121032807) (lf 6936606350433440595976) (lf 8121032807) (lf 8121032807)) (node (lf 3408159) (lf 8560199067492894195748) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3522863) (lf 1098969576328527910) (lf 1335435)) (node (lf 1319063) (lf 1134990677302902808) (lf 1319063) (lf 1319063)) (node (lf 5839118407) (lf 129755190755423) (lf 5839118407) (lf 5839118407)) (node (lf 15906726091) (lf 6789140484234552836104) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957195) (lf 3441009) (lf 1062952873400696880) (lf 1140957195)) (node (lf 57727649128487) (lf 1080949680529866780) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297806) (lf 1098983321835044876) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 8117477194329896861704) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 981891931620196380) (lf 8560199080687033729084) (lf 12013723795)) (node (lf 11289668611578869858322) (lf 102266795671606) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14430134471) (lf 1044940128319766570) (lf 14430134471) (lf 14430134471)) (node (lf 2072701) (lf 9002902897670079692812) (lf 2072701) (lf 2072701))) (node (node (lf 10805780617) (lf 1080977173353726030) (lf 10805780617) (lf 10805780617)) (node (lf 66524279136281) (lf 9297996782744185028662) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450596896) (lf 1044946177043005514) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 9002947938064399990804) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617368583) (lf 3277117) (lf 8117504232420335550502) (lf 2617368583)) (node (lf 2214830097) (lf 819738703118647320) (lf 2214830097) (lf 2214830097)) (node (lf 7047012361) (lf 860288693024784392) (lf 7047012361) (lf 7047012361)) (node (lf 1135039063399416036) (lf 6567806576947399835656) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723147) (lf 3539321) (lf 1098992666072973360) (lf 5301723147)) (node (lf 32438747488267) (lf 95661806960680) (lf 32438747488267) (lf 32438747488267)) (node (lf 7584096337) (lf 945860935041040404) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867123) (lf 6272559594774731063308) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295408787) (lf 138551552344104) (lf 8707908146763358076998) (lf 14295408787)) (node (lf 12685041829) (lf 13825065024) (lf 12685041829) (lf 12685041829)) (node (lf 67626072694859) (lf 129755190755376) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 6936714443421567451156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550643867) (lf 131954482544752) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 1135009369001033786) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 1044950575089516626) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 8707628904894762926116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 7674674290458467172394) (lf 22541666230281)) (node (lf 417827) (lf 1080949679992406044) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 1098983321566609416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1044909887320358920) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361882121) (lf 10939924496) (lf 8560226096787239862322) (lf 44531361882121)) (node (lf 25841409253391) (lf 1135009369000722472) (lf 25841409253391) (lf 25841409253391)) (node (lf 1522279352254513235) (lf 1004411579561197604) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 8121147447) (lf 8560027917512914272268) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 14631067738) (lf 9003056057440805912656) (lf 5838921751)) (node (lf 846777896962130068) (lf 16913170556) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 6510321755) (lf 909832140437930040) (lf 6510321755) (lf 6510321755)) (node (lf 139104127525053) (lf 891794094777827348) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280084) (lf 100065222246416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 981897974907617358) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040927463) (lf 1062977070374420584) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 7453313358275015016484) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885804043) (lf 3440993) (lf 1062947375842476080) (lf 2885804043)) (node (lf 88859811084653856798556166) (lf 9297942725255005323292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 891789698409218060) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107241) (lf 8560117987306438590472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 720655664502898824) (lf 89620398735384) (lf 9002902921859335503928) (lf 720655664502898824)) (node (lf 26941189333009) (lf 1080983764853276712) (lf 26941189333009) (lf 26941189333009)) (node (lf 14832804051) (lf 936853736994242598) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710125199416) (lf 1062926485121531916) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31337759285257) (lf 1080971125167358006) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 9297978763947629002798) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135028616763703452) (lf 1004417079401119814) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138689183988937637950) (lf 7453331363877431509012) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6936696433977169445004) (lf 1135023663994601488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516151) (lf 119854821277786) (lf 516151) (lf 516151)) (node (lf 8121032745) (lf 7748263089678137262088) (lf 8121032745) (lf 8121032745)) (node (lf 3522847) (lf 8707800041680603316260) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155659) (lf 3309861) (lf 9003074047650059616292) (lf 155659)) (node (lf 8117414157133615890572) (lf 9298239956233342550032) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222010417) (lf 105012756471820) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638249700) (lf 666607514862911496) (lf 15638249700) (lf 15638249700))) (node (node (lf 9597722763) (lf 3162467) (lf 936849882931986480) (lf 9597722763)) (node (lf 819750800901554310) (lf 116558702051356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100949364644900102929432590) (lf 945860934504169484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419347153) (lf 7674692286165279014920) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1204243) (lf 981891931351760920) (lf 8117504242315940200504) (lf 1204243)) (node (lf 35737416572945) (lf 100067235512366) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470319253) (lf 1062954526560845862) (lf 134704470319253) (lf 134704470319253)) (node (lf 114248065300118170422165562) (lf 7453313345080875483148) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 84122774184073) (lf 1135014320964337722) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 95663954591790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 1044943972181205062) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 8707709960891962720276) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 8560118003799113007142) (lf 9463472261)) (node (lf 1269903) (lf 14228324376) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 1004384089891045384) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 8560027915313891016712) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720901) (lf 3178869) (lf 1098987168514752560) (lf 86321394720901)) (node (lf 26940786647049) (lf 12482723880) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223439) (lf 860280997248581652) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 8707800026287440527368) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 9003056046445689634876) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 12214599734) (lf 12282388627) (lf 12282388627)) (node (lf 16577650839) (lf 105015708942384) (lf 16577650839) (lf 16577650839)) (node (lf 70926889558077) (lf 9002920912068589207564) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1946378259) (lf 117660831383638) (lf 1946378259) (lf 1946378259)) (node (lf 11511056563710617518104) (lf 927841585239539766) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1925349) (lf 1098989372571549770) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 9003056024455457079316) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 9003056034351061729318) (lf 11208302727)) (node (lf 6509830169) (lf 83570937298968) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 1004413776705437704) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8560054936911655288840) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 3416479) (lf 1062970465587003440) (lf 9731956871)) (node (lf 10994736881380117200906) (lf 95665565057064) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192721) (lf 1062954525352886292) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549875) (lf 7748299120674179547148) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108257235077) (lf 12483584058) (lf 8707800062571324244042) (lf 117108257235077)) (node (lf 16443138197) (lf 16107044928) (lf 16443138197) (lf 16443138197)) (node (lf 121510733373595) (lf 909832140035276850) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180221) (lf 9002758786880050085908) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 85771570872336) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393243) (lf 138552693194816) (lf 138001394393243) (lf 138001394393243)) (node (lf 15638241445) (lf 1062972121699680338) (lf 15638241445) (lf 15638241445)) (node (lf 3457291) (lf 936838887815643172) (lf 3457291) (lf 3457291)))) (node (node (node (lf 84122371432583) (lf 3342675) (lf 8560199070791429079082) (lf 84122371432583)) (node (lf 1351717) (lf 102265050841116) (lf 1351717) (lf 1351717)) (node (lf 7315628107) (lf 860277698176778252) (lf 7315628107) (lf 7315628107)) (node (lf 62129722695761) (lf 7453286321284087955464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907429028706310520840) (lf 89619862126608) (lf 9003001997752602951730) (lf 82209907429028706310520840)) (node (lf 91277957943849737030778894) (lf 8053588008) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410953392339) (lf 990896932388569124) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781975) (lf 8560036924712169029644) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429659287) (lf 16107462768) (lf 14429659287) (lf 14429659287)) (node (lf 1098981675520786580) (lf 131956025983066) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 68725718605853) (lf 1062954527768805432) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 1062930883168043028) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572230797) (lf 9664462864) (lf 121506572230797) (lf 121506572230797)) (node (lf 1423205656265465914) (lf 1080983771564343386) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040911015) (lf 1099008059235991647) (lf 16040911015) (lf 16040911015)) (node (lf 3522841) (lf 7453331372673524531236) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 801731996492890150) (lf 1204357)) (node (lf 221207) (lf 702645111196188696) (lf 221207) (lf 221207)) (node (lf 96718788228421268288241696) (lf 105014769737770) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 7674512142180183867400) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3342691) (lf 1062950674377408560) (lf 11476787339)) (node (lf 8486322024707295297670) (lf 1134992876326354972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967751) (lf 1004423672578670604) (lf 131405666967751) (lf 131405666967751)) (node (lf 1085498367919587536) (lf 8707709954294892953608) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5570207763) (lf 1135014318682636312) (lf 8707854095871248138296) (lf 5570207763)) (node (lf 11215908654132681310224) (lf 14228504622) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 134705007206549) (lf 860285396771553322) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980598971) (lf 8707691942095406694412) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393367) (lf 10939727936) (lf 12416393367) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 1135023666007867438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 1098987173548294214) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 8560181044298291658772) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 7674692302657953431590) (lf 11074117765)) (node (lf 1564823) (lf 131951596797976) (lf 1564823) (lf 1564823)) (node (lf 963883583311200390) (lf 747672311309844488) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584194667) (lf 6789149491433807593480) (lf 7584194667) (lf 7584194667))) (node (node (lf 85771571798154) (lf 3342709) (lf 1044946171204288560) (lf 85771571798154)) (node (lf 57727112224777) (lf 14362001448) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465169) (lf 846758098034458644) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 9002956938666584981512) (lf 16577880275) (lf 16577880275))) (node (node (lf 151734215417874) (lf 95668450738216) (lf 8560199086184591867974) (lf 151734215417874)) (node (lf 102816619585683) (lf 12482773050) (lf 102816619585683) (lf 102816619585683)) (node (lf 14363033752) (lf 122608834625584) (lf 14363033752) (lf 14363033752)) (node (lf 68727329235005) (lf 9002947933666353479692) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107127827) (lf 119859854639194) (lf 6107127827) (lf 6107127827)) (node (lf 1531963) (lf 100063611977782) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1004423677142073424) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 6936723459416915230756) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208417415) (lf 3375433) (lf 936842186350526506) (lf 11208417415)) (node (lf 10805813401) (lf 981868288093667352) (lf 10805813401) (lf 10805813401)) (node (lf 6107521035) (lf 1004423672310235144) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 828737101985349640) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3473791) (lf 9002839868166017318962) (lf 13892706443)) (node (lf 1053944579064422562) (lf 963870381587218472) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131955422773392) (lf 860278799299035172) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980549845) (lf 9002677717688710758412) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295408773) (lf 1597504) (lf 8707854105766852788298) (lf 14295408773)) (node (lf 12416491669) (lf 13825212494) (lf 12416491669) (lf 12416491669)) (node (lf 138003407855771) (lf 1044940128856637490) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719037) (lf 7748398204264028389396) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537051025429) (lf 116557896548368) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001260044443) (lf 8053850176) (lf 138001260044443) (lf 138001260044443)) (node (lf 1099008067021611172) (lf 1062970471157170268) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3490065) (lf 1062939679261065252) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79174032212100) (lf 3391835) (lf 828760191729549360) (lf 79174032212100)) (node (lf 15369281669) (lf 119857237147676) (lf 15369281669) (lf 15369281669)) (node (lf 663565) (lf 1004396184787566604) (lf 663565) (lf 663565)) (node (lf 70926084153393) (lf 8560090965708674318344) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 79724190736521) (lf 89620398538776) (lf 7305757431078695960632) (lf 79724190736521)) (node (lf 131403384938639) (lf 1080977167783411752) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410819158163) (lf 860280998456541222) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528440393785) (lf 828739301008605196) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429642887) (lf 16912769148) (lf 14429642887) (lf 14429642887)) (node (lf 65424633258023) (lf 16912449632) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369885) (lf 936852082962071612) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 8117369114535909539860) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638221) (lf 783705506442493968) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980091067) (lf 14228062304) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266164902) (lf 630578717843881992) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 7674737337554715590692) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 945847186716229670) (lf 1204359)) (node (lf 778263) (lf 83567179005976) (lf 778263) (lf 778263)) (node (lf 1663171) (lf 105015977697340) (lf 1663171) (lf 1663171)) (node (lf 109412288176133265261412394) (lf 9002677715489687502856) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624500363) (lf 3244397) (lf 945859281344233520) (lf 13624500363)) (node (lf 57727112241189) (lf 8855419025868775440412) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 1062954524816015372) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 8707754990291166740488) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 8707755018878469062716) (lf 10403094675)) (node (lf 1466419) (lf 131953073193006) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 936853737262678058) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250171) (lf 8707709956493916209164) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876937) (lf 113260637192270) (lf 10268876937) (lf 10268876937)) (node (lf 66524816023607) (lf 837769590544482358) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600452128) (lf 990902981514461258) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1958079) (lf 8560199058696801173524) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 7674755353052736733222) (lf 1006706695)) (node (lf 8191210140627507527822) (lf 783709902341521432) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 663623) (lf 74773166424072) (lf 663623) (lf 663623)) (node (lf 139104396091627) (lf 8707610875103090622472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154255887) (lf 3424633) (lf 990906273405468720) (lf 3154255887)) (node (lf 57728185999369) (lf 983080) (lf 57728185999369) (lf 57728185999369)) (node (lf 794705) (lf 909832138022010900) (lf 794705) (lf 794705)) (node (lf 16309182643) (lf 8707908112678497615880) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876947) (lf 119859854393384) (lf 9002947965552190685254) (lf 10268876947)) (node (lf 12416606373) (lf 12483035194) (lf 12416606373) (lf 12416606373)) (node (lf 1736856) (lf 120959097602096) (lf 1736856) (lf 1736856)) (node (lf 114852675792889672658288700) (lf 8707908114877520871436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85232590957988797898440714) (lf 10939727968) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 1135009369000771642) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 1099000918584492112) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 8707610890496253411364) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3359055) (lf 1062942977795948586) (lf 1122313)) (node (lf 303139) (lf 837755296490520604) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 1062954524547579912) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 936823494652854280) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 107214597963811) (lf 9002902918560800620594) (lf 7600842263877932630150)) (node (lf 1433647) (lf 102258876825640) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 860288694903832612) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 6936714439023520940044) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910023) (lf 1736899) (lf 8560235120479169036368) (lf 1677910023)) (node (lf 16443220133) (lf 14363033686) (lf 16443220133) (lf 16443220133)) (node (lf 9224371956933029609626) (lf 860290895269298232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 801722100888240148) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569877) (lf 79172890591248) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 138546787582016) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449927719) (lf 1098999263142862940) (lf 7449927719) (lf 7449927719)) (node (lf 3227925) (lf 9002812838871671652388) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138699) (lf 3318163) (lf 945853783786012720) (lf 1138699)) (node (lf 30239724199943) (lf 138548935098396) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249124504285802479628) (lf 860288693293219852) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 111225898279995991998988336) (lf 7305739390291907379208) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114908697043081) (lf 819744752580083736) (lf 8117459206319666413624) (lf 114908697043081)) (node (lf 1071961176664227982) (lf 138552693194792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 860290894061338662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515448) (lf 936825693676109836) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13745439023113) (lf 927848737836482614) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 819750793988456494) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053717661) (lf 1062954528037240892) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007711) (lf 8560117993903508357140) (lf 1007711) (lf 1007711))) (node (node (lf 121506572181645) (lf 1134986279256588304) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 981902372954128470) (lf 1564735) (lf 1564735)) (node (lf 8121098345) (lf 7305541231908302716936) (lf 8121098345) (lf 8121098345)) (node (lf 3440927) (lf 8707773020082839044132) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597579) (lf 3244337) (lf 6936777503711955402790) (lf 1597579)) (node (lf 1319055) (lf 95667712540696) (lf 1319055) (lf 1319055)) (node (lf 6912860231) (lf 134153237332063) (lf 6912860231) (lf 6912860231)) (node (lf 15906726059) (lf 6936714436824497684488) (lf 15906726059) (lf 15906726059))) (node (node (lf 1946263563) (lf 3457393) (lf 936857579513495600) (lf 1946263563)) (node (lf 31338833174537) (lf 9298239962830412316700) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125265038) (lf 1098955282677751820) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896979) (lf 8560199052099731406856) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 89620667432988) (lf 8560226102284798001212) (lf 14161207443)) (node (lf 11289920815357227327522) (lf 12214337590) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16577650899) (lf 1062954526829281322) (lf 16577650899) (lf 16577650899)) (node (lf 68727732084845) (lf 7674755338759085572108) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416458905) (lf 113262784872526) (lf 12416458905) (lf 12416458905)) (node (lf 35737953443865) (lf 116560446881846) (lf 35737953443865) (lf 35737953443865)) (node (lf 942183) (lf 1044946171204460618) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 8117513229723985657876) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 8560226090190170095654) (lf 4764852231)) (node (lf 4362346525) (lf 9297978751853001097240) (lf 4362346525) (lf 4362346525)) (node (lf 860241) (lf 1004403881100640264) (lf 860241) (lf 860241)) (node (lf 131957302051044) (lf 6936741458422261956616) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3154239495) (lf 3187075) (lf 990907372917112880) (lf 3154239495)) (node (lf 58827831894059) (lf 116559909863464) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223377) (lf 990896931314827284) (lf 6510223377) (lf 6510223377)) (node (lf 204517216788594) (lf 666609713886167052) (lf 204517216788594) (lf 204517216788594))) (node (node (lf 86321931657349) (lf 11678277678) (lf 9003056051943247773766) (lf 86321931657349)) (node (lf 12685041813) (lf 1736768) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357961242) (lf 134153237332016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 7674584206371291693076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698127515) (lf 138551552344184) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 1135009369001230394) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 1044950569250971730) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 801730896981262372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1677860873) (lf 3490127) (lf 7453331375972059414570) (lf 1677860873)) (node (lf 1351843) (lf 85769960357916) (lf 1351843) (lf 1351843)) (node (lf 663627) (lf 1098953083654496264) (lf 663627) (lf 663627)) (node (lf 16040911023) (lf 1062924286098276360) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398541) (lf 13087408144) (lf 9002947954557074407474) (lf 44533509398541)) (node (lf 61026049810471) (lf 14227603496) (lf 61026049810471) (lf 61026049810471)) (node (lf 1522266157846519826) (lf 909832139095752740) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 7986798647) (lf 8707601870102859120652) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 14631329882) (lf 9003074071839315427408) (lf 84023517546404981246148614)) (node (lf 1098981675520901284) (lf 14362083414) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 68725987057755) (lf 936853738202202168) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 909808493555744788) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280076) (lf 102264245534736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 113257751511118) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577798375) (lf 1099005865245966440) (lf 16577798375) (lf 16577798375)) (node (lf 3277079) (lf 7674674287159932289060) (lf 3277079) (lf 3277079)))) (node (node (node (lf 5033287691) (lf 3473761) (lf 1098976173398310960) (lf 5033287691)) (node (lf 88859811120682653817520134) (lf 819740898383806492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 1004411577950584844) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107217) (lf 8707691939896383438856) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936828446616682632) (lf 107212584779800) (lf 7674755362948341383224) (lf 936828446616682632)) (node (lf 62125695688745) (lf 131948912312360) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443416787) (lf 1004417077253636134) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 1098955282677366796) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598996) (lf 107214598504502) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135802102669479) (lf 837765192497971246) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944732) (lf 945864786217418822) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 7674692292762348781588) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 963849491537641488) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516143) (lf 1135026961187078234) (lf 516143) (lf 516143)) (node (lf 13282196226605860044840) (lf 8117197971152999383048) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178789) (lf 9002947946860493013028) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1161947396767301638) (lf 3326245) (lf 765703199339659302) (lf 1161947396767301638)) (node (lf 270359) (lf 85772107743256) (lf 270359) (lf 270359)) (node (lf 35737953509409) (lf 105013293342740) (lf 35737953509409) (lf 35737953509409)) (node (lf 16108036326) (lf 6567707497755597504520) (lf 16108036326) (lf 16108036326))) (node (node (lf 10403029131) (lf 3228003) (lf 945857082320945200) (lf 10403029131)) (node (lf 1035927981531652258) (lf 85768349941788) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912858300615) (lf 1004418175020449804) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419314385) (lf 7748479262460251439112) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1543675923) (lf 1080971123154092056) (lf 8560226100085774745656) (lf 1543675923)) (node (lf 62126769446953) (lf 102266258800686) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443482325) (lf 1062972118746890278) (lf 16443482325) (lf 16443482325)) (node (lf 16980599027) (lf 7674674273965792755724) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893333) (lf 117658683621440) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 1135002771931004974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 1044957722384859206) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 7453376399873705295892) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3309875) (lf 8707691956389057855526) (lf 10000343173)) (node (lf 1564827) (lf 117657945423896) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 860277697908342792) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 8707601867903835865096) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 3228021) (lf 936859778536783920) (lf 702640716170477700)) (node (lf 57727649128485) (lf 524328) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583965263) (lf 105013292957716) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 9002947931467330224136) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 327715) (lf 9003074060844199149628) (lf 1220629)) (node (lf 16308953267) (lf 131953610063926) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 105015977410608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492541) (lf 8117504218126684389388) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1946378251) (lf 1135024766928781398) (lf 1946378251) (lf 1946378251)) (node (lf 11511308765289750265880) (lf 116560447143990) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990885) (lf 1098989367538212938) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 9003074038853966594068) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 828755793683021866) (lf 13355786375)) (node (lf 4362346513) (lf 1134990677303099416) (lf 4362346513) (lf 4362346513)) (node (lf 6107553867) (lf 1004417075240370184) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 8707628889501600137224) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 3359103) (lf 1062977062656868400) (lf 11745239183)) (node (lf 102816082649227) (lf 837769590141796392) (lf 102816082649227) (lf 102816082649227)) (node (lf 132505178595473) (lf 1062930883168428052) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662549) (lf 8117234002149041668108) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295441557) (lf 13087752250) (lf 9002947967751213940810) (lf 14295441557)) (node (lf 12685090981) (lf 983104) (lf 12685090981) (lf 12685090981)) (node (lf 138003542139035) (lf 936853737799548978) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067049149) (lf 765693303735009300) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 9664004112) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 119853210615872) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 1098993770618060882) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 945846087204601892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 84122371432581) (lf 3359063) (lf 8560226092389193351210) (lf 84122371432581)) (node (lf 160531382312994) (lf 10469507100) (lf 160531382312994) (lf 160531382312994)) (node (lf 7315480589) (lf 860278797688422412) (lf 7315480589) (lf 7315480589)) (node (lf 62129722695729) (lf 7674647250169005228040) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82209907429036952849072140) (lf 1080953530431176720) (lf 8707908135768241799218) (lf 82209907429036952849072140)) (node (lf 96218744414351) (lf 138546787123240) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 1044940127917113380) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781943) (lf 8707610877302113878028) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 16107724912) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 1098983324787834936) (lf 8389402717) (lf 8389402717)) (node (lf 9445872510601273245884) (lf 1098959680723877908) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730843) (lf 131951059927056) (lf 121508719730843) (lf 121508719730843)) (node (lf 1423205656064114716) (lf 119860995489882) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577781959) (lf 1099008066416705644) (lf 16577781959) (lf 16577781959)) (node (lf 3277083) (lf 7674692301558441803812) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 828753594659766310) (lf 1335429)) (node (lf 221199) (lf 9297861658262689251352) (lf 221199) (lf 221199)) (node (lf 96718788228421268288176160) (lf 12818571312) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742763) (lf 8117233999950018412552) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3211625) (lf 1098979471933243440) (lf 13624270987)) (node (lf 26940786663461) (lf 981901277469032476) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858267791) (lf 1044940126306500620) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731837136) (lf 9002857859474782650376) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3422773267) (lf 10940022812) (lf 8707908139066776682552) (lf 3422773267)) (node (lf 11216124835161333678120) (lf 117659421818926) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1098999269653364884) (lf 860288695306485802) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315739) (lf 7305757406889440149516) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520954912905) (lf 13087211584) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515577) (lf 1080959575597514798) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 1098987168514957382) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 8707754996888236507156) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 8560136018197622521894) (lf 11074183301)) (node (lf 1826967) (lf 10201530392) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 860280996443275272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8389501035) (lf 6936723444023752441864) (lf 8389501035) (lf 8389501035))) (node (node (lf 85771370446980) (lf 3252619) (lf 1062960569982206000) (lf 85771370446980)) (node (lf 31339370061833) (lf 14630469672) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192783) (lf 860290892853379092) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 8560280116893024223240) (lf 16577880243) (lf 16577880243))) (node (node (lf 151734483853330) (lf 100066497314856) (lf 9002920943954426413126) (lf 151734483853330)) (node (lf 133603213631667) (lf 113262180548666) (lf 133603213631667) (lf 133603213631667)) (node (lf 14363033752) (lf 111063492804656) (lf 14363033752) (lf 14363033752)) (node (lf 68726792364093) (lf 8707809035685718540300) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644171) (lf 1135026963804553306) (lf 3959644171) (lf 3959644171)) (node (lf 33539064487979) (lf 116560715317306) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 1044957723055947856) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 7453232293481722200100) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 945849385739485226) (lf 13355901063)) (node (lf 10805813393) (lf 10469310492) (lf 10805813393) (lf 10805813393)) (node (lf 7181262859) (lf 1044940126038065160) (lf 7181262859) (lf 7181262859)) (node (lf 16175194347) (lf 846751500763267080) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3506559) (lf 8560136024794692288562) (lf 11745222791)) (node (lf 1053937981793255562) (lf 1080963973643681832) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131955422773392) (lf 860280998322323492) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443547861) (lf 6125057699778824273932) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822122132367603810436) (lf 13825761358) (lf 8707908148962381332554) (lf 7822122132367603810436)) (node (lf 16443187365) (lf 131955220676686) (lf 16443187365) (lf 16443187365)) (node (lf 9224371956933029675210) (lf 1044957721042681906) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653533) (lf 8117333085738890510356) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537319477269) (lf 981863889644093456) (lf 33537319477269) (lf 33537319477269)) (node (lf 7010609527555859234970) (lf 138546787385408) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892455) (lf 1062970465587028060) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 1098968476816900132) (lf 3522833) (lf 3522833)))) (node (node (node (lf 83572078723204) (lf 3473755) (lf 846774590507466800) (lf 83572078723204)) (node (lf 125355399856260) (lf 10469769244) (lf 125355399856260) (lf 125355399856260)) (node (lf 893021) (lf 105012756086796) (lf 893021) (lf 893021)) (node (lf 62129454063665) (lf 8707664918298619166728) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114908697059469) (lf 10939990040) (lf 8560136028093227171896) (lf 114908697059469)) (node (lf 855780147877691534) (lf 14227865640) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 105014500917286) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 846753699786522636) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 16913031292) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 16107110512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766869) (lf 945860937725395004) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056863) (lf 8560090972305744085012) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682637) (lf 9297942718657935556624) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021021) (lf 138552693194848) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908841) (lf 6567671468958578475016) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 8560181053094384680996) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1044926379994775590) (lf 1335431)) (node (lf 86441664369572614215221262) (lf 116558433419288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 120959097626716) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 6125057697579801018376) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3260781) (lf 990895278289027120) (lf 1155085)) (node (lf 31339370061863) (lf 9298140883638609985564) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125297862) (lf 1062926485121916940) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255348851) (lf 9002902895471056437256) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013707411) (lf 927848736091652124) (lf 9002902924058358759484) (lf 12013707411)) (node (lf 32439284424723) (lf 11677925422) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104422856248672278) (lf 945860936517435434) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 8560181039900245147660) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393365) (lf 113262784675918) (lf 12416393365) (lf 12416393365)) (node (lf 31339772715033) (lf 954865387798216758) (lf 31339772715033) (lf 31339772715033)) (node (lf 12987084341976450695200) (lf 1004423676739420234) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 8707773011286746021908) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 8560199068592405823526) (lf 2617319431)) (node (lf 1318945) (lf 6863008534118911098904) (lf 1318945) (lf 1318945)) (node (lf 860231) (lf 122604673695752) (lf 860231) (lf 860231)) (node (lf 139104396091621) (lf 9002758780282980319240) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301739535) (lf 3449251) (lf 1044949469739221040) (lf 5301739535)) (node (lf 89464347826474012186542088) (lf 16912449576) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 925777) (lf 936853735786283028) (lf 925777) (lf 925777)) (node (lf 9224480056519836713138) (lf 9003056017858387312648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235091) (lf 131952334995496) (lf 8707854103567829532742) (lf 117108257235091)) (node (lf 12416606357) (lf 131953878499386) (lf 12416606357) (lf 12416606357)) (node (lf 1794139) (lf 127556167467056) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 9003056020057410568204) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 138549404860512) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 116560715579450) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 990907379560972370) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 9002758795676143108132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1140924423) (lf 3408207) (lf 6936777505910978658346) (lf 1140924423)) (node (lf 319523) (lf 85766202261532) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 1062924286098661384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 945830694041813000) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 13087211555) (lf 8560199075189475590194) (lf 1187857)) (node (lf 26941189349415) (lf 116560715268136) (lf 26941189349415) (lf 26941189349415)) (node (lf 63228026216531) (lf 860290893927120932) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147495) (lf 7453223273088327909388) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691192343) (lf 14362632278) (lf 8707854109065387671632) (lf 3691192343)) (node (lf 16443220117) (lf 1736800) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956382669815962) (lf 891817741928415288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 828743699055116308) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51131384569869) (lf 1134986279256391696) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 116562057756750) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798631) (lf 1062977062656868415) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 6936804524210208047140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885787659) (lf 3375457) (lf 990889780730806320) (lf 2885787659)) (node (lf 56628540203047) (lf 783712101364776988) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 860290892316508172) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 7674674271766769500168) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114909770817677) (lf 878301993096364056) (lf 8560181064089500958776) (lf 114909770817677)) (node (lf 8781505959233624260750) (lf 1080981565829988392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206032956583854226) (lf 891817740720455718) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872496543863466164280) (lf 990868890009862156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143619751945) (lf 963877534855512118) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957911) (lf 954863188238057518) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297944788) (lf 1098983325056270396) (lf 138553297944788) (lf 138553297944788)) (node (lf 974959) (lf 9002839851673342902292) (lf 974959) (lf 974959))) (node (node (lf 121508719730837) (lf 927820694518611984) (lf 121508719730837) (lf 121508719730837)) (node (lf 532543) (lf 1080981565830070358) (lf 532543) (lf 532543)) (node (lf 66528037642281) (lf 7453115184498247565320) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473695) (lf 8117504231320823922724) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335443) (lf 3326257) (lf 9002812839971183280166) (lf 1335443)) (node (lf 1564833) (lf 100065759117336) (lf 1564833) (lf 1564833)) (node (lf 5302181895) (lf 860264503768612872) (lf 5302181895) (lf 5302181895)) (node (lf 16040943819) (lf 7305649318299359805448) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946296333) (lf 3482023) (lf 990900775847247920) (lf 1946296333)) (node (lf 57728185999399) (lf 1134992876326813724) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 1099000914021089292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 8707773004689676255240) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013756563) (lf 107212853477404) (lf 8707800054874742849596) (lf 12013756563)) (node (lf 11289920813158002606098) (lf 113261912113206) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430134423) (lf 1062972119015325738) (lf 14430134423) (lf 14430134423)) (node (lf 68727732084797) (lf 8117477196528920117260) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12416393353) (lf 14228414560) (lf 12416393353) (lf 12416393353)) (node (lf 66524816023593) (lf 100062001102902) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 1044957722653294666) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 8560280123490093989908) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 8707800042780114944038) (lf 4765048839)) (node (lf 6509830173) (lf 837753097870065688) (lf 6509830173) (lf 6509830173)) (node (lf 663561) (lf 860290892048072712) (lf 663561) (lf 663561)) (node (lf 138554573168874) (lf 7305676339897124077576) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301723143) (lf 3219847) (lf 1044950569250865200) (lf 5301723143)) (node (lf 10994520702000933650442) (lf 963865983540641832) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583965201) (lf 1044940126843371540) (lf 7583965201) (lf 7583965201)) (node (lf 204517485224050) (lf 6567707499954620760076) (lf 204517485224050) (lf 204517485224050))) (node (node (lf 10537345173) (lf 13087653934) (lf 9003074066341757288518) (lf 10537345173)) (node (lf 16443220147) (lf 14362001472) (lf 16443220147) (lf 16443220147)) (node (lf 104576584825608357357895706) (lf 860288695843356722) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 9002749779680795328532) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627475) (lf 83572547584016) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 14227865664) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 1044957723190165586) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 828752495148138532) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2751602697) (lf 3162451) (lf 7674692304856976687146) (lf 2751602697)) (node (lf 1368227) (lf 1134992876326158364) (lf 1368227) (lf 1368227)) (node (lf 761931) (lf 1099000913752653832) (lf 761931) (lf 761931)) (node (lf 16040714415) (lf 1098953083654111240) (lf 16040714415) (lf 16040714415))) (node (node (lf 44533509398537) (lf 878301992559493136) (lf 8560235103986494619698) (lf 44533509398537)) (node (lf 61026049777679) (lf 117653516058664) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522279351986053138) (lf 936853736860024868) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 7986667575) (lf 747674507178983436) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 1335392) (lf 9003056064037875679324) (lf 10268893331)) (node (lf 1098981675520901268) (lf 131955757547606) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 53332555816989) (lf 945860937456959544) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131196) (lf 936830091722620948) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86322065875085) (lf 9664200720) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 1135020364117311566) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 1099005860212703327) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 8560118002699601379364) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2885902347) (lf 3490145) (lf 846777889042399280) (lf 2885902347)) (node (lf 100617059360903) (lf 9297978754052024352796) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465414) (lf 909832137485139980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074449) (lf 9002839845076273135624) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936836693155233932) (lf 927848735823216664) (lf 8117477220718175928376) (lf 936836693155233932)) (node (lf 35737416622097) (lf 8053850152) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916693) (lf 945860936248999974) (lf 14295916693) (lf 14295916693)) (node (lf 8389615707) (lf 8560090967907697573900) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428896601853558792) (lf 1135007172595253302) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100617327796375) (lf 954865387261345838) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135028616763703452) (lf 1004418178912763974) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105591) (lf 7748479269057321205780) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 981863890047156240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 1135026961187274842) (lf 1564859) (lf 1564859)) (node (lf 131957033582820) (lf 8559919828922833928200) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195173) (lf 8707854084876131860516) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p36426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10548ef51bb808e46ea8f3c41523cd47762c691dca327100c8c9518b87fe462a8bfc57322fd0bc620182f085ef100c17b449f8b22127a165c26105950b3e13082ce859b0984166454f8b1a153a22dc41508b5115620a845488a7105422944998b22126224bc591092d12762c8849c870f10041c3438b88020e2a1c6c40107190f5e1ff83d687a30ffc1e843cf87fe0f3a145c25f05150a1e12f8286851b097c14642d184c20b428bbc08d22ed13e620b84f889e7105c279428584be0a12218c4130861149e2c78526870b10041c2438988020e22198c26306610b4e13082d28867104c219442f882610ba215c413085510b6209842c88af105422b4459882a116227bc41709ed155e2c685568aa716342a945518b1a15422aac58d0aa945c620a9170a4cb104c932527d8b9247d2278c41709e1486e130921a831f10040c7469384be1a4a93dc10b063e48040975279820249de0248288a4eb05f4939c87b0fc322dc3f042f3850a0a2c2f282f28fe71fcc10b480f916e203a415c8b7105549c60248234a4df1954345526d84a20402935c1bb03f549a63ec88aaa4cf18d431b85be85db1e5c1768234a4cb01442f58432a4c7098c38687070661498606780cb0045497e00885a9016149762c287ad0b2d3d867b0909703a23bda92dc70b0ae61d8227ac41709e9496620180c72325495e12e8029246e168c058525584ba17848fd80090515494e11e83db0352076a928c1c5018608d2927c5c10c09493612881a0a4971c341e8459b8b0a166a924c58f0a55491e2f08604a487194432785be9c1f10040b183849bfb1bc451cc87b116b22dc45a4a15947237f450a8395142537f61d0839b159128e61d18399073e28e26f4d2431bfa07540eb8de89bfb383c0e88dfca48b178430052439c1237cc0e98e889e4b11842398f24a4831dfc3c3875c89eb1ad427a4a19948a286291fd23f14e513d609184f4a47f2d1c1ed8b3887a70ffc1e94ba18432088c0d04ad1805201140344a45948a0e741c98ad0948b2b941cb8ba09477088411781a0943328ec50c8391148948f6919824d044607fa91dd235246d48e62c7852e858f0cc401182c703860f5291bc045051513c62c6858f09e148d62f485e50f2d0c7e12d831ea46709340d05231882e046427a522f8e1a0f4a8e5c7af239548b620b84f48f8721d43e1522b804e065403752298716058c913c16b00dd489620985df085d488e12f85e1050d488605a82e287ab0ffc1ea521f87fe1c341ea521d8376080290dc627012a0b4217ac40305e90afe12c8077057d486617892178cba19642df521584b201dc16240dd81ba48542308f32a42b117c06ecf2308de3c7a06dc0dd1c9a036c77640dd81ba037c6f84e359c6a397414d8eb4a427096404082c4a4230434135920fa34204b23ecc8750fb148361d186bc8fb720f43ed520b8b5a16bc38c52098b4a169c38c51798bd645e2903c0c701fd48163d0840ca407204c3fe520190421f428ffc0810585208645e8820820718c45b640fd8206087407e51fd824613e21b8c3fb06e147ee2e280b0a39f0fdc8e751f986ea45e28fbc5c523eb00b405851f3811611528f8c1bd037211528f7c58f02d2008c0db82349033232440c51ed90f21fae46287eaa3d71c2438385bea3d3031c080426f9f8a404c1498e548163097413740ad815a002c058428984be0a228f3c08b08ad45e612f9178a3cb42e423090a6a3c7478c795c46308c23caa8f1d14508e63c7274ccea508c23a628f0c1ab0a7d126e2c880d30935477e0458458a3bb1c3c2758552a3b73a942398df8a3b311bc2388f2aa3af3c9c2399156a3ab170430d863ca3a7161412591cf0b324746423887f910221fa8e7c24b0821473601591890045472e3278796840b16341ff87170f2d080e101821904094726085812ea38f1ffc3e0c8bf0f81471632a868ea38703d4054426984aa1ff413451c18e1a1e5a8dfc86711921f7a8dec75b0c7d46ee2d485a3085d46e639486bea36f095413551b582e604b28d9c3c1046922564578894a36307b48d7c0f3014d46b639586be831f1ba40b78388830b063c0c28234a3571a0433d8796a353043409751a78d32469608684e0a34704bc8d0c8030faf22643eb519f82b21b648cec18123371be48ccc7e3110222e28cbc6530d1d465610e821b05ea1e3c1c551938caa0bd28c8c3fb02ae1b6c1b986f91052232445840738e16154a038c073001201c28c7c415231d1a4e2f0837b009a0a2a346c68d0f021a4a8c7c627012a115a8c6c35506763dc28c5c71507a1462608a81130469461e41088bd1149126e32f849aa30b100c17947678b22197c24f47658eca1df43b3518382c6223e1d481a090c3164424d4813917a204a412c16504691eee3dd88608f6f1edc44748238f762092405c8bf10150bbe20182ee901322f44044815904622bc40a47cb90fa190e44f87ca82d305a40b680228c7f190c2d2863ea30305ac0b3802282bf05840af8022a2ff1c2c0de8552a2fb02d417f80e8a2f71a3c2e08690a2f30144145440f87ee103a8bbc25f05ce0b2a337c66f0cd6443a8bac21b044608028b9c47108c643fa8b8c1b9037a11628b7c46308e6440a8b6c21d044a0802133c25504cd45ae3c2877d03760f4a8b4c4b50972128c4fb51678f0a1e0c8b2c049009a08d28b1c24b0819) (ReplayFast.packedGroup 6 0xb3a990c4b516d54a8e1f793209407092c9514609896a12e450146078c0e168c3044145819e09fc17a4137826e051401152e784924b9c0745369804a029a266c4cd26a7197c9a9536780ba06029b2c62505a10eee10683baa6c7009c035416782ce0e129b0c85b10f94d7e0ac8216a6bb49fc8ff8734a6b720bc444535989f2143a9abd26105e94d5620b84150aa14d4e06982f4a6a306ec0ff534f842203a29a6c6df06e14d2e24d921b24511f163e28180a5e34bc442c5349838208d29a3c77d0f0215549a2c22510c11f163f087c4a68708942aa534184560e2a914c0d32451205e3de8816a5bf1e8496f8410a62b0ffc98a533fa3fe49fa99ec22502014cee3f0884308214ce602785230bce10c294ec24b25394cde0e383d290db21b443c5335881e0774999c7ef108d4cc643388770b354cbe13f832d00454cb60228022a657171430251ef814a47ba994c15502a60c7c41187b8a60706a49815327836e06e40115325837e08d2981c3df26054c8e0ab818090af21b442b53218376487a939c59b24e6060a98fc77f0f0e1d8a98ecef708be3bca98dc6e10f2d4c6622393178c9a120a98ac71107a61ffe35787968f6f1edc3ff531388e2118c855531183520f6c0ee530f87c21e84207530d909e110a985c23b260e4b461ef92d0a613190c43e859481cf02d417f80e6a60f15ac3cf8598a60b06a4981c70107754c0630e82cca5ff092c3d6859a904b163c41252fd8f424bee207873725f3223442052f78bde49ba428c85110f94bd609e813300454bce2b8852aa5e321a428c52ef90fe164a976c24900ba4bae2cd927303014ac63d592b0a5d30bbc17a865905a14b9e3e5859aa5cb08ac0d052e38e06111c29f52e1881a4b7e9428180a5bb46041c552db8182121296cc7170aad4b5e2728580a5ab106c36f92d382b61462968c1a90ad608fc43c87eb013e0772967c25101f54b360b18388a5930bfc05a92c8a59700ac05452c9881e4aa407352b1a5624b1e45186748fe71fac3f940e185260382962c16307154b0e0228288a583178414452bf833e01c295ec65301921a448bd921109394aee0de8554a573191c24152b78bd610c295ac6ff0a7d4ace126814103f94a1e94386748fcb071c38b85548edb1f94439467987760ae48c246738cf21db433952b1847a4aaa957d2a3255b211c43f859aa5571eac20752a98f9a211a953c58f09ca45fa952c0c723094a8e3d6840ea5431b243ae51eda3da077294fc0c724754a763d6840f253747442cc5299a50e19da94bc5c30c094a562368ef6a5270094948c08b015d4a3e3f781dca51b1c2c2aa528b8c8e106c24248a39092228a944c39d060a1022943d2510b354a163f18846a507106c2215281a3ae01b2928c87f114148ee32a9184a453197c8c25221818e01b290cc5e1246d48462ef86048f9f03a43e78676a40b1bfc29e51ff911a21e28f0c2a11f954766423887f24b9475e020804304691fc63de87f0a3a7170430051cb842e221a3e7c7cf114546c6329849ca32b004c03451918b8249128c6c6530d1145f637f889ca2c71e7c468c56b24fd233e32a82f0906f20dc441481190fe2042163c263058d0bb620182ec85e7097c17948cd880248a2465c4032431232612f923a8b2f1e942cb48c787ee474a462c39b2321230e8ec91d69183163492848bf8e12472a45ec3fd244122de50a8a18915f0fdc90248a984aa484244fc61323fd22762c391e09133087c8ca4881804a46c243ac35323190c6e12d831a88230fdc20842c184b20b02162c25905890b0e12c82c290e3091c8be45998b0a16621b9c3fb06e509f612b827c84f3095c13c427b84ae09ea171c3fd05c50b861fe82e086df0fec1b742e587fa0b92190c25b06410c7612d831c90970fdc8b1440d87ee1032205c3f7081510261fb84088a7f161c29f44838b16120a3eec84b0fb921264258848906f212c41b482f909620ba40dc84b10351f9642587e48f9f212c3e742179102085a3f7c8810fdd2176440885c907b220443847cd91021f323f1c8810fc5001e41e8006903f20f440f4807907a201a3dec8750f791f2643a87c890c721d44314083913e020a448c89f1139216e44f885a90a3227c4284869916e21a2427c8b7109d18564628614911b2314461486d918a21b2429c8c510a51fee46487fa8f7f23243df486b919221aa433c8c910cd21564648854906723244194829919220a20dac8990369057644c815c91172264454483b913220ea382c8af0e092076457881c8f8f22bc3e34831917e20c23fbc8bd0fed1ece45e87b290bf22f442f477b919a1dea444c8d10ef5221e467877a910b232c3bd47fb918e1dea382c8c10e09185644886148b4322242d047f9910e16823fbc8850b411fd644685a08fe3222c2d042178ff2085a3f3c7f7042d1f763fd82168f8b1fd410b47bf8fe2085a0dac7e7036905763ee815c81071f1404140078f7e001a3dec7bd000d1ee63dc80068f6b1ed400347b38f66001a1dcc3f907710eee1fc83ba8a7b161c29e45178b12145a28cc5890a3112062c5848088ff162c23f44858b16121293fc5850b2d164e2c285928b2b16142ca525d84964972925c3ff249501ce2c68072a46f097c91b522f87fe48ba8fcc5eb23f1473e3d691cea427184c90951f1882a47c28f9c41523e547f635a91fca3bf)) (q (ReplayFast.packedGroup 6 0xf6c1f086330f565074679833919e20c6c35186a10d3e055c67f83730a0220ac5bf864911095076a0988891a024f943fe88211006222c40287d9025e04b45428d09017a0ffc20083930a0e2e5a8e1d41327ca1ff44108803111620143ec812f025a2a14684941b1a0a072c05e83ff0802507467a83db03a20c846338cf106721aac679833108d605ec006801919f6470c615541d817a0d2c19f8cf319e20e4c18f4a85817a08f454286bf0d7a0f843d083a119ea10346798843066620ac6789399063d506e4448d010eaa5066a0988891a024f9440287d9025e072ca08c5070b0133363ad8b9983f20fca444cb99199a095413588891a122a14a09880510061f64445941091132e646668889282b20148db4889a8261f6409781d508de33d468287571111483e90791b6a82304bc35f871b11114fd60fc83ff0eb20fca9f0c1cb27e920b641687e302f902f655380bd1a062e649f08ccc96eb065c1d54a358802100c5ba839b14692ed60bd8a209113072c1ff81d507e633d205ecb99199a22248db880528223424a0a80bc975f0fc453340bd8fb2504c5cc8ccd04aa302c1ff83f50802100c096812f04722ed45d78b83173a06a40ab8bc3017a4e625dac7d917323334a09812f025a08e412a8c0b07fe0fd420084030d9a2f545da8ba3170e4e640d48157017b20b410b80bd01721ef2a0bc6a90da15056a088d091732333444491b7100a1f64a09812f282a141c59e54158ada3402a08cb99199a22248db8803111620143ec941308022a1435f941116392a1634d8a8519e1504e086810b19fe503c67854118bde1af4096879b1189503e1ff8401280f048c35a8330a80b186c31c53f58e360fca542c3ff08021a5434c8331024633fa444c8891945290640391b69113222419e8cf106ae342434d8b99199a46dc401888b0d7a22241ab8d09069233cc5cc8ccd236e200c445833d19e21a6c1ff86bf0e3629040a583f2948310045ce839915b922265cc8ccd07fe100467a888919e20cdc1a2811719e634241988695236e200c44593f50d7a1cb468083ff080214245d78b9d07be0e6c542813f14814fd61ff8401022e0cc434a83450d7e34229f9c60f27e633b2444ccf527ea2224682847318cd22264448cf4a7cb2e648db8ccc91130ffc596940327c9206e40d8888a803131c08053f587fe2cb4a0693e49733501401691fb280a5034676940119e60ffc2008d0327ea328c1ac834106a634246788cf50dde48fc1d78b99027e2ecc1c98a2ea7eb500467993f5281e0d54a038cf4a81f4fd4681940119e634243778d09280a5004679878d0f0a49f468293fb19e20cec67a875f0e562dca9fad405005a500405885cb27ea33baa06c3ff08064fc2a02d40506a6328c19d8cf106aa3424a008cf328174fec9068aa6a81305ec4df540598ce500467983ff043e089c2008cf5280a0d6465181fb03a2298c5338395247d50166338cf5280233cc10f8227280a328c0fd81d114ce501e2028ceea80b3424a008cf3005e47ec68186ef07fe48fca02813f145d50162008a44a8030d1c1a78335069a33d46848cf11946500463381d10d36042c8e487d110420c8423983af1a0a500c6765401a80233baa01c3ff08064c02a00c02d069e34241a38cf50f1a1e543c291fb24fa340c3458d050ebe4ffe33393fd8e562dc29fdc69b02164fe418f882710421f64452812d07421af29fcc39507264fda906c69b02164fe418f882710421f64452920d02594fe61cb839927ef04b493486bca7eb33cc6848d0305621bbc57253f387fe100c305860d05a6025467c52158c1e48523e3c7c710014fc604482caa7df04349f6c12d2342099a918c51b24614fae351811109bd4fa68db86bd27cf222c40153e5875e33b29f1c69b0d794f861538ceea7bf100420193dd808a0a128d8c4c723610fe61fc87010ff54f6e414883ea7b3098412f82f08fff1acc3ff53d78e021cda378c6d90de14f5651c86faa7a7187431c531781824c5a9e8c7bb0b414f3e3bf878f0d154f3636c81590a314f2e0e387170aa54d763cf935ca793030c0628022a78f06e40db93c580ce019401152a9a552104204ec09d034e07729e1c1a90e020ee29e0c55b088e12948a053bf8f5a4eea9dec78122ce0bd29ddc2490986166a9dcc6df02b60dca9dbc3df166d4ed62b581dca76705649d8c6d90a2d4ebe7f58e8d054a426a9d6c43921414eae8638eb5054a40029d4c2a91f954e9e9d382b1054640029d3cfcd0556431a9d2d3a5274e3f7c152908aa74f0acc1568fbea74b393473d82a71c354e8e43d887d116a224437c87770ce120be2cd9399105e220a9d0d18100460c941c4539f801202ba8e6c08904c247329cec089015d040e0818b68a73708fc0d5855f23db47b493f538d87364e329ccc39b02ae1b6c1b953978bea2bf29cac5fb11894e4e0b78526a72309140c0538f8db21bd29c6c15726f54e2e0db81faa29b0374231847322994e26090811d04694e1e2728532952f159c2b4855b152d283e2b38569141d4e1624f84c8a707052c0fd5381840248740dc82d0a6ff002c037537d8016004c037537b8f4a4bae12292eaa6f30bcc9bbc009002602ba9bac1bb07d607ea9b9c3ff037608d29b8c1bb07a91c563be87110e2a45ec2df532380ba4c8a9b7c65f01a612729a6c15b26994db6044936b8c3a) (q (ReplayFast.packedGroup 6 0x99c3fe885f021a50ec34c858909bd363619c940f017a095c6ee8dc718b6043401b8439087e36346d985df2842378c13387fd100a1ecc3ec807508c23694243812f085e072c9cf543d9ac6304c6af8c3b2876359c21c85c32422355aa1bccb1281e03d4a1b8d631826357c6ae810d2876359c2e186ab067e099c6aa88050fb204bc0ea846b1ac235943aa85070da150ee03e8266996332fc6558cb1184650de200819f075532c6a078cbb0672332c34c8231043e015408084391962177ca108cc504ce200c44591ad066632baa10c5c12841303e05e828f194e02f41478c0f1a7a0ce46924c0f817a0a3ca0791b7107b34cc607807d8d32043405e825707ea1ff4402880310be1f6444584df09c246a409686bd0d7e1b640ac86ff0aca06ac11c879b0df2467c45c8037107a085c3d9807d0a7d35ce01b817b00c5320e34c91ac98830b5c550430f8eda0c3a519c2d7080a0c3250ac2d7080a2c22187c337017a0c3c456880704ce1ede14782911a490c3e19e91c30b4e16d434a8345061e326c63b86bf235a1c6c3208c94861f0cf419b91c30b4e16d434a85af022e0d1418a802b0f6e320c6818c410d7e0c3c688872d142a3462187c5a70b5e02f42008403286e35cc6aa829104ce20040ca881d0bfe198c69382d7061e0e541d08a32a86f1a5435f85a70b5e1cb4a1b8a350c0a358a51ac0bd0806101416b8a35028e2e0aa1bc02b142a34d2620c0bd1bba31046bb8d210522099c400881d0bfe198c69e8405061f0b5c1874d0387fe100c6814c83a81e0d1408b91c30b6a1a543c682270d7a320c2a98dd323be117c6d24c83805628560fa8509032a053a3dbc33d066e470c2d386950b5e0d1450a87b71906285435e8ddd1aee316c21f8db30c061a0c6f18d3d08de10146e9850915b9320e19b91c30d2a0c5435e8c40942b02f4148829318751ede19e83372386169c34a85af068a18141ff84011bba358c6b986bf142a1edc0a383dd15ad1ede2008a15028e2b723b6c0bd052a1db41a291c30d2a0cdc1338803111650dc641844118b61edc35e5437993650a463a4c83887a320aa14c6ef0d79320e2008c8301ea357468ac195116d320e0ca80708edb1db46308c830882308a641c3ff080200946418ccb0d560cc400a843d286e32da641d40f19761a6463fc025017a0a54133880311161af421e84370dde32dc6588cab01ea011c55dc19f00d51db605e85d3052a503c12b83ff0802099c3fe880510061f644458abb088210f421b8c7f0eda31246d48d7d004a03d4023806b02e6067c0968d5f020a1bbc19886950d791db642f810d0d3246a409687f709be138435e86bf0472056422586ff0ac62274377876d030131fe42f80bd04ae321460f8c8318f2043434c80470fee137c2708511089610b42438c7e957702f414a8267100a1f64a0783ff08022aec6428c9b021a1aac220812d0662307c0b98c2f801a00540374abb817a0a5413388050fb22aeca06940f07fe100468b8d21021a1aac09784410662072c617843d001a006405480f51a292aee05e829504ce503c55d9429001a0054a1d8441189150ee21e8da9286f03d40364abb900a1f6405e85d307fe1004086812d025e11040b981cb087a50dc198800d003202a4a1c833f06722aeaa1ccc5b01ea36ca55dc015001a02f4201806f187630fc619840505ae2aeaa1bc6950d5602f412b87fd10be1fdc270860f0c2614dc6f18c671b4950d61ff84030c3a340aa19cc6b19ea31faa18c6a9245950be086812c9883359c1a28d3e817b02f4200840324463102a16c10d285150ae2838534a8530ffc200940f06621aac6e3542782160434669940f19c5509630d94238b821a0c31e54218d0617faa0fc39b07422c72a0ec0090161506e20193f395420bfc55353ed8b5a18e2620cc4101794f962d185ad0c79470e1ff8401022e0cc26c1d19902f934ae28881970a6134261c88ba89a0b186c8f34d018b8e1d543684c4f8b5a19023dbcc5b0dde30ea2fec7b70bf9310662093df1a02313a681c08905a5340667684391b0533ee00480aa99f303d42694c418882310267bc4371a55310667693df086e310267ac3ff080633ce313809505a509a63d9826899e316b422b4cef82164fb2676c4010806328e2f580510519319e30d91de985701ac444c013015102f66818d011112328c05e878d07fe089c201846f08e2117c6828c6719f2186c015808b23be0b4c2a98ced281e33c467793e5100620ec61580a9039607cc67a8405075e33cc1f383510e5a3422615cd031a02117c67c847118ce11bc682861b08d233ec8f3848719ee03d421c8c2a9a0722246518d0319f610d421f8cf7238630aa681c8891946340c2848cf7087230ac0ca85349a0722246518d030a06146c2954d03a7e6340c3c68227283a48942438cf90aae506aa0ec88919461e34118821f044e00240098047283a155c24384cb01f607d4057541da83633e42438454a837222465185090af207d42318c66a83304fc29a5413890e463a9f9c88919461104615843719ee470e023922a99ff15048ef4c0b8a362a1602384309113504c4448d0127ca1ff4402880310421f64445812f025a2a146848c0b19ea1d64a0c4c0ba386504c4448d0127ca1ff44108803111620143ec812f025a2a14684941b1a0a4fcc4008895017a302c1ff83f50806) (ReplayFast.packedGroup 6 0x4c0238cd90bb209f440687d90679229e05e8cd1052e049c1c7822d043e100461381a1114d1eee0938cd3017a0da41c7822d043e10043dd80f519a2309c0d08297114f05ec50947bb99a6042c05e836919a20a5c3dd81cb025e50343e88ccf1012208416b82790b3a0c7a3ddccd119be1eec2358ce88f77334c09380bd06d20e3c1ff8401080650d466782d716ee0d6c1b083b98d9a0fca0bcc10b017a0da4351831f104e1f64431812f025a13840e5817302f614dc6138c2b01ea337c235845d19d2319c66e402182f20ee4632802119d60d1419c833f19aa335ca068ccf0f76334405e83ff08060b5c2028b7d170629dc1ef86cd170d1eee66b940d199e087c11381ff19aa02f42018cd105ae10142838b828c2705cc0bd806b184d0cf6097812d039605ec05480f5184d00860bc83b918ca0084a068cce804305e4a0783b919c61a64632833d238632841ff84010662003408280190042098c30987bb19d2319c29b84e110ca1f6c45347bb82f2503c1dc8ce30d32319419e91c319420ffc2008331001a041400c8a350d7e1c6c64191b91429184e6718699146a1afc15c80bd04ae1e343ca822719ba155c30987bb0b422e642e785d30c521174673942119bd1eee38d87d70f7604bc27081cb0aca15f46724b99817a095c2d085cf0ba611842df8ce70b8233a251ac8ab0fb2229e097876d839602ba19ed40f19c61a642da8d03199e229c674833d146a1afc452885f09c214dc8ef8cdd0102184c3b64a358b6a169c38d8640903f1ecc3e8433d914e33a4a078005284e328419b833d19aa335c2da8d03199e338c34c881f0d7a28d4668481f915a207c452802b1a06333c05e878d044e1db43098cdd0116319c2a981f50152035c6688a33852e28ca3b6c8131a06333c3b680bc914f16d46818ccf281e338c34c80bd0c1e229c002942719420cf466b872b0d7e2294409876d8eda0b0a453c5b5281e338c34c88a711561afc38d8b98914f1a644534b9987fe1cac3948a1599ae2e6467248a790c6138429b846123be33723b6c2d719a10ee61dc8341281e02f412b833b066a1db44538cab1abe31d46aa8699021a50346418d0f114a183c42f87f709be173c2ec85111aae11ac230842b1aba121c6ad48a78eda0cec1dc83430682503c4538c61195e5034652830f194d229e3c2862b0f1a1d7c50a88a7021a1a6410f822718ee07ec64188a51156217c3ec84e1235214dc0ea857d1911229ea0688a71a22342c60fc72b080a2d22453c10d0d3202f420188a71a4e0b5c60f93f91611307e20084031609229e307810d0e56320c18788ab114e1f6444a812d0c6605ec2358663186633e46984a15990a35bca068d33061e345a3b6c33506760d0c64d8d771ace5034690830f1a790ee61dc8c95066a359419d8d75281a34741878d3a877349f41dc833518e90fa6404827a87730cec63b940318d631bc187c0bd080628520bcd40f017a0ffc200876d061e05e41f48c8518c204341dc8c9b0d560ce41988c75001a00541488267100a1f64096817302f601ac60f43b9861e1db40bc83e918c2503c642810d180a0ffc20086991b4a099ca1d880510061f64445812d025e1af435f82390771369605e8b95851e31ba1f4cb9507d11ede3db82669893006400680aa972b503c5ca87b704ce20143ec80ad039646a40988d5f02e605ec624802500d6364e00980aa985700946154d8d801a006405447b78f6e02f25cac401172a364c1d58173241d2e56a0783ff08022e5434a8699066200340828015017a10041d58173025a1f5c0368803189232ee1498266972b0e3ca0780bd08020eac0b98333172a0a3c4548d32981f200c8db4b9587fe099c6d28805100635bc3ec888b02621afc1ef883d87c22b521f4d40f197e0fa4655833919960ccc6578cbb0d3202f420083ab033e308c14982671006222c8d6843f198a181c3418cb68f87169c6c643e984ca0e3c3e18365017a0a44133880310760ffc20086ab0662003400c8caf194e10142e180a9043e089c0e581ff07d2141c38d86d08f87503c19f8ca7017a100ca0680ad194a07e416b850f161905e61878265281e02f41ff883d052205e465d8c610f86332c34c82671006329c44586bf0e362e541f980bd0f1a089c20181f9281a154c65e8ca50ac20b5c5884b95871e0d923e1c0bd0522035c19f8267195e200440e8ca71466329467a9435196a11846624179817a20f414880d7061e1db4133880510061f643e1888b1ae6303c0bc8d93017a0a4413388050fb22e540964d93820a50b26bec019015d2e560b98d7c82f3503c1ff84011b2631240868699235204b435e86bf02f20ee61cd83a107720f7c5ca4d93a81e35f46c98173285e36ea6c9c0f507fe1e543c284011afa05cc0968607020a45ec1988d8d8b5e18126bec401116d0ee635c940f062a0ffc200839b07422e545ce81a90a1e15640ee87e910660ee49e186970d7d303e05e829104ce20143ec87fd10be503c642810d025a04bc0b981cb181e326c34c84df196314442994c0f87fe100419f8c7718de48fc202839b163920f6187876d281e303c41e8c05190a318463a943b0672326a41ed40f017a32c4a1b943d1b1a099c3fe88031012222c6d28dbb189200dc21c843f1afa36a42ef9421107a0ccc6e08d6f235a11842ce8d9304f633d416b8d169b4b)))) (q (q (ReplayFast.packedGroup 6 0xebc9098cb50f1a089c27e85070aa6319c15e42778d9a2084201810b025e075428384fd1b6e1a8c190831f075e0f7c1ed8d1904ee2e1a0bacca91a8246dc40287d9057607541b6409d864247241ef86be80f700cc01d802100f60d8404e817527ea32f415e845f06d632d20bac7b7100a1f641ff81750576072c1dc436d8a0e352a15dc12f021a13f46a44175821602f43fe88051042217c3ec812f05760da40ba831e857713f42838d5f1ac209d62b1831882eb1a8c3c68227080213f428385531b6e158c591409d817a31c46308c7502160da414882670ffa208418f86a309fa321203dc03b004201ec6388c61074e1a7a03dc03b0066008403d834b013a02e40ba8d4b0c263534234845f1a8e50946a241758696503405e840302ea348469e828f188105d6085869b0e4246da05cc3ff199902766548ccb0d3609d465f91b71006222c35f83e30e3618fc65a868308ba32da03dd40d071e02f412b83f5069601ec6548c07194a3314665860f0d3646dc13a87fd10061fdc44585d70baa1afc35e871d0e4601fe3fd807d91621be203dc34b281a0e3c1ec80bd04ae0fd403e810b0172348460e8de3236e1ff440287d9025e04b40e58173047211bc2358407006e05d43d9807b00fe1fcc04e40b9a81a0f6405e836d1a3a46dc05c82ba86db0f6405e91b70d36042c12b87fd100a200c41087d91116472435f862f0fee174c15d836c80fb02f412b8c111aa2354c309826b00fa352423784fb1a950af665e846f198909a634d8267063e020e41087fc8067020c01d8021017a09a46388c6102160af463583e518ea0da414882670ffa2024410831f0b3a1a54351827d190a00cc01f8c7907fe100c28d8431245a16b400c82d287cb0f9434fc34b19350f960108c71074f042c05e869b0e422e5413342bd82160f6405e825708061a7c63a834b19361a6c1d382950ba633bc13387fd100a200c41087f70fb2222c190812f0d7e0af411c856d07ca2e0a393c23d266909a6a068269194a5034686810b017a1a7c687834b1a421a6c3908267051e342a390c3ff100a200c3ec888b025e4f8435f469f817a10041b48b2086db1a6c18f83210d7e1af41b4836d260a1c8c37c88b5106909a61348d23017a100c14782d71579184e220843d086e30e46a38d43004a03d4023806b033e0d82203cc5b287230aa1f2c31f06420da41da81dd266622ba1d3c0bd04ae09ac15dc69b02161ff4402880310421f64445831f0642472409686bf0d7a0da41b683b5047215b43cd81dd0df222d43f64269874e02f41ff840316622c3418b82bb04d10f8e30d85c123aa1904341875b080e32da13ac44118fe308a134c25704e609d413443a788022c821b5c75707c50c6608886a309c1020e01d802101063504657810b021e20143ec812d02e614d2087c0bd04ce0a3c6934083807600840418c7118c2042c8db87fd100a200c400880710421f6441d889506b60d8c18c83210d2a043c64a85c71a021b44644871b03aa0f9a087c82110263014087846128650c66085812f05830ebca198c6b0216100420181d507be0f6c6448461192a1d545d18b87063209de05e825707fe100c13b82750fea1ecc305807505a5020e01d80210105043e41d838f021602f41fa83af0c1e0f94190831b05820b1439387210d3e0dac13982d705ba0b6c03f8887074e085c11c810e87cb042c05e83f5075e183c16082c506420f941f3831b0c660b7416d807f0d3e1a843d581cf06d6472a041c0830c2602f42018d2305ae2c32309cd0d19ea50d46a284611aa1113e0028320880f11a465e43e38b8e06d630d8640821f0ebc41d83e304861e842088847107e085c3fd810f00fe1bfc0da43a787fe20f409440b98f2a1e142f78441087a1a2c62a8cf91b61020e05e83a70c26020c133828f281a342a041c10b017a095c1fa840108061ff440287d9025e073c0e6840707b62e745c1836b063209dc13a87f70f66182c22780b91a06020c60687e6880f02f41ff84010806101a309c0bd07fe100420183af080f2e5c5bf827315ad0e9e05e83ff0806503465283af16fe0b5c6534179909222ea01dc02118ca00ec0bc43a59116225a0bcccd319ae02f41ff84010806503466783af16362c1c1398aa4807700840bc8cd519a631941ff834906963284675810b0d3600ec45587d9025e072c1d283f280770ffc35f871b07e607e467291b919d211a422f863f19be3374341808b0c36339c22b843700750e96675869b02160f646328c09017a1e343c283f50e361afca0688a5115622b466788210fb20c7c190812f025a055c1da8239015a001c3df87e903ba1564234845f0eba337c66e80f50116186c6138457087200ee2438cd8800f095c03d803b000d09e62d285b50da105e666980bd06d210040bc8279074a2e741d08ba8874b334c0bc8ca104f2142c67583a509fe338a1d2c69b017a0da42008111063e209c4108863114a138435f86bd0742052c2848a7d0aca339213ccca1017a0da405e840119a20a5c5098147159505e66698c650f7631940bc8ce3017a0da4453827919be10f421a8ce719b20cf62ef8c0a84f3319405e8369114e0094668829702f2338c085840109420cf4309812d0fa21f4c404882110620c7c1d383a50b3a1a6c3d38405080e09e467592c909fa27c219ec8a7004a02f466882970066) (ReplayFast.packedGroup 6 0x244167533586ea2322998ca71276e2dc2997c5a70b460dd41d380150661020e3518082a4e7091493947158f121c52991c263265d01ee010807a9ae70a746b9531d847e4ed298cc24126454bb626192ec91934f7c46452c9a592236a481c23f120535962af8d64906b0ffc41a5313819e4ef2988c0c126314b8e0d992e281cf091c073528b89564a2a944c2412511165e2c285969b4b1ba46d2530f87be4f0a918c4ff24614c1e11e930e913f08fc983425984b2227a425c7ad10954c1601491faa36303248d8517f8b1a45fa97dc219044a03fa973c94f0952257a964c2fb12514ade4a582f9125149c60078011248549a63338ab2a4a310dc73d5239a74a0a8c1588e24a41f01dc30782c2a407150422c5201a5d20b2a8fec5c3248d47662ed85dd0f2d470e2b891c286e31b6c1b851cb811202148c251c78b324d8424251c389ca46d28e0c019001a03dc0f780a8a36b06f42a951ad80c20e5c9c851a38f1e1e2435b9242a26316c42d485fe9ebb013c2164e918c3e116a6f1c5e3085d378602582349bb712d425c84b71401372e1578dc7856a4ea26dfc24f018a08d26ddcdbb087e36fa6e0c5d304f536fe2208439226136ee6dd8ea3086e3a426ddc43d086a3a4a6dbc0bd052a0a446b14db3817a0a4c1478c329b6348d4145816124e136be2c880c9046936a612f84130bd647aa6d2c4fd2725240e2af927e9203240448185be9b3f195c2df48c78f5a231a6c3c0930a8a1162031c267238e018a6bdc08905a135de3c087890eb935d612888c1278a35be2c693488cf3068c11286789acb06ac6af41db847e076a6afc23f03b9357611e93109ab71e949c74d578d360c7a6a8c7a5048a4cc49d94d4f90be137a6a4d1a304cd351e2c88c889a8b141c2bc4d4395d22bbc2578af09a3b219c4584d178f4a4e6a681c5cb23e909ae12a826b2406227a677c5cb19d115ee0fd875f0af533ae0f992ca99d300a40584ce58d32043435e88ab00de1f648da4ce3a7ce099a66fc58f0b2210aa66ec5b50b4e190266cc089059d335e0fa858d19a714242bc4ccf8ebe15f2666c68b0991332e0a580ac998b13246c84cc382220c822f8c5f10fed32fe36d87fa997b18741684c47888210dc21e8d7b09e6311a65bc24b0f5a47642084bf3832e2fca65ac437023132be2208c44995712c405b92e6995306546394ca5804e064c650c04500dd3256928867499270aac1334c8f8d3231848d44c8981ea132a63ac2450f4a49fc629ca390df111f60e5847c989f1a6c35f4bf38a1248e25d4c159048a1e7c93a927e823304640b98c7282332ea46cf846102312df62d282d08aef00dc3d944f38b1e164451f411989e604645d48d9f0a0e117c6e544f3823232246e585091bb62fcc6498de1198632246e581191752367c2c7859108ba36bc26580f518a631d421c871b1b0e10ac278c5a3189d04662c7858d16fa36fc20b91fd023213c42798d4f19861a546f08c8f0b1a15dc2bc871b03961afc93491c896fb2fcc649858d16fa378434c8c891b9615dc2bc871b039607d46618c6102612df66ed8b7d191f32246e54b7d8b1a2df2644cba908be367a5f9cba908c6367a5e2c58f0b1a164422a8453003216d427c4b8d978a2fcc1808b8c990b0d643af45158b1a1644289c0950c4e116a23ec71b0af911ee28a851308fa11ec8e54c7f8a0e1d7a63cc3f10ebd02fe05d80bf0f6531de45a86f898eb13ec6df810d0d3231aa639c58f0a6531ae0968c61a4d21afa62ac76306961d7261cc14b0a5d308e1f88760981349f41b24c0796ee143a5d4c58d0b2247cc56b8c9308e6376a5ccc6fb1472164a5cbc2070b352e5616b827a96ff163c2c68105021a042c6438c730d6a13e25bec7550aed04662c7858d023128d651a8c9289e71aa42784119823213ca5bbc41723f92b5e2c6859114fb186c2294a3f808e10b251ac58f0b2210dc63e8441085a011c6104a158e2e071c1ea4a1387c20f7c51f49f18f421bfc97d48a7a6264c72350c6a10e020c8244bc5670dea28e493f488780a24ada41ec3ed245d20d63d791c090634804190480b807e09ea403c5e1074d1fd618c87f390c6209a3f6c70b0a9d1fa630e86408fcf18741f682d08f77187431e47b78dca16fa3dac61b08ad1c862d682888d3f189c22c461385663f3a2ebc66309a514360ce818d0469101e3338f5c87eb15dc0de858087cb15dc2c081bd0aad0f8e2fd86bc8773320c0e888ab0fb246a21d3c37505150db640587b486d705cc296431d80b204b218dc8650fb604b2160c6cb0ebd0af6049809507a90aee374939284ef16942d18487085e09d60098456810704441908083236d05d640987fd236d01ee03d8c70821f0a3c133407b80f60d5c63b407b86a246dc3fe8813104201ec0878c6b2866202405e8c7506d20a440ba831f0b3a1a54351827d190a00fc9188c7882eb098405e8003022209f464285cf0ba6105c3548c8f0b8616fc230861d1929043e05e83af021e0da41a88c74821f0c7418d859f000a0b1203dc5050a1a321464486a30222117c19083af286500ce01d8021006601ec1b1810f18e2318463b810b236e1ff4402880710421f6409781d50582322419085010d463212087c17504ee32bc087810b0ffa201442f87d9025e13f42838d6f04ea35c213bd1b7100a1f643fe8813100e05d413b940d194a)) (q (ReplayFast.packedGroup 6 0x172c1ec834706a60cec55982f916de2c54877865f22223dd48658b4f007a212c5b4403d88c2258c322884708d621743f7810b0d36120c23f803d017602fc3de87d1114a209c09784732372357419041779da6411481c82bd200a17143c786690cd60f64136835306763b540bb8db1118a4994966943b07320e545534db188e63c2a0bbd3fd0cbe1e3c3c08ed50b521e243c9817724ca0944966943b1b6203d44649107207a0da486d4db18f2a1e243c9878103422e846d89432a4cb28441838a2082ef2314883817701ea39ea462c3a107462a9a0bbcf7502ee2314a1d8387031e499421c90f6918b1b6c46286f9053222ec5538849081950ee58e8307154550e61258fd2a86f08fc7e954338456057ca16c08905dd509e93a859aa817106c28c53fda7fa0c041838aa0a7fb2a9c17e8b08a3a3092c7eb5045857a40e482250ef873e2d12822c5c5068e172c8b0910f06a60cec7d1940b21cd40e67dd90f116dd3f8e11580fa9fb749748e8884a9faf1eb4956884a9f7717d476acb47060e2ad2769c34705791bb637683030602277a376cb0906162762163c1f901590af63c082bd0dda0b1c3c48ed51da62d147dd84051fbe170c3af93fd1fc53eee7f485c315663f5c5a282af073a38745168f11832a0d92769c781058e16943c48f111f76170c3af863116920c042028b190cbe11cc2308ed323ce3f6a7e9cc530b353eee7888781058e1e247ef84050c620b045a44f118f021e247f485c30ebe411276ac7810f12172c2e2875f208a2d145b88b6f1daa101439591109dab1714877839f15650b1e1638ed5168a172c2e18fe91e221b2c5b84f118f121c6c1f093a91e2229c276ac2c71daa172c2e184731db53b5616385c30b9619ac7fc85a5207211847f942c78f121e043af8fbb058e3b527dbc6db0df10b1e8228b7127521cac5a28ab30b52169c3ca87890f260f8418282f914e2279c58a93710376093c0638fd3046a0f4c7db837702360cdc14c81fb1c5202948eb82c6a08b18c482253e7866e07ea76acfbb1da94f860239224a2a7197c2645045956e0c1c5a44ed58b4a3b52802d00513be0c1c4e3500586120c2c5534fbb8f121e043af8fba9fd728e42cd4fbb8b8a16943c4877b1fd6509c1838b7127520f847dd8a709fff06ec1e94feb9fd62acc23082f922362c5432f91e708e63c4a7f5c3071c4f18c455b4dd7a08a0a6475b477b968a18c45a446ed857a3fac9f091530dda3f8480284050f021e243af87930f1e2d145a48aa70e5a0d941ae82af05fa0a5c7ff8e2716123ed4464832306fe2cb41ef8a6703d6078417646ed8b8a1e043c4875f221e10148b08dd71bb219145a28b49168e2a9c392871f0dda0bf43bd8b091122197c3388b43095e2cea9f0c5c30b9640029cfc6db00fd4e6e24684c8a66b093c2648100a65f031c1775153857a3fac8a98607200146ee43e88910ce1454e3c487810ebe454c5b893a9066a0f4c0dd8a7107c22d128a9c5c5284e0c1c17e830922a6410c14c8eb51612277c32f80c716760bbc8dd8f35231e118c8a751bb81ea129c8ac51538b8a3f4c9f39069265e2cb41d790e69fd7448c2e28fea857b0af43338b6f0cce43c62fd8ab2a04f110473e42bd857a409c7f58fe10562101455350278f02172c3c4875f21e2454c8dd9027265b2acc2fa8ab4a04f0a6c1589026a377172c3c090f10f121d7c2d48fd307aa070c0df93ff05620acc73e80292659454e9d491270bee0c1c5a35127954e2adc1ee8aa4a1e3449c87886ef05622ad288fc0c72083093c0804fe588e6118476b4ed588e611842358ed51fca40e47f34faf811202aa40fc81f025d3b9e10c822501f52ce68a984631e712b461ea9371038602ba15ecad11672199c559829b05661694773904108d6169436593e127523ec423082bd1f5d41063c487930f021d7c5b893a90e563edc714933527253b9e2d285a31f5a3874961865f08e6118476a91e71fc92ce65688ee716723faa788c1bb06720f4a773c7890f020b047734ee981ea009405542bd8f12122415e84569dcf2b447f58789156e4ffc9cd8aa507a60ce456885ef0b993b8606c89c69c6b093c0fd4ad1887a1e243c085cb0ebe3b9c3338ad1284e2dc49d4829b0e564f9c82084731c6a3ba2568cee70cce1694559829b05662b44816846108e640ac81c8ee095a3169423084731e222b446f991bb086e3c3a568cad120723a0a568c7890f261e0456850398912479a788c5a50b463a1478891192586197c8f34fbb83763eea773c7890f02172c3af85a5223e509c14d942d27524f9c81f8e351dce118c19a939f207150b63c487810b961d7c88f85f9284f1e2455b939b154a3eec9ffcab727362a940dd93b6a7370f74553511fa23e110421b939b1d194fe6023842ea6b71c049ad4b3985360acc59c8fb4a7eb1a6c0858320a7cf169419a9392a7c34ea419c9392a73744548ddc48d23753f4e2d285a327353eee19a83d2967316942d18e27008a4b0c1d382e927263f4c7dd83af166e17dc59c53c3849e03ea9dec10b1aad38d62f787890b9600b419a83d107a602240dd80a701ea4edc14d82b31c6a4ffc71b53b7956e293c1f08aa6a76b0c145a24ad1919203d41d48ad0a7532dc459b83dd16894e7e3c482bd07a20f4c16781c70cbe3a429cdc2e90512004c16753938f120f441e982e92693) (q (ReplayFast.packedGroup 6 0x40140d380c70cbe0af4338803c91371bbc9bd46718c562cec2558aa70bf2168c9fc80550b56191476a87a30ce2226c4278f2b24ca094421190cb08853cae2fc84ab16860914795546f872a3edaa36c4bb1626197c2558b4ca8d705649c95469864620f2a33c32328ca20f2751cea305660a9c710546584460e329eac31506462a8c950c15706e10af60d3865f2542401401e85c10b460af48a980fd1b764cd40578009085d4ede18a8370a76b0f6c5274ea39ff20a9475152a18b4651840d3865f254200f29d4cab10bea092c795529b8f5a4a6c425482f8f4a20ba9c9c41b270f1b6428c52a18b824a829bfc83f109520be122882ea63b1ea42cd52ef8f52164a96bc21109094a862648dba834f069c9fe8b4505f22c528ddc5f51e5545be63b8234a27712a48e8480b90163a92899d18902e141161e38234a0731b6c1cd86f89e571ea48dd859a96b7159c5ad403d8b5600f275ac7ad25d5359608f82349abf1b6c0ab919c973312bc9c648afa2de3c342308f0491434e1c29a48998302466437a485382de0e2a1f4c3e90ff9213675a84392275202e21c91328b2f09242cd84a78f96038a23ac5d9101506964148372823b453c2318f34807b0474802803d034a2d1455982f905460a9c1528b150cbe031c280847516d111fe11e83e1115d06969fe865f034a0c1c59d803d054a0a9c1519005018e047432285010b2e499412880651bc6108c8658b3f094e110c426847f10aa219c3b5928b042214622cbd3fd0cbe031c2808b3b0c8a165c07f915327f9165e2538237049e03e45338b430ad21ea49758599042221dc42a8f2b0905140626480fc834b401408e81a5156111fe253884d109e215444d847f08c219c20d2d3fd018e197c0d2850104a2132407f4501871e4ff432f8aa9094e031c2d28a11207250ec26480fd01fe478c44c8457008a4dfa0d2d3fd0cbe2aa455380c7099203fc128824f1422510c1ec81a488eb1eb41258b4f095211d4516825100ca378c211904516bd11d625487ad049616943c792eb288605440ab83d9164e165c9d4832327260e32211c5a90b4e1e543c9878f02ca35d42938529271213da0d3d3fd156506960c193b6823b00f408e82a7054640140d28b4516d20be412587ad162a197c5a781a70b2e0f6423a41a7968a0a3c1518422834b0a9c04b830727fa2d0c32f87a9167612bc28083d9034e214c06385a90b461e543c9824f014602940f183ef046a4ed40d24501860e0a9c1518501034d11d6206884710fe11d43c487810ab21d743648b588b2f1e243c0875f0ec61ae42ac8b6f27aa165a429ca67047e15a42cc88790fd6357c0d483ed165914069fe865f167612bc3d487890f021d7c3b186b90ab22e6476a442385f22c5432f8b4f0f5a092c5b885a9084629c41f0856b081a211c43f8475894a1662211c2f9162a197c5a780c70f5a092c5b88793049e028c05293b5164e12942b3859910f6220c41588492772212c5af93a902d24dca0d3cb4927fa197c59d84af0f52191431885670ce24bbc450411da00a00f455993fd0cbe2aa455387ab012e2ac4125811d034e293c950946510f21fac6ae8aa507da060a0d3d3fd018e16a42d187950f26093c05180a5276a060c0f183ef046a0696a2b92e8823b4ff432f8aa9156212bc553824b0f56025c13282550f12191455b811d149e4edc2b5889f10ee21e442a87eb04ce359498e87fd155e083c0d181a5034e471c24187b3088a108c2ab855525ae2ab208ed3fd0cbe2aa42578aa70496031c3d580970b52169c2d287950f121e4c322824f014602948f386310ace166443c887d10a6224423a8671088e17bc55785cd037a155c11a8555023a14040b4922ca5431e243c0855925415196a3286c9155551962578599113e15646bb8ab6910b1bfc44253b58f2a1e4c8c09373046a4ba40db827f00450b0618a934c83071e243c082c082ff060c103817e8ddb1bb455989e705f62c52802d00515664ed44f35463885e033c1775461a8960144a2fc65f1bc5517629a853309f6149aa2dc3bd06c1516615882971f6519be33791090cce441aa2bc04d05155156a2a8e7b053638b2a2ac2b305324092a29c2af052e385a813d027221d4b8612192e0a883021ca204ff5811602aa76ecedd08c63fd2a28c5351b4a14caa27d3db23ad51360e383d6a8970144144543d9c2e0a6c712542d809a50f28cdc6db23364c6299ac0cb285944463d38243222143be121826c9fdb3fb47104c77844a31dc1774e979d2e10dc75b4fd7809e148c218496395fa3f5c57142bd818e197c99a403d807a258c15e8ab316de43bc5b78ab30c0e17ec7ef54498d2608d2a23c7a5288b09142cd48898012222215ec607057a0d2c01e85cca887129405d544183c6029aa1fc15725d550f61bd828aa5434a845555433891a014421753db810e078c057519580164652986d30d10b13fb621c8feca37305bc2995111a7324f6c20650cb8f7a0c1c59d841b167d1ef63de8aa8a08b4a0c428c8510b3540e61c98397154d3eee5a38b1d271a2d0a4b1c03d0c0e3eec4b190009da722c445d882910920dcc103840c92c74ff432f896298ef0f0404892e892c719ac2648ff88fdf0f0416847bd88362ab2334c061154d05de3d28fd2807b05dc81c9045057a00f45a2426d881a02fe63b88428177090c7eb403d8b8a) (ReplayFast.packedGroup 6 0x1b645b7432f84961eb432f8655169e12a43b58967242e2acc3c7816516de43c41cf8fd30db60cbc5934baf8012004c462c1e5015d21765d78307168e197c5d7830716762d0c2fc82d528da195403c865d0c0623142158b3f2196217415182af1fde33a47495265864e0e2242ec6d90f523f4c37c82091172217494548c5975e0c1c5a187a90bf20b54a3688c50caa401436f8251018e1e543c98165104a4994a1d83990db63edc7e988b1040e08fc4148a6706e64dcc0dc827125d1499636f81650caa40143c7832f865e0aec35a923987524b325d7cab1154e092c3d5865f15520b54a3688c50dbe195403c90050ed6191476a90f1263a21ec43b8869116a2154a37943b02c60cbc55592390f7a51c455648c58caa40143b586590cba01e45d785bf060e253236fc65500f240143b586df12ce28b45a288c5242d2e66012806e918b1954559839d00c2197c5a7878f16d212a43d692eb02a2055c0ac8b2716be0cbc29386a928e91b7e932865f05aa51b436f83070bf201845a18245263a21ec42784430832432c5a3865f16761954802876b00f22e64a1d923916791b7e16a946d24ca195455886df15690cbe32c865d0cbe1e3ca30842f265e0e34009832f05a11b7e5538243263a21ec45a87890f02191487888c5057a02ec37b862b0e564fca28bc6df02b61e243c788691056145aa4ec32725994fce1ec86b90ebe2ada9dcc245261212ac43d534d88723fba03ec6d910ce01f291cc2bb082e139c90b50f18bea43c23b5c26104be4cba28bc517269a135418a86b68df7166c43d882b116a4ee414d8fb68def1bec3b586f6975f24a4495921693b31b6437c453da4720abc9d2415d85f22c3203cc03d00f21954083d49d156101e6a5184b50f4a14f401e86550b461e3ca5b93f313b209442fd807905f20e7c1258fd30db61b645828b0f02c60ea442992c3051206840048013009204fc05780fa80f352dc01e86550ca614f42fd87a50b0a05cc3c487810c8a2c2459d894907fa0304a5e8b490c6e1b2c0c18baf0eba0f641f6823f0ab22cb42cd91c7035221ec43b8879083e106c3df88b510aa1fac98b81db03ba041c03c87b902ba0e647db54bd807a194c59d8655161214f43d28645167a159c2c9887710aa4b6c20d94bb8a522cfaa5cc1bd03f952de01e853d154e092c32987a50caa19145508aa90b3621dc42a92db0f7a52d62948aaaa96751fc346548ba91612a417c8b3aa9634c4455754378f4a50daa56c4a914d14f564f082fb155514f629e803d0caa4f52a41c08d059d14f601e8655290614f431b86530f121e04a5985c30ebe1d74a4f83d90ab22314a568b43167612a4a41803d0caa52cc29e86370f121e042e1875f07b21d742ac949f118a52b432994b1167952cea41803d0a7a18dc32986550f121e0434684a10a6a1b243af875d07b21564a58c56f293e2314a5694af96862cec5a0824526124d8498854ad85f23f6c5585483807a14f431b86530caa2a84584839d16162c4ca4194428a7b00f432a853d16cd2d865a984a316c12d9e58c8ab705f22d225b0cb610a69215e971885726212d863c486450f1e2dcc5b68b530f4a09142cd887b10ee21a442a946b26224b6c98b8b6116ce106422284e52957155c1118526a35b055c8d65275848a055c93a52f18182056c97854a98012004c12780aea94f12948e3533fa67e4f5a05dc3a101754bc620d86df25e152962999493a92614d2a51c03d0caa527a9ead3d5144114f601e86550a7a527aa50ccd9059e023407d549f956a2d1c17c8b16a93b2c4c17c8b42a9370a9c1478e32a9331e7c97554978ac2159c5b1549188961fdaa44c4b509462d32879d107086e43ca8dfc3e114dd14f601e86530caa46fc29e53ffa91252428dfd3d527fe46fca4acab1290b0be458953ffa91e0be4a4553d594220be450e51bf84961c6c3c488c5261202ec43d83d907ba20aca4282f9154a4ffc9ea83d28a7b00f4329879b154e28845a18b3b0746091433491bf0bf612a459f859b271a4dec7e9887b10ee2c741068771109e21ac2218419167a0aec26a84e51682157429e549389ca0aeaa48cff9051e40f2a47cab1291b12945545279a58649e2a45cb0b094a2c4aa44c2a705363ec2a43c2b305320a947d9548596120e8405d83d907ba0f845838a6103760f4c18a832325422c12a41c3d9030552062b992ba9b07360c37a547f8ca6132aa3ec4cb0d194c263d2859a81c74c240715275a4ea1652a3dd3f328f627664ef82f913b151ee4e393f3a7e60c1417d8b08a8f30c8c0c754778882419aa39c16f07194cd62ab84fb0b0137e699a92e88957055c3f088b503020acc7db44239bf2110479442bd898246ea01ed4730b460af40d3865f27f200f480280c7095601542d58ab3169e2da4516824b0f5a12a4128842316be106c2cd887b109e110c2fd8b6e807b069c32f84ab057a00f42e385a327f251cc32f805515662d3ca3ac39d048605cc5b487ad0952510c75a8151041a055c0ac8b2716be0aec26a8b690b3621dc435887b116a0f643c487810f1e2dbc29a945d0bf61bec27287611fa62d945b887710e5a14f2a39c4ab16894bc69788484a8e3121436c8211281546fe0ac946b237e06029d4cb7114e23cae2b583e11fb519c62ba8760895719c40d3865f060e2aa4255803d0c5619149d48ed48ce3))))) (q (q (q (ReplayFast.packedGroup 6 0xb3247ec6552945223e32a9152910b0fac1958ffe909723f41cd89728f7f4c2436c8c528d871e3c0b786590576104c90b825f04c60e3232cc6590cba1e3c20b8ce9242e097c1c646959c620a947d846718bc650ca197c4a9083619c42cd42d9865e0b64a4f4671a6c24b6a277c017085d0b664a38653065e041c34a82d9109619c216cc4ef0a520b6234ad48b291919c619787bf0ca2194c32780790c8a1b0c33894750d29212e16c878f065e1944a3d884b00ce067c96188cc90970b640b1832f09de51ec1288147111d1efe59f8aad05f22c3a361cb0916762cfc9788b1c8d6f04d40d04695960a0be455146718ce253a42df4671927e0be4495451787525272281ca6105f2299a277c32f02b90c9e59d8447168105760ae8aaa85b34ff419780790f121e0432282d9145a287447788f1145e28ac51086532486092c5118a25064e281c27787a50b0a0ff451884a90b3621dc42a92db0832106c51384e723860aec5148a1f0dfe32fa193c6531446288412587a511de23c49218789064e3a4c51843279442092c3d288ef11e2490c3c7856b1e5649fc1c7839510f61b1c50f8869064e49947f791a302a2289c26a93b085b30cbc16c949e89df15d43618c2285b30cbc08385170f121e0416c83f10a6a13ae366867085b3091428b94d127fa0cbc03c84eb148a13bc16c86530a061adc34a8a6314d2055c252947526124ea453546958d2a1b3432987a5048a1c6c19787890f0222141ec83db0ec215642b7927f10f621dc3f0882b116a21543df81570db605f41b886f502160c848c386be8f7f2c1458f8b230dbf129498846b78ca2194c32783f712c2535c0ab86b7248624f448792e70182509a35bc3f7127e244406084a5284d140e32983f70f4a09142c287890f021b7c3628a6d07b21d842ac927f0af221ec441882b0a061adc5328a6314c229a40ab837101820ec43ee46b787b62cc2281c32b266d0b661fb82450b0a4ff41978079162a29c45938b5902ae1b34a5b83d907da212c8888b37107e0b640d487be89df1e941228b4514ce2cf4945887b0ad249fa275d3fd065e01e43c487810f1e53a427589470ca613bc3668b33064e1adca6f83d90ec21d7c281867d06c62d2e8fa80b1005203f2599c6510ca6193c1d083f712c2490c20b8413127e244415d80c1094a25640ac942689df1e9412287890f021e3c53683d90dbe1b1419387610d6e156426a927f0af221ec277886927662d5236fc6510c9e1b7a536c6530742510c5a54947865e069a275c7890f1e2c245a2894d24861b1419386b7167a194c59d84eb095252ba442d4d90175145e197810727fa01e43c482450a6a145c1d0941f168a2d24a7094c72999145e29a94d127fa0cbc6a88517049e052c9ad94e50ca62d84197824f02964d6c03c93fd14da1e942c2864526fe22144a18b33128d4dfe3d2858512822514599c6db07ba4dfa442d3fd065e093c0a5935b29ca194c03c8a6d248622141ee8b1b2912055c122947526122ccc9d4d3b710f54d6e0dd94c094db1e941228b4516924a2c2b394d4910b1e249218fdb292e15649f945179aa214d49fe832f00f24ea4329851716562d2453a8b1916a60fec0ab80c12959145e3d285850c8a539c1fb8f2b14c6244448781570db6490c28b831506560dc49ad8a648a2f243c48892430d8e19147f791a314d613ac28b888514d9539e3d2824514ce4a2c2b594d49aa314d49fe832f0f123544a6394e516ce0cbca748789298e1e94122858500f21914a6694e7082e104c4a382bb07ba256442586d907f220faa74d2b71279539e3c494c7065e01e43c79243064e1b1c35b84eb292e0f7458382f91549525ea4b8fdaa99b1e942c28645129625342b38b2d248649fc19388771fde5332a72cb4516e22cdc1ee85671fb52d865b08b18a9c70e241c3816b0511354629a93fd065e4ea46a88b66a95b5224a134d518ca601e43c4878f29c23cac488890f24860c9c3638fef0d6e29ac26a94ad1aa153863d282450f121e3c4a5894d14ce490c2b583270d8e49fc7f786b710f62cfc26a886927654d269a483d2a7534ea45a254dfa91202ea9bfc3f926fd5336a668b3e82bb057459e54dd83860b3a749c569094a166443b885526224c5c51484450ade3a4aa6dc22b020153663299488a9af250c4a09242a9ab21ec93f54d3845603faa68c32f28f54ede41593b71fdd509e3d282450b0a4c248e8942710ee07343df528b9056252c4a68b1d2486055c9458371167e0c547f753d5a7aa2c32a67c1650a55076609381d8a7fb0cbc9fe54cd8db20fe2a65c5b70cc153063c483eb26e253040fd54c98c2e18eaa63c1bb07d6531619183d2a987097c1318386a983188466c4a3994721bdaa5bc7890f0252da63cc7890f0231e2a5fc33b0ebd52f62ed85fea96f1d7ca51c6170c79367e32d8d9ea8eb092c3d683950b364a2c43d547186560f4aa36ca7107c22dc29f9c4eb2369056e0ad940aa71f06ec41e407d80fa51aa945c8b50a2e1ae49c750cb869e1d7a7f7c7890f1e139c36386b69d2713ac2a74a45a83e2912674c263082e1ad42df496b91de23c42df496992d225ac2df4961929e25442df485d92be25842df46df92a625542df432f8caa01e480286df10ba2d145b486550cbe2d3c32284a90f5a092c1978b5f0836166c43d887710d2215424282112816) (ReplayFast.packedGroup 6 0x2f341cc8b9ea9eb092c11f8a56a563422c2208e4ca50f2a9c8e88ab092c74a1c4b14df59bea10dc6ff513d888210e489e4bf18bf617e45f848a3891a140233ac8a30ce9263e4c78b44a50f4ac49438a58a5634a1c9588ae0a9e3454c07e549b807e1fc2a43c15f249950f6a43949b2879538655e8add06022bc27d9cfb30755536e1cf8399163953361548e2aa93b0d94a4e835ca3c30d947d9c37506c5385e7d991e11c4a385c14f8e1aa3c3478415582911c6547868f08e7a9f67533415a829d05523ecaa66d4cd1f560a847ef54cd855a0a4c812539b8bca0a228f0c2951c5939a634c869b1cd13fa68f08e5b1fd238628f0d39b23c23ea29cdc2ad0526405a6e3d3a51b8e40be72d82ab1c3135f60068d7c9fd30ab414a8e2a9c5f1a6435f4e1d9fd23a2c70e82951c5d3fa68178fe905423eb2817c293055a40ba8a9c2d922a53946a66843f086a39428a9d4db22a653c433f939b0ca65224a6654b7a96e11ac8f254db8c0e454e16c9152a8bf071c41e5153a9e2454c9d6939b8ca6536c6f183f126ed454e9cd945f22a6069aa2fd39b0f2a36ec2f194e1049e517aa79c6cd0a69517e0d3937728bd4e6ea72939b275953c63ca94ef0ca2194c33d867d1b765384a548de2a9df474ca51803d29de1324a7254efa3a6528c01e94ef091a4eb2a77c03d29c953b61d481632499474e2ed91d2979713eca754b8597960bf45c24ac195fa0c0456054eb875653a615d8532a9cb5394a73ce55088242daa72c43d087e396aa70d15f161e04046d78c22a75b4eb472d84371ca14eb622093aca9bf198431e54dd8a6a14ac0b28526a9b7194c2098de3002e060e3c487810ebe060c3629242a9b312d425b89b2a9af2d144638b68a9ab0eac1999472a9a739dc2209106a8ef0fb40e44e43a8ee391421e8e42a8ef10fca3b54d1a9a23a2c21e8e84a9a3110421f911ca817098ca055031807200dc81854cf8a6a0944a4553f38d6a4fca642c7890f020d4c642475986b61d641b051239d1a110489154cd9caa10e484e54cba10210e472654c1a14610e472e54b7a14610d485c54af8d9617325a7c4b709462d3a850d0a11777427421b90b684732eec11c4b338f121e045994c558f121e0462a548ba99e06821eac3ed07a946ce21e90f2847346cc11c4b378f4e522c208498f966e29c233bc5f50ced212e425898e83b706ac2af81daa95b1eac20853619df21bbc77e484ba6c20e8442546758f5619d2a55c7610a120d92275c3f10f121e0427550a1887a10d4850549f8b8218f2956d2ad239d527608b814ea92f10f48454f1788723c5a15ecb47168646cc15e8b44a50f1ea49434595992a1652a46c3a1072a23d2957c24b15371eb49574a198c8a1e3c54d8a18a1fb43f45374b3787b62cda87ec3db16693fae0e482349acb492ca6e922e9537211444890fd1aca1eb454d84c10ce92a6e2b48a9a94332eec7f5838f143229b491f8a032556300287ec847108a21fc448925d1acb30043d58d649fd710443d58b6e9acb12dc33a4bbba366090c11e8a0c95032eec1ee83e115012eee5dd83db153113a629a84e90a652ef66b28330953f0cc41b1498f931e242a541ca9f07ba0f845414a9f953e0f6c5de4b9388c643f230fc7a51fd6356a185c61f0912114a181cb9306160c0a8a6c56f0eb9037606e84712299522e0bc86f6a8eb3c1c06c8e76a87300fc13e54338a1214d2468c14b040520de98788370f362342a13c63127ad2f3e3d38bce97270c0c17f8b92a6130924984541f8742510a4fac24b0b3527be4f789f4a817359401144a7894e16629fec5710a691efe3d287bea7e7048c27b4e7f887239fa242c4a90f4a121289ad13508723a9a9f3c6db14094ede09f9232970f049c1b04a6b864629ac1e9430397a60c0c5c353b38db60e5413653b187b2049c1b252ed804a01aa500c249140128163d3943894031e942618fd280a7109c02945978f4a017426192ed0422165a4f7c9ef06022812135c2d704d527b64f693b306164ec24f6c9ed14014ece5e582ff171d4ec61818b8493db27b418089f2a7530f845324cc38d36330a7ffc4b51ffd4dfe3c4878f29550b9606082e4a6c3212c1ca88f6979f1e6c5e7498f931e0e4c4be535b88be11c4790533f8aea14d299ec12305754cde2b5933ea5e306ec9f383d29acb1e543c9811b1ac936c66d8910e90a321442214e938f4e10325d8c4131d252a1e5438bb107be2f3a973c5e308653a4e20a8e9325af032424c528b8f4a1e9c5e5426d8f4e09b28e1c0c500a543be3d390ee952b15a42ad8a94a367092c11f82451415468e2f1842a9fc7086c7f1516f818a05ac02946618b4619828afc21b29b508e65218239150d19862d286609fff128c4cb46c98d9235da749c5b1299538c660091d117a1354630f8456972f457c21b913890b3032426444858db2106c242885910aa21a443b8b97281532fe3ca879318a7021c042823485d71e543c982e905d645ba4a3c7950f26251ca4191b29397274425489ca9847012c21745198db2106c96b8518918b021c4624b6181f6031c0d34b55812208d235bc15f0d6e008a599c75d06aa1d8a591c33b07ad2c7e0a1813f015d2c560ef80ae961f086499e4a6d864620f4535c223071129a63cd856724fd29961d085691fb5291610d94d292e705441c64961882e4f2c4d849478c42)) (q (ReplayFast.packedGroup 6 0x2ef430245e597620c2c5d78065032a019c0c58251007a0b6417687950f1e31dc2f2825d297e2ccc058925f07121b2c63c888f01e235d43c487810f26232416c8cbf0af2432c27d8c5508e63be22f2cbaf0616062c0ca8bb118ee01940338251007a0b6417687950f261e3c2f288cd111e03c427582350cae131c7489501274e2c847f2465789d61e3ca5782d9099232fc244865729ba1b3462a8759a02e0a447e546578cb6195c674875901b932fe3c79502911f03fc85080c91bc51796185806504a21794961888f22a531de185806500ce09443ca879301da32fc11a8c7704ba497c01193c71af9315614f85fb18a9432e863829f203131de18580f501da01940338251007a0b64850841328164f6c1ad4bb186162ebc032803d05b2422c865843709d642025d7c03d05b20bb43c487810f1e53cc29a85330eba13ec5d78fe9116e214c15d8a6d8bca51824b1c8cd07160094522465985221ef2176d1d312c600f418582bd0f2a1e4c3c7865901e203e4176818b032a019411a920724e2047c13184eb1762105c35a8d7509ee14a45bb44eb891a378a176c7890f261e043c7937d185e22dc29a853314da214c0b784eb0bca518496182ed0a4e13940e44659a3a6258c01e830b057a185c3c79227032a481c93886590ca2194c31b93f919d22ec6a6e86cd0a1d196601e830b23a6258c913818b04a2185c3ca865925f603fc6d780c729bd196601e830b057a474c4b19227032a49c403280670316094416c87950f261e3c0768cbf046a502c8f1841708262ec4a6e8c770d9a1962938c35b0eae0d82913d1d305b21e3c45b853310a6478e2f294612141474e33d91d29d231e3c20a80931d22152ca0594dd0d9a0d824b1c30b12c60654128803d05b20af484590cb01e2478c2f294611c61478e33e86170f1e4b1431e8bbd8b4e1b2c1b2836107da2ef24b1c30b007a0b6415e862b23c6128433e8963211538c621b908092c70b6432294f30a6a13ac32c823907b2258c2fd85f91c61478e01e91e2a40f1d6c3aa8364a3c70b648655109852a403a865d4972109292e1ce839f14953fa684684731dd93c8e8f1846b1e452e3e5c7846b08e63c1a5c7d10908da3c32590c2ab0522405a361c47108d23c1a32cc7890f0252aa01ec03d061619547f7878f0cb21b2c361466181ea1a3232cc30b0f121e0432c875f033e00f432a86608d871b14938819f171e489c1d54659807a19f4185867b0ca2194c9fc82d9214100f6185819f29e600f432c87890f021d7c32f866186163fbc3c792068cb30c2c0cf865906161b3401e85310d8a1b2c1d5816f0d863fbc7f446598cb219840d394bd06164bbc94c4659818e1e243c0803d0ebe0c2c3ca87930cb209440c483a9046a232463b465986161e243c0803d0ebe0fb406390cb26fa4ba430394af06160ccc32c4b0d964209cc58654ad901e210a791c46d08ba3c8a80ad3ff2029513e007801700dd4bbe0238de28cbb1eb4572403d807a1b2ca5142bd8052427a01ec65d25de474c30b862b0c7a00f4a5687890f021d84275830b1fde15640cf82bc943340b4a278fe6857b0e3c322878f0756519c15e8cb7143243f45b485f5213152b6185819f0a69513e14a911ca50b06049428408a737178c24893f89fdf01149cd465d8f1e0c2c0cf92ef0c2e18f42d192c3240d196632e865f27f2067c3c487930f022324a1694eb0a6a14cc7f78658a5df185c31e803d0616197432f93f923a64a6626490a0a40f53542994f1d88be3c7276cc5630ad22f8a76bced908ba3b5a8a9d207273533966729098a13f17240584b8b85f20c1c5c550159f8a42dc14a901299cb3f0414a9010975f0c2c07987950f26009403791d70f121e046728baf0ec13396185802500de03cc3ca8793289d315680d8f4119ca4052451d0c3086e427a185cc5522a6228ca1e92ef299e194c32887950f260b64a788ee71fc60c2c128823518464eb2185c78f0a6a5174299856f28c2214c18588b7115d3156451865525320ea45c2915325de31542ac90cb071e50f416c80fd158e1284a7b5299a2a6228c94c943d8cfe03f2977c67d01f94a661c788a322a653c4250867d1fc63154865855925322b1ca6b52998ca21e3ca30945c9fd31e243c0878f171e0e34199875e95970e545654dc7847a19d25d6c33507192e7e5cf8391073e2eb264ac7a9192a4bba5c7d50507552e162f28286959f2e1417c8307171d16563d48594958f50f47f44a53958e0f6c5294ac195822b8255ccac915720c0456746758cea52b2642ce4d21160a8480748a3914632142ed85c50c053216a7788a3219652fc64291530f1e0b647f1924d071222dc95848a3a532228c30382d91b8d4a668a980fd0942191416c8aa715662ad455887ab0bea092c94c54cf8f121e043b1875d0d9a0d5ca6754d785b253da451d50729e20b6430388a329de31541c7915309421564a6b85f91df2132424484672159541ea7884a105b253bc62a8559071e53da451d4f129de454c30382d91cba431c21d88a32145541619c838caa0753f49629501954e53fe55a83951545528612880fb018e5282a7ecaa7142253e61d08ab4a97f1e243c08343297d4eaea7c93aaa1971e243c08347219553ee5518ab114224e3455a54f99cba0ab47e654f7954e231c55850fda1fa2d0a955c67525552f362208df0973f) (q (ReplayFast.packedGroup 6 0x1ac2c18db90a3a15248d5863c8f6f305c2c18585133e1eda4d1c5850b122f8460e85870b0a16245fa8451134602e420a843d00d6128460284b913fa31ec2df85df192311a46e44c7b8b5e47745428b0e983b16242c2858b17b1124603084909833032424e44918746315a05cc0b9092230162c585890b0a2f6425b84b917ee46c44fe44db886a3612248c0b9087a162c2c185890b0a30142a085430a8a2f642498491097227f426d8c7b1b7a10f460e85331982306263dc5df1fae08d41288532983316142c484b913fa1284936853289b710f43c28c19150a136a60cc5830bbe179c60c8796980b02e42c385890b0a2fd225fc4b717f102e605c8ddf097e3014601c09308b112fe2c280b90b0e08742c58bdb0942086c25f8c51093a10946ef806b0c0a300a62bc779041608543b7919c98a31e3c2488526897f02e42c585870b0a2f6c10e84a10a3613ec24e865317f215e425f824f21e5310e29184930469301605c8ddf23be1164047846d0b06301411a8523086a31ea601c43d08da477c64847db887e314226dc43f180502e63ed84151bbe01aca1780b90a5215bc26d857108da10d421f9211236231ec6158c428fb702e42b8942f087a377c2c18c1908da10d421f8c911b0a31442918c9c89b710f403584a10c72536426d846b1bb1136e2ff94bd235e177c6f240b9a85e01ac21e8ddf082a160c2c2899f08d611b405c84db0f6e376205cc58507fe301460d9435004230346088bb701720ebc60a44db80d610546ef8585133e11aca1785410b06136c3db8dc289b701ac20a8ddf0b0a267c8d78c1d08da11aca17854309b621943ed9481192e315c2c081cb03ea46a46634c5788da11ac64b85410b0645fc21f853529ba315c0b28c9ca90301ac2c2899f235e160c8d58beb896e2faaa17c06b087a377c2a184150b16160c2c2845723ce006c235846d192e324460291af235618e42b78bd6a35f177437085be9bcb5204a2e4ddf9bbe11442c585851699377e2c3858516c5375630d85be90c7218c4554b5d8b1216145ae47b78c7a190432987af0e161e5c37087b69b4f067c6c7c02900dd01ae0358c1c9adf00aca8744db8b0e162434c84da80d716942d1806b087e10f421a8c511b0a4fe47eb8047150a146c6de8cc11b1e3064236846908ba32446e48d9d1ade15148ef4cc18b121a642c384db10ca1f6c0b98195285e33026c7d2ed08da32426b7c0f31b5d327601291df0926022c2a291af04693176045802280d7170421f84350b5616a42d285a308da11ac22e8c971836362462b8da123ce124c01280471fae477c04580231ade066c079806a983b307421e846b1bbe17046f24c1d983a160c21f843d086a11b4234846b08ba31746ef8d8f193a37546f28da70bbe4f842488a850c36319c29085430f2e46ac3a78638aa2702140458860aa23052c057550f83e64a4218fc6a3063d54363d48598aa171cac319529b84964a6aa84c029008a01b234fc0950d3d541e0b28d7524d9541626380c7232638960288e24aa070fc43b2534d80f245ea8b2d1650519387e70f8441269938962f5842e9c3f389421b8e1ea9bf19548c994df05e153ae2d685a50c095126a2491928197004c065828b23251ac68c794eb08ad1ab635886ad0f2d53c637087970d62149a9b2c3c326c953be45f82d0a9d7032c8c254df81960b42a6bd2250bbe308c0289192a99f178414554bf8d4e1a943cb54b78d3604446ab87f309bd52be09c814924c1076e1f081da8cef19dc3bb86f8a6cf104410888430fc24d9aa55c4d326954aa612392a88f9f091c05b87ab0c8e12cc3e7548184561272954d2a901d14d9e1209366a8c3025c0fd5041849e131c064904101fd512e1278e350eb607f2820d041098e03248d8865310c21ebc347869118ce177c605917ea083131c0649040a81710041d588b71b6e33529f6c1fd012e00ca630d1c90d363182884c3eb26e11d66884875905560a7c7d453298856468c974c5e70f2d43ee8ec85fe9cff39fc87d413d910e0bd432f91a2826704f4099840324c208d40dc92f4a5b74f640119261008a0bd2812c28f05464092963c25f05ed206e90d82f68cef1e8c33b42e38b160ff4326881b05c546860b181a08253468409444ef8b6613ba956c5af18454a862d193eca53301b402080470939442684591091f7d4a2e218804b10c149c6023806ca4cb110472c525f95e617d45784cf799ee34da05fc0bf0821489e3118452a3c7186431d51b38aea1d928a9c7890efa1a2a879c4bb13fd432e3d3903d84964ab2748c7890efa1a3a718c7ab258e102a52dc5df0c0529465288a5b0602295a52ac3dd14a92f4e1fa8e350b012b560e981d71eb12a1e52b8ae707be2b52540ca81150d2b3e3d4879f17a52b065678ac08ce717e43394ce982be35d265fcef908c642b263bd0f3236610d487b4c55852e0ac481e4ac5958a0c045724bcf8f4a2f3a1eac70d07a92ef63d1928a97631b8c9324baf87364a82599c64d25b5145e3718516910b1c444424b218e165202429c6e910a5225e2f5944a88f7162c23d46578f36225a2f2c15726510c2e3c487810bb6474c447875e85db38c4845403d85da17941859305175e09440ca803d0c0e194c33f80ff05b2030c32b488f8d96181232bd2ef1aa252da01ec30b04a2176c01e878f01da181c32a8fef258a) (ReplayFast.packedGroup 6 0x9ea39ac33728c20082399c8c308da11a479946f38486091c4e1420787524b120d2c7a50bf60e641398fb71fa622c410381a48d9f2b5475e81d51ddd1a9601791fa8d13095ca4d466b8b1e164410a46658cca19ac62646658d12164464486648d1332342318d9708e62b5c6e8466b8b1e16442208439023208546c046658b2236b46238435087e04646c093e11899161e6718e2e8b0712eca8644e18d3213821f4c3e904cd154e44b80d31c4912fe2b5823f26b90dc611f91ec842b177c21541c1838a0702105c02518b901ae2c184bf0b1216142c5837117b201ac35c8779041608543b784a11c4a146c33285070a5229245ee85530fb6015444c838f0736214c5d245538b16161c2c28bdb279638944cb899527c2177c38785ff0aa6153c58794d713ee2e24679805d186230b416b8c348ccb0dc42c2858b17ad160e2c5858506e2160c2c48bd90a522f5a2c1c58506e2162c2c48bd900d61ae43bc820b042a1dbc5248bdd0a6a369421f8da11749136e28d93ca897f01ac2e185a306e2136c9fc87da892b1ebc36844918d9e16fa1b8c06b09220dc435287810efa1dfc35c877504161dbc2c284a1092a13f428386a72796154c8da8d85082a114411182250b8e1d245408b5d0a5233042df825f04c626d44c489b7123a0e34a46856d0e69125603584910d4a128424a87af0da2171c2e1868c892b01ac24883710d4a160c25084bf0e960fd43688c910a8214ac3c0877f092a1a2225fc371092201ac25093471b0a171c3a4940486e316142c3899f06e22f1c1cf8af886e3267c24885870b0a12fc1b88bfd0f5e2f1c3328bf886e3267c37988bb109222c441484910efa161c10582150b0a2f1c1b88e92897f267c379849100d61ae43ba8587042a1dbc2c284bf0f5e2ff43358bc68de701ac35c87790ede1bd2335c77d116222cc414888d0e660dc61ec83e107ba2a4c5dc916b298e0c541b88baa8ccb01ac35c877904161dbc332866b0de5267e2c3858517f51cd639a92f91d251a962c286a50b0e1284248877f0f0201ac354858917ea1a242da87850b0612e44ff80c910c211640498c4304a2267c29a46a589221df403586a90d4a154c4cf82250f0a16f42dd84a10a5614d4a8384b90b0a27e24cfc6c700d51a9603585070b1216143528be08d4f125c64588608d4b124403586a90f021df43bf858309421a2464588610a8a12563a58785092a1602344ca4d09391256621824d0a691246035858516ba124434485a7092a1a9c28389a0892b01ac24885870b0a125403584910a0e01ac3448585182e1a9435585830b0a52fc1028401017a33d46068c11176e2e9c1d7836918251a262488b5d00d6161425089a91346141c4cf8bdf1b3e301422885bf0dca1a246604bdf8b0a01ac24885070942171c2e1918d17d5268e20b84150826268a4d4c4910d4f01ac2c38585092b141c5f1449196ba01ac2c38585094212445f189a9092a1a9c21286c7192e3272353c5870b0a12445f1806b0d8e12442c385850d4e26a44d584a11b3e2f7c24e46a79a7201aa24ac4910b0e16145f1806b0d8e124464885850b0e26a44d58d9f0b0a12442c384a117ed12465ae84a1092a124428d89fc892b2d743538225092a1a243c3851d0aa51a9e2288b5d00d612846608c150f0e1e24353870b18a216ac3208c1a98a301ac64b8c1a982b36142c1806b16ba31442508cc10b0a325c60a899e98a31aa42a98223044e3144a5f4c1596ba160c25084e50aa6088c1138c510f2e148424e4c1398260d2c60a4db9838e1c5c1e94c1d8bbe2a123edc43d0fb51bce20881790de51a2606482310456160c25087971b72104c212806b0b0a128460e870f0b8e170c3448dda9b73149c2a484969b0b11a46c24da18736226260dc58308d2306c3cb85431b0b11ac6e74c1b88d6306a69cc5c309b5331e2e186d09983196c212849c89b710f426d4c9d896e465c5fc4c97882a171c6ea4c9180d6171c235845d1b4107060e0802299170894249855698f70e6c8cd4c57a66610325fbc86117bf032425c89fe8933125c24c878f149b08ac29349fd892e12643c493428923153c2a88789268902e60e392d880d702e42c585890b0a1244526806b17b22f5c5ef84e50ade1fb2035c9fd149a02e40358585134214a45fb49a18942267c4d08c05182f194c5f54bf7894201ac05c8a4d0922161429a88a117ee218424b822508261544602856f136d2fde05c843d00d6160c3c087890f2a194c87d8c16949b02e421e806b0b16161c2c185890b0a12845fa8bdb17c614a45268bfb18ae21843c087890f2a194c16c90fb1a71124621e85870b0a27f45fb8be30a5229345fd849115f1315e2c285870b162f6c06489ff00ba315c1d08bc697ef27f421e858b0b0a2fdc5eb852914922f742488aea97ef128403580b913fa16145fb8861092e03242098c05183b12e44724bf780d602e438d843d0b061e043c487950ca643ec6ce94c908c237624fec5890b0a128405c858b17b22fdc43080c9097227f25fbc5890b0a162c5ec8653096e2fda60bc45d1b39301624b88610a361094112870f0aad268e9bf84968e1f1c3c38985be89ab194c43040b9817210f4648846909a91ede3968e2e89ab02e44d1841500d611ac2368dcf1916186c0458c6723ce301426a87b70a1e00aca884c0598ce186c05c8c171346)))) (q (q (ReplayFast.packedGroup 6 0xdfc1e083cd06c62b663cb94f30f612b1612484c31d792b0e24387b4820f041ca3d46ad8d5a13da55cc68f0d2227fe2ef924e906f24c41c544ef86460e320aec4c70d19041e08384ef106e225c20c82d902ba373c508824513fe1a3434584a1098e1e642cd887710aa2a845998aa893ff0574277937d26d627fc55c8401017a22dc1d58c411a1d27fe27788971b9e057416c8047173220dc2638e93148a1a4412787990efe1ebc4ff838b157f0e3c6c24ab989de225c6e7815d05b2011c0378027106e13cc51f842f0b4616b42f38ab90d0a1e5c55584f10e861cf455ec51b0a1d2ae66328dce82bb011c277806f00522e6441b8897198205742398b8a82bb13bc2998ab909de225c41b804700de00a462882d926fa2e641d589312816373c61784f302de3034a6a832309e21ebc3cb86910e861c2c07c80f102ba23447f54ab989de225c41b804700de00a40838dcf27f2131c55c49318bce1ba454247db8e8a13c20d2c6db034913be44b84ef1b9d1c0e9868b3289df1c0c3ed84c7147e13bc2948adc89df011c3ed84c7085e16b451f816509de03d4078893700ce094441b8897082624c434587850f5e37944124931857a067c62847db926e1c0c1288837112e104c34686910f0a1f6c0648c1b01fe022c633927d12c626244988ab9896a40523edc8370e06225c51f819f0a522b7434682bd18a11c0ea4a8703126e322441b86910942015420c824b0f5a1f6c17c8ebd162d2a561ee93d68fb724dc41b8691098e28fc25084190b3621dc42a852915d22ccc55e470380aa106456084b504961eb46748b91158a166c43d88690e06100455c85290db64b4c55f47038832015425a8b91158a092c3d688510bea166c43b885515862ccc57680c910f621e43f5886b10d2019c12884f3008e104c3ed8703104a08d455f8151270d1c0e49681a303824c9c0e18a9515f61c0c52847db925a019c12887db0046057c4b18a51046a2a5457d81a3037e1c0e56c8d5d0e06118c29f4ac5958a2c0a5c8c7ad04960c1c17c8b911d7b17ec4284c89912e32246e74ce9958212d4125859b10f6213c2218b8324bd2a3e2ad8569151d32261288837191233a42778e938192131c07f4ce9906e32243d7878500ce0944023841319d21a3407884c7147e10bc0b288250b5a37966ba932708a6377e2be80dc99d320dc64487af04a2011c34280ff019213c42174c898f5e1e14033825109e6104c07686611912028c48e87da9913198493e80ed0f5e1e14033825109e6011c2098c89183613bc51f842f02ca20942d185af18a6008c8c4811f033e14a436883609913019c948496380ce33a241bc897008e104c30385df27c253ac49b8a850c0a032460d84c70b5645ec3cc877f0f0a1ebc41b8b992a0e477a41bc0c901fe08dc127825116ce27fc4b18c0d071e0c541918d8519122d1c5338b43106e2cb24ffcb67116e36146448b4714422c244ff8b1c99130be45308f2b1625116e049845a98a33144a2c8c889983377c1478cc09bbf3b941538ece8a93152428749378ca64bba496c937125a0c0449846178c2e18643cb4dcf9b9e069a6ecc15707364e426eac0c10c9a529a6e8c11f0045373e8028dc985b230b26e1d35310a64b9c21982f50bce4d026dec65518b936b617393251979368690b85bf0c3a46121bfc37f2089365e30b861d254936165588aa7149e3cac55b4cf5a6a6354467a4d81837a1c6269cc855166533d68c782f097831aa427b4af7a6a6463a55fcaf7157e0c0456f49a993523cd44d4846b1e512e2e5c5829b054e3ed25c5d001051e410a5c1cb8b17060bf45e04c318c3a30c2660c29b1db532768e580aa992303240618456991b1a6c1904c8998a23eac14d8fde98cb1a3416c864118bb1ebc3484c51854e4092626c29b2045310e8e580ae986b1dfc3c78690889f0ebc22782c4986332f4166808d05e930b606382f49837032432984c710c1305e30e8d7a982b058ca2b4c1385b21a2a608cc11138e01844df4c1180be01745084c0d8dd251ca602c4871eb92fee2e580b097f308d41c480f9033201c2390c45917ea1c825fbc4871c492fd634f922908a92fae047848b08a92f8e1459223009246120c2c045004e4b0c650806d018e06125f0c009001633c42174bdf890e10ba5eec54109ed2f6e1c983010ce907760d483df03b92f66329842709392f5e2e086830c712f1e2c7931a97731ffc198486f8b4e18e242dc5c70c790826223870303664b8c436886f0412216c2414bb78d3204349fb43bf877e0cc25d5d04720da0ebc83f40eb849e07fa072c0e5041203aa33bc7a31086211445a88910ced2e961fd81570fb92e4e05e8c27053233425c4c22307a51c9e3d081ab0aca1c9a5aec55b088e21b62cc886d0a7d2d5638894708f3b1e74a134af9970a488c3484ad5859602345aa43bb87760dca526c29105263932524d4cd201d27fe1399394936b26d479c846b1e5927e6278860493ef4fcc15d417f82fe090c99d431f82220c7a4e1c46d08c63fc24dac46d08e645724d4c46d08e645624d1c78f1fde0e2a4d0c61b08b101ee03d8c64933f44cc11a491d8b7216ac32048b391663c1c22e8f04916711b45c9473388d61cca3e3d1b70f8e0282300c5b30b56180244cc5ad0b4a17fa3edc15f278e08d23bcc261258d1dd644b88528edf4c9c0fd436d86da) (q (ReplayFast.packedGroup 6 0x1fd435044bf897e4d7412288ea92371e7c2098415082e4d542a782230f0e1bf42938389097e246448988eb1242056436c839b048a360a23dc79f0826105420b891b1ef63de46568f7f1f0215ac42d88eb26aa153c12281a3044608943c386fd0f12149c24f891908f6245a48dc79f0d7210546e1885d1f263744475891b048a1bfc93f8de390f2223423087309ba310547c9879f0d7208fc93f8879111a118439886ff12b9370e20a84170172370c1ee894c9b8724541f0894c9abb104c20a8d578992134c674c0c9093d3306223917c97130a4c1478e4a902b08a43cb4321875e0c8440a921281c712f412480e2870f0c8c1c383850f0e2e22644c5d928712e461aa83590405269e3c3875e9303260415d89a68eb331443ac4b8b807a127a42bc55b10ad2cce366876490bb216c42e892495d3190c43e859895b30df41454ac58f4a164a4dcc4612281217642e89b8923f244c15d891890bb157c4d847ed882a105c3f6485b90b615942b589aa90b7247c2ae891a9083027c0ee481189961a423b8c14b0a1d08262ad82088ecf0f7c9eb47378cbe104c20a80d3093d1b5e111821b03fd19e620984150c2b194c24f45958b7616a42db85b110b913ce329849689b706f49aa449181a61d9a1bfc24d027e07fa11bc1b7027207fa0c2c4bb0c621652083c10706fe0614248893710b62ba49ec8047082608dc06392592a0a38948bc8ab90e6e2e2c3d78e93049e110ea7e8d84846f041c1bf8071033608da1bfc5e712624fe415bd17926a508de023806d001606140838491126e216c20184f3046e20d4a774237938e13cc49b804700da009c012807115d22adc5588aa710b64efc15b82250aa6034c5548237071e370ca8042b79106212443b883302ca100c8c9882522f20adc552837f26e60e24527838f08fd0ade1ee87010cf10956a2d8364846f44ec79583d903f6293a0ccd479269506160838491126e2ba420184f300aa10640c28b911c4a45e449881990f2e1e6426d8687269651e40838ae9030a2e4424889371c4a1cdc15b840309e645e449881990f2e106402a8799054e136c343855302de1ebc562934b10224bec42d8e93046e093c43084450546095415c866305aa47e41e983d9236e1ff4400881d06261034421884f1082110c56c826d0ee21ddc36a86d70fee11ac30a4ad996d62dcc7958a7290230a8c038880f13d6277c4f28f2b1389203e126937289b72b140ae868d13d212844ef8b3313c90ade24889371722154c7128c89020e100c2799179126206643cb868710c24d2ca7585ef0f5e1e64574885b27b22b6439b8271008e015420c841310222e2c749824f046e136c5158b6b14de2d0c5b683a308fe52b415b44db89b649fc43d880f056e0e3ca3c44db8ab2136c22c481180aa2b1440889eb0ace2792562c305168e2b145a148118bde01544f489df13ca0e7c92e8811056d06668bc8931126e216c31281989913041c24889371722389439b818502ba1a34a848bf717f33f9476e4b91830a041c248935324b24f84a3e4199926e216c57493d9080613cc209819890b7233c1f1c553230906662a985eb22f205bc56c82d10e2a0f241e68bf8830b041c248893709e606142d685e70bd6537c41a84f0830b0af40838ae9092224dc9ec840309e64fe4927935301a648a48bc861d06ce24c40b78ad905a21cdc5c883bd07820e240c28bf906960f8c0cc8edb08da3fe21f1c2a710b60f8c21e8f3c90b710f47fe43e387c610f47e843e382161a6c6ab8821114a0f8a39bd35322f224c491480d315d24f6402384131732009442d419985460a9c24884f3126e041c9fc935322f224c4914861d15d2034c9ec8ad905a220d40b7862b0cc6100c16a8b9107b20ef41e083c3071208d40c28797046e06643cc807101ae0d2c28d85350a1e15648db8801103a0c4c2068fdb108228ac5b58b6d111a43bc3b887369723041c9fc92290c3a4d4c8bc893115d2034c248893727b22b641688b9118831874a3c82d097234fe49a991f9126e4f640238413033e4afc5cc950525f61c541e94b3384963af2581c24d29712ba64439353147d2b66023841300164df442dcb8b24e112460238107172201c40638b3322f22b648fc89311c4a48a453685eb00de009c9be8b0309e6104c574861d197a12441e0885b23c11246a27937d092214d2574c047020e2e4403880c7166645e456c91f912622e64712922914da04f4037802726fa2c0c2798ae9090e1c8490d92fb040a51a43d84ae980e248a4617937d0936037407c942b018e2ba256cc107172201c4063813d008e2ccc8bc816f126238949148a6d00de009c9be8b991606100c279947905a232f49a5921b0c4a03e43cb8daf15b2478406e81e70ea60fca56cc107172201c4063813d008e2ccc8bc84031c4a51e49148a6d09e624c49be82d10c4a2b625c8c0470826041c5c8935304be034c4439179126248a45c583a928f252aa5c8c107008e389459980c720092e2e201825100ce20940cf80911ba24b32581c047005249c40638b0316674d4c6f182f49607100c023802900de49c4063813d04a2209412e84131c4a45e49148931075202449d04afb8e9e1d0c3cb4aed8b8e3682574c16f080608d429a836315d2079c0e4856f0a8e1ec43cb44918592100c41e87b10f2e4d94388849106c52ba60b78403046a) (ReplayFast.packedGroup 6 0x1a22197c7890ec10b7e220906085431f2c438427b8b3621dc42a86de84271b6c1ca86f4841f45cc78441dda18a118485541db8f0e1d820ecc03d0d1d0046008895483672a548ff925c835b3c9459c415b8db6056a008c011035900d601e868a802300d4008852912b106ae16c88108023165420984170a660aec00884a111e206ac4a1944710f622d43d2847a8363217c9f541ab8b2a104c20b85330576004447884a1271a250a0adc5fb07322802008c5a90b62181400885a90b6e104c63290a08023104c20b8533057616540088415226206cc24c81ab0f4a076c0ad94470b26156c482415b8f4a16140ed8413082a105c43d88770fc236ec02a815b120a23dc0d8890711fe0fec2fa864722aa450c29d87fa82b7076c20a8dd912f225ec0ad897483670044269803d1ab9056e25d944710ee21549e084472572141c8a182111136451a01ac595096a056c46e87a502b600440ed93bb10fa190c0d9857512ba244401a809f12a21cdc49f80e7129906ce0088cb1082e1b340a3850e82b7104c20a815b094206ca0d5c4a90982266a0adc15b0022076c65889ab02e61c6c2098415082e1b340a3803d03ba265c20d8447225644bc7c384d709b231aa0adccb100221e940ed81d9028e00f44a6824b13ea21ec43b886910aa07740ad81ab122e111c9c9841b042212020adc1dd0f4a094436c89930836056c4bc918300aa3af449a41ab83561e944fa887710aa21ec434824b041e2d743b98518841f00f44a881dd8826105467441db8ade1fb20ecc575082e1b343b841b3a5ae3ffa0d8c5bb0b5216dc2d88413082e1b6436d8901057623da0d7c24514d10046008896e8303193419740118b2a06044958011035b16ec2d485b70b6225a2008c0110b5216c42fd8605035a0e7c4a641ad839614a40a38173082625340d683a9035e067c2508dba835f092c50287bf0db625da0d6c24b0826105c63b910b1eea12840868131140a1efc3e886d51a9d060648885bb0b5216dc2d889690b2a0604495418589524a0a0c0c94d02130e7c79540358826105423b84470836132c894401d87d64d42008c595082a105c008896f003a072c01a8181017215f42878127021226b49d4894c830300d44b7801d0ad61e7c11f927f10f21fac43b8833039625341f08f2b14ca260c380930f24a64fec25f415186460d7a084c79f0ad608fc93f88790fd6076c4a6403592de0074008890b0ad61e7c11f927f10f21fac0e58415082e00d446c8841013e23e405c89050afa06ac0ec850e806b08fc2098415006a23fc39b91b125ae23cc48384a10c9218c48dd40358ad61e7c11f927f10f222343f5887710d621544198415082e12946608905017223e41ef81dd26061d9c3ce82b908ce241c98b929f11e500762dd85a90b6e16c44b5896f0f3e00442098415082e091400e89210296143c2ac857124fe26b443d88770dfe1f8441588551962269415d897d006a26740848679093e26ec32282d9030904262098417057625f406488e910964c6201ac4b5235a055c46b824516ba4c44223820f035a06c42408483129a107420f877707260db41b9401d848a25bc3cf80110b0a104c20a8417006a1f7c3f0886710f6511c93f84a10ab2143c0a5801d10b602e49aa854f13fa24541118787122e0fe42938479279a246201ac96f0022104c20b94e9109609143cf85850826105c084850f0ab249fc43d8877116a00d44358dd90302244c46a8151041a084c0ac81530ae225dc4bc85270dfe4ad490286d30ff6112c0d786f90ba24f4426f4109824e052c0be8157122500d6122879f0b0a105c4158035035e04240ab86db175e40e49cc817d04b6042c15085d3006e049c8d4850f0fa2156440488210fee49fc6e0827b10ee192c1fc41098f3e00d40d78869082e244c0a5850f0ab215c44bc8109021a04bc3e8885f09be4f3421d89d8835f1a7435d86f4821309143cf927f10ee21ac2098415082e05f45d48151041a25dc95a8527088e1e3c4ba805d093e032446f4035905609142098417006a05f40ab8913029610e47c54035848a1e7c2c28417024e143c2ac927f10ee220c01a8109025e1f4441081af09b606cc0d8827b11aa01643d9427b8db62ebc64686f4835f105420b80b90ae224544698913035e15dc9cc403590d6156420a8417240a136c05c8571122a007448983f90df22ebc5d2939905be17440858035054209ec09787d91019136e4bc847b888240e2008c6b9002224344de82450f4a11ec28384db1362195c2ad927e8caf21ec45a865688f700444de890d0d722494283847b1299195e32b83a31275195e3d28413082e195a23dc7a5048a104c20b83a108f6195e37a8d5b0db6260223dc8b9117621fc4248903081a25841ed898480231ae40088507129a092c23d86a111d600741d086568d43105420b83e11e5615ac25f83a10dfa1bfc2a7890488f7105420b892107c215ac25f86fd0dfe153c4d6401d8826105c36c86db123d004623d86b90a0e159c26d81270f3e16ec2d4801d0b6e16c4008841312d6257412286ff24fe4d7443c83d9111a080c39886310156259c8d8824f12a207fc22384a5034621b223dc50708f6052c26d86b90f3e16ec2d485b70b6210544b5895d048a1bfc2ae927f1bc63e4a23dc6b9082e142c23d83d9067e0d2c48d885d1f3a3db408884bf0dfe))) (q (ReplayFast.packedGroup 6 0x1e7600891ee8ef300449934771802252ba099c01102651da600892dc8ecf0044a4341838022060a35bc0110d6d1cee0088d9e8e7300446ba473780224f12399c011278d1cc600893c88e4f00449d0471580224bd209bc011026d1bd600891cc8de7004490b46bb80221c52351c01126451a2600892668cf3004492146578022232a323c01123d516fe008918082bf00440af4169802205a2011c011004516a600885be88ff0f8423f92f90b51191612e825f158e1d640cf825d04be513c56345bd8b7a16ac2dc85b3128225ac131825f0752383a310c2432509179605e8ce7053e33522e8c7890d2116c611388148b1316ac2d98604861308fc18443018f4a0c022c2c7a11529085e10b892c8b070f84393450589421cca267c28f14990bae385914c85b70bac16d44af9b662e4a255c0d117b10efe08f83be894f092c37944a58f5a2b3a1fcd2c905290ede04493648767004416a829524c10ec61cb84aa86df092425343098f3e4cda180c39b27710bfe12d85e485c30fac97842db8c42251a0d4c393222105d63d3946e81cf0dcc7d48fbf053a386200fc01f01ce06a40ba829505b641044af88db049212f44a582ff15350b6e0ba81a90b72006c22b8b2101ce0a5412f8261129e256c223905d20560b5c848401f85b606a44b2830101ce252c4af8a03108e21fc12581750b5616e431e85830ab6254c4ad92a7035205d42de801f22fe15cc0de922d0eca141407540e7835205d4170895f01ce12ec25289652082253a180c36f05290b86131826102ea492c4a282950612039c12e83b107660ebc17080f512960c041fc8e391f720a4c49442e182ea16e42d583090cc618f40d480e7049e0b821d9c5b90b560c24331863d02ea06a4073824f07660b86170857512a50ece1d8830904c609840ba924b128a039c14a825d01ea252c1808fbd07f22e2449443b184c609840ba924b128a0c2414a84af06df0c044a5430981ce06a4131826102ea492c14a801b0b7225144b2904112be253c22b8b2110ae256a170c20122e203720d1c0c910c1039e49488db0d120a5417d80e703460edc4b841a385c2098c12f8c0d0752039c4c3858903460a5446d80b50d120ff400b800f11f601a4120805b02b21f14131826107660ec471d42e181ce068c46d829505f61a2413182611755068e0d4826304ba0e3c0d1865711f5068e1d1898c81cf098c12f80e7071e0e741cf8309071e06a4131825d03460d6a073c68911b60a5417d80b505b6097412f895f239e210c423883f10561f3440c82e106de231c07385b10ab2025c02a84cf158e06a48ba817504c6097c341931f071a2502267c8db052a0bec257868886df130c46d42e185f602d413982e1117a0ebc3bb836e876f09cc1fc42dd911e1d9216dc6011252005c12e825f001e1d6455d8ac6842f0a5417c82fd131506a6323826304c205d4925829504be1a844a2890f12be06a411f84cf0ba240441db82dd05b616144a082171295161633c8294899f098c1308175249619144a542178b0a0a541fe826304be1eb45018847107e085c26787fa8abf157c44e46a1a56e0a52323c26304c205d4925829512964adc323469d981a14ca344c26304c205d492589448c8f191482445d1852a098c12f826120ae41bc16b901c8a7f01ac6b6417582ea252a1fcc26304be098480383af201905d614a892905f205d42de826304ba16ac2dc825f0b6609844b689450a7e1e848088d291f82412413982dd052225042058c0d107e255c1fc86d912d114fe323894a899f1b4c4b944c5849a05040ff41a3873a0e4409f88f482eb0a541318261038e0f441e784c50dfa068c0dd84cf132224e44bf89af12460be41c881750ba2158c29f45d190e621248e789b682eb133c49c84c512fe0eb414a827313220be412e825f04c23ea480381752425133e1318261079e06ec48784cf07c2252a267c295099e174433cc2731251174612f825d1f5a098c1309009079e06ec0e383ad052a4adc4a5895b121e159411e872713e205d490a44cf92821316131825f04c20f441e7878728c90a5649e825f04c24cbc14a44b191da383c49743099c1e242214ac295127a174418484ce852b0a5449444af84c6098483983af20990c2612f8261119d0a5649e825f04c2233c49e85d10ed60a5418484af11ce12c44cc43098b5616cc12e825f0c06405214ac93d0ed6174412e825f132a26cc4728309095e09bc7e2901300aa0a543e78988896702dc95444af927a174425984af11c912ce49e85d1098a12cc4ca4657827e0d6a257c4af11c5191e1ee89448c8b243c1ed89448ba3034c32f87788b7714842184481828e0d820e3c1c7090116de3d392a88b631eb418292a88b531cec3b4873885430a849df45958f4a3eda2c9c51b110d15de1e983cf0c4a33622abc0c9280114ee4ec8d1d2799146633e8685297d136e49892c489b319544d14129825246da26bc4d708d2117485544d7a14e117c85a44bf9cd239c43518eac8933176434444838d9e3d8211dc23f047a08ec4f9448184c6098438b83d688f708f411d88e088f308fc2b484bd013e129a23bc5570aa21c2c2c0446782de1ba4a2e444b9de611cc857441f887210dc745441d9e1610dc781441b8f5a40f220bd2511ce9105621c844121ed104e34193ac8367159c0d94373949a29221b6c5d9021a) (q (ReplayFast.packedGroup 6 0xf8c44b48eb8f4a40e48cc8dd891d3024411a48e79f9e43241568e5e909703dc2c741198232212a469c11911a5178e08c85e28a33046428c48e5823236b230bc1190c2d1ab608c86ac901f046440748e382322bea470c119133d143608c850c9193046456a48bf82322ee2454c11929e1219e08c90fa826704640994835823251223ffc11918a51e5e08c94be8f270464994478b823245923c1c11925011bd608c8dbe8cd704648ec4665823220d22f2c1190ffd164608c93728b1f046437a458d82324e2229ec1192629145608c91d689c3046445f4499823248d223ec11911910fe608c91aa86db04648c4425782321e5a11ac119046908ce1c78dcb0a7a40ba117c23d07b6315c92942299d3611c46fb42218232234c21741198b22163c1108a3f023210d42c6846b08ba362c53e8d78823308cc08c8c47045216442c78221147e10dc63e822f08c635e2119c58f0a6608cc23e8cb907f2199492484fb1b5604342f28db50d3216342c88173115204b467087d10b8a217c92394eb0c0a138467e84530b9e095ca488d90846708842c8879304661634114847d0bca19ac3c1878b0932368c64c8cc91bce145468f9185178a114c03b85431b8a182c683869906d9126623e85e50f061e2c114866b08e608843c982330b1a164464f8c6316fe320428a8c6d230a2f1422a860f0a86321c03a8c690d3212623c5c4610452118c64c47838b22219a335c59104424f841148c7d09921a0c2398d8a8a870114960447d995208821b5c1d10f8d08be3c987830b222b5c66642299a8e0886114838f07f21994117858f04420dac28481a10a650dae2c7852d04520e3c1fc8665045e16349db8578845308a41b58c290882046433588e486d71e2c1b588e107f219942c78441087214ac299811909f605cc3358d7f115232ca1b5c36b1842118c2398c4515ae31621b5c3f90cca16342a188e7184a0dac28384fb18be312c08688e3100a200c3ec888b08fa04ba471c543045246dc614436b87f219944738c25045230a42c68579039650542c787d906d604c22a1c2290f16238c2a148e787f2335c33248e38cd6238c472c43919b5238e470866b07f219942c7843918e614ac659817309f635fc69682a527dd23861fc8bf30cc911f623e8e2e8f1730f42a1866b08723562114c22918e515ee34d8369277a461ca1442298af608a41fc86650a1228ea2bdc3f90cca163c2c6878b0af614b23c5c229045e163c11081a10a5915ee09f85788453239447181190b1a164411491f3088231642308c4484532394470834d069e0d1c1fc86650f161e0c11082290b1a15ea470c34d11ca0fe43328507068e2382472c8e3023216342c88a7d24fa28d422084631889238e2e291f5044208cc07d866b18e60ea44718c37087234b2471c7930466495417a947a91c30fe4332858d044208a40fd87830f16333a46fc045100d236e00c82d08f9b002414445e587f2199428392488b7b0aa42c34083875e020a2c1c5f50bf229722a4c39f1a11150e220811889bf00940558409802601b21fec5b50b4e18f21fcc3f908be0ff21fccad707f10ff61fe859108d233121fec4090f261e0c348845f0b2216341fe8453081204642388c81099603d4657440988be16442c683fd08a611bc6d184690d0636421fec45f07fa186c20484691b2110261fe861b0b5a117c66f84091af111ee0048d9288130ff43418cb487fb0fe4237845f1b450fe62c6859123e611bc2388c98876b150c2a443179b6e179217dca1314120f7450541c787ba3f6a070c19f05d9029e93c94a9051101ae2b3929a80d3090c3d38d5e80371a6c395860f0d7e22944098821089d005e08684de801f003c494829511b60bec00d801f12da25140e383eb121e252c04f8582801f006c00f83ad001e072c1f9400f929624a446d800f052a0bec02a805b002e09cc2de4017803e098c12e825f201a3ea45248349014d003e00f801b075a0fcc494829511b60bec131801704ba097c007806b201a3ea4715806902e604fc053c0a70b7901ae494829511b60bec00b825d001e09cc0358e1901c201a2035c929052a09cc46d824705f6007c1ec8263002e098400782910812211c07080691c72392c1da806a81c305cc2de40a79e820c5c094401b8036007c1f8890e803711ec46d88df0f9a006c0e5800f014e24a41fc829504ba097c05a809f01c101ae14a80b50f9a0ff4131825f04e60a4c2de894101d23034035935f12ad038676880e11dbd237e49483f9108e236c00f83d912964a2420483910b7923762188dba91b312f42b3929c8963098c12f84b091af098c12f89411c1e23ba310c1570c41071e4a281c712b52356113821f27d9234e0278de091971de40fe48bd812a189c16748bb83760fbc075489b98ce1164311876290e309345d081fa90cf1a0c264485d81a2008a1bfc3f1037a15cc1bf485b814a38d242bd37701f5212e1eb823505ce49da421c24d044607ec420c0a3014a057a262c571037a13120a8c3eb02a120fe44b849b1c4920561558ce328512046001812c8fdb00ac3f6480d8e161d7a172c64d05c91fd63d38175072a1b6c76947ed810e2c522f1c5e325d11fae3d2824500c23af2008c01112c51f860088da08fbf004457647cf80224d5a105c01104151c3e008870e838300440e0476f80221dba3e2c01125b5) (ReplayFast.packedGroup 6 0xe2c19a8c0c97c309dc5f080b099c310ac2168cdb8b465072454c45311521152165c2cd059622a62d2800b016104860b184010dd20aec45482570242336a66fc40102de1ba411a83cd04ad23b6200816f11da063a66dc2230a52149c2a684f699af42642208e4e999f4edc6104ccd86760d1c1c44cc982de1ba42774cc58bba1baa661ccc306ca0d8c1e3883499871fbc1de883506c1330604882d1059e06fc32a87c4997330cc2208d36996b1ebc3af49659df210dc778478b961e09c405e824f223e1e2a3cec0ed01e646c460d8a850f3a4a42196c965065932ce31a86370c8e2ea20ecc7af03b132c63d7803d0d211176236845d1de5327e1c48c9f0efe1e3c8bd4cafa17641cc3f990b2995b3bac239907a9953148424b4c9f8dc60e2264cc6e3259920b60ab882d273132362e0864096472c8c1f94c87845a087c0198347260a0682640c22b0d260bd23f7c0910fdd31f616894df0bc2032a639c7a51bfa4eea314c6290b5131b610f822d0341247648e83f298d30244168492d8b8253ac302892d0c81318e045849e98bf061c610478b8bc21e2a62cc6170c79315e3f68bb898a705ec9f74c4b86460fca623cf8f0872384a3f9ccc30fe64faa504c71107ad25c60af8970936f03b407980250e66028c50448c9936e2322370c7af0dc2095a48ec33307ad1e76051891d0f39311622e8f1e8c77185c31d4c3d8b1a13e261bc0a30f3930a6a03850e8e2f1c5ca264c258f5e1a2a610c7ff015d304e29085328b7716ec30b46e18bc610c43708688806b1ebc01a4bf3843e08c407d45d18efa17425ecc8d308612f362c38284978b2ee43ff81c883fb093c0fe4a6585b21ec412b47478e8e29925dcc0f701de08d247dc21d11f6460a5d5c6350f5e18dc3a28ba98dc6095a5d2c40305e246140248b3897270124145496d802625b25c4cdf508823c5a5bfc8d3085925be052896e934b0e2c199838c81730fcc2c0857d09f602e214ac2d5052a078c05289a496bb1ba42994ad387262b4a59cc49905152c5612b84990dc60a2a57dc37d04ad2bb612983ab06f608d2575c6190e2216a24b6c00912d92b665e386e50b512b5e29a850f0a3a14ca273cad709ca139c38c49c1848a270256bc5930a3a36ec342825695ab00b46214acf9e3610e47014abb8882458254dcfa30882384a54ac02d1f5d29a62c6922c94cb1d4c12b4a5d88c63e5a526cecb08c23b0a524c1f104a528ee1e081e307e528d62f1842e9427284c70884391f19284e22084371c15282e2e487ba8dc71b9c37185a89413057c11a4a0385a216d41984a018c46095a4fec5a51af527d67ef84371fb127c6375825693b330c417849cb8c3a16a24dec5250a6526ee1e08091197926de1e0823493671d143a88256936333642d291f492e703dc4b94079805202c403c87cf05ea005491049af8b9226b66cb86409357195484f800b057a49f42e48d970c824a94773922f19792696201815f11f1267e10e822b11f606824cece73087243b24cdd4f30a6a13a409d850e9333214c2994997849a07ea4cac7850f2a1a2a4c9c48723e121364268991888210dc74a42df93220b7c71f4991886e10e472247078c821c1c2d4498d88823cd24acc187032208d220fc41f12b1262e4308e251b7526265e68f0a930f185c4718640930b3b9c71a4983a31e3c8a4c0c5c927a525fe32a8271017a007c31a8dbd0f5e25741af85e50b5217a41408665117d25f62f48ad892f71ebc6094979803e1ebc0c1868a92ef09c405e85e50702185c2d449758116115c05785ad23e209c405e82350b7e1e2a4b9c02d018e09c405e91f50b46169403c91cb254a02bc168896f009a16424a8c5c912a125c60df823492df0a2c3bc85bf046925b600a87c492d753ac1684969844a08740ff49678a42095a351c1ef03ca08d229ec01f018e1f8432a929f161e14f460b4171818e100c05281bb271e1644351858702d2057c0b849658caa472c01287c50806007c60b88e5037e16fc08d921907a61df434849638f2e17941b149619b7a19024aec5c70aee19024acd11308823a024abc24d104915de31b87af0a321cf42bb4955818e03cc0228b99246e1f140df890092a71d243cb49519b2e18f24a6d225044206ec9bb494b8b4616b463249478a4610b24a2c5e90cc9250e278828c928350b4144859126ed24fe12880fe865b0094022832c927b465449dc18b033608d2196ccd9011216b419682ca92731ffc0554577893216a2196c01f00460a340df832d0aed24d63bc8234925f1ffc011492d8e8a19aa495c21f046203fa492c77f0f1e1a3a48ac1c9046905c608d81709227244c147891492473f64810828f2101248601e83f2923f3f74842828f2045246e14b82a31f61246696285dd0c09245e1e682d0922b40fc816872f2075244e7fd8ff70e5e3f9a488c4051745155638785548cb33b7c77886591dd9243e0e181bf004512b64e584ad09862baa486c5c12809242e37a93769213428497794e4920f4794235845d215d130626092fe920b130c20d4903843a4b92480c40102c608d247fc6d30efe4bdc0bb48fb826a050c1d948f984a2031c11a48f798324a6247ac3a9276d23ce294846691e3170452d48e784ca239c15282a71d6d161e0268049046914ee13393ef0b0e1ff43cd885f0a7623be34c801691db0f1c11a43e394da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131c71280f502124a7c57cd18f143335b406e4915a6fa03c407c81090d0a13c4961929f1b2e0b4466f853282ff0ef407a80f9094201540848a191bc2245437385ed15f210640838ce502fe28845a187eb168d24561de8a19185e4df407880f501f2131c084840127f214cc29a94a51ada30340b788d10646245257cd44f26fa00a42df8bad119928660848a19279e46e44d24a1982120af43ac8533066630321dec68d09e20ef24d5cfdb2909267659e8fdb16ad0ef634685d102124df41de84272586328494f8d97004a0b4497d94c4884f30bc322868d057a042473490150a6630341919489183646c468484270416093c50c897f896a2a021dec109186a191468e8025148a2694961868d1b2e4a7c9be82d1077a327c1a583ad07b237841b3897f236252243588b510bf63ca4231914292ff041c6c18886929726743958e7e8fcf093c00f870101de45b2380c0fb046a02943bc42e3a91209ba084c10914422c745a38b430cd217ec475427396d62c945b68b4d16262cd436d879b018209cc38082e28cc305b461b41099d9604244a584a1098e1f9c2f7868329d625fc17c8661253e496463e92470e1a170c65a83d923a23b0a4bfcecb083639d45928b2b16d51f9e4a584a1075604243d78ecb15f20be44bd8661253e49645b993a5213e002c3f3909f001a18dc92c89ab068225fa5b9d37d08fa1c3465e4af98836422c2fd8b6a92970eac08487af1d96252c2f78af905f24d349239259162e2c1450e8b2b80c201a257cc10907561ebc7659085257a52224a5c7af1b7a2be473446619d963b443d68b128c43522484241099d96198470881090942131c11c8ead0c42166c8e8887b1c262dcc1d88a6327522caa084c3ab0cc23b2c7568ed3021249644a594cf24323b5e9bb80fc929749644a5868c82130be40844ed39d5a0eac76584b52109252e4d793a5129648da084cb67162e04245304ead8cc238fc7614e7b87c24742310cecb1cea39ec20d80610c4125c634882d912e139a676b868c8cc338441d58ead07b2093c7658661094239a416c82f91da24a7c06392591da614d406592472a0a031c9e78edb278647d49d24edb849e03d44b6922b2706080c111945c8197168c2d280cb28ae16441684661849e34247088ecb291239a417c8ed1018e496488f8ed301fe1e2c3304ed78eb217245a54ed389e23b3a768cb13160a2874030943e9d9f093c94f80c724b2032ca2b8591197939a67658e690836090c5928b6d00c2055c96f478ba4321e2a684ce93236234242ab4ead9d5a3b2e1ce8391143d3b0e5158b6b164a06a4138827324b22c4a756cead096a4742756ca2b164a2db40ab87a100c24b82745ce451fb51d8e1ec8e8b0ec62ca41cf923f1d2b0c8c6b24763849632dc2ac87629d1743f45378b6b0cca08f41cf87a70bf61b4c05f4b7394e60f845b94b378e1a32d23b1c3d90ec61d9438686b9166e48fa73dce3f1c260e7420d4a2988362daa13dca1d1456288c51487ad049609ea513ca27145539d65158a231ce712a420d4e699456391465b4e4b8f121d8a722c567146105fe20d817e9c7f46fc5b6417f945605fc5b64e3b827205240114e118f4e1e845b9417f87c21e841ee8a6f02fe384459a4e1394620f845034e11824e4dd2513c24b0f5a289c50e818114452d465a38b5122762daa205c7a7081537f60a181350045369e2c684f69433011c6d38a189beb283c51541bf837e1cda50cca19087a11b47894de78e7a1902613cb290fe90a4e05e8293053a0a446134de59202024c39b4b29a9b62d1c1c88b289b670ffc6d94293817a30ec1498cd4906f225c41b4de38dd214aa6f0cde1168e0e745174de1873e0e8c51043719fb60dc45334d5b8ef2356a0d9cab1154e2a943cf81b29bb31ccc49d4dd184e20a1c6e5c0bd0931354679191db26fa35426e2cc0d112e0aea3facdc316862c4c5588b2516d609cc2fd87f49b87106c58e8b47154e06945844dc18b5a10c26dfc669196e28ac0308ab08cd319a451046218c422c926dbc5df1ca12f1607b8d7d178936d634889718ca6242229ec6810b821a0c92c85e10a7907160128b9912e2008a0e0c04525864f7465085af093224040e281c1004606fc38c4db380de243c49d48e18ef223826cfc5671b3d319e3f683629747171c36843cb8796047c19843b5876a319a03dc07b006507160e281c30e312b9e0e08c0292671914499439795ce0e5c5d1436d86da053a6d6c3c507e606f49044dab87e6368e19192389b4308cc9d24d9f8ada29626c9c6e50bd9270e4e18ed68d871b0c882846d1e11364632a8fee9b17067c3ac4d838a22360c21e90c920f2302ca5b90be9b07302c6574d5d80ce357449d4ad19f8a404c148908493f317044fc4433805a2b42027c85307161da4027808b183610ca5d6cbad075535e6a69843f1af135fe5d6838a9af310f473d4d7587e60c8c1eb4d6d88ce14ca68ecca11a39357603287331ab7243c1f9445b8efe530c3c288cd19424b0c0b189010e7216b422d42cba6920b2a6acc5a30b5e1b426a7c8f924f1351e88f80a69a5b118481a4d2983ca540a38bc3f306661c5a68fc515046a06245cc4d1da6fa16fc4d24d09808e2e624aac02512a9341e31282cc807300e401b902899fb115c7914ce78c4a095a0bcd1cf02f216524a3c8d3128e08d2671c6e902de) (ReplayFast.packedGroup 6 0x2f1222bc37104d6131c07987af0212115c341847e89cb161c144447f9c4a10045ae82570e16489c50c445782fe3f8c13584c706e2389412f80f30f5e0424200868b0c6e18d465986e3130e126414082830cca1c2c3a292270fce229c20f82fb081a48fc87e84470ab617ec8a5437184d605fc07987af021210041b884270d0614cc374816f04ae19945dc870b178a53cc69444278d1649f45634371821205fc13584c71fc6109c27294eb0b121a0c2f784a101e61ebc38d84010cc637845ae89a509de095c6bf8bf901ba0dc439f8239035a46dc40188011116225435f86c10b3e1b54319817721fa4eba213c17f01e61ebc084868b158e18dc31a825d0dc62eb41c5426b81e600f407987af257a05fc8af80fd02121004348868f22f62ae417191f70b1253ac9278d05248e45bc29e86e30cd613bc66c88e30e16266ca4487c704de09ac17d840d278243f20bfc0f3007a05fc07a802501e61ebc08484010d221a3c8bd9305157218d48d891e726fa30bca278ca129121f1405786e31642238c26b82fb081a111c81a828f1fe110365a082f916210bee59d82f916150b8e3d78691125a1a3a0bfc0f3007a05fc08480f326fa1ebc17182fb0d1653ac2a1929f16ba0f4e33282d085f732840138029289e1ebc2008cb30c6a257424c874523c10b8e0bf84c7021203cca27937d041a1a0c9f083d2841b1ebc200868b0c6e32cc31a87b50dc617b44718107114d05fe08480f3289e4df43d78401257a00f4348868f22f64c14a7592470dc6522422b88e31386135c1478ee308e240ea079c0f3041a19fc0bf865305b20424171867127590b8e5638ce319c24eb2106c17f01e60b641068a6d1ca108360bf80f305b2539407e91f70ca60b8a0bfd37d021203cc49b86530c9e05fc33e80f5166905fe0798655289e04243c78fef0ca60b64327817f004a3474213867b23ce241a0bfc0f30caa04243c78fef00aa194c52289a5084e19eca448d5082d71aa41b140f382fe0beca7587c30d0e042420080f301de47dc07b820d248e170c0b5929f04fe35ec4258cc282d705fc17d81090d0e1f0ca7580f323ee083492385c308024b04004816b12161fb49ed91e0841b100429985350dd23034429816f04ae13bc19c833717721c642a685470a1d03ce0bf82fb29d61a0c263810901e654143588a1881e70bec2508de101e63f8c0bf858929d61a0c26385ef02120dc423f840d09ca22bc50c80dd16ba2eb420c855917f213bc11c8de1041a2a0491f87a510a20a946df420d9bc24ebc5a88473179e0832272d4eb08ae114c0099225294911fea7592c11c4a004c59a440d96ba26921b8cee71fc6100412786f50e0248946488a1885f705fca758c8d0d1e1e6407980fd23ee042417d9259223e472c9238c430b8600ac1b883d923c10dc66f080fd012e267410685591bea143c450859308b246c403094891d31083611c8371168628ac537840d00c24b84423820d251d0bee6f0817f29d632343478799124a03cc07e858922be04242008b0f121647dc04b92c1134a0e2c1c684ef06720c943e384e509ce2d9c23f8a8105f612d40308ea50e563a9a23fc37108fe2d0a273c4e704dd1f1e05180a5004513962728a810ad2159c53a44e588de4eba23fc9ab08fe09ba079c17f021203cc2a1929f09ca131c34180f52a0a2be2272c17f01e6150c94f804502120d9c3e38de126fa53ac9238b9905a2170c1d685350a662e3c46f8511136a3c8c8c7869f236213940838caf195a11ac23694b71e5d1f1e2e089ac81e705fc08480f3098e1a0c07a93e126fa0f4ea758b3481e70f4c492944f26fa49640bf9305021210043e3802501e62e640578d1d1a1214540f291f12912135c4898b6684d7424c82f9119205a09ac7f347c787a605fca75937d0f8e46c467e47c787a624940848a45134a4bec1c5838d066e38d411c84ef0d1e1e640bf80550bde106408384e72126214454044e792fe11fe235909a87a727e40bfc10902fe2dcc12f83d3098e389423f868b1bc2139c07b87c728a21f348fa802d275a168c4b9828916ce459c462841f109a1cbc3958b968f9b10049d2837506f6319c5dc47c79bc24f3c263810908020f645a885fb0a6614d46b6816f1b4a2ee49d6884d1476333494f8e1f16ce0a9447387291d5d139e712810909ce52946b688a901b9139e6f08e2502124e941ba84e70a6614d415d8da509fe0d8a273cee722a604241a48d6d03fa28648c7891c88ff0f4c2638b7304be05fc084840101ae1a1427884e704664e941ba837d0c2e095c4ae864106f611fc5dc8dad18cd11fe12f84010d0a08cc9d2837d0c2e25741ba8e2508fe0d8c29985350cd313fc15d44e7935e1f3484f447f9bc2389420083d916a217ec29985351ada1ba415d93ad1712185c12b84ff09ce190450983c30b920b7c70f8077054a1f1c0e98eae87a705fc6dd817f122a37849d28b7302120dd407e80970d221e64346862b161e174471285eb110e20fc44b934b2a26351c2888bf5075a0f4c1ec899d09ca4f2c2ac837116862dac5158b6d14de01842fd847f1cda1fcc754437186e23f6c1068a21169219a425a9498933b26745ad8b5696e705fc0848ac71657338c29949158d1a49f407e43bd8ace2d220bfc109077a131c07a937d02fe389448a8b2b258616b459ac45714312cae1de817f122a)) (q (ReplayFast.packedGroup 6 0x71c3de830999922a92149c4a1098e08a213dc4191ba908a65508a1115462adc5588aa902ae1e7c1228567293210e46ea420d87be0c220e0c04f157d05fe5108a2b1c263a2a079d259075603cc25084c702fe03d4263804f12524df401e820c82ff013c5508a11156e2aa4558879f01821934a2282450ace21dc8e3885508321b7ca528aae81e732c41d5804f156e1a3431585d1071e2a9c5588f2b0366531c52740cb84f62882027c0f304a2013c0e0822902fe0a4c1a085e1019646841b887ed1dcd0dc660a82510b0e23e41444341809e08a407981c102fe0a4c128855702e60bec594836711ae058c1c591a110a61dfc3c3879322de14ac09b80c30ffe4b3a17dc26b1f7e386c14c8faa8453070402780f304a208a413885e10d2602f4065837d248e1f0ca75924f0b8609cc343867f04ae0bec94f80c7106a5284044891685f709c405e85e104a24b040628587259e25049bb82831b0109ce13880bd04a22c3c6a740cb8382013c0798251299e488c0048013018a4a7c96780af0196491a114c0f3075249641c781c10bde03cc128804f0aae08a48fb91fb069a0d1c07e943d1dce0cd4005885b09421a1c34194eb059e0dcc1e7840d05f21fd43b182728453070417d867f0d0e1284a7585890452013c2579259071e17bc07982510aae0dcc20682f906820dc407784270866088c8e18701184e370c3b182ca886712bc28644278f86177c912894d0c0a088400a85c30fda2a7a1b8d25905f612840798251009e155c1c78373038217bc20682f929d608a407d80c5192248941b8440d96262c5c9f38b0486e72c745848b47034a2d0a1b8d4c108c2112a1a0c38f07b21fd217dc1c129d603cc128804f0aae03f48f3926d018a489411494891ca2202c7f6828f1a5908a602781c10d0603f433d8681095e457c07982510ffe2c3c11442cb9c7e2d0a114d24f0cd61774a7585c1125a2c7c64689870e7a03ac1b18d7d24c5070602780f304a208a41658da103820bec9e7816323420d041c442cb845203cc16583a905f7013c079825105f64a7c32a80c7259e47d48e5802d06e10bee1438cdb05090b2e07983a9045203cc128804f0aae45e4165929f018e4b3c8c7829105f50dc606580ae85f7387c9d6884d054e0a942308e9c8523195494f829109e2251460b42cb845245e413880bd04be03cc128804f0aae2f3414282251dce021c0048975015e06f470f93ad054e0bec152840d088e3a72114c0f304a2013c2ab9259158e245411481c1132a454c9e792c516524ac44bd8b67059603bc8fa89b10b960dc43f6895886e309741288ba10342251c420884d1646252a165c8af1b6226245f08473132108a60278ac701e609441a69183009e2b1c48a822905b2193c3c4838f0942496407982510aae00f41a3833504e60b2c1e84229809e0dc41148785084e2fca1b8c04f158e0d34a7680f28453013c563834d071e2454250925901e609442ab82290d16454c3d7834706e203bc8fa89b1005a169421991e7031a143461088c5037a09cc17d8b67081a1584223914b05663a6a139cdc304e50dc60278ac7122a496407982510aae26141b88ce117c214a45e980dc8453013c563834d122a496407982510aae1a1493e909f0b920d1c773800b132e1ed41b88ce10a42146c294898708ee229c20682fb088e08a41598299206d0dc65c493ad083e284c0e88502838349f40e0429185163b3c9bb417fa3ee47ec7f1817e84d70dcc26782a5054638b20e0cfe3213e05fe017924c809f03cc128806500ce115c1b88457260a013c20080bd165205fc273404f838200f422b80f300ca05fc027922529d6162498281c10f5e019c135868f01ea03c449d8ae7115e2ca44298bf905460a4432c8473203109ae22b817f009e4c14341826a88b70d841f6833088af07043d780f308b6115c12f93df1b221a4434586370c6a25740bf847d04ae1d14788447d84be1e1c371847c88b70af401a41c181e6019c032825108fe07041b8c54329d6533c94f80c7198224020e0c17f08fe4f7c12f80f300ce019429e816303824a7c06388f901221ce46d98733039232f408f93cf0711070607981950a7a058c128806500ce11fc9ef8371236205fc12f92c30b5a151c07a80f109e2357439c81c108b61dbc6ef45478a7a11fc12f817f258616b407985a31932058c128806500ce4f7c2a38901127e047c4974547a5861b9c12f80c30e4d14f623f80f3031614f21b8ce250bd60dc229ed3df01e6019c032828b050a16b494f8cc111f111fe22b930502fe11fc277c401017a2ca4273cd25051e335223fc0f30316115c032804f244a53ac2c4930500ce094423f8b29124610d408480f501e21a0c11a8ae7115d11fe079818b032a115c2c4930512320e2c2e185c1124a03c46ae8364809f03cc2c4925900ce09448d88e93020e307429085df009e14a45948b0d201d115e079806700ca05fc734875901ea03c412e82bd016226549e785a5258a2ca44578ae712750dc6749879d02b909aea44810882ff067c0794109923e246c56840f381e600f413580f3021210041b8845701ee05fc34194eb248e17842e1828305124a7c6bd8b5d0cc90a0e0048587118a4f6c3b2417f84d6115c07780f706e2097c0bf80f30f5e0424200868b0c6e49f431a8cb30dc608cc9d28499050619941bd870b0e02) (q (ReplayFast.packedGroup 6 0x1340ab8175276622e445883d90fc620a40be8baf024e0c541af86cd1555029e02794fd014e100402687af010e013c4948aa714222ad407984a1098e2aa4558913b25fe106c43d887705b225ec434881910aa32cca358aad10a60466138828102322a82079c087009e1ebc34882d90ca6523c84240cb8c6e1ebc3448647178d029e026804f154e284455a8aa30486055c36d8cb10942131c0658aa915623ad41388177288e10ec92c88771a722a82026c04f29fa0134063929f010e013c05385ef01e62a9c5088ab7156a2ac46c28567049e071c63a8aa50db20572079c04d24b209c402780f3009a029c92c9219009e447c6c240a7809a031c94f8087009e029c5538a11156e2ad45588d85096a06bc035824f10f60f746848869154a2aa4a35815d91da2ab2053c04d24b209c402780a701e71284065ca11156a2ac44178aa2814f013492c8087014e389463b40a7809a49648bc91b080d338942ef8853085501360278069009a0b8407980a701960914a7c815c814f029c515415d968e2d245848b3b179e511c2b388771baa215420c9317294a0c9a065ca21143a391451180cb1c22092c13d40f3810e01a420080f32362131c2ef815d22be03f4587890b0eea10c2053cb6b07422d0a026c0a7030203cc0278aa7156e2ac46c292c103b20f7412780c5009a1644552418180d2021c4cc40a780d203cc043853310a617842a180a701f905762a18853183901a602788b7052603cc03485e1030101a645b804f00d252241144069810e03cc2f7815d116e306c45e832d00aa01a4842902320b60c2416b840c80d34c8403482e4865b013c2ab824f1b0901a603488eb16850b9625a8b248303150c3c58ed70519057645b8a2b05ca0d02079c04f01e6057425084c71c4a06048a9832d01962a9c55b8ab515522ac41d0941f1b0a0f74a638aa4865b057426384a1009e22dc1144181810e057425084c701e6389419680cb0c56013c5538ab715422aa45588e11048606cc0c0947915590cb607984f1050d032e51080cb2926289a170c2e526420e8417042e5896a28aa170c4b516850576170868c81e70b9434684a102ba03ca184cfbb14410b9617084a1098e03ca170c5d10c56013c5538a11156e2ad41d08d85049e2aac0a581b322124db49ba427381f203c411a40f3809e2aa40438aa7156e1e84508824315422ac40c08aad10a62a8c1c9822881832b6412b408784e6094402780871562131c25080f304e202f41c78aa70496030422b929f0caa031c17088350d06024455a94eb11fe0f4a170c04f010e128426382730182115c32a87af01e609c405e825f24de0b846cb929f04e603cc148819f294103060278aa704e6021c55884c701e609c405e825f071e2adc0ec83dd07c20f645528a4f018206ec09f884311f109ce07982e50bc2021c34185ef009e2ac45088245098e2aa471284a1071e2a9c139944307560f644478ab50eca1efc2338aac85cb013c0438ab11422131c55484a101e609c405e825f071e2a9c739944325fe0b6443b881910aa046455082730f5e1a2c1d582e1850232ca139c04f01e609c404384a1098e2aa45588aa714220e3ca2192ff10ee206442a81191542031c55b8f2b07ba293c552824f0b220dec1d5411987b20b9498b86df057211145578a15154a0f741ed8ab71642293a043c0f3023209441848271017a0b842f0869325820dc4139929f0caa4bec04394eb12aa35ea170c0f302320944184832d0f5e36f4170432d81e60464346825104e202f41b9929f018e49b449f832d1476347a1b9c0f30232094418483a905090c2613880bd008a2c3c2c3411981e6097c0278ab102322adc18483ab0bc200f40e043098f5e03cc13880bd0d2236f47f783728233013c5538a1101e609c405e825f071e3cac527824f1a122aa4a2183dd154a06ec2c383090bc21a4c40386bb02310c262e894c707550b8613880bd24f24b042e8849881e70b840799259009e0c2425084c708af1c6c1c783a915462a844938aa7156a2aa455883fb0db61eb42c5864d2276281497f85f310f621dc45a88550ff6084c98b93110c221a5c55787f906fe10ce9da8704884f306c749855720824a4a184c2e10f5e03cc1c7804f075232c45518aa7156a17bc36d92bd1552128c5028ab085c303cc92c804f05c2131c060caa1156a2aa455880c10c9a1214a5a8aac85c303cc17085ef071e013c1d48aa3154e2ad455882e38db612d450242e18ba21a340278ab7009e03cc553862b04a249641c78ab11e56293c0d9910926da0b820ecc4a100d5070620087af19661a3a079c0f324b20c2401e87af0bde0e3c0278aa114222a9c1d58401156a070425084c715522ac4a238a0510ee1b4c42a825726221c2c55741c1809e24a4a7587c3154e2ad43d38401154200f43d781d9257a0b8c3448aa91d2a19ac3268aa509461c2c0e08ab086130e3c1d5804f14222a9c1218ab7156a1e6c92c8aa1156236141278d091552510c0c083dd06122ab21a0ca1f14424f9c51740f387560d0407943738f5e03f4587915f0ba21a44329890b146a36ea1a0c7af080249640278cb1006a00f425084c7156a18dc31a8aa112522aa455887a50dc61934a338257154a1c2c0e0c209155d03ce0e080f3049e155c1d59259071e013c55a8aa71542284455b8aa90f36090c55885671baa) (ReplayFast.packedGroup 6 0xeac07c84890e23100426485350a6635b4a52816f1666540ca3b8dae891310042648533294a1ec424486e914021162387d37d0e1e26840ae94a507551c3e0ae807100e603c429e863f007a4e120aec07326fa057417e844b0e0b121c67893f882bb01cc9be8ac3008e01bc0138d8f00e613ac038853d114e18fc8de87550e9e1d0c1b183ab06ee0de420085b104e501ce0ae937d081a0d044d083ab294a01c4495937d081a0d0497d83ab134214f4498939b0c7e238c45080728e0310045d446ff85b2069c37f92a487230e741c88a3c8dff4dbc4c146e78b8e09520aec3d302b9191e67a86468dbf36e434f42fd88c2118c77d42b7856e4dba17cc2f905fa0c1c52846c9807a238a35dc5730405157e31f840112fa157a338c67121923d8c9069078830306040d746ada452486c2484697945a0e7455946898dce4b0a338c29f201a3d04906901a8cb30d94625836081e718949b280f305a1195e5c194e080f301e40d3464d9df23d8c864907903a21cac630407d837601f2323c69f1b7233ca314c53d1942373a308c5a50d960b441e68a6485f30be45444217890a085a2f9c21f03f5167e2e086030b5a527a106ca4f15622adc1068aa48b171cec24e45898de60bd22c1c5f90bea2b9217cca5105f229e217eca5105fa29da2afd1e10b8e1d2462c45578406120c2a6c58314e115269ef804527ba031c17945478b6a21ba29ec01100e1140e85884631df91406008947a8437086c0fd44e980222542273c4850fc1133e24287de88af090c22b44c7803e1dba099c24d02650a56051829489534f643e7427b890a195a11ec27b047904863888120847f08fc8b144a3880623e224cc16311e90f2e35983ca890b1dac007447f8c6e18d4008800f0b5111f61388dca88cf1e9475e445d8f464e8a22bc64917b511260088500888f530c3934183803e060a222c4fd282d10ce182841a884f2cf4555830513c1103622e90a708c63bd2204c9e1060a2cf21fbc0d504690f4e6f094fc814f004400780a6873315245ce839917850a8626182a087a300941d280a8877f0d841df8364874b002c204439788de42d21b9c04d2282118c793404d88d201321b8c3a50c650d061a08efb08d63bd21a0c46d08e642e2170c2e121090cb673b82a51fb90c9e5798add0742285a18ac2a7220d0c2674490970566448215dc53309d20aea172d4c30ed10b8e87a84391cf10b86235908c85bb44e421c8eb285272bcc5658adc8523118487f411f823e08d213dc0bd053a0a5c619423d817a349414c8c3a845334ec109c47318dd082600f873083b311cc73e41c7a8aa32120e0d107189a42120aed08508da3bb20abc15d02ad06be1cb8a4683032b4c50d417d847a4ecc13686d91599057654383e107b62b6a0abca5f14aa295a090c32b07a10466614836281e70f241b140a78cf218a2043c0871bee1184700408788e6118c74f407d81220b4a034d3350af9013e2c686ac809b11b46224035a6fa513c38784588023013c558804f00fa2adc3d78087154e24a40268251002210040b1803d0a2e029c25084c715524bfc43d8877109e215408c80350bde01a407984a102c61004128805501e24a0c11a81211559046620087af125218dc31a86890dc60e2c12b82810e1652c455040a7809e01f455b8087002200f402687af12520704658917b0bc2246203ec04f1562021c0278929009a0944008840102c62ad403e84a1098e2aa42b38ac510ee21ac05380f3a342050c09a8731199e4b3a053c92904a2019403380f1046a1ce43bc8aaf149e1bfc223855e80fb013c0438011009a058c200892904a201f4a758c9f064a2aac0a381a100ce1cdc39887ff127d01f60278087002201343468c350c564b3419181b28023013c55394ff002217bc0278aa7156a1e9c03e87af014e1284263867f0d062aa4558824b22764bfc0bb83d910f61b4c3bb88b50cca1bdc55286b90412203455740a780fa1ebc043804f154e00440268251084e2aa45588ab50bde092c254908502ee4d3436d924712322a8a03ec04f1562013c55b8ab5010e2a9c00885ef049612d43df91d105c62ab41ee8aa328f22a92008c04d010e013c4948aa7156a1e9c00884a1098e2aa455891d1049601f4865859b0f5e0b644bd88770c6e18d440c8855014e10040b186e3196604641c540a7809e2a9c55a87a70496166c43d88b510d218d443b87af23a224a4026825115461b6c96a82130b2a2ab42f98165014e2a84201929f24b223e414880912942239439b40a78d72215438d83d90b160fdc493864d26224c5c3fd8aaf08921a5c92d84330ff100460278929009a1a3400880a70f5e18dc31a869118ca2422053c04f009a24a40088aa90d1a17445538251156e25c43c28ab122763cac1ec83dd149e2a9409f884326e206ec9ba88f926d9004634682510192306c32985571d26186c348951323be1e14008407d809e2a9c494804d156e07641ec83dd07c22a9452783ff037604fc4cb88431771013602794fd014e17bc0268087009e2a9c5088ab50f4e03cc55181570942131c3418aa900d22ac403e91d1155a0f6442984670bc20b720abc04f01e62a8c55a8087154e1e9c50880a70bde01343d792bd00d22aa403e8aad0dd2214c0b7818f0576491ca2e88a127e61704364917a81e7013c5088ab5010e2a9c12180a70bde)))) (q (q (ReplayFast.packedGroup 6 0x21bc31b863511d61ebc3cf81350eaa1d0c484867d09964d4ca3d92b1275a335c2438cbf0a061bbc91f83ff0cca359406086ea90df16ec09a80110f5e235a2ddc909026a004447f84cb0d0a4d4ca3d93ad10de13c470b823d0b92427c32080090b7523fe09a817712164f3c47f490b838e3612484c13502ee30d46bc88ffa58a1fca437c4b910dd22862308f2090df293c55b856d149e2adc5538ab107c24a721cacbbf174e0e545f6460d8c1e183482e46eb8d5e1baa110c48f04411b9e3739296828717141b04135826a05dc24c87f3026a00440bb886f0d064edc1159193099651ec4504135828605dc0a381350fe623e6429852a828700440bb886f094204d40a185c50855050e48180e70912050c47ac3d9106910ae48c87f282870d943f985c3123104d6437868302ee004447a81350286061c0c884a928f634942158fe891eb1a0c0bb8011120612243cf8fe8811b234c11a808d0045060e3d781830d1d21be43785c502ee1dbc4818011091236dc30248eb8dc64b12437c17710de04d40a184a9027e0044a3d80ad11d521be0bb89030022122443788eb868219ec3408ab91ca121be0bb8c6d12062e8400880ad18924edc24c895702c221bc33d85c10d0223ac3cb8cc50c2e379c1fc48eb86ca0d841f588be90df00440bb89030912039c49292c510de39442ef84310a520a4a474c15f2465239604688e8897312d425c89e488571ffc9654275885610b42d68274882f3bb42389088882b105420b48df85b21a3a46cc4351c15202e283880a91af52cc34548d1891608d2068c861092e034421848c39692106c5b64393872628aa3f3c3c90fcd0e4e5a18393164922a6558841b154d2156a3d8d2480a705b4029417782ee14cc42988b685f73be42208dec83b30214631417782ee071c42a417783b21a0c17d80db0bde0044299885313d226fc4f289db048a1b6c25a817685f7076417d88558022215217dd27d05f5191e04a864683b300440ec81c710ab2154299405381a2014a450d4cb090e223e8468461210521ae39789d683b321ac0088c1103b237c2437c86f1c9921dea068ce71af521be21f908490d700448fb853305f62156429885b10a921a64ef841b13c9216e25c84b513a1215660894fa90a315c48ef484b909611c4239910c90973c342378f089087299c04f89de8523210c23782909087443422f9102906b2a9c9578ab090371424283836488b7116c1b248198ffe02a2193c327149628941d18bc290171e5c66342a385460abc71044a98caa12a23fdd24712311fe694582148feb00bc84f47f3965254021c8c5f916dd06be7138ab2830306bc1c881808fcf189438c47e388fa13923f0c1f501591f7e99c849e8f9f004426547cda8d22a923e2c65f0922034c40d47a39562271c5278ab7154a08fe968823e84d7127406892c081cf039c17d826b28a5036e06d947521091e8633585a885ef197c17b479d8862004c3ce479f802202b217bc0d305ed1e760088cfb08611e4ea03820527e51e2e2f08be28dd7095c2f186ea8eef538c9114775844a0bda3b9c11b066107261e381c88edf00bc058476b818e520a24bc73b092d0dce2be8c3d0a1d086e0ab933106e617dc10d8bb307be2f523b4c41b16891d8e0ea8ec88e834e5c57f4505a4c61d821b9c157266217dc54141f18a0a230a026c04d03e20dca393ced915211c4659e88c716ad1c3e4e68af515ba2364577421b95062a2a0f8c4711e39079e111821a806b07c40f38234804f01c400880271732011c07a803500221bfe30390a08dcf1d043354629802237240d3462383da078c11a41678802046c0b3411f93ee14ba08dc11b023d1846008863e8b070044364863e8abf1b341b24489a00a464ca3d41fd837a07f2107d173041e117c782415d891205720fec57103f9155e526847314b9112e225846f08e23bea225d0c508e63bda17ec2fd08950c5616c92a5034d068e15882a31ff103e637989a281e728fc542865b034501e618a8fdc80df1eec13d4035834e0b644b640278a7a009c0148ca100de513c03c40278a7a00d4037810726fa01c402a8027034e181c1e986ff1b6227d445784a1054e2fd4a5294fa804f0b649be80711b9e069c6508d97254a009c31e86e705a100d601a80290c5201ba01ac0f900de041c9be80710a7a00d437f8dcf0756069c1ba84c914321ab4a2f8bf4806b00d429e81a700dd00d607c806f020e01c429e8403075603cc16c86ff1b9e4a941be837b050209cc083937d14ca184401a8a1881e701c41d5853d00de4df420182d91b9e4a94652837d01e6299207cc2bd01f112262fd858317a103e6038853d00de4df407c83aa82bb160c57140f985b2069c6e780f912da4a946cb8ca50fde157a07cc2d9034e18fc9528d9728d20b42039c77325f901be0ae80730a7a155c31182fd1fd2112c014806f008e01c407c8c2f26fa33bc2444623857a155e0ae807326fa155c17e8fe908961c1429a85330c46369445b4623a6fa1c1403880f9185e14f4244c8b70e22122445b45578a7a181c0ae807100e603c49be863f007a155c9c289a1294a22dc176455782ba01cc9be8047158601bc4538027240d00d6311803482bb14f40ae80550e1e0d2c1a885350a6650ac6d288d10906155c5378a0714c623ac539470f8e1e0bf4225815d00e630bc9be80710a7a) (ReplayFast.packedGroup 6 0x14a44f8825101fe13b42508dcf0c9a33bc058835f0b46169c1988a8519ee046a326cdcf0c0e1d643f988c08a8f151c1b2835f0b9219322a3c5c70d9a151a322cc2906bd088e1c283890bd249e20e1c991038627c400882230802058c2518273034e20dc37f4223932201940e183d913e2094400885290316181c2518285034e191415e87590cba24ac111465d894220d2322c011034e181c11482730447252c85041c3a5f6088c12881470a52004477381c306aa089c112825d0e72019c03284c90162089c11285a30b4a169c5428ae717160dca240caa115521ef43814391a65a43c41c842a7a74e423488782a71fc1070e7738223044e089400883d904a2181c97d84a10c8a1ce40df84c913e214a403380650cba356c49092290d9a069c24081c3106a1d4c3a387590702246a0e1c1470a5212040e1850e8c8b085c322883493e3067c4c848a1a2b6419c8ac90db003644720d2ca61149e29bc53981a514c5152e2a585450a9d047608e86eb114126d610b93ac92032b1c46041c982360f1c0e489011235046628789170a9604624c8c25101f524062b787b081f7004407d80fc91930c944d147138802240408d81c88cef1914494465d844e089446487ef0d3e370424842f985f215a456045f593222d8a0e4c0910391153e9e5921b05a21c4c2a7440b8cba2bfc5708afd081617d433b40fb90b203ea32ed4f523a219724bac01123d2069a4b9c01116c1230655894f50836197656f8ae502ba1efa2fcc5fb0bf225d20bec8c102fa2ef432e48c182fa53d48e8815d0b2a2b920becaff14b22b8457e85f502f91d0620d87408c9b18fc1fe87bb12e5086e1ff8d27043634da0e1d40f038513b69ee92370a92128c2d68c688387098c5bb825109da230439b41bf838606fa2a3d4c92542151a253c4a7136916562cd87bf10f62b3445a85948613129c4f8824113e5074e0e9830887ef431c3269098871b003c2df83f7071927c625389b5148515765578ab10aba2ada1ded1d1077927be75c846f1d652786737846f1cd5272e05681ef1271270e16c86ed0806095a4e0ce45145526d612489c08b7702b401585ba80d72a9c55b806b156126be91d8b9305e126b60c98026932b26542874581828e04fc2c0432d8e2e15f2151cb3d23a22d5a0d8c5110361068e151832c80f326b40d18078935b42dc7e282ab21091b3e3c791848adb156c5e445618ada2a5c54c85611525074e0e986ce8b17023c2c549a5941e2832489c55b0ace2fa22c4c401134915de31a857684172224105456d8ad215b2242c4850b11196e32d8912935709844e5496f849e25ba0e2c3ff0389257612f895c82e3028c0b849a58f5e32ca4d1c2511bc925de2438be08aef097c2bb489b84c625da070c0e127591d8e045889a8a8f151c8f187b113e1074e6f482b303a61d8c789499d85ea2764112922e8ed31da45b4499b9612106c5894999a542151c273499583fe06dc0de84f89323158c5374989927e36e435649839442106c515497f989202b4951833092f72bdc45e49759802106c5e8486f8efe21ba4b9c3d50661219e6d0924501cd15b62b6886686f310041bc861692e3323c859485da2f2124442e443b9c0a3d8c21d8f5a85df09ec1778225141113fe27f94e8811b0244046420b801e36341054955833e009a4a8c5230a65253685284391cbd252e6d78b7e80a7014c2994947827a328a48fc4250a65239e88b84391d1d10b648f843d087e3ada181c30313dd04f691488e6819f04f406780d3085924de93290c291cf24dc71285a328c5219e2b18bfc8fcb0a641478e208eeb03bc9c246138e7a1d2443341d791ce400c3098e2883a7074c0eb8f8285370a6c1598e3686130c246f4848305661dd208cc1190fca245a4a2c2b3054e388a4a0c937112d23860a488e0927f48a434f84908b0f48a422443f78b0e0dec1fb4937a452389413d92ad05dd24c64989295216924c623884691de924be112821d03f50ab67518fc5216e0ab472a43b387664612491cfc921860ab472c485d912e0a145c28049093d0336066885c893b012424e491fa2b61104753491d893a03344d04669912e19a48f0432f8f020cba48dc11b117d245e603836283b71dfc0ed49158a3614ca489c4251b2523466c388d0921716041fa8197132d07ae86c84631e0107860f581e104691dd67cf81d11e611c9e3248dc68de72a3c39346758486192433a43cf9e62118c8a54121803e04841e786f30ee911762fb845c92132bbc20d8adc91ff027c07248db9d82118c7bd486f8f0e1e3c3c880c090ab186c601479f8752009a0b5d3f302d613da375c46308e6453a099c27f02c604cc919462596a62cec1ee8b2e8b7707a449c4503a27a3a5a1ccc6250792236c45f4291801a00645be80b082ef100c42a41358522140c0bb83f1027e48f443881350c6e47d490341358a060a441f8813512f10a460bb8503027e140c0bb8291049a46843f9429182ee140c636824d1742240c4128135082a2f642788d792466301414881770a06093409a8c6d1742240c412841517b213c4813839908e626221ccc1770a06093409a8c6d1742240c41284152916141c5ec85a303f247d41b2429387320a4a281c0110b7621bc3cf81350a061d6c375450380221e7c09a85030dd72424265935328f64eb424388a68a07004400781770b76)) (q (ReplayFast.packedGroup 6 0x3bc08d80a3014a00440c6850d02321a8c0db8125132618a40df893708be42b20fbc0c3094a046c05180a5027e24cc3b3411981861294077811b04a206340cb850d101e188c35181bd093207dc1b18119062a4eb20fbc01124fa47d419a85a51af6477c18a83bf041907860fb820903c112c63c087890ebd129608d801110b24f0a251cb3d196e2d5a22ac7e50d290fde1c2868925990f562f18430879f2fe41528086879b181c20081bf0526358a0e0c1c118aa42dc14f901287834d6c1e7415d82ba17e43a043bf8c0e06fc1b9d053219241e400d90c686373ae421c913e842f097c18d41bf97e2497a08dc011042e181c0df818b033e030c295811b05b50c6e12e87591251046e033825104be046c06387310aa64f7499e822282374f7c12f80650e72046c14591790b5e17a41b9852682374f7c12f80c304a2063c14a811b134620fa0dfc21700220e4418d93050316067c061852b077e4f7c0df43bf842e0c6c982819f05b50dce06182510e72369a18dc0110c0e0c6a18ac01106290c6e10b819f06364f7c16d431b842e00441c880c30a56062c0cf81bf05e71d6455541bf84e603c4061825f037e1ce427685790de60a5408390c285b700441c880c311f218a43f9908a852b27dc0c74217842e264414a8291047a00b4061825118be522a14ac2170022181c6d0829181862aaa10bc251042e00444ba860729c9086e0088606842f06344c882510022181c10b802d068e49f468191f50752168c9bb8c2105161e143c686290ebe086a10bc0110c0e2644077818d032e0e3c04b825100661ffc5dc83a926ee128400884c9042e18a4118cac71151085e42e82f30a961c82106d09708be42420fec415083e4eb42818c1f109907261c883f6838b16c41e6887682cf0c6c8d341379a862422092c25f00a2008a08cc09102360f1c50140f390de149a061c0c3012e046403280f30282062c092801f0e6626dc3e380eb004204da092c0110232181c0c580c301da025c09280f3028207e414a8623017a235401081a706aa348c6538d251a6e15ec69e40c381e60504128801103fa059c97d892b01fe29149598daf018615d422a863f1e450626067893e82cf004430386770232062c078806504a203cc0a08067098e004439988cb1276128c8de81a7045104960cf811981e6264405180a504a205042948011023209744208767016247ec1a3834f0b4e0cd44ca81e509f6128c09281a70e6232e4351413789f6049208cc0f31322028c05281410312264404b80f3028200cc1288529002206343038137161e046209bc99101e6025c0a08033031a03bc3518011099204dc2628607071e14a41d4891706721b340be80e1126e45e4563855c826f0044303818d1322025c07981410066094429481e3177204664a58dba81e70944008813701e610040b187ff0232019403380ed01ea181c0b3825d0046071408d8291033e0e24367822282cf04dc08c80ed00ce0194079816304a210043ff819f02ce097c6be802282cf0d9c128817302ce1d6425887368233051c08c41618efe1e1c63f931e823353b4079c0110c0e04dc08c80ed00ce01940b0801f04a203cc04481c502be0722079c1370232152431480f500ce14a485080f5252203ca0e4c4ed2401064e21c8f8882fb004431481a722f2262208cc147023249348af813702c2007c0a3811926ee35f45d08c6d120614a412880110a8e05f40168d0301621adc1af85a701120cc450a83d506e505f600886070942206c6d0819316660b2c25294f507221fcc2ca8ab48233094408c89750022181c936820d29cd04660088607023200440be8403034e32e20bec137005a06341288c20823314a41c780110c0e128409b81c922f203bc04b8147006614340c682510ffe05840b9817d0232141c27e83390d9a0b2c70f8a13275a0b640d38391236e4614402854f0fb22a5c096810b21c5072600886291201046604b803301de0d8c08c937703920b6427593ac8393128400881c9254a0bcc0d3890082fb05f420f91791c3908360648b4e82c3051c0b041c3887e10f47364189802249343b385b30c02085c7eb93ac82c3062409b809700220584032806701da03d429486070386495c05886290b4610c485041c38066019c03280110a5224ec30381c3246e10c431490a0838716bc2d983bf0d9a356a0b0c189026e09440088903249a2e840b081c304ba00b435b80890116083405885a31fae1dd4936420d8f1200f459141c38312240c29483d924da064e0088607094236843f9817c831304dc0c480ef01da08c4115822504a20044294894b0c0e36ea0c4c137012e09440e181930312019c1a380331841070e0a38137012e0944294834700660e3c1ec8011031a14343038101094205f4563888703860b6c1e0921b0ee9070e12885290022181c08084a107b205f45638137012e00cc9bc4137841a08ac4f881c3003e03140618137249a03242948a3f01e2031c00881a70dfd083600892cf0c0e019c0e1801f00ca36cc0ca89f10c9a18ac84f83650b8e1b34950899925861d64106464d80224b3c303818b032a019c0e1801f13e2094432684010e721974677835f064a1c4c1c8870305b20ecc0d347039df211cc863465d838627c432692cf003e065440d835b11920372326c011259e181c03381c3003e01946d9818b032a) (q (ReplayFast.packedGroup 6 0xcac037412182420d7c3aa93d2877b172419a803102410e664818ba116aa12121bcca6f0732299c5278379140e01944e28433073e29ca1d1c05b074652621d9c173004d0de65378379138a0e645338a4f073a10ca1bcca6f06f229bc0088a710f5251144418849048a299c52783a1860e0e742084241848201743d383a126ce4aa21ccca6f06f312ec25e8a71002227121b9c02701f90406032802702010b1630782c4865b019401342f388de26e216dc7811c9503963e580e485770044a5942a38022271a146c01128fd0a1e009800b00db009c032806c84ff177c5ef4231a8061fa43a287510f76187413086530182088c9b5948300261b8424f4223819e124210bc7cf099100c630e8a0b0b920cd420180110062258432a9247133a3232104cca3093a0a320e9c1570062100ca3d81a592aa32e2018c03102af1a0c2cf413b801a00540364031a57e00c206ac50506c5023602080d48063023423d80310b8e0d3c25084d309961a1428c813b0d9a15dc23f865b0a5504ee1c784f10c8226ac30b922912fa0692046c0310b8e0d441a5800f02761b343aa87490e7a14ac046867d0c6a030209dc03109a6146434285c7069e0ce41a584a1071e13c432084cb1356462c30b922902762b1c035d12700d5023610190050906153472d8a4f00be2712018c031015a0234265815707b20b1c1a381ed07e20fac0f184f1182e48a427284d3158e51ec9d6870f157a1e720abc031011a134c34284a1071e055c93e836323c20c8c1bc8ac729be088a0abc031011a134c33e86850996128493e838f06c6258c23d815726da0e6459c935282af48a40ab81a5a8f608c20abc47b245225fc4a1403189a619f434281a5011a003c2658157068e00c40e9820907522eac1be94a50576337430b82570e3203341e283eb15d90826265885d0412122c91486ad13760fac2868aec83a7221c2a9859307c645e429189bb075208d429a8a490a1d055e0d284d3099619f434281d30b920cd484f800912fa185c12b86411b5226240ab41d3811a0694265836323c247e442e848b275a51ec91486ad078e14341d541a589420e3c0d283d9068e2b1c94341a5811a134c1438217040612841c784cb26a609fc0e982a307520692151cb2b0755085e84f80090b9219f4342838f001e132c4c393530f0e51ec10b82db12160a8c29542db8a520f540704217842e304c5e542a38cb6032a143c38f158e0a1a13fc4a104fd0a1e25084cb04ff4d4c111d47b1151085e1d58ce30a61082614387db1ba105fe02e898282770df4143408d89a619f40468197069a0cdc1a485350a6604ec0a683b3075619a4606408d832e0cdc00785350a66052c09d814d16ea13fc6068253024a148c0464157a8f64eb208ec11d02ae26140ab801f023a093c05280ef014605fc2df8bb90b221de40df80530022069c0e4c897275906fe13f8df882af0474127834707e201941d5815712e60f64250838f00224f0c06381be82af029407780a30c460dec2df8ac712510476250838f002208240bf811d034e055c0e4833506ea08c20e4c0110391055e008817f023a069c10481570eca1564250838f042e0cd41ba8ac729ed085e07b817f04120d8c0168c2102de046a08ec20902ae00f40bf821704460cd401e92a51dce20f490d801107220472111c03d23c230b210bcc2d188600b48f0417f80ca0eaa0abc15704120cd41c780110992085c0bf8977131207260d381c882ff0194221817f00c2021a10bc4a1002203dc0168217015e057404483732131055e104806502ae0eaa10bc01105b2069c56a897282af00441b191e106462b1c314815707224262104c06507560d1c19983d909420e3c0088209181a2b1c314840a8413019410b83ab07da00f41a383d9071e0df43a385cd0942019400884c904460a8c90d8ce9041214d2151c9412759088e00881a70d5a08241514217868e00443d883d907e6085c1e1801100ca0eac11184a1071e132412881be8523031442b4251a6a6197c57d422385b22bec6e7421780ca0c5438b832d0ac2248c22142019cbe110486441e19d1e11048924149849e080409c814903c1083625a84b716d108262c9850e83ef0fb401e8c17254906fe4cd87690c92230c31881bf192a38c45a141bf9c620ef45a141b794522d1a0c6d46d168905f62b485f480a7019400880530991046e03285328233147c53440ff8bca1f9c12b40f19bde11cc73740c391c615e428e847680cf01940088a2d16d22dbc05d8b4480cb046c09f8065017a09c4113811b00ce265c04b940d0c52349c06180f51a6200cc010930519de0af421e83728187019405e82710236089c03389970c52025c01991f71971019e033819f00ca030c00883cc80cf0194116811b2466264404b83470065019600886070236046403280ed136e007c0f1893a80cb04640ca8119023609449ba80f1148a019403384c701fe031c0be818d067e088c27682da831b05f412880f1148a046408d806701fe085c3989375018606341b0832509da0bca0c6c1190022094407880ff018e069c15e834081e30464078817d0236085c6ec417d833e0466128811912ea539208cc4a50232046c0528bfb02fa12648bc8ac7052105f608c811b027e12640c6834b06724eb4008817d09910636252811b0146029400889b50ecd04660fb80c3094a) (ReplayFast.packedGroup 6 0x374c3c2878d0ec2503431f8d191b9a1cac1ab4303862e100c560846f08d2100c18b878502ee1e343b0830300ca10042b38569171a052c4d28a7f14f62a3422b8a9c860727b42b3830286af02f41ff8403095d0d4e1ab940d012e00840bb80bd0f1a0ffc3c28403069a0d4c3b083d51a4a359c6aa8d0f1a7e1cb4257c2d7075e2e021ead40d017a0ffc20083d51a7a348c6858d2706d20ebc3968b9a87ab503405e8401095e0da41ea82d71a4234443968910895f35041878d0c87ab10042018b7b0ace2de21abd40d1a3234d41a683531ac20c3c6b8423d86ae0d341e2823c86af12bc4d684ee868b0f1409a4317817a09c420083c516ea04d20bbc3590806132c18b81770dda0d44692417782ee1e343c2840307a905de0ca8176862f05dc0ca81770992132c1c78317027e0d5c1a280bd04e2100c26681350dd9133605e83ff0802348c693836914a62b220bbc3510996100445b81768997100403288b706a202f41388403035a3492264c78d0f0a100c1e283d50c0d04862e381210c25131e2e092a10bfd05264c28ee71fc6052225bc0c702010f5e067936e876f00b41b2436d80ca0eac200942d18ae3eca1b5c8e106d90d76487921e86230194a3d430d8d321af205fc7a7073e0c1405f42c38eaa141c66e8d00857f247453e42a98c321c1a14dc6810b8219ac3024275899a1bb20c8c32b0bc2039a0c3c0650322061c40c42518b8a4912117c2a918a507ae30392470269028618a904a80ef0aa413340058f3e48da000d07d000a000486e843f020e39c2002c00121ba10d486a4001a0fa094480f829b1faa00043fe810e800307ac86c80a105363f5403b90eb04a2407c14788131012217c23a90d52826121c82c860f241e0b0c7808001000a47cc1f4853704ea167428884e30a3643820f5c07708c243aa050c07721d60f5c128901f05ae416404480a11dd239c2050c0a108724352050c251203e0b5c82c807721d6504c23090d880ef094480f807701420b5416b936d20b10286128901f01421a0c14d8fd5021e1ff4404828f08ea23c486a40a185363f54128901f021e1ff44048077051e43a42208e7101ea00947d79059020e0b5c23a90d480ef07ac03b80d7042e134c243868321aa10dc874407785363f547808251203e0a3c08781eb08e21ff440288010c36439440987c9103a0d74868864728464164874807705ae28cc050836b06220c3415f866d045d0d7614d8fd504a2407c0878801103a1ff4404861b051e1d6c1ae905905ae11d418890d50cc609dc31c435da31e02549a9936a84a341f412890e906ba39c421b810721a90d76128844121d109461288f010bc2493c23990ea84a312dc1ae85e11aa610e486a80511c4a131c349897d112e45e42a98a6d230a188c1db860504a2169430387af0fde00446d58aec898f10e486a80510bc210c41ae829b219a063c4a38089170e3dc467584bd80ca22da1aec29b06ba0d8a25bce71096301141dac02500d90d761da85431ce20d743038197080b0044608435d85360d721dac02b0c0e004432a8c9c85370ed4875829b07af11cc780429b87ae004414d90cd076a43ac01691fb21d241f4158926887af0a6c202835f005a0ed487582c707ae02aa202c02d076a43ac05587e107af022c872846521b10ed61da927d1e010ed61da829b219a0af43fa8e711ee205ec1eb806514220abc83e43d7a00a41f21dac2bd20fa0b641eb8011076a172414d90cd04ba354c73880d913be1014868835310ea2eac2588c9909322e8430c8d7489630364a0443d785361fcc86643b58536433430e85c904ba1fcc64c83d2853725547388441087243a411090d48463150434f42218b8a4842049c093127907b60f682210c45075e0129441074a22043c141ad8c5251ea018c42d0402140c0eb825d0536225c71285eb22f22fdc443816f027a06b430e85c90b5208c40188bb0835b140c14d888722f21ba40288ced085a06b4044802d088e04941a6811d189106b6281829b085a2fdc0d6429b8536375a1c1c7af2009088e3148065004e2a9455383150c3a35ec8bb80fd278612841bc8ab107b60f4c8e8420595d626ac44d83d683570b64345801128f6472c1028cbd245206aa102c01105b2271ca0d947b0d16004434891cb015600ac7748097042e48a49a9861d12ba08120d5c01103550816555868b002202b40dd847b15624d4c06989c70962088c0c483b50ae2081459c837d070648cc56b44b192ae28441e98597156912962e185070816331a24ec4d3120d124601392b0890712c4612447f9472511a23bc14b0a6911563bf89a6886751a41d54411844e17ca205c74b0e7e1e5c3d043d588020d446e88134879b0044923807102690f160ca8026878711847b543bf804a03d43c143bd89220bdc32f8967110d044e0898bb88733007c33091748657009c6d042ef84561f7a137c48306f104863d785c30e7a18d433d89530f4102c603284d280df1154137402f80de17243b7802f016249542f091d30c064a5c340889b06bd02c6017806f0b9202c40058121057a36ea090c13d019e31048bc406f805e17240e98031057a48a471292471b7500be2e4802f11fa2762017c5c9213e00a4017834706760fb409a898105dd00be84f8029077a04d4802927d005e17241cc806f0906080c1c388b70c0e1534845406f8242))))) (q (q (q (ReplayFast.packedGroup 6 0x10e41108f78822b22bc043817b0aad044e2d785170515000e134800304f9038e00d8f468173290443240a182161a6c635400788c2001a034c5750ae64fca00bc10b0d360c82003c62b000e1bac7904007800e05cc235914308de452c0898f95002e072c0348ff3236e20143ec813080d3072c032800f02e600b454a906500d245442838a9520ca183c0898f950c56085c26986630ca602848a4810d02561f5444a86330e36454c1f240a18b96141c35484950d1501a60fc911b0396044c7ca8d9b0e56006c64790d72292085c09186b509f6033408c401782ee001e00380170159018e1a7833522a2006c86b401788de005c8a8942b2295005e237914b08d6450c0fc911b0396001c0898f95012e366c3958c8f18c2452486b84fb02461ad427b84f502322c8428d80b313f62fbc896843901c5001e235914308de452c0898f951b3603bc00381cb014607e405286a3003e446c0b4801722a21cac6478c612292435c27d86b50231005e283852e800f11ac8a180f51d3a03dc237914b02263e5421c8217225a1234a15915100c614d427d91490d32001c3be80690ea614cc88d85111906218c00b4069805a23140344007a29614d427d914928564544003857d0a6e469c42f88a5190602e488d4007805a45448a58d9b0ade001c99c8c20800f1c6c086914b1b3636646ce874704ae446c37e8709190608e464788a5115622b40e6885f0fb2469c477812d113a14440ac8873110e06243ee903719b2001c05040638c5611ac8a1846f2296044c07a90ad1d3a3fcc1528267100a1f6474e80d71f2a04540a7910102f62044031414f9b36047208ad4f32821044e6cd802b03ea061c0a78115022636320c3c1f50056366c0c343a1810a24f208cc1ef02321a8a1cdc4b724f10d7600f835c86db090c1d042f388d60bca1b5c0190b750cbe3148488861300642c742ef8f1e0bba167c4a706110b367d780138022004a148c25f12dd034639d80d084ef1d343734223873620b20fbc5df0ff105f65088065138d05c634881d30d15046e1c088f881fb0b341688c8111c9027e1bc809f138d0246356821680fb11642c58452802701f4048801306f20b6407e84a109da019430e84e9293e046c0a283ab116e0cac5088ab115464a1c2b493b124e9046e31f832d00fa13a430e949f27ca046c77380c701220b6417a8065051605c41959469044505c630e949f27ca01f416c8403002625f41d388e3136648bc90d928d02fa0f044a28222823701f4063809105b20bd407e863f065a004c27680f705224f9408d40fd8c7e0cb40328b0f01fa305c219863f065a03f460b807d018e024427682d905ea004c8c88171131636ec34f85930ade4f2a0b8c06524fa07dc1b2802b293902460328027012105760ae908a8123024431f8171059e01f48c882770f750ba629080ce84ef0ba420193ad04ee033c8bc86e911c6229a167c07d26a611240b8c0910c7e01f400984ed01ee03d414893e502364d4c10b411ba4fa305c07b80c700ca0ba4145853311da337c3a8836c81230cb43dd85c129c901f631f807d117a4db40d388a680fb01f430e82cf012251a498040c390de14ca03ec11b0eb613b4032807d0a121eec2e483ab06c901f6a01861d059e22f400986c901221e3c061401380ca1874130824f0c7e500c0b8936d00fa0b3c9809483289608d4005801307de4e3c90e85090b060c8c292836a82e318fc27783f1018e18fc12784ed0c3a09849c0832f182e05c417a44ef80ca4cfc31f44ed8b8e1eea275c67b2806493c14d85e10e1a276468342aba0fe42641558fc086e701941b9417f82fe21a2272c43d1f0513261b28dfd26c509d69a985eb26dd099667f85410b6a2fac27b91c10b19082e10584c91f35082e1058fa704ca11cc2308ecd1f3233e470a84e308723e42105c4c91f36082c2e08f6704ca17fc2f0862904e909fe24393f884cb09fc766826508e63e9a105cfa50416110470a44e3890e085a13fc20b1c2a09947d38011087e11847cd8f99088210e47d28f9108f609fa132cf6704ca082c70a829905663d147d284cd8bc2493a132c20b1c2a00441328ecd1ece271c06f8f9b0d061a140d544cb9206139a132c20b1c2a00447708f668417132c7c88265086e3e920afc08b001e0094105804302be1a8a264c43f087a38541328fa4886b00a416c802706220fa64b6806c85a7011403642659ece09947cd8107086a3e42132c26501630cb4058807084cb1a0c7d38265096211cc76642658d063e9c13284611f31099619684cb1f223d1409d82651e7e00a425484c884cb0cb41d285d9007e3d9c132828f07d20b5416b8f530c4e0b4c26692bf1eed13361c782548997041c7b344c98d063e9c7b3832d074a4f54230847308de3e647668fa129d6009442880a8895f00947fa4457890e3412021d2ed1856010402186a2841311f4104426f840609ba0bec17d06f10f560c7889b10a50d5e7588439226d0d4e0568303827e11da11ec5a3051107ce00c802b027e061a0bbc065015900660bb81f5005602bc056801900ca053e284814e82ef025c0108177047a0d4c01d81f31a7a348c69a82671006117c4458d2f189e35bc3968d2683e70c0c04b835300760d5c0f9831708060be21abd40d017a043c3fe88131a320b5c12c8d6f1b290c0e0bb8303062e35c404b80211a96) (ReplayFast.packedGroup 6 0x2aec00b4031806225541a7820104422532018c031043600c411085c50bde015c01c801712aa002c1a3834f071e491c0318299087240ca031c9d50dee22e443f8063094201fc2ac8ac513a101fe3b2886b05b9018e42d91348063015c4aa834f085a00c403f85d700c501fe4aa834f00620044934834f12aa10b4005834d1bba0992031c2a313a5015e00b834f01b2015c03184411e6d018e4aa834f04422b3a02bc02d23f6005c06f834f0102456c1a780d7152a41ac01c80e3002e0004085825b12aa015c28184e300fe018a040c441002d01fe1628081102d00e601c8347069e25540f0834f068e00e44aa822111cd00e601c8473002e2554005834700fe448a01cc347001600e44aa9123068e002c01c91f71e2901fe21c8221222900e61a380e300021a6c0c3801700fe08840e581d10b8a042c12d82b9248e181c2e78039002200b40e180a900ea022c30687f085734cac0c341d188723c3a0c3c01712aa0d1c20f94d10882021e271800680ff01fc30782b900021a6c071801704b6002c1a38335069e47243e88441087e10e43fb85cf2656001c88984e3114101fe000869b01c6005c1a3838f24f610e41fd846100fe14fc6898d6b282635a203fc69b04b631848e4927b0e461c743e887d70fb2110431788210b4222ac9fa86dd27c601fc37c85d5116220a441983ba802f25541a38335002e021c0e884731be6061c2308e8283a3005c1a3808712aa38f4307834f01c600042378e8908d611cc2308e851be63a0c01681d11d0e4a44747869b187e096c0e581ef03ca47243e8885f0fee4fac2e7851108422f6474042658022181c08e41d192aa021c1a3801708de3a2461f8264810f005c0718001021625540058335069e021c1e08c5b13de392430781d108c23a8423584731d4e380c09787d1102620842278265097d07461e081d11c06072c016837087831cac630801b0326072c6f5802d08c24a447204087802e038c000895500160d1c1a7834d010e27bc3958c610396070c6f44087802e25541a78087078211cc70143c192aa0d3c62d91f5152a070c8fb85a30b4a1dac3518fd70a05021e00b80010d361cac04388a50d7d021e00b800112aa038c410885f27ea0eb4078847308c237dc34f82310a6e469c6fd40178002255400580e3068e0d3c75c8e8d002e391c1e08c6123921cb43e88eb11042217c9fa83ad01e2021c34f82310a6e469c7554017869e002c4aa8eb901c600041a38e8d075e02749fa8e01104e00b43ec91c90396005c9488e9e8783072c0e881c31c010dc694884611d41070e016939c8327074463040f193fa47d2000c955066a064c005800123ee03c20c9c43f0002171419a81c3042e0884303924700220dc49a9819286e310e483841c3887208848694001866a2554005800121ce11047374001866a0d3c1e083710386255400580e3069a0f0c6a6811d000211cc77f40019a9a0004395802d000e022c05481cb04ca323c86f43c3866a070c4aa8441086e118473184e31cc9099627d826487830cd44aa8347219e11047304371866a002c4aa8371088227821b8d0e308de439a0e1c33512aa070c86d84410386399a162c3af01020b120b3c10d02cd0c6634d927a85f7091c36d80be813b0744085869b075e20c4097402f82161a6c04e400b857a002c2e48347169600bc18c85c900162d2c1a3802f05f60884a3d8e5085f71404a72400b83a6002c0718347069a49f415e8321130a37b472781d106f1002e1a683470b920bec93e909f00160f04004892f06e2074c1f2863f09e213541e143e5869a0d1c2e482fb24fa427c00583c1001224bc1b881d307ca528c9f28861078710bc1e143e585f60d1c1a6927d04061d3c3a185c9213e002c1e08009082224bc1b881d309aa28d41e1c055005e064c72843c18c36268435d864086e349f417d8055068e0d344c242fb878249f41a385c900aa038c31e859f0c360dc41908cd705f607442a68cbe878300440e98055068e00bc0c994e5074f0884728437183a60d1c02a802f06331bb413ed4e511e2394208cc1d11a4d038e1a680e3023209f44aa8a9a84fb04641a68319002209f4190c01306290c664aa81d302320d1c017947b29c909f61c88f6283270c44608411984422554071834d023208844aa86070d06311a071c47301c5046608c843f0325046646c8e0c81c70d3419a80e31d7e0d3c105811904fa006c75d427d869a0cd40718ebf064209f41a7820b02321cac34f853704161afc452885f06323b142a0846f1d8d0c86071834f069a082c19a869b08e63afa13ec0e3069a18ac2ab40e3a3ee038c016834f069a082c08c872b066a001c1e1825b0d3609f40448a9523ea02bc00885a5039635ec1d6938f07ce2adc5b888390c5a17c213ec4611e96183c13e8893080e542a152c19f008509f640988210d36113a071c119069e0d341058347066a061c07182a5003609f47a886630c0d0a961a6833501c63dbc1a68335044225547b484391c0d038e19a8347030e04641a7834d04160a940718f54854b0cd41a38187069e0d3410581190cce09f44aa84411c0d09f6395869b00361afc13e88a50c16217c8ef853706323d342a0846f1e9d09f61b886be830f189c36f8d7a82ef10f47be4159886e3de20a7c4411f0504664aa8118825710e47bc4119868e0d3470484411f06)) (q (ReplayFast.packedGroup 6 0x194268916903810176001805d00c649f404380590052009c0328353010201b4020868d24e24f3c96291531362022c149833b033624ec04e87730c8a16d410b8d870c290276884888881170164013807501c1021e02c802700ca00a4031927d24e201749e792c5136201d42e5835512f2038434693cf22a60164013807500ca003c14986c70cf2141c2f68b9f114616a405382170ace156c228856d073e2ffa040c07500b2009c032867124e20382031c0590052017403a8063279e23343f98fe880ff000c17e88d1068101ee001893880eb0164013819f18a210d402c4063857a016202ec95500b30174563806305620162031c06300ba2b1c719829700b1018e02e8ac7055e016202ecac700ba016415a829d202d01765638e2b1cb60a7c02cc001038d015e1d7872f07ce20ec607404389f62f7201fc2f3228a117c8ab403b86c600041af40398ca64dbc1354037807e3e0c0bb803f1f0600e401d8e09006e3e1421b8f790bd609fc031403f8076382401c80450086007ca8483a512aa47f426440399eb200ec704803f1f0610dc01c403f807638244aa8f591e8600ec7048f73052e015c79d810f0ffa202402c805d1eb23cec08787fd1ef200fc2ec8f73052e20245ca8f49006e3e1445e806388c23dea02ecf590076041c70440599e860b549a9847527c23de202bc03b260a3822021c32d1c1200ee01d80371f0a11ac7be403b825600dc7c2846109c63dea01cc1071ef100de01b8e09007200ec7c0847108d23b0467c8f7c807700e401b8e0927ca010c7c184e51efa33e401d4043807200dc704930523aa3cec02188da8073000c01c80371c123d6400886370f5e0b6402b8f81130e01642ee924e80b3000c7ac803905b218d43d78637006e382400880571f02261c348805911b6361c001801f042e122c49d80c280b3000c01289cb095e0bbc10b405788e2117c76084af1ef500e601c8f8108e2117c2348ec11ef63df430d845717ae3de421b8f828073000c01b8e0900723cec01480570c7e231400883a10155015e01c8f3b0b9206d446d40398072010c76088db08da186c5eb8f7c8087000c01b8e09065a3d6401284b1059a3d0c7a4828f021e0b5c3fe88131012096423a8f7b1ef23414249815e807700dc70488db04fe056201ccf83086e3de401c8ec111b611b42718f7c807300dc7048039007613947be403b8006085c07a83f5091e24ec021403980063e0c2728f7d09f6141c2718f7f0416236c34c80f5102a0a947b94037806e10fc7be40379eb20c842698683029d00ce32981f709e500c62fd80be805f4afca7240218cae421200cc28d09a5000e05e83ff080200c401780331a4a0a7c01b802118de000c6918019281a0da46538d0b0af634f41aa8d27075e2c6a01bc031005e17bc65c802f0066349420080371a2a329a01bc127007200bc0198d25006202f401b8355067634f42bd8d22806f025c017821f044e00da01cc031017a00bc0198d25053e10046688039004e05cc0ca8ca727de34cca078d2306d22a8a01cc02f006217bc65c4033805e00c42f781a4806300c4019802f1a4d00ce05e827107fe1e5401c8c310076015c0178021017a08b41ff821f0802342c6378d2300320ebc0198ca700024c1469281a118660da40bd8a3680af118c236802f1a5e5094698403b87fe1e5405e8271007230c4018821f044e100c69b8d1b061e0b5c6b18b09160e0ebc1ed8d4d0e6a0de201cc3ff080600ec04b801927e2008401980bd07fe1004000802f1a1600e4691403b805e08a201bc1fb006e0de201cc3af1a4a0da458d40378232329a018c02f006e00c46538039004200cc6918355000234f49828c871a4a4fec5da8c328073025c23682291a621a0c01d40378062006401b8c6f007234ec18b803b88e2118c69a8d2f0eb6243201cc0370032084a01bc019006e1e343c2879113860d2405e8271068900de1968bf2806334dc017c0bd04e2100c0d64003817a174c010802f007600cc13380190ffa326c638880906d2000a017c07b003200ca00dc73f0e9611f200bc5e10eed002e28d94308003006c018803901c6005c000800b068e0d3c21f8607002200dc63080a103aa073c0e6805d00c201644e689d7005e1d942b78cb5139e27444ea86fd089a1e9443640378036038c00080170072181c008810b006e209c3ec91c9025a0f8402e8061139100de01c80310e4a1c7c005801b0b8a00dc0718001002e181c33184390bde1a6c085825b071e4ef49fa83df07ba04bc3ea87d70fb2207445593e3248e18142e785df0b42362481891f700ae00bc8518f190c96026c189405787f64e7a01bc0e30002005c01880390e56006c0508173080a181a00dc017088200e401880370e56015c000895501c6318400d81cb000e070c16f84e31c8500de02b802d00620004071803700ea018c9fa88270fb21db48e4406380ae000401c801700160eb41d780f1088241a201bc03101c600e400b80010216002c21c802f006e018c41093bd27ea0d9c1d7807f075a03c203fd06322f2402a031c7d1063900be085825b0f661ee43e888a5104600ba02bc00b00ae038c4aa8001002e00e4018898d013a213422089a90dd6504c8344057807200c43958017000225540718081032610fc5c48087084500c61a7800b0062255402b82210635015e018800b069e) (q (ReplayFast.packedGroup 6 0x9344cb8203007621c41b2938b037215d40348029057a008c22a804729b9031623b800307e24cfc101404b86060e3c00183f100a6080c497803b0ab215d402580c5166e060c25082170e2251ec19791f90d59031602583f10006080c029874303a60a6c3d783f10076080c03480530e36072c34882d90ca645a4075404b87e200ec001820300d2014c38d81cb200a376c26980ea80070fc40298003004a00ac016836500960314a818053200a15648d9838f09450336269802e818b40140e9827c8097012c001800d07e200ac01d9263005a0d9402987af196a074c14d81711b69000e02583f100a60314066803b01aa07bc076800303a60b344bf829f08f60eac2d781930f86059446e40038f5e0fc40298c7908aa2cdc241815f029e000c4bf40ed81aa15d4062838f00a615648028ddb0e2103561f880cd00760314000804b00a6540c06a82cd07fa25fa06ac7af18920352075cf5f12e242ea066c0c5009604fc1d540c58606012c1f8805300760d9493e950318f22a542b981ef2546031414b9185058a1ebc37685b523be1272062c3f106ca49f4a81805304560a7a025c3f100a6003c0628225043a08ac075804b019a0a7c0ff40cd810a0fc40fa8e3b03b60124172404b81d60314042821d044a0fc4029800f009607d409c83370ee2076c066829c80970ea407580c5010a087411283f100a6003c01d81ff064a15cc2ba80230096047a075c0c5043a08941f880250056126499f81fe818b0fc407580c500560eda062c053001e03140758779010e03b40b780f50aea14ba07ac16f07e230e436b40ed87e20a34087950303d23022043c163010d03ae1d484770f3e00041f88053007647841bb832f051a540c0e980eb0b3e376ca7340eb8f5e496c3b184d6818b11ec029c0c5018e03d405280fb07e203b402980eb02d230243b241698942019400886cb0d9a2fec1938867121103ae07d83f100ca14d41908b3280a703ec1f8824f046e03b407581bd1176031c00f87c7018a03bc03283ab037e014c3668339178237142974053818e031407d80ed07e2007c12782370f8e019400080f51f66014a076c0c707e203140ef8229049e03ec07782a3029603b207dc0c5018e07e42ba80a5003e028c077828d02d203b6032852c818f093c032802701f503161b9830f018e0294179830b0e6203149f88329271d031618782f301da03141899225062a3942189c30f018a0bcc0088313085e16b49f28c91062a241a189c30f01da36ea187c24f02010c2e2dc801f23ce07e4590895b12be4f044a742f3849e0324080417185b240141c1817085e32ac45b4830716850bbe0ec821684e709cc1f942df851a22220d0c5c3034216a20f6c1e303d90ae62ef9296801713f40054283891e073211dc23b098d097603294f284b71d542838ba28467170c34381fd82ee1812049c02905a5023e0478092832333141e5811882f753ac3e1801f198e170c18582b882931fcc43488a9133606dc02f80b50b6e2c74073c15b168501661278065071e009c25e8149014a028c073825d23ee340c93e91f50b7e01642d1839b01de08b4139825b00a207f2073c149014602940328027071e12f412782330322039c12f839b0b7e03bc1148273252e1fb41b24149897a0194013824f071e3f8c7738149278605ec063828304664b040734283999a0cec3bf878705060e12045c56f01150b762188493030d0b5e37785fd192501ee012807a832700940f281928063091c01842d5967a2aac0088b590f560194512836d108e21fc2608b5684771d5c00f812081fb08ec1bc4063842e361c0314003800603f2132c00304c90b1600187728243000c0904149800605220f6c00303d9024e00180928573000c20542b180060efa157c00309490a6e001829a83af000c0eb42a580060ef2151c00307310476001811c81ff000c07f429f8006272a14ec00307190a660018baa852f000c48d42918006234213bc00304ed0a3e001880a851b000c351428380061f8a01ac003006909fe001863a84e7000c311404f8006013a065c003019509ae00189b284c3000c13940c18006030212dc00305050966001874684af000c610423580062bb2116c003052108a60018bb8844f000c4ac4221800624ea10fc0031259084e00186e08417000c59c420180062f320fdc00312b907de001898683c3000c2f141d18006185a0e7c00311c50736001850c838f000c45f41a580061ffa0d0c0030f2d064e0018782830f000c412417b80061bd20bbc0030cd5057e00185e482b3000c28a414f80061382095c00307f104660018256821f000c11a40f180062c52071c0030f5e1c2c33540df81be04d4008847b0c560cac07184f1051612440d58ab70efe1df453581b281c70cac3d781ab0921037e06f83212561037e80292b081b3000c0ef8e3b03d2234a05fc7c3198d02260018065011202ac012847b04c202b438a824d2342356405f828b026a2e84481882509a6237205fccc70b6a22146bd40bd860a0c1c4f5801116e1029e84d84731ddd028672e817b1ec9027617887af0cca30c4937408b927e085a043c003049a24d2040ce5d08de3962031c019093d017602c80271b1601644aa805d26a60164014802700ca04ec254806280bb000c02c8027033600a40c5909f00ba019449c807507221c0a031c059004e) (ReplayFast.packedGroup 6 0x56c58e809902c60e3c05b8147047e2cb41918da301360e14369950918e61ae432c409b9b461e1c1918147168e2a9c2fd8005200a51ec350813511f614a4140923b167e0b2437885a90d7202fc12a85c9279d02663df94ba80b7109c01383d301360de407e80df1692288455389df00b62d1c3cd8005094217ec63d919f163a2cfc5a194370fd64bac2cb930b0ad61b5420c8099165a23cc17f83231cd5037e1bc83d3000a128406f89eb01d739ec02540df860a110a04dc3d3000a128460880df154e271c4938ab51422384402581cb01363ad206fcc1103960f4c2138005094202ec05e879b01be25244ef8a2116864bac04dd2730b2e054c0aa809b103d037e3cd85fb000a128418289bf0486357c4ed814b0096474423f86b901b70f641ee803b0646277205ec0bd169102ee4f48305168d001625c8004816f0f4c28b87f2800b036c802947b000a471492780b709e1001606f80050efa0e0c07580bb156103ae06f900501b61a041c18799000a0eac1b3895500020e3c2f7806f06ea03ac18280bd009626fc4f48e7b23a211fc1bc840907b21ae40a58fb281d72d1c5a489df168628841d1805b08fe08447528e6724e61a6c394836f0632026417f40df800a0e3c06d85ef01be03b45a389df168609243df80eb167d03b6182804b13d2092c3df89e301d714a420440df800a0e3c06d85ef01be0396294842681770e3c55b8aa71cf60de455a8a1101760eaa06fcaa7138e2ad45588aad048e1efa002c0db28f60b6400280df020e25b49b794eb074a0ed467e40df81be401400288df07063a4449280db0bde068c5538ab515624bfc43d88b502ea2a8c0758da309321e8a06fc0db260a17140f5400581b6401435082d90b821a04002802701be068c09a91f723f6178400482a901e2186c1e988b281bf036c00280df000602b404f83d31e0d037e4e38aa7048e401434085c10bde51ec35082d9191a13c466e81d10c3a139c369827b135e08941e98ab5040a449c13640dba00a51ec2e88dbd0d1a03941e9802701da441c73b82b3250e271c1ec80db24fa037a076c02700020eac75180eb954e2ad45088443156202ee05d94c7224d0396802868d000b4014a3d80051b7a02de31b84eb248e1f0c13d4005800a3374278947b016e039400087f50b92132a072d00528f60b643488799186a18ac7518aa7138e2ac455b82470ace166443c888d0b0a2a946d187f31cf60de4555824d037614a498988dc816f3374278900528f60b642e089ab09ce23ec4d7400589e2493c80282d90d221e64a3d810726de0af402a84f10c5600144e38aa91562039405b8479027e0de2002d3ff000a01e2072c9c715522ac455b80b708f2159c1b783790366025c126937481c70c4414082d9001e0c8c6d1900506c21dfc9e785c7099e089410240cd9fae07b205fc2330286491a05cd0b7056a3952046c2b70509020e8428e551ebe08bc859407d81ca4c22020c041093d01ee2178c2302da0b7a034c011000602b202bc5710d4e322c1298545021d00968ca802525da5104440815880a7004426f404f81724faa01bc0370a0e2554008804f03ae014c42586830d85014e4aa85c3079a47f4215404f8f86170c027803712aa0f3427e92970a5247f448c80110276142c283930506b60cc49e5895506b60f340cd89190bba1944a7587c300a61a1c0c880ff0562233c034405392aa2464008813b06b60cc42ef865100a609ec13a83e90792144c012829b01b9014e4aa8919002204ec1ad8331074a003c029802500ae0884046807d006501a60d6826e80af08941e3806904dd014e02a80110bde23dc8b481090901013e366803780224a5c09d80bf0bba177c0718bc129b9008e9628026803b11f41444015870217a41458015038d000e07580f500061b3436283f101da014c126813f006e0d6c027801d004625fc7d780252915007609f824d07e24c7c36b8969003a48f40d282c5004a111c022838a809f0fc409f8037049a03d400180530eaa1b5c03d923c806f04fc07a800307e2014c0078339271e00dc3aa81d3182e25a40908069005d00de0018339271e0ea41c7837f027e09340b980f50d9a0fc407680530396013c3d7874b07061b5c4b48237034a05ac01b921b1af648042d6889922f2217491b805701063f247e18fcb0a7204dc5f385f717c9020e07c843a80af430485e84652151013e0018339271e0dfc09f824d02e603d436683f101da014c0e580cd05b64c7c4b4804f10ee01a401bc083006e3f1c84a90c120ea015c8274037823600dc7e08fb901f63ef208dd09b20f6415407dc3af166100de07c8f55006e015c7a340f9821a04a2041cfc9217a414484b808320ed03360018339271e0ea407a80530e7e07940e68085019a0b64a3d817112d62e92066c05307e2000c366817b11ae033207ac0030d9a1b2c36283f101da014c00780eb049a04fc4cb926b040624bc0dc874b0e7e03d41c780f900d225ac0b840f98406156425140f5827e093493581e7271621c41ad833101f2046c08c40ed800633bc1ac834f1a062fec1f886cd068621c45c8892f001214bc161874b0e7e063c10588b7065e3fa2075d4f3000503561208b42818b031485c846921890316235839680d3401491d947a809727941828ab0804746840b18025053d000e025800307e2014c00780c5027e)))) (q (q (ReplayFast.packedGroup 6 0x3d7c00690b7001600a403682d30381002e05b807900163d7a05cc5ef0002421405c806d8bde03047af94e52142011c4aa800b005201b2060c5ef016f0f14a724083801a3942027d0b3001a020c7288001071e00342f78419009e42ec7e286990a764fa2027cfc500de47e444390730a22013a041c12701060e9c7e2400d801a42cc02190bb065a53ac01383a502e6066c0b3853708b2135c206819307a100360068043806e181a006d30512aa003408484b10bc2493c1a0400d9f8a2554842833d213a049c133800d0ffa168c2d685af0bc2202480980c1191241cc1b38123280e116c1b283eb0c8202da006cfc504ce20143ec800d2166009c0b9812d020a042c83986b5249e03140218906801b0ecc9f7400ba9ca002c7e282671006222c00690bb0ffa217c5dd8c0b150a42cc288810d09ba352429b81cb0ac6351485a400da16e4214377830d177642cc60594e6801742dc8428fc504ce200c44585cf001642ec37782d70d82198c38d8631254242e2005cfc51776011c013806d02e600349f7800b2165006e00d8d5881830da413387fd10122084644831f213a0cf485940bf8b5618f205dc5210a36143c36685c70f6209fa010c0bb097a008205dc03d039e01945ae40218e9e1d0c01085c103f9008605d874f0e8631dc6bc81e100424fe205ecc7727f235e2010c0bd27ca02ec3ad80bf0b9231dc6bc8a850a42073c32f881b0a6a01946ed8020817f0ff49f2875b003e528c31e81cf0c3632a406840bd81761d6c00f874f0e8618dc31a8c650c42194c0608c771af2084c2148a84817702ec33e86370e861d6c00f874f0c6a1c040e7886f0022085c250852b0ade062400281488177134c01e81cf09a6019429a8533137a15bc29084151aae215413040b786824a4c483409d9f7e4fbc843409ba41605da04cc21b09a5025e002826e81230014454408b8ca64a62035c0051245019e001863e80b7267c17a404ba4760a22002c00500220bc402d84bb000a01940138011034e016c250911f06f20bc404582450c5209c45a28ab316de1e9c0258b27076206a4111887b03aa4972025c00500220bc403283d3004e069c02d84a1223e0de45a28f2b16e22dbc1b98097161e18a418a82e702021a84140809900963f6c68b85a50c4e15642aa8b6480b70014008808b034e18a403582810122019c04c839b0c0e016a04cc0110432093c0c69469131d0246045806b000a004403283d301222a9c943809b0c0e016c10c824f0131026e55380050022019401381a7223e2c3c04cc37908860f6c3e64091800a004403283d30122181c0028065004e0c8475180010cdd02460028011011601ac03283d305e23b5412285f7263a1174303805b01ee022c0028065004e01842398dfe811700140328011144228441838a2c80d7001400882f10c5209c40358ed5105e50ea035cab3164e0c045b7405b80b6001400881a705b20194013897323961284314831505ce05141408309045a070c16a800500ca0f4c195928708860f642af405b800a00440d382d900ca009c4b98629062a0b9c19083ab028a0dec1be8309021e04740e2825d0f61012e032802706e62c3ca348d7a800b0b64350947b200a0014025838300b653ac0358075834208cc2f0870d29bd01ae002805b00d64014341804b070651ec10b93532452217434f921b07da2032035c005200a016c341804b0706000ca3d86a105b201ac14094eb248e06842e2808b012202b410b807501321c2c1758de302310266914857919a6062434f81150a520f3c5084091a00a0014025805b0d0601ac16c86a1070651eca7582810342000c3ae870b015a085c06e8487127d022e3e181450d06041c013922b0276255404585290dd20a543858118811714ac175808b26b101d6025800305b251ec0a2806b00b625f48028665100e0014a7582172452034c6349239046901aea3d9353042e001202dc04b07064014a3d86a105b21a2c31a863700b6162414086e30139016e02581710fe640141c182d90d1601a4001947b0d42016c06580cf00d648dc20a406b819e4d4c03a806a80b70e0c16c868b0c6a01a4001805b26a6027403a86e50bce01ae3de809f1e05016e8bc847d0e1a1d0c35686b1041d012e04c806b00960e7c05d404b8132109c02d809b02c601ac1c78147009602dc16c947b028a001455b80bd06f209349198107076a4dd404840bd938e051c16c947b000a128480281cb26162a94a3c83231b46383c3bf8787017e033c34580e303560af404f8b8880d7026c04c805b084e001425080bd156a2adc03580eb06f101ae2948aad138e091c00284a10282012c30f806b0d720ea40a840bd80b6026c04c8427017602f418280db0a52278a06dc305000a1284025824b1cf6187c1bc91d10d72052c06d409b8132384400284a10fe6026c06f80e501760c144f1804b04961bea072c0df0132026c3f98e1100b6109c00284a1138e2ad455b8aad048e03941bc81410096187c2cd91d10d7221ec1ec882b058200ea072c005094203aa06fc0e500b5026e551830513b5026602d8427168e2d243cd809913be2d0c1248141154e0014250947b00be17ec233815b08322c742cd887b109e22d42948b3f0f7e1bc40c2838f0d722cec0a886ac81332d0c00284a106f22d2444f887b116a03f45a3879b13be2a9c02d84270bf6) (q (ReplayFast.packedGroup 6 0x33a430d80b90186172419580908173004405f40b18f1e02ac04b8065183214cc372924f017902ae3669240812f019404b8532814f076c0108454812f1ba425e4031968a00c434b800516d212d420d4031968a01944f3809716be2dbc36c80311565027657488fe812f025c516852916b102669a7937a812f2d145598b69000a0e74106841a811b16b460a40878692099203bc4d300ed021600293ac810300141d4838f00ca05cc0408085010e02344f289e902f2276a046c90516d60bec592408793be2c740738b46810b00140328173010217ec30481b68103024455884c302f901d66ed800a80bf004405691f700020014016801101560204008802d01560214007847b0ef2017c03a824d030e021c2d7879d05dd021e0168011001e11ec0558085010e09343bc818723ee49f48a98faf2212312400080051fea0d4c198888f1a06000c01d81f9257613e4287839512260772040c3d3232a4ac203ccb0716320f745844075a3ee49f4346405fa4fa47dc15d40338b8a00040f540238132255400f868300460014250838f00be00cc72c405f800a128423780331cb9008e002801109420e3c16380331cba11cc6f6401f800225541c786070d06008c00f80050cc612840198e191cba397c72791b70e56200444a863308c2183c72988bd1c71007e30387c3000a1a0c33f801f29d612844aa838f055e00cc04040238c0e1f0c343867f0022007ca7580230b860d4403a828f248e121404b89690159008e011804da452085a019c005002221a402f80908047181c33f8c81000253ac10b935301a6008c3038683000a112c0088955014e00cc17e819d04623044a198e571cba397c6f683b91c09008e0088d7b06d602b44078fb2802b1dfc00a401d800a20d200cc25f026500360068019004e019400e9179000a01e46ed935302910076006801d004e019400284d321410036013800d0a52007400c806512aa001401182ed292e033c0a4402380321fca006c01d0032009c0ca817312aa0af4002800d0a56008c28d851d21420d84342867d0f25008e1498f57211e422c843809d0bf62eda00ec5c123a6009c0ca8065000a181c92786810bba137c10f81f704dd00660138955003217043fd4019809a000c278802700ca137c0c58955003a0e940ca82bd001a0d841918cbd0046085c91492c3106e1d640628018804700140058c352912008c9a592c2809b009c0c58955003a136415e800d032a0194007865905320d9200ec02712aa0af40068005032a01941d2863f00064da400e93e525860d941f68cbd245201e200ec003004e019415e80050eb202e455a400d801a032c31f400d8022009c0cf8037001a007416184df018a0132006c01d0b8e009c021808d016219f40cf8217001a023c0da408d876a010c013819f003a02c400282c3018a229a00ec02700ca023400e868509a500762e38027008a023406d819f01a2007430c81fb23c5007612f85c708fa007464b89ab054a085a046c005008a171c013819f01a2062c0ca80650962036c12d80c10a52221c0059169000a01149b7808d07ee0cfc13740d184be16bc068828a81b70014022922b09621d5c3aa826e81a316d43558c9881970cb400287570eaa01c426f819504dd030608986d080330304002801110b6006410b849f11ea24ba062c01100ba01c404781b50b46171c00884af0c360e9422c87b500e2062c0cd8195018206f4581815905ba480c9798291186a149a060cab5000a004405cc09f016f4d84776408f811e1ed44bd80b6811f00440478134816f0014008800f0c3618dc475865305ee3174250814880e701cc9554083865a0f42033c01100cd01e6268806fa2d2002a036c4d3001500ce1a0803305f9013e0028e4c808f12846ed84f322d101065a2801113bd00ce8c78627052100ae002800a801b011c020400b80ee002c0158f5f001a39443e19230805700340158173122a013a015c00b29ce01b4006802b0fae04b408590730d6a098c082804f0bbe146c52d85a909f20854228803280db002c01587d7025a042c839800d009e146c27a84fb29ce42d42e0846f2171013e0058e50805700ac7e2880300160034133806f0b263942015c00b01720e9c85b400d801600ac85d800d0b9602e485b81eb00020036005800d216e0ab4036400d801a00ac85d850b1ebe0ae4041402b80f200ac35c800d001602dc7af804f29cd02de00594e70a1242d40058fc504ce11bc03784cd217101e635c800b017242dc02786a51ebd00ae401888b0d7200348598077009e3d7c28490b51262135c3db8d6f21250036859800d21761a640158f5f021a01e43fe88051006217c3ec888b234a04bc71785370396159438d857f216901e60158f5f00f23f14006800b04ce013c156402b805601de85b800b08823952015c00b1caa01e47e2800d217642cc0159073022201dc809806f197609a43fe836910be421469593ea80ef002c8598079005641cc03b81970a6901de7e28e55210a01dc72887fd0362221a015d0b3001a01e405b85e10056098c1a0840d0b82186c2d486af0d6604ac8ea402b822e002c0158e5100a2389409292c10cbe544a05bd0bb1f8a002c72a806f066e421409a85bd15e218c413e90b880f3002c03c8f5f01721a9485b4079801a013c00580b9216d003600594e705723942005c955078a) (ReplayFast.packedGroup 6 0x2794250800d00aa001401792a9031602cc05a84df101e2c4c45784e30f89006e29e8011003627a43318041094205cc00e839f02f90076002841a8037128400d87f30a7a000c0068055258a214c26d80210a56001400e82a1255e1eb41ec8cab02c218943e28078803b09245a387a5003a4c2200dc53d0492000c02a8005036e106c00d87a52612136c010801d995621f459d86430f8a03a405a8b08803706dc20d8b1d02b600b200bcb6b073e2d0a001c53d0006011409f824d00a64dd4049801707b20d944cb8203125e206c00d827918d2012a00bc24d027e014c9ba803d0942024c0028035003a0d9400b82aa807b0044015801322d24d2c2a1403580220e940c58093049a04fc0299375094200d42a194eb05a248a401b4035803a001400682a7007a00d42a9847312c900f6006844a8077024c29e800d00264f3c02e84a1258a1fcc0484037a912085c0154031820e015a017cb4313ca12cc5a6402d954e432c558402187d60e1a009c68d001b00440078013001a1284a448095005a3234010402d801a128400994890ca6004402382bf001e025401786370f5e1c2c016829b0232023c061402d80264dbc008800f012a194c31b870b0e020822010c01300ad003600680050026104c0054013805e004c00689ff005e008444b81348043194c0108011005e18ac174813d019e4d4c30e85230a3610948bc8389005a1a14271811907aa03fc1e485c90b8e31a443b80051b42154455a8037013e00649fe402d805e0662010c011001e00bc31b80210ca6003409a80511b52084a010c02f002738940068134800300c412e8005000200b401040018002004c1968086805b01941e940218022181c250815c802700c401e802f004209ac04b82d4800301940008031005e1d94196943304c900060098031065a019400886070a6614d400080210fea02ec1e98414800300c405380130eca019429a85330076085c000832d000a01947f1945d12ee0bf2000c0c90062000407b91f503864ddc01692290b4e0d7411e88530589004e1b28031007a000403285352866053410b801301ee095c057895103b1004e03283d3002500ee3b28509007500c60088031007e000416580650472001419684a1002218fc081804315c2290c0308e5c808700143d5840f108a22443398b011b3e01ca01fc00500020de401f8ab71692019451884a1073a15a4463403f800a00041bc84a1113e220c4249307154e0de4250889f10fa224400880310c6219ca000c043071e000401f404380ca010c00180010c2224a4063804900c6013400289c12189013602180650006184406380a300c60cb40008929009201341c9818100b2159c06c8356809b028c05280030c220cb42df82290fda0132031c011000600040d740498146029407780110062019400181f5051a16fc0c086310006184400081cb065a01640028e5d00923d9202cc32d009b001405040498022035c09884410fa61f5c86387c1100635cc133901904a23f32021c00500850006000800500b2010e250801100ce000c846810308361dea000c303004600040178005065a019402180ef014a028c02e93ab04be11bc035828d0b7e0eaa021c02f065a010c1a5811c80870cb44c2403f8942024201bcefb005e02da009c417041e212c30d8c910026004401b86c30892161c9e1848705f20b8a01bc00d1095005e10d80370696005c3034037806e00fc2694037806e4a5c2ed85b329d616bc157803f047602b40f8403f803e005a01bd2970bb616cca7585af055e0ae42e180370092000c36b8203088a35640798533098a203c8ef8607008607ac04d8047005e1a1c01f40498a16506201bd2970bb616cca7585af055e08ac8b6836b12d1005e94b85e1006d005600a85e1249e012200ac015002e1ebc3478ab9001a018a00bc0170022000c0558011257e005c00a804d00c70014728404d8cf6194494b8d770ca6004403d91a2806f00dc09a4017802e00bc024c005002a1ebc008919700dd005e00b8637001a07aa00bc0150f5e1a3c3279197002204d41d28cfc802b005400b803704ee007c09a401780d200540118011026a01c40cd818b078a04eca7587c30d060014982845b040e490403f8216802b004400180ad000a491c2e285e1252e19fc00186830f5e02e4058878b002e005408c870b0896096466991e0802f491c2e2868301620f8c01180050bc24a5ca75801106c201341e292c1002e532c024924107a6018c11340b18d06178494b80b101730fb459b40b1800a1a0c90d82fc81570f4409a402f805e001400580b103a500be0588ddb015612840588005005d02c600880b1000a0194013801104f902ae34080aa816302c405c815700260194250838f0c564cbc02e80bd156502c603380b0817b00145088aa70cea2a8205cd191065a004c0028587039102c600984a1071e18ac9bb93e50b3e00c41bc80b1000a4cbc02e8aa10e4e2a9a058c04d051102ae10f801e812b16942da861b092d015e00290a0807302ac00f80390caa320400883d726a648a49b7849b04ea12ac26680950e424a5c74883490a6a164c02b850e80730eac19980050016522401c869c815752240154039912e00e200fc005003e002c00884b880db376c036408b8942376c04584ac812f019460980ab012e02c4250878f00ca14cc3729421042e))) (q (ReplayFast.packedGroup 4 0x4402289030a52001432a91cb2326033c0078009275a533c00c802e801f003c01e402587a60014006908d08c2420ca6584e305c1004629a802503e62e8400b81350022009409a88970109005e00b824d040204d2012c655239601a402d899f24760224012805f06ca0954016808d05a1009632a91cb163d00762c0801d28221962003cdb1221e4a4c003401b809e009400d80051fd100963038003010500860108032801f04fc007401b801a00140144011a6ee4b02005c005001600a401781e30036009400893ad123e00da00dc013071e038414180368017008c005803129110006000801a804b00040124049800203f2023c001013d003e00788e8808b00046654043800212e2020c001108500fe0008c10807b0004054403b8002271a01cc00113bd00d600089e8806300bc1f5934b000200c437680748063004c0408038805f0004056400f8002003a016c06904e50086000802100e100a6000806c80434c140cf803b260a024c02e93050042024c00086ed26a61344018402180520004045930500ed006e16781b710d2260c0bf801b01a900761d480168037511c43e86430131005e0b18003276d00469d680cd29c9000600880050002083400540038022000c25c802a8007006c00180171561000e001801b0a7a2dac5a187a70022) (q (ReplayFast.packedGroup 3 0x1fcca654007801e00540058003000200340028021000e0074225400f8006021401b84870025002e01b800b008600ac243800500064eb2005c0230013010c015400787a600fc02740038002003402a8287000625540048b8f115e006c3828007083a11cc21b90f88013000c0048b4300aa12d40028b470072010403e40098006015400584b5001e0e7c0028008801f12d43d6804900aa00141bc80350ad20272005cb6b073e2ac2004cab5008e00ec03e8ab08003014c0004003804e020400140018016002400f800f00260024250838f000a0002005c00b0011003e0408009804a00440228ba10012005c0174009804a) (ReplayFast.packedGroup 1 0xa00a40018001001a001417e4003806e000c24380088007001c0058003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36426 : (runProg 6 (evenMask 217) (s36426,get4 s36426 0) p36426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h38 h84 h86 h88 h90 h96 h98 h100 h102 h108 h112 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u42 := (R u38 (R u36 (R u34 Z1723 34) 36) 38)
  have u50 := (R u38 (R u36 (R u34 Z1724 34) 36) 38)
  have u2 := (R u38 (R u36 (R u34 Z1725 34) 36) 38)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36426 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7290,(R u1 Z8 1)⟩,⟨Z721,(R Z4898 u112 112),Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5869 u112 112) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6729,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,(R Z7503 u88 88),(R u1 Z213 1)⟩,⟨Z961,(R Z5134 u112 112),Z961,Z961⟩,⟨Z1999,Z6072,Z1999,Z1999⟩,⟨Z2896,Z6830,Z2896,Z2896⟩⟩,⟨⟨(R Z404 u88 88),Z4098,Z7664,(R Z404 u88 88)⟩,⟨Z1191,(R (R Z5309 u84 84) u112 112),Z1191,Z1191⟩,⟨Z2168,Z6278,Z2168,Z2168⟩,⟨(R u63 Z3128 63),Z6970,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4468,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1382,Z5453,Z1382,Z1382⟩,⟨(R (R Z2400 u102 102) u112 112),Z6588,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3250 127),Z7124,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,Z7334,(R u65 Z32 65)⟩,⟨(R u79 Z746 79),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1773 36),Z5956,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2739 113),Z6757,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z268 u2 2) u22 22),Z3831,(R Z7536 u88 88),(R (R Z268 u2 2) u22 22)⟩,⟨Z980,(R (R (R Z5193 u22 22) u84 84) u86 86),Z980,Z980⟩,⟨Z2030,Z6102,Z2030,Z2030⟩,⟨(R u49 Z2930 49),Z6862,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4184 u124 124),Z7727,(R u65 Z450 65)⟩,⟨(R Z1260 u26 26),(R (R (R Z5345 u22 22) u42 42) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2223 108),Z6346,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3186,Z7013,Z3186,Z3186⟩⟩,⟨⟨Z612,(R (R Z4660 u42 42) u112 112),Z612,Z612⟩,⟨Z1413,(R (R Z5606 u96 96) u124 124),Z1413,Z1413⟩,⟨(R (R u49 (R Z2524 u33 33) 49) u50 50),Z6623,(R (R u49 (R Z2524 u33 33) 49) u50 50),(R (R u49 (R Z2524 u33 33) 49) u50 50)⟩,⟨(R u63 Z3268 63),Z7169,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7382,(R u65 Z115 65)⟩,⟨(R u15 Z763 15),(R (R Z5005 u42 42) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 (R u34 Z1834 34) 36),Z5994,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6785,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3869,(R Z7555 u88 88),(R u15 Z320 15)⟩,⟨(R Z1045 u22 22),(R (R Z5218 u84 84) u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u36 Z2047 36),Z6159,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z2991 u26 26) u42 42) u50 50),Z6890,(R (R (R Z2991 u26 26) u42 42) u50 50),(R (R (R Z2991 u26 26) u42 42) u50 50)⟩⟩,⟨⟨Z498,(R (R Z4262 u22 22) u86 86),Z7799,Z498⟩,⟨(R u90 Z1322 90),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2326,Z6406,Z2326,Z2326⟩,⟨Z3210,(R Z7054 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z657 79),(R Z4740 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1481,(R (R Z5735 u42 42) u96 96),Z1481,Z1481⟩,⟨(R u113 Z2568 113),Z6666,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R Z7204 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3703,Z7458,(R u36 Z161 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5073 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6030,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨Z2855,Z6807,Z2855,Z2855⟩⟩,⟨⟨Z374,(R Z4006 u96 96),Z7622,Z374⟩,⟨Z1150,(R (R (R Z5264 u84 84) u96 96) u112 112),Z1150,Z1150⟩,⟨(R (R Z2108 u33 33) u42 42),Z6208,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u127 Z3056 127),Z6921,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4300 u22 22) u86 86) u112 112),Z7852,(R u79 Z543 79)⟩,⟨(R u90 Z1338 90),(R (R Z5407 u22 22) u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u38 Z2356 38),Z6478,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3226,(R Z7091 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z704,(R (R (R Z4792 u22 22) u42 42) u86 86),Z704,Z704⟩,⟨Z1516,(R (R Z5839 u42 42) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2624 113),Z6708,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,Z7236,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7296,(R u65 Z19 65)⟩,⟨(R u15 Z728 15),Z4909,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1627,Z5887,Z1627,Z1627⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6737,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3771,(R Z7508 u88 88),(R u65 Z226 65)⟩,⟨(R Z966 u84 84),(R Z5145 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2006,Z6086,Z2006,Z2006⟩,⟨Z2906,Z6835,Z2906,Z2906⟩⟩,⟨⟨(R u1 Z411 1),(R Z4114 u124 124),Z7671,(R u1 Z411 1)⟩,⟨Z1201,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1201,Z1201⟩,⟨(R u108 Z2175 108),Z6290,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3152 127),Z6978,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z599,(R (R Z4538 u96 96) u112 112),Z599,Z599⟩,⟨Z1390,(R Z5484 u112 112),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6595,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z7138,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z7344,(R u65 Z64 65)⟩,⟨(R u79 Z750 79),(R (R Z4947 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1810,Z5964,Z1810,Z1810⟩,⟨Z2750,Z6763,Z2750,Z2750⟩⟩,⟨⟨(R Z295 u102 102),Z3847,(R Z7540 u88 88),(R Z295 u102 102)⟩,⟨Z984,(R (R (R Z5200 u22 22) u84 84) u86 86),Z984,Z984⟩,⟨(R u36 Z2035 36),Z6118,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2946 113),Z6871,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u26 26),(R (R (R Z4190 u22 22) u84 84) u86 86),Z7769,(R (R Z480 u2 2) u26 26)⟩,⟨(R u90 Z1267 90),(R (R (R Z5350 u22 22) u86 86) u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2272 108),(R Z6359 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3194,Z7019,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),(R Z4694 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1423 90),(R (R Z5636 u42 42) u124 124),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2528 113),Z6630,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R Z7174 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R Z7400 u88 88),(R u65 Z126 65)⟩,⟨(R u15 Z767 15),(R Z5032 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1874 38),Z6006,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2815 63),Z6792,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,(R Z7565 u88 88),(R u79 Z335 79)⟩,⟨Z1064,(R (R Z5236 u84 84) u96 96),Z1064,Z1064⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6164,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z3008,Z6898,Z3008,Z3008⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4269 u22 22) u86 86) u96 96),Z7805,(R u90 Z502 90)⟩,⟨(R u90 Z1326 90),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2338,Z6426,Z2338,Z2338⟩,⟨Z3214,Z7071,Z3214,Z3214⟩⟩,⟨⟨Z669,(R (R Z4773 u84 84) u96 96),Z669,Z669⟩,⟨Z1491,(R Z5746 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2574 113),Z6691,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3378,(R Z7211 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3719,Z7486,(R Z188 u84 84)⟩,⟨(R (R (R Z888 u2 2) u26 26) u50 50),(R (R Z5080 u22 22) u86 86),(R (R (R Z888 u2 2) u26 26) u50 50),(R (R (R Z888 u2 2) u26 26) u50 50)⟩,⟨(R u38 (R u34 Z1935 34) 38),Z6040,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨Z2874,Z6812,Z2874,Z2874⟩⟩,⟨⟨Z378,(R Z4044 u124 124),Z7631,Z378⟩,⟨Z1168,(R (R Z5285 u42 42) u84 84),Z1168,Z1168⟩,⟨Z2113,Z6226,Z2113,Z2113⟩,⟨(R u127 Z3063 127),Z6931,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4306 u22 22) u86 86) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1343,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1343,Z1343⟩,⟨(R u38 Z2363 38),Z6499,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3232 63),Z7098,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z708,(R (R (R Z4797 u22 22) u86 86) u124 124),Z708,Z708⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5846 u42 42),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2635 113),Z6713,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,Z7245,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3514,(R Z7309 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z735 15),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1631,Z5903,Z1631,Z1631⟩,⟨(R u49 Z2717 49),Z6745,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3803,(R Z7514 u88 88),(R u65 Z237 65)⟩,⟨Z972,(R (R Z5174 u42 42) u112 112),Z972,Z972⟩,⟨Z2015,Z6091,Z2015,Z2015⟩,⟨(R Z2910 u88 88),Z6849,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4128 u22 22) u86 86),Z7686,(R u1 Z426 1)⟩,⟨(R Z1205 u22 22),(R (R Z5322 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2189,Z6306,Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z6985,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4550 u96 96),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1399,(R Z5506 u124 124),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6604,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z7144,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3582,Z7368,(R Z87 u98 98)⟩,⟨(R u79 Z754 79),(R (R Z4951 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),Z5971,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u38 Z2767 38),Z6772,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3858,(R Z7545 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z988,(R (R (R (R Z5204 u22 22) u84 84) u86 86) u112 112),Z988,Z988⟩,⟨Z2039,Z6134,Z2039,Z2039⟩,⟨(R u113 Z2955 113),Z6879,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),(R (R Z4210 u84 84) u96 96),Z7779,(R (R (R Z485 u2 2) u26 26) u42 42)⟩,⟨Z1287,(R (R (R Z5356 u22 22) u42 42) u86 86),Z1287,Z1287⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),(R Z6374 u88 88),(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,⟨Z3198,Z7031,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z633 15),Z4708,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1453,(R (R Z5659 u96 96) u112 112),Z1453,Z1453⟩,⟨(R u113 Z2532 113),Z6646,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7181,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R Z7407 u88 88),(R u65 Z130 65)⟩,⟨(R u79 Z789 79),(R Z5058 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1911,Z6019,Z1911,Z1911⟩,⟨(R u127 Z2837 127),(R Z6797 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,Z7587,(R u79 Z344 79)⟩,⟨(R Z1074 u86 86),(R (R Z5245 u84 84) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6178 u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z3012 u124 124),(R Z6903 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4284 u22 22) u86 86),Z7816,Z512⟩,⟨(R u90 Z1330 90),(R (R (R Z5395 u22 22) u86 86) u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2343,Z6442,Z2343,Z2343⟩,⟨Z3218,Z7079,Z3218,Z3218⟩⟩,⟨⟨Z688,(R (R Z4780 u84 84) u112 112),Z688,Z688⟩,⟨Z1495,(R (R Z5750 u96 96) u124 124),Z1495,Z1495⟩,⟨(R u49 Z2595 49),Z6696,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,Z7220,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3739,(R Z7492 u88 88),(R (R Z192 u84 84) u100 100)⟩,⟨Z917,(R (R Z5085 u22 22) u86 86),Z917,Z917⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6050,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨Z2880,Z6817,Z2880,Z2880⟩⟩,⟨⟨Z386,(R (R Z4060 u22 22) u86 86),Z7641,Z386⟩,⟨(R Z1177 u88 88),(R (R Z5295 u42 42) u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2130,Z6242,Z2130,Z2130⟩,⟨(R Z3092 u44 44),(R Z6950 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z562,(R Z4426 u96 96),Z562,Z562⟩,⟨Z1364,(R (R Z5416 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2381,Z6518,Z2381,Z2381⟩,⟨(R u63 Z3237 63),Z7106,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z713,(R Z4831 u42 42),Z713,Z713⟩,⟨(R u90 Z1545 90),(R (R Z5850 u42 42) u124 124),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2654,Z6719,Z2654,Z2654⟩,⟨Z3460,Z7265,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7318 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z742 79),(R (R Z4935 u84 84) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5943,Z1765,Z1765⟩,⟨(R u113 Z2731 113),(R Z6750 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z249,Z3823,(R Z7519 u88 88),Z249⟩,⟨Z976,(R Z5189 u112 112),Z976,Z976⟩,⟨Z2025,Z6096,Z2025,Z2025⟩,⟨(R u49 Z2920 49),Z6856,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4168,Z7705,(R u65 Z441 65)⟩,⟨Z1248,(R (R Z5326 u22 22) u86 86),Z1248,Z1248⟩,⟨(R Z2214 u44 44),Z6334,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,Z7007,Z3175,Z3175⟩⟩,⟨⟨Z608,Z4638,Z608,Z608⟩,⟨Z1403,(R Z5596 u124 124),Z1403,Z1403⟩,⟨Z2478,Z6617,Z2478,Z2478⟩,⟨Z3264,Z7151,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,Z7375,(R u1 Z92 1)⟩,⟨(R u15 Z759 15),(R Z4980 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 (R u34 Z1822 34) 36),Z5978,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R Z2800 u102 102),(R Z6779 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3863,(R Z7550 u88 88),(R u15 Z314 15)⟩,⟨Z1023,(R Z5209 u84 84),Z1023,Z1023⟩,⟨(R u38 (R u36 Z2043 36) 38),Z6144,(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,⟨Z2965,Z6883,Z2965,Z2965⟩⟩,⟨⟨(R u90 Z491 90),(R Z4250 u84 84),Z7793,(R u90 Z491 90)⟩,⟨(R u90 Z1318 90),(R (R (R Z5361 u22 22) u86 86) u124 124),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2300,(R Z6391 u88 88),Z2300,Z2300⟩,⟨Z3202,Z7036,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z646 79),(R Z4720 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,(R Z5698 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2536 113),Z6659,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,(R Z7188 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3683,Z7422,(R u36 Z150 36)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5069 u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z6024,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6802 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z365,Z3976,Z7611,Z365⟩,⟨Z1135,(R Z5255 u84 84),Z1135,Z1135⟩,⟨Z2096,Z6198,Z2096,Z2096⟩,⟨(R u63 Z3024 63),Z6910,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4292 u22 22) u86 86),Z7830,(R u15 Z519 15)⟩,⟨(R u90 Z1334 90),(R (R (R Z5400 u22 22) u42 42) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2348,Z6460,Z2348,Z2348⟩,⟨Z3222,(R Z7084 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z693,(R (R Z4784 u22 22) u86 86),Z693,Z693⟩,⟨Z1500,(R Z5824 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2610 49),Z6703,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,Z7229,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3759,(R Z7498 u88 88),(R u1 Z201 1)⟩,⟨Z939,Z5099,Z939,Z939⟩,⟨Z1983,Z6066,Z1983,Z1983⟩,⟨Z2885,Z6825,Z2885,Z2885⟩⟩,⟨⟨Z397,Z4076,Z7658,Z397⟩,⟨Z1187,(R (R Z5303 u84 84) u112 112),Z1187,Z1187⟩,⟨Z2135,Z6262,Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R Z6956 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z577,Z4452,Z577,Z577⟩,⟨Z1371,(R Z5439 u112 112),Z1371,Z1371⟩,⟨(R (R Z2396 u102 102) u112 112),Z6572,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3242 63),Z7119,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z717,(R (R Z4885 u42 42) u112 112),Z717,Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5863 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2666 36),Z6724,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3465,Z7275,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,Z7291,(R u1 Z9 1)⟩,⟨Z722,(R (R Z4899 u112 112) u124 124),Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5875,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6730,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z218,Z3764,(R Z7504 u88 88),Z218⟩,⟨Z963,(R Z5136 u124 124),Z963,Z963⟩,⟨Z2001,Z6074,Z2001,Z2001⟩,⟨Z2897,Z6831,Z2897,Z2897⟩⟩,⟨⟨(R Z405 u88 88),Z4100,Z7665,(R Z405 u88 88)⟩,⟨Z1192,(R (R Z5310 u84 84) u124 124),Z1192,Z1192⟩,⟨Z2169,Z6282,Z2169,Z2169⟩,⟨(R u63 Z3140 63),Z6973,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4508 u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1387,(R (R Z5457 u42 42) u96 96),Z1387,Z1387⟩,⟨Z2401,Z6590,Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z7125,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,Z7336,(R u65 Z34 65)⟩,⟨(R u79 Z747 79),(R (R Z4944 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,Z5958,Z1783,Z1783⟩,⟨(R u113 Z2743 113),Z6760,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z3832,(R Z7537 u88 88),Z275⟩,⟨Z981,(R (R (R Z5195 u22 22) u84 84) u86 86),Z981,Z981⟩,⟨(R u38 (R u36 Z2031 36) 38),Z6106,(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨(R u49 Z2932 49),Z6866,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4186,Z7730,(R u65 Z452 65)⟩,⟨(R u90 Z1262 90),(R (R Z5347 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2224 108),(R Z6350 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3188,Z7014,Z3188,Z3188⟩⟩,⟨⟨Z618,(R Z4678 u112 112),Z618,Z618⟩,⟨Z1414,(R Z5607 u96 96),Z1414,Z1414⟩,⟨(R u113 Z2525 113),Z6624,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z7170,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7395,(R u65 Z116 65)⟩,⟨(R u15 Z764 15),(R (R Z5008 u96 96) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5995,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6786,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R Z7561 u88 88),(R u79 Z328 79)⟩,⟨(R Z1046 u22 22),(R Z5219 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u36 Z2048 36),Z6160,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2997,Z6893,Z2997,Z2997⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4264 u22 22) u86 86),Z7800,(R u90 Z499 90)⟩,⟨(R u90 Z1323 90),(R (R (R (R Z5369 u22 22) u86 86) u96 96) u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2329,Z6414,Z2329,Z2329⟩,⟨Z3211,Z7057,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z658 79),(R Z4747 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,(R (R (R Z5736 u42 42) u96 96) u124 124),Z1482,Z1482⟩,⟨(R u113 Z2569 113),Z6667,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R Z7207 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3704,Z7459,(R Z162 u2 2)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5075 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z6032,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2859,Z6809,Z2859,Z2859⟩⟩,⟨⟨Z375,Z4018,Z7627,Z375⟩,⟨Z1154,(R (R Z5265 u84 84) u96 96),Z1154,Z1154⟩,⟨(R Z2109 u33 33),Z6210,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3057 127),Z6925,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4301 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1339 90),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u38 Z2357 38),Z6482,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3227,(R Z7092 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z705,(R (R Z4793 u22 22) u86 86),Z705,Z705⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5843 u42 42) u112 112),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2632 113),Z6710,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,Z7237,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7305,(R u65 Z20 65)⟩,⟨(R u15 Z730 15),(R Z4910 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1628,Z5891,Z1628,Z1628⟩,⟨Z2700,Z6739,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R Z7509 u88 88),(R u65 Z227 65)⟩,⟨(R Z967 u84 84),(R (R Z5146 u96 96) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2007,Z6087,Z2007,Z2007⟩,⟨(R Z2907 u88 88),Z6836,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4116 u124 124),Z7675,(R u1 Z414 1)⟩,⟨Z1202,(R (R Z5319 u22 22) u86 86),Z1202,Z1202⟩,⟨(R u108 Z2178 108),(R Z6294 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3153 127),Z6979,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4542 u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1392,(R Z5491 u42 42),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6596,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),Z7139,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z7345,(R u65 Z66 65)⟩,⟨(R u79 Z751 79),(R (R (R Z4948 u22 22) u86 86) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),Z5966,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2753,(R Z6765 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3848,(R Z7542 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z985,(R (R (R (R Z5201 u22 22) u42 42) u84 84) u86 86),Z985,Z985⟩,⟨(R u36 Z2036 36),Z6122,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2947 113),Z6872,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R (R (R Z4192 u22 22) u84 84) u86 86),Z7770,(R (R Z481 u2 2) u42 42)⟩,⟨(R u90 Z1268 90),(R (R Z5351 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R Z6366 u88 88),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124)⟩,⟨Z3195,Z7020,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),(R Z4696 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5643 u112 112),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2529 113),Z6632,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z7176,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R Z7403 u88 88),(R u65 Z127 65)⟩,⟨(R u15 Z768 15),(R (R Z5040 u42 42) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1879 38),Z6008,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2821 63),(R Z6793 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,Z7575,(R u79 Z340 79)⟩,⟨(R Z1070 u86 86),(R (R Z5240 u42 42) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6166,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u90 Z3009 90),Z6899,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z504 90),(R (R (R Z4270 u22 22) u86 86) u96 96),Z7812,(R u90 Z504 90)⟩,⟨(R u90 Z1327 90),(R (R (R Z5390 u22 22) u42 42) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2339,Z6434,Z2339,Z2339⟩,⟨Z3215,Z7074,Z3215,Z3215⟩⟩,⟨⟨Z671,(R Z4776 u84 84),Z671,Z671⟩,⟨Z1492,(R (R Z5747 u96 96) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2576 113),Z6692,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3395,(R Z7212 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3733,Z7487,(R Z189 u100 100)⟩,⟨(R (R (R (R Z889 u2 2) u22 22) u26 26) u50 50),(R (R Z5082 u22 22) u86 86),(R (R (R (R Z889 u2 2) u22 22) u26 26) u50 50),(R (R (R (R Z889 u2 2) u22 22) u26 26) u50 50)⟩,⟨(R u38 (R u34 Z1936 34) 38),Z6042,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨Z2875,Z6814,Z2875,Z2875⟩⟩,⟨⟨Z379,Z4052,Z7632,Z379⟩,⟨Z1171,(R (R Z5288 u84 84) u112 112),Z1171,Z1171⟩,⟨Z2115,Z6230,Z2115,Z2115⟩,⟨(R Z3068 u124 124),(R Z6946 u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1355,(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),Z1355,Z1355⟩,⟨Z2364,Z6503,Z2364,Z2364⟩,⟨(R u63 Z3233 63),Z7099,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z710,(R (R Z4798 u22 22) u86 86),Z710,Z710⟩,⟨(R u90 Z1532 90),(R (R Z5847 u42 42) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2636 113),Z6716,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,Z7246,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R Z7313 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z736 15),(R Z4924 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5907,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6746,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3810,(R Z7515 u88 88),(R u65 Z238 65)⟩,⟨Z973,(R Z5183 u112 112),Z973,Z973⟩,⟨Z2016,Z6092,Z2016,Z2016⟩,⟨(R Z2911 u88 88),Z6853,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,Z7702,(R u65 Z434 65)⟩,⟨(R Z1206 u22 22),(R (R (R Z5323 u22 22) u86 86) u112 112),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2203,Z6307,Z2203,Z2203⟩,⟨(R u127 Z3164 127),Z6989,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z605,Z4632,Z605,Z605⟩,⟨Z1400,Z5507,Z1400,Z1400⟩,⟨(R Z2475 u44 44),Z6606,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3260 127),Z7148,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7369,Z88⟩,⟨(R u79 Z755 79),Z4953,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,(R Z5974 u88 88),Z1817,Z1817⟩,⟨(R (R Z2775 u22 22) u50 50),Z6776,(R (R Z2775 u22 22) u50 50),(R (R Z2775 u22 22) u50 50)⟩⟩,⟨⟨Z300,Z3859,(R Z7546 u88 88),Z300⟩,⟨Z989,(R (R (R Z5205 u22 22) u84 84) u86 86),Z989,Z989⟩,⟨Z2040,Z6136,Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z6880,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z486,(R (R Z4226 u42 42) u84 84),Z7780,Z486⟩,⟨(R u90 Z1315 90),(R (R Z5357 u22 22) u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R Z6378 u88 88),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124)⟩,⟨Z3199,Z7032,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),(R Z4710 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1455,(R (R Z5661 u96 96) u124 124),Z1455,Z1455⟩,⟨(R u113 Z2533 113),Z6650,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,Z7185,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3672,(R Z7408 u88 88),Z139⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5060 u84 84),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1918 u102 102),Z6020,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6798 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3902,Z7598,(R u79 Z346 79)⟩,⟨Z1075,(R Z5246 u84 84),Z1075,Z1075⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6182,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z3018,Z6905,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4286 u22 22) u42 42) u86 86),Z7817,(R u15 Z513 15)⟩,⟨(R u90 Z1331 90),(R (R Z5396 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2344,Z6446,Z2344,Z2344⟩,⟨Z3219,Z7081,Z3219,Z3219⟩⟩,⟨⟨Z689,(R Z4781 u84 84),Z689,Z689⟩,⟨Z1496,(R Z5751 u96 96),Z1496,Z1496⟩,⟨(R u49 Z2598 49),Z6698,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3413,Z7225,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3741,(R Z7494 u88 88),(R (R Z193 u84 84) u100 100)⟩,⟨Z922,(R (R (R Z5086 u22 22) u86 86) u124 124),Z922,Z922⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6052,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨Z2882,Z6818,Z2882,Z2882⟩⟩,⟨⟨Z390,Z4064,Z7653,Z390⟩,⟨(R Z1179 u88 88),(R (R (R Z5296 u42 42) u84 84) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2131,Z6246,Z2131,Z2131⟩,⟨Z3093,(R Z6951 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z565,(R Z4428 u96 96),Z565,Z565⟩,⟨Z1366,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1366,Z1366⟩,⟨Z2384,Z6522,Z2384,Z2384⟩,⟨(R u63 Z3238 63),Z7107,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z714,(R (R Z4855 u96 96) u112 112),Z714,Z714⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5851 u42 42),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u36 Z2655 36),Z6720,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3462,Z7269,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3543,(R Z7319 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z743 79),(R Z4936 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1770 36),Z5947,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2732 113),Z6752,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3828,(R Z7520 u88 88),(R u38 Z251 38)⟩,⟨Z977,(R Z5190 u124 124),Z977,Z977⟩,⟨Z2027,Z6098,Z2027,Z2027⟩,⟨(R u49 Z2921 49),Z6859,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4172,Z7709,(R u65 Z446 65)⟩,⟨(R Z1256 u26 26),(R (R Z5340 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2217 108),Z6338,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3177,Z7008,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z609 108),Z4640,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1404,Z5597,Z1404,Z1404⟩,⟨(R Z2479 u44 44),Z6618,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3265 63),Z7157,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3602,Z7379,(R u1 Z100 1)⟩,⟨(R u15 Z760 15),(R Z4989 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1828 36),Z5982,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2801 u86 86),Z6780,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,(R Z7551 u88 88),(R u15 Z315 15)⟩,⟨Z1037,(R (R Z5211 u84 84) u96 96),Z1037,Z1037⟩,⟨(R u38 Z2044 38),Z6146,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2966,Z6886,Z2966,Z2966⟩⟩,⟨⟨(R u90 Z495 90),(R Z4252 u84 84),Z7794,(R u90 Z495 90)⟩,⟨(R u90 Z1319 90),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2312,(R Z6394 u88 88),Z2312,Z2312⟩,⟨Z3203,Z7042,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z647 79),(R Z4724 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,(R Z5704 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6662,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z7200,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z158,Z3684,Z7427,Z158⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z6026,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R Z6803 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z366,(R (R Z3986 u22 22) u86 86),Z7615,Z366⟩,⟨Z1141,(R Z5257 u84 84),Z1141,Z1141⟩,⟨(R (R Z2104 u33 33) u42 42),Z6200,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u63 Z3025 63),Z6914,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4294 u22 22) u86 86),Z7831,(R u15 Z531 15)⟩,⟨(R u90 Z1335 90),(R (R (R Z5402 u22 22) u42 42) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u38 Z2350 38),Z6462,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3223,(R Z7086 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z694,(R (R Z4786 u22 22) u86 86),Z694,Z694⟩,⟨Z1503,(R Z5828 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2621 113),Z6704,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,Z7230,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3760,(R Z7499 u88 88),(R u1 Z206 1)⟩,⟨Z940,Z5101,Z940,Z940⟩,⟨Z1989,Z6067,Z1989,Z1989⟩,⟨Z2886,Z6826,Z2886,Z2886⟩⟩,⟨⟨(R Z400 u88 88),(R Z4078 u96 96),Z7659,(R Z400 u88 88)⟩,⟨Z1188,(R Z5304 u84 84),Z1188,Z1188⟩,⟨(R u108 Z2163 108),Z6266,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3097 u44 44),(R Z6957 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z579,Z4460,Z579,Z579⟩,⟨Z1375,Z5442,Z1375,Z1375⟩,⟨(R Z2397 u112 112),Z6576,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3247 63),Z7120,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z718,(R Z4888 u42 42),Z718,Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5864 u112 112) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2667 36),Z6725,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3467,Z7276,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7292,(R u1 Z12 1)⟩,⟨Z723,Z4902,Z723,Z723⟩,⟨Z1617,Z5879,Z1617,Z1617⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R Z6734 u88 88),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R Z7505 u88 88),(R u65 Z221 65)⟩,⟨(R Z964 u84 84),(R (R Z5141 u42 42) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2002,Z6078,Z2002,Z2002⟩,⟨Z2899,Z6832,Z2899,Z2899⟩⟩,⟨⟨Z406,Z4104,Z7669,Z406⟩,⟨Z1199,(R (R Z5314 u22 22) u86 86),Z1199,Z1199⟩,⟨Z2172,Z6286,Z2172,Z2172⟩,⟨Z3149,Z6974,Z3149,Z3149⟩⟩,⟨⟨Z593,Z4512,Z593,Z593⟩,⟨Z1388,(R (R Z5460 u96 96) u112 112),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6591,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),Z7126,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,Z7340,(R u65 Z62 65)⟩,⟨(R u79 Z748 79),(R (R (R Z4945 u22 22) u42 42) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,Z5960,Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z6761,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z284,Z3842,(R Z7538 u88 88),Z284⟩,⟨Z982,(R (R (R Z5196 u22 22) u84 84) u86 86),Z982,Z982⟩,⟨(R u38 Z2032 38),Z6110,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2940 113),Z6867,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z4188,Z7731,Z455⟩,⟨(R u90 Z1264 90),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2225 108),(R Z6354 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3190,Z7015,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z619 15),(R Z4688 u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1415 u26 26),(R Z5628 u112 112),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2526 113),Z6626,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z7171,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z7396,(R u65 Z117 65)⟩,⟨(R u15 Z765 15),(R (R Z5010 u96 96) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,Z6000,Z1871,Z1871⟩,⟨Z2806,Z6790,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R Z7562 u88 88),(R u79 Z331 79)⟩,⟨(R Z1048 u22 22),(R (R Z5220 u84 84) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2050,Z6162,Z2050,Z2050⟩,⟨(R u90 Z2998 90),Z6895,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z500,(R (R Z4266 u22 22) u86 86),Z7801,Z500⟩,⟨(R u90 Z1324 90),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2330,Z6418,Z2330,Z2330⟩,⟨Z3212,Z7067,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4752 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1483,(R (R Z5737 u42 42) u96 96),Z1483,Z1483⟩,⟨(R u113 Z2571 113),Z6668,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3366,(R Z7208 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z172,Z3706,Z7465,Z172⟩,⟨Z864,(R (R Z5076 u22 22) u86 86),Z864,Z864⟩,⟨(R u38 Z1932 38),Z6034,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2871,Z6810,Z2871,Z2871⟩⟩,⟨⟨Z376,(R Z4034 u112 112),Z7629,Z376⟩,⟨Z1155,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1155,Z1155⟩,⟨Z2110,Z6218,Z2110,Z2110⟩,⟨(R u127 Z3061 127),Z6929,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4302 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1340 90),(R (R Z5409 u22 22) u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2358,Z6486,Z2358,Z2358⟩,⟨Z3228,(R Z7093 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z706,(R (R (R Z4795 u22 22) u86 86) u112 112),Z706,Z706⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5844 u42 42),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2633 113),Z6711,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3439,Z7240,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7307 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z731 15),(R Z4917 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1629,Z5895,Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z6741,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R Z7510 u88 88),(R u65 Z232 65)⟩,⟨Z969,(R Z5147 u96 96),Z969,Z969⟩,⟨Z2009,Z6088,Z2009,Z2009⟩,⟨(R Z2908 u88 88),Z6837,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),Z4120,Z7683,(R u1 Z415 1)⟩,⟨(R Z1203 u22 22),(R (R (R Z5320 u22 22) u42 42) u86 86),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2181,Z6298,Z2181,Z2181⟩,⟨(R u127 Z3154 127),Z6980,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4546 u96 96) u124 124),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1393,(R Z5493 u42 42),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6598,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),Z7142,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,Z7346,(R u65 Z67 65)⟩,⟨(R u79 Z752 79),(R (R Z4949 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),Z5967,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u38 Z2756 38),Z6767,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3849,(R Z7543 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z986,(R (R (R Z5202 u22 22) u84 84) u86 86),Z986,Z986⟩,⟨(R u36 Z2037 36),Z6125,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2952 113),Z6873,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),(R Z4194 u84 84),Z7773,(R (R (R Z483 u2 2) u26 26) u42 42)⟩,⟨Z1273,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1273,Z1273⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z6368 u88 88),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3196,Z7021,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z631 15),(R Z4704 u124 124),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1447,(R (R Z5648 u112 112) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6640,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z7177,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,(R Z7404 u88 88),(R u65 Z128 65)⟩,⟨(R u79 Z785 79),(R Z5047 u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1880 38),Z6016,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2826 63),(R Z6794 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3884,Z7577,(R u79 Z341 79)⟩,⟨(R Z1071 u86 86),(R Z5241 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6170,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u90 Z3010 90),Z6900,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4272 u22 22) u86 86) u96 96),Z7813,(R u90 Z505 90)⟩,⟨(R u90 Z1328 90),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2340,Z6438,Z2340,Z2340⟩,⟨Z3216,Z7076,Z3216,Z3216⟩⟩,⟨⟨Z677,(R (R Z4777 u42 42) u84 84),Z677,Z677⟩,⟨Z1493,(R (R (R Z5748 u96 96) u112 112) u124 124),Z1493,Z1493⟩,⟨(R Z2593 u98 98),Z6694,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3397,(R Z7213 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3735,(R Z7489 u88 88),(R (R Z190 u84 84) u100 100)⟩,⟨(R u90 Z910 90),(R (R Z5083 u22 22) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u38 (R u34 Z1937 34) 38),Z6044,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨Z2877,Z6815,Z2877,Z2877⟩⟩,⟨⟨Z380,(R Z4054 u84 84),Z7634,Z380⟩,⟨Z1174,(R Z5289 u84 84),Z1174,Z1174⟩,⟨Z2116,Z6234,Z2116,Z2116⟩,⟨Z3075,(R Z6947 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4310 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1356,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1356,Z1356⟩,⟨(R u38 Z2368 38),Z6507,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),Z7103,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z711,(R Z4809 u112 112),Z711,Z711⟩,⟨(R u90 Z1533 90),(R (R (R Z5848 u42 42) u112 112) u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2645,(R Z6717 u88 88),Z2645,Z2645⟩,⟨Z3454,Z7258,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7314 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z737 15),(R (R Z4926 u84 84) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5911,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2724,Z6747,Z2724,Z2724⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R Z7516 u88 88),(R u65 Z239 65)⟩,⟨Z974,Z5184,Z974,Z974⟩,⟨Z2019,Z6094,Z2019,Z2019⟩,⟨Z2912,Z6854,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z4144,Z7703,(R u65 Z437 65)⟩,⟨Z1235,(R (R Z5324 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2204,Z6322,Z2204,Z2204⟩,⟨(R u127 Z3165 127),Z6990,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4634 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1401,(R Z5587 u96 96),Z1401,Z1401⟩,⟨(R Z2476 u44 44),Z6614,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3261 127),Z7149,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,Z7370,(R u1 Z89 1)⟩,⟨(R u79 Z757 79),(R Z4955 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 (R u34 Z1819 34) 36),(R Z5975 u88 88),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨Z2781,Z6777,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R Z7548 u88 88),(R u15 Z308 15)⟩,⟨Z990,(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),Z990,Z990⟩,⟨(R u38 (R u36 Z2041 36) 38),Z6138,(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨(R u113 Z2958 113),Z6881,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4236 u84 84),Z7781,(R u90 Z488 90)⟩,⟨(R u90 Z1316 90),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),(R Z6386 u88 88),(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124)⟩,⟨Z3200,Z7034,Z3200,Z3200⟩⟩,⟨⟨Z643,(R (R Z4714 u112 112) u124 124),Z643,Z643⟩,⟨Z1464,(R Z5662 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z6652,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z7186,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R Z7409 u88 88),Z141⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5061 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z6022,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6799 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3922,Z7604,Z349⟩,⟨Z1129,(R (R Z5247 u84 84) u96 96),Z1129,Z1129⟩,⟨Z2083,Z6186,Z2083,Z2083⟩,⟨(R u63 Z3019 63),Z6906,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4288 u22 22) u42 42) u86 86),Z7820,(R u15 Z517 15)⟩,⟨(R u90 Z1332 90),(R (R (R Z5397 u22 22) u42 42) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2345,Z6450,Z2345,Z2345⟩,⟨Z3220,(R Z7082 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z690,(R (R Z4782 u84 84) u124 124),Z690,Z690⟩,⟨Z1497,(R (R Z5752 u96 96) u124 124),Z1497,Z1497⟩,⟨(R u49 Z2607 49),Z6699,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3415,Z7226,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z194,Z3756,(R Z7495 u88 88),Z194⟩,⟨Z934,(R (R Z5087 u22 22) u86 86),Z934,Z934⟩,⟨(R u38 Z1948 38),Z6054,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2883,Z6820,Z2883,Z2883⟩⟩,⟨⟨Z392,Z4070,Z7656,Z392⟩,⟨(R Z1180 u88 88),(R (R Z5297 u42 42) u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2133,Z6250,Z2133,Z2133⟩,⟨(R Z3094 u44 44),(R Z6952 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z567,Z4440,Z567,Z567⟩,⟨Z1369,(R Z5432 u96 96),Z1369,Z1369⟩,⟨Z2393,Z6526,Z2393,Z2393⟩,⟨(R u63 Z3239 63),Z7115,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z715,(R Z4858 u96 96),Z715,Z715⟩,⟨Z1553,(R Z5853 u112 112),Z1553,Z1553⟩,⟨(R u36 Z2664 36),Z6722,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3463,Z7270,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3547,Z7321,(R u65 Z30 65)⟩,⟨(R u79 Z744 79),(R (R Z4937 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1771 36),Z5951,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2733 113),Z6753,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3829,(R Z7532 u88 88),(R u38 Z256 38)⟩,⟨Z978,Z5191,Z978,Z978⟩,⟨Z2028,Z6099,Z2028,Z2028⟩,⟨(R u49 Z2926 49),Z6860,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4174 u112 112),Z7715,(R u65 Z447 65)⟩,⟨(R Z1257 u26 26),(R (R (R Z5341 u22 22) u86 86) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2218 108),Z6342,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3182,Z7009,Z3182,Z3182⟩⟩,⟨⟨(R u108 Z610 108),(R Z4644 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1411,(R (R Z5601 u42 42) u96 96),Z1411,Z1411⟩,⟨(R u49 Z2515 49),Z6619,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z7159,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,Z7380,(R u1 Z101 1)⟩,⟨(R u15 Z761 15),Z4990,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 (R u34 Z1830 34) 36),Z5984,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6782,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z317 15),Z3866,(R Z7553 u88 88),(R u15 Z317 15)⟩,⟨Z1038,(R (R Z5215 u42 42) u84 84),Z1038,Z1038⟩,⟨(R u38 Z2045 38),Z6154,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R (R Z2989 u26 26) u42 42) u50 50),(R Z6887 u88 88),(R (R (R Z2989 u26 26) u42 42) u50 50),(R (R (R Z2989 u26 26) u42 42) u50 50)⟩⟩,⟨⟨Z496,(R (R Z4254 u22 22) u86 86),Z7795,Z496⟩,⟨(R u90 Z1320 90),(R (R (R (R Z5366 u22 22) u42 42) u86 86) u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2318,(R Z6398 u88 88),Z2318,Z2318⟩,⟨Z3208,Z7046,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z648 79),(R Z4732 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,(R Z5707 u124 124),Z1478,Z1478⟩,⟨(R u113 Z2538 113),Z6663,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R Z7202 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3686,Z7436,(R u36 Z159 36)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5071 u84 84) u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z6027,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u127 Z2850 127),(R Z6804 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z369,(R (R Z3988 u22 22) u86 86),Z7617,Z369⟩,⟨Z1142,(R (R (R Z5261 u42 42) u84 84) u96 96),Z1142,Z1142⟩,⟨(R (R Z2105 u33 33) u42 42),Z6202,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u63 Z3036 63),Z6915,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z536,(R (R Z4296 u22 22) u86 86),Z7832,Z536⟩,⟨(R u90 Z1336 90),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2351,Z6466,Z2351,Z2351⟩,⟨Z3224,(R Z7087 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z695,(R (R Z4787 u22 22) u86 86),Z695,Z695⟩,⟨Z1504,(R (R Z5833 u112 112) u124 124),Z1504,Z1504⟩,⟨(R u113 Z2622 113),Z6706,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3427,Z7231,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3761,(R Z7500 u88 88),(R u1 Z207 1)⟩,⟨Z941,(R Z5116 u96 96),Z941,Z941⟩,⟨Z1990,Z6068,Z1990,Z1990⟩,⟨Z2888,Z6827,Z2888,Z2888⟩⟩,⟨⟨(R Z402 u88 88),(R Z4080 u96 96),Z7660,(R Z402 u88 88)⟩,⟨Z1189,(R (R Z5307 u84 84) u112 112),Z1189,Z1189⟩,⟨(R u108 Z2165 108),Z6268,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3124,(R Z6958 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z588 u44 44),(R Z4464 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1376,(R Z5443 u96 96),Z1376,Z1376⟩,⟨(R (R Z2398 u102 102) u112 112),Z6578,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),Z7121,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,(R Z4890 u112 112),Z719,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5865 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2669 u50 50),Z6727,(R Z2669 u50 50),(R Z2669 u50 50)⟩,⟨Z3488,Z7277,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3496,(R Z7293 u88 88),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R u15 Z727 15),(R (R Z4905 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1623,Z5883,Z1623,Z1623⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6735,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3769,(R Z7506 u88 88),(R u65 Z225 65)⟩,⟨(R Z965 u84 84),(R (R Z5144 u96 96) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2004,Z6080,Z2004,Z2004⟩,⟨Z2902,Z6833,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z408 1),Z4112,Z7670,(R u1 Z408 1)⟩,⟨Z1200,(R (R Z5315 u22 22) u86 86),Z1200,Z1200⟩,⟨(R u108 Z2174 108),Z6288,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3151 127),Z6975,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4530 u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1389,(R Z5463 u96 96),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6592,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),Z7137,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3560,Z7341,(R u65 Z63 65)⟩,⟨(R u79 Z749 79),(R (R Z4946 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,Z5962,Z1809,Z1809⟩,⟨(R u113 Z2745 113),Z6762,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3845,(R Z7539 u88 88),(R Z294 u86 86)⟩,⟨Z983,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z983,Z983⟩,⟨(R u38 Z2033 38),(R Z6114 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2943 113),Z6868,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,(R (R (R Z4189 u22 22) u84 84) u86 86),Z7732,Z459⟩,⟨(R u90 Z1265 90),(R (R Z5349 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2241,(R Z6358 u88 88),Z2241,Z2241⟩,⟨Z3192,Z7018,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z620 15),Z4692,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1418 u26 26),(R (R Z5634 u42 42) u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2527 113),Z6627,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z7172,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R Z7399 u88 88),(R u65 Z118 65)⟩,⟨(R u15 Z766 15),(R Z5011 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1873 38),Z6004,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),Z6791,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,(R Z7564 u88 88),(R u79 Z334 79)⟩,⟨Z1063,(R Z5235 u84 84),Z1063,Z1063⟩,⟨Z2066,Z6163,Z2066,Z2066⟩,⟨(R u90 Z3001 90),Z6897,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4268 u22 22) u86 86),Z7802,(R u90 Z501 90)⟩,⟨(R u90 Z1325 90),(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2331,Z6422,Z2331,Z2331⟩,⟨Z3213,(R Z7068 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,(R (R Z5743 u96 96) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2572 113),Z6670,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,(R Z7209 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z178,Z3716,Z7471,Z178⟩,⟨(R (R (R Z887 u2 2) u22 22) u50 50),(R (R (R Z5077 u22 22) u86 86) u96 96),(R (R (R Z887 u2 2) u22 22) u50 50),(R (R (R Z887 u2 2) u22 22) u50 50)⟩,⟨(R u38 Z1934 38),Z6038,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2872,Z6811,Z2872,Z2872⟩⟩,⟨⟨Z377,Z4038,Z7630,Z377⟩,⟨Z1167,(R (R Z5267 u84 84) u96 96),Z1167,Z1167⟩,⟨Z2112,Z6222,Z2112,Z2112⟩,⟨(R u127 Z3062 127),Z6930,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4304 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1341,(R (R Z5411 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u38 Z2362 38),Z6490,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3229,(R Z7094 u88 88),Z3229,Z3229⟩⟩,⟨⟨Z707,(R (R Z4796 u22 22) u86 86),Z707,Z707⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5845 u42 42) u124 124),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),Z6712,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3446,Z7241,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R Z7308 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z732 15),Z4920,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1630,(R Z5899 u88 88),Z1630,Z1630⟩,⟨(R u49 Z2707 49),Z6744,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R Z7511 u88 88),(R u65 Z233 65)⟩,⟨Z971,(R Z5173 u42 42),Z971,Z971⟩,⟨Z2010,Z6090,Z2010,Z2010⟩,⟨(R Z2909 u88 88),Z6838,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4126 u22 22) u86 86),Z7685,(R u1 Z423 1)⟩,⟨(R Z1204 u22 22),(R (R Z5321 u22 22) u86 86),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R Z2187 u98 98),Z6302,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3162 127),Z6983,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z602,(R (R Z4548 u96 96) u124 124),Z602,Z602⟩,⟨Z1394,(R Z5503 u112 112),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6599,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z7143,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,Z7350,(R u65 Z69 65)⟩,⟨(R u79 Z753 79),(R (R (R Z4950 u22 22) u86 86) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),Z5970,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u38 Z2761 38),Z6768,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3854,(R Z7544 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z987,(R (R (R Z5203 u22 22) u84 84) u86 86),Z987,Z987⟩,⟨Z2038,Z6126,Z2038,Z2038⟩,⟨(R u113 Z2953 113),Z6878,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),(R Z4202 u84 84),Z7775,(R (R (R Z484 u2 2) u26 26) u42 42)⟩,⟨Z1274,(R (R Z5355 u22 22) u86 86),Z1274,Z1274⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),(R Z6370 u88 88),(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,⟨Z3197,Z7025,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z632 15),Z4706,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1452,(R (R Z5656 u42 42) u96 96),Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z6644,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7180,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,(R Z7405 u88 88),(R u65 Z129 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1881 38),Z6018,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u127 Z2834 127),(R Z6795 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7585,(R u79 Z343 79)⟩,⟨(R Z1072 u86 86),(R Z5244 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6174,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u90 Z3011 90),Z6901,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z507,(R (R Z4282 u22 22) u86 86),Z7815,Z507⟩,⟨(R u90 Z1329 90),(R (R Z5394 u22 22) u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2342,Z6440,Z2342,Z2342⟩,⟨Z3217,Z7078,Z3217,Z3217⟩⟩,⟨⟨Z683,(R Z4779 u84 84),Z683,Z683⟩,⟨Z1494,(R (R Z5749 u96 96) u112 112),Z1494,Z1494⟩,⟨Z2594,Z6695,Z2594,Z2594⟩,⟨Z3399,(R Z7214 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3738,(R Z7490 u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5084 u22 22) u86 86) u112 112),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z6046 u88 88),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨Z2878,Z6816,Z2878,Z2878⟩⟩,⟨⟨Z383,(R (R Z4058 u22 22) u86 86),Z7640,Z383⟩,⟨(R Z1176 u88 88),(R (R (R Z5294 u42 42) u84 84) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,(R Z6238 u88 88),Z2121,Z2121⟩,⟨Z3086,(R Z6948 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4312 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1363,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1363,Z1363⟩,⟨Z2380,Z6510,Z2380,Z2380⟩,⟨(R u63 Z3235 63),Z7104,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z712,Z4812,Z712,Z712⟩,⟨Z1536,(R (R Z5849 u42 42) u112 112),Z1536,Z1536⟩,⟨Z2647,Z6718,Z2647,Z2647⟩,⟨Z3456,Z7262,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R Z7317 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z741 15),(R (R Z4930 u42 42) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5939,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6748,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z247,Z3814,(R Z7518 u88 88),Z247⟩,⟨Z975,Z5186,Z975,Z975⟩,⟨Z2024,Z6095,Z2024,Z2024⟩,⟨(R u49 Z2917 49),Z6855,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4160,Z7704,(R u65 Z440 65)⟩,⟨Z1247,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1247,Z1247⟩,⟨(R Z2212 u44 44),Z6326,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),Z7006,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4636 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1402,(R Z5591 u42 42),Z1402,Z1402⟩,⟨(R Z2477 u44 44),Z6616,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),Z7150,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z7374,(R u1 Z91 1)⟩,⟨Z758,Z4979,Z758,Z758⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z5976 u88 88),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨Z2790,Z6778,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R Z7549 u88 88),(R u15 Z309 15)⟩,⟨Z994,(R (R (R Z5207 u22 22) u84 84) u86 86),Z994,Z994⟩,⟨(R u38 (R u36 Z2042 36) 38),Z6142,(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨Z2961,Z6882,Z2961,Z2961⟩⟩,⟨⟨Z489,(R Z4242 u84 84),Z7792,Z489⟩,⟨(R u90 Z1317 90),(R (R Z5360 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2295,(R Z6390 u88 88),Z2295,Z2295⟩,⟨Z3201,Z7035,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),(R Z4718 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,(R (R Z5689 u42 42) u112 112),Z1465,Z1465⟩,⟨(R u113 Z2535 113),Z6658,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z7187,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3682,Z7412,(R u36 Z148 36)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5062 u84 84) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),Z6023,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6800 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,(R Z3966 u124 124),Z7609,Z353⟩,⟨Z1130,(R (R Z5251 u42 42) u84 84),Z1130,Z1130⟩,⟨Z2095,Z6190,Z2095,Z2095⟩,⟨(R u63 Z3023 63),Z6909,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4290 u22 22) u86 86),Z7828,(R u15 Z518 15)⟩,⟨(R u90 Z1333 90),(R (R (R (R Z5399 u22 22) u42 42) u86 86) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2347,Z6458,Z2347,Z2347⟩,⟨Z3221,(R Z7083 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z691,(R Z4783 u84 84),Z691,Z691⟩,⟨Z1499,(R (R Z5819 u42 42) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2609 49),Z6701,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3417,Z7227,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3758,(R Z7497 u88 88),(R u1 Z200 1)⟩,⟨Z935,(R Z5091 u96 96),Z935,Z935⟩,⟨Z1977,Z6058,Z1977,Z1977⟩,⟨Z2884,Z6822,Z2884,Z2884⟩⟩,⟨⟨Z394,Z4072,Z7657,Z394⟩,⟨Z1181,(R Z5300 u84 84),Z1181,Z1181⟩,⟨Z2134,Z6258,Z2134,Z2134⟩,⟨(R Z3095 u44 44),(R Z6955 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z576,Z4448,Z576,Z576⟩,⟨Z1370,(R Z5436 u42 42),Z1370,Z1370⟩,⟨(R (R Z2395 u102 102) u112 112),Z6530,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3241 63),Z7117,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z716,(R Z4879 u112 112),Z716,Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5857 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2665,Z6723,Z2665,Z2665⟩,⟨Z3464,Z7274,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3551,Z7331,(R u65 Z31 65)⟩,⟨(R u79 Z745 79),(R (R Z4939 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1772 36),Z5954,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2738 113),Z6755,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3830,(R Z7535 u88 88),(R u38 Z262 38)⟩,⟨Z979,(R Z5192 u124 124),Z979,Z979⟩,⟨Z2029,Z6100,Z2029,Z2029⟩,⟨(R u49 Z2927 49),Z6861,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4176 u112 112),Z7716,(R u65 Z449 65)⟩,⟨(R Z1259 u26 26),(R (R Z5344 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2219 108),Z6344,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3184,Z7012,Z3184,Z3184⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4658 u42 42) u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1412,(R (R Z5604 u96 96) u112 112),Z1412,Z1412⟩,⟨(R u49 Z2518 49),Z6620,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z7167,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7381,(R u1 Z104 1)⟩,⟨(R u15 Z762 15),(R Z4991 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 (R u34 Z1831 34) 36),Z5986,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6784,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3868,(R Z7554 u88 88),(R u15 Z318 15)⟩,⟨(R Z1044 u22 22),(R Z5216 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z2046 38),Z6158,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R Z2990 u26 26) u42 42) u50 50),Z6888,(R (R (R Z2990 u26 26) u42 42) u50 50),(R (R (R Z2990 u26 26) u42 42) u50 50)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4256 u22 22) u86 86),Z7796,(R u90 Z497 90)⟩,⟨(R u90 Z1321 90),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2319,Z6402,Z2319,Z2319⟩,⟨Z3209,Z7052,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4735 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,(R (R (R Z5734 u42 42) u96 96) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2540 113),Z6664,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R Z7203 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3697,Z7437,(R u36 Z160 36)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6028,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u127 Z2852 127),(R Z6805 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z372,Z4000,Z7620,Z372⟩,⟨Z1148,(R (R Z5262 u84 84) u96 96),Z1148,Z1148⟩,⟨(R (R Z2107 u33 33) u42 42),Z6206,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u63 Z3037 63),(R Z6918 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4298 u22 22) u86 86) u112 112),Z7850,(R u79 Z539 79)⟩,⟨(R u90 Z1337 90),(R (R Z5405 u22 22) u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2352,Z6470,Z2352,Z2352⟩,⟨Z3225,(R Z7088 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z702,(R (R (R Z4788 u22 22) u86 86) u96 96),Z702,Z702⟩,⟨Z1510,(R Z5834 u112 112),Z1510,Z1510⟩,⟨(R u113 Z2623 113),Z6707,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,Z7235,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3762,(R Z7501 u88 88),(R u1 Z211 1)⟩,⟨Z960,Z5126,Z960,Z960⟩,⟨Z1998,Z6070,Z1998,Z1998⟩,⟨Z2891,Z6828,Z2891,Z2891⟩⟩,⟨⟨(R Z403 u88 88),Z4092,Z7663,(R Z403 u88 88)⟩,⟨Z1190,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1190,Z1190⟩,⟨(R u108 Z2166 108),Z6270,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3127 63),Z6968,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4466,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1381,(R Z5447 u42 42),Z1381,Z1381⟩,⟨(R Z2399 u102 102),Z6580,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3249 127),Z7122,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,(R Z4894 u112 112),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5868 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6728,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3489,Z7288,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36426 ok36426)
