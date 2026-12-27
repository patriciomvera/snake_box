import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s26081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841536031588368) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 1116994970222805020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965263) (lf 14966816828) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 13556645962) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 2885787659) (lf 138549404860460) (lf 2885787659) (lf 2885787659)) (node (lf 103916265447603) (lf 117653516058664) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711885015) (lf 9127460872) (lf 16711885015) (lf 16711885015)) (node (lf 1958111) (lf 9002956965054864048184) (lf 1958111) (lf 1958111))) (node (node (lf 5570453523) (lf 963883580894396494) (lf 5570453523) (lf 5570453523)) (node (lf 1548349) (lf 9150395804158429397038) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 972854491232206860) (lf 7986815079) (lf 7986815079)) (node (lf 3440943) (lf 1098999268645961798) (lf 3440943) (lf 3440943))) (node (node (lf 14698373275) (lf 927820693310537744) (lf 14698373275) (lf 14698373275)) (node (lf 15503843527) (lf 1135043453861691456) (lf 15503843527) (lf 15503843527)) (node (lf 7852679251) (lf 111061815083046) (lf 7852679251) (lf 7852679251)) (lf 3375457))) (node (node (node (lf 1335431) (lf 112163272884252) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 117653516222492) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 122607492530226) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615675) (lf 14765719640) (lf 8389615675) (lf 8389615675))) (node (node (lf 24740957921293) (lf 1135002774548742190) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772796967) (lf 131948912214056) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 9002893888271801679880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304157634800) (lf 972880879511273532) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 12147925139) (lf 1080981571400237142) (lf 12147925139) (lf 12147925139)) (node (lf 68723839311901) (lf 9150503893848021368884) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196222757368004648) (lf 107762072190996) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375425) (lf 1098993765584617552) (lf 3375425) (lf 3375425))) (node (node (lf 1319063) (lf 1080943082922999824) (lf 1319063) (lf 1319063)) (node (lf 50033081278475) (lf 1080977167783460942) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727597867109) (lf 11409358890) (lf 68727597867109) (lf 68727597867109)) (lf 3260777))) (node (node (node (lf 10000343173) (lf 102265520603176) (lf 10000343173) (lf 10000343173)) (node (lf 16107552912) (lf 117653515894824) (lf 16107552912) (lf 16107552912)) (node (lf 64327403610181) (lf 1004421477716131914) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926889492541) (lf 9002893904764476096550) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 112159850864772) (lf 1080971125167358006) (lf 112159850864772) (lf 112159850864772)) (node (lf 35737953558569) (lf 1135006070465789996) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585337443484827680) (lf 111060070252556) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3227913) (lf 891820483728162884) (lf 3227913) (lf 3227913))) (node (node (lf 14429905047) (lf 1134986279256293392) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 100061195796534) (lf 1564855) (lf 1564855)) (node (lf 62129722466349) (lf 7748461254658811691028) (lf 62129722466349) (lf 62129722466349)) (lf 3260743)) (node (node (lf 270365) (lf 5637472284) (lf 270365) (lf 270365)) (node (lf 44535388921925) (lf 14966390792) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104664461493) (lf 111063023042616) (lf 139104664461493) (lf 139104664461493)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 107214463729708) (lf 11208417415) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 837769590141796392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 6789032397843495747592) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609204125884) (lf 972875381953134642) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 9346855575561) (lf 113260637044800) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558541550665754) (lf 138546787123244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 828739304498331660) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 990907379896434756) (lf 3490077) (lf 3490077))) (node (node (lf 14564139145) (lf 1116971880478507024) (lf 14564139145) (lf 14564139145)) (node (lf 1613893) (lf 9298239979323086733370) (lf 1613893) (lf 1613893)) (node (lf 16175194343) (lf 7748542319452104507412) (lf 16175194343) (lf 16175194343)) (lf 3277139)) (node (node (lf 100617059360903) (lf 136347495268380) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713499443340) (lf 14966489108) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130775) (lf 134153036005436) (lf 16712130775) (lf 16712130775)) (lf 3473791)))) (node (node (node (node (lf 90119) (lf 963877532305375248) (lf 90119) (lf 90119)) (node (lf 129205167055019) (lf 5637668892) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436448785) (lf 655423) (lf 5436448785) (lf 5436448785)) (node (lf 141303956283609) (lf 13556875338) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9597722763) (lf 95668450885678) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460787) (lf 138546787123240) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033349713947) (lf 9127657480) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658067577) (lf 1098999267706437688) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161191059) (lf 1080977167783411747) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311931) (lf 837768491032854580) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 9002956940865608237068) (lf 16040911047) (lf 16040911047)) (node (lf 3227955) (lf 111057654382666) (lf 3227955) (lf 3227955))) (node (node (lf 10477894764999764770828) (lf 1134986279256588304) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486466157489704943750) (lf 8855365009061525962828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846332147) (lf 11140923430) (lf 16846332147) (lf 16846332147)) (lf 3490145))) (node (node (node (lf 1597579) (lf 117660831105052) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 1080981565829988380) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605092909203) (lf 1004413780731969604) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 1802344) (lf 8255135803) (lf 8255135803))) (node (node (lf 80999653353768227677749252) (lf 927840490224205876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107859607) (lf 1117012562409111592) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832845004) (lf 990907375869902856) (lf 14832845004) (lf 14832845004)) (node (lf 3219847) (lf 945859282820808764) (lf 3219847) (lf 3219847))) (node (node (lf 3691175955) (lf 1135026965952036954) (lf 3691175955) (lf 3691175955)) (node (lf 68723570745373) (lf 9150512901047276126260) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315742795) (lf 115458653700116) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 14764834896) (lf 3506497) (lf 3506497))) (node (node (lf 1269911) (lf 9150548910053085855760) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 8855419053356566134862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528305913909) (lf 103366038880306) (lf 66528305913909) (lf 66528305913909)) (lf 3195245))) (node (node (node (lf 13221666949) (lf 113262784528424) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 138546786959400) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 122610042732624) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14020102025498824900668) (lf 9002956955159259398182) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 5301985295) (lf 102265520652346) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023605) (lf 918836583665713196) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 14765096972) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 909834882237677636) (lf 3178765) (lf 3178765))) (node (node (lf 12416376969) (lf 918813493921382416) (lf 12416376969) (lf 12416376969)) (node (lf 96718788228421268288241696) (lf 9150503894947532996662) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110016382146554406048989228) (lf 846758099175309332) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195211)) (node (node (lf 1319057) (lf 136347495235612) (lf 1319057) (lf 1319057)) (node (lf 42336231399437) (lf 1004418174752014344) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117027414004498612) (lf 12348883000) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3539321))) (node (node (node (lf 1122313) (lf 10939269164) (lf 1122313) (lf 1122313)) (node (lf 8929061901273685835922) (lf 1116992771199516712) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 7231790284410349322248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974959) (lf 9002857885863061717048) (lf 974959) (lf 974959))) (node (node (lf 10035172900632860393480) (lf 131952334995520) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001394393267) (lf 1135019264605519916) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 7453367388276404027404) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 990910678431367236) (lf 3490079) (lf 3490079))) (node (node (lf 972878684649324680) (lf 810727102059282448) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11953940565910645915652) (lf 1080976068271767616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943791) (lf 7969939277134040809492) (lf 16040943791) (lf 16040943791)) (lf 3424597)) (node (node (lf 1035927981531652258) (lf 918833285130780700) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535523139655) (lf 1004413777510744084) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781975) (lf 115461874925636) (lf 16577781975) (lf 16577781975)) (lf 112163272884259)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318145765392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944579064422562) (lf 927853678659469340) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618231379) (lf 1827036) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410315284696) (lf 1802320) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11476787339) (lf 95668451049518) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 1080976068271767592) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558312547386998810) (lf 7231952413996934955016) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1056889) (lf 7748515319844572790844) (lf 1056889) (lf 1056889))) (node (node (lf 14161240211) (lf 1117005970372755534) (lf 14161240211) (lf 14161240211)) (node (lf 33539064438813) (lf 918833285130879028) (lf 33539064438813) (lf 33539064438813)) (node (lf 15503777959) (lf 9002983962463372509196) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 9002956974950468698186) (lf 3359031) (lf 3359031))) (node (node (lf 10478020867438799912972) (lf 8855355968876922372112) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14564237449) (lf 1080976068271833164) (lf 14564237449) (lf 14564237449)) (node (lf 16577880243) (lf 103365502009386) (lf 16577880243) (lf 16577880243)) (lf 3195235))) (node (node (node (lf 1089541) (lf 138549404860444) (lf 1089541) (lf 1089541)) (node (lf 11745419407) (lf 95660598984744) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 122608700719172) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 16375513192) (lf 16980598971) (lf 16980598971))) (node (node (lf 81000834017453136398098436) (lf 837769597188259894) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 9076653869361651925158) (lf 1116988373152940076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16913244364) (lf 7748299120674179547148) (lf 16913244364) (lf 16913244364)) (node (lf 3285391) (lf 972880880585080892) (lf 3285391) (lf 3285391))) (node (node (lf 1237139) (lf 79167521783824) (lf 1237139) (lf 1237139)) (node (lf 16912982202) (lf 8043744285419708792884) (lf 16912982202) (lf 16912982202)) (node (lf 16040943819) (lf 9932996628) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 990910679370891346) (lf 3195205) (lf 3195205))) (node (node (lf 1237135) (lf 9298275985030361579536) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 1135024762163740756) (lf 129207314784459) (lf 129207314784459)) (node (lf 112434528969722038816768052) (lf 11946033202) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 117660831105064) (lf 4764803079) (lf 4764803079)) (node (lf 92487031319406406267060242) (lf 98960341893160) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1761367) (lf 122610312167506) (lf 1761367) (lf 1761367)) (node (lf 141304224719069) (lf 882798992432857130) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13892722831) (lf 102265520816186) (lf 13892722831) (lf 13892722831)) (node (lf 12416639157) (lf 1135009369000722476) (lf 12416639157) (lf 12416639157)) (node (lf 1892581) (lf 6789149493632830849036) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 909834884116725828) (lf 3326221) (lf 3326221))) (node (node (lf 12416458901) (lf 1116971880478474256) (lf 12416458901) (lf 12416458901)) (node (lf 565315) (lf 918836583665762362) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 846758101054357524) (lf 1957999) (lf 1957999)) (lf 3359055)) (node (node (lf 1368227) (lf 102258474057756) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 1004410478438940684) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147479) (lf 108864268189756) (lf 8121147479) (lf 8121147479)) (lf 3391869))) (node (node (node (lf 1188972292462395396) (lf 13086916652) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64325255864371) (lf 927843783054671912) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777753) (lf 91268592222216) (lf 1777753) (lf 1777753)) (node (lf 2105583) (lf 882806689014251576) (lf 2105583) (lf 2105583))) (node (node (lf 9731956873) (lf 112163272949836) (lf 9731956873) (lf 9731956873)) (node (lf 138001260109995) (lf 1135020364117164076) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 990899679556829196) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 1098999268511744068) (lf 3260711) (lf 3260711))) (node (node (lf 3959660571) (lf 9150395787665754980368) (lf 3959660571) (lf 3959660571)) (node (lf 15369543813) (lf 1117005965339246656) (lf 15369543813) (lf 15369543813)) (node (lf 1974385) (lf 990910675210141716) (lf 1974385) (lf 1974385)) (lf 3277145)) (node (node (lf 31338833174537) (lf 1135006070465789980) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 122610311659540) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 13154222148) (lf 2039929) (lf 2039929)) (lf 89619861667856)))) (node (node (node (node (lf 1335429) (lf 95668450738204) (lf 1335429) (lf 1335429)) (node (lf 59927477723179) (lf 1117004865827602460) (lf 59927477723179) (lf 59927477723179)) (node (lf 63227623530515) (lf 16376389748) (lf 63227623530515) (lf 63227623530515)) (node (lf 1153058410315055288) (lf 118761349382226) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 13624500363) (lf 981880387217866798) (lf 13624500363) (lf 13624500363)) (node (lf 1098979476296319124) (lf 1080977167783411752) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 120410684874907) (lf 828737105475076104) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056833) (lf 882808888305942588) (lf 1056833) (lf 1056833))) (node (node (lf 46732801187861) (lf 131954482479188) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221977629) (lf 1135006070465888308) (lf 35738221977629) (lf 35738221977629)) (node (lf 66528037642341) (lf 93468420816916) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473723) (lf 1098999268914397258) (lf 3473723) (lf 3473723))) (node (node (lf 221207) (lf 7896134284241535614992) (lf 221207) (lf 221207)) (node (lf 14497120392) (lf 9150548943038434689100) (lf 14497120392) (lf 14497120392)) (node (lf 9224480056519836713138) (lf 11409162282) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342691))) (node (node (node (lf 1409392645) (lf 4496654376) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 4295327784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 1004421477447696454) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846250171) (lf 828753598149492774) (lf 16846250171) (lf 16846250171))) (node (node (lf 918813498284261508) (lf 927848737836482614) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515577) (lf 918833285130780716) (lf 1515577) (lf 1515577)) (node (lf 193522637144144) (lf 97865930522636) (lf 193522637144144) (lf 193522637144144)) (node (lf 3482023) (lf 103361341620284) (lf 3482023) (lf 3482023))) (node (node (lf 12282159251) (lf 79169132396560) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 9150666023434607001652) (lf 516155) (lf 516155)) (node (lf 1126030764498567338) (lf 7969741118750436147220) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3342661) (lf 134155183489128) (lf 3342661) (lf 3342661))) (node (node (lf 1826959) (lf 102258474024988) (lf 1826959) (lf 1826959)) (node (lf 8634004080183119200394) (lf 9298276037806919712880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104664576181) (lf 134152364916786) (lf 139104664576181) (lf 139104664576181)) (lf 3178869))) (node (node (node (lf 11208302727) (lf 138549404860456) (lf 11208302727) (lf 11208302727)) (node (lf 102816485367955) (lf 963869282075574312) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104419557713788998) (lf 122610042896472) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153060609606975708) (lf 828760194950823986) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892706439) (lf 1080971125435793466) (lf 13892706439) (lf 13892706439)) (node (lf 136351858475188) (lf 117653516058668) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876131) (lf 828739302619283468) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 120959433048132) (lf 3178773) (lf 3178773))) (node (node (lf 14564139157) (lf 918813493921415184) (lf 14564139157) (lf 14564139157)) (node (lf 1614019) (lf 1116994970222854202) (lf 1614019) (lf 1614019)) (node (lf 7449927759) (lf 990899680093700116) (lf 7449927759) (lf 7449927759)) (lf 3211601)) (node (node (lf 30239724216359) (lf 5637505052) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849485) (lf 1004418175020449804) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 118759872987196) (lf 7986798647) (lf 7986798647)) (lf 3539325))) (node (node (node (lf 1122439) (lf 131952334995500) (lf 1122439) (lf 1122439)) (node (lf 33538930286613) (lf 1135009369000722472) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120901717) (lf 103363220307976) (lf 8120901717) (lf 8120901717)) (node (lf 2056431) (lf 972878680488017976) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 1080976073842098252) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 138546787287084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 7969903243938975268876) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 7969939304621831503942) (lf 3309867) (lf 3309867))) (node (node (lf 12550627475) (lf 837748699823554576) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504854511682) (lf 138546787287104) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13577380161132323242064) (lf 101166210285606) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3473755)) (node (node (lf 1400875) (lf 102258876825628) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 14966669354) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528305946681) (lf 14765572166) (lf 66528305946681) (lf 66528305946681)) (lf 878297594512916496))))) (node (node (node (node (node (lf 90117) (lf 927848735286345744) (lf 90117) (lf 90117)) (node (lf 90068884532266470469812234) (lf 1135009369000722460) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465169) (lf 14966882372) (lf 5436465169) (lf 5436465169)) (node (lf 136905775554777) (lf 115462277578826) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5033271307) (lf 810743601377476654) (lf 5033271307) (lf 5033271307)) (node (lf 101716973740181) (lf 119852807749672) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040025) (lf 115457848393736) (lf 2040025) (lf 2040025)) (node (lf 1958079) (lf 990910677626060856) (lf 1958079) (lf 1958079))) (node (node (lf 10134659219) (lf 963883583041880142) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026805) (lf 7600977388355065577518) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274567) (lf 120955674951692) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 945866977925791818) (lf 3457327) (lf 3457327))) (node (node (lf 981886983751221386) (lf 79170474868752) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13893165191) (lf 927853679062138956) (lf 13893165191) (lf 13893165191)) (node (lf 7852679219) (lf 11140726822) (lf 7852679219) (lf 7852679219)) (lf 3408225))) (node (node (node (lf 1597575) (lf 113260637044764) (lf 1597575) (lf 1597575)) (node (lf 25841409253391) (lf 131948912214044) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020455122562727954) (lf 1004418177570586674) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332443) (lf 14496366680) (lf 8255332443) (lf 8255332443))) (node (node (lf 42333143965709) (lf 1135014320159031342) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407757334) (lf 136347495596072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 945830694042075144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 1098981670956695612) (lf 3162371) (lf 3162371))) (node (node (lf 12147925125) (lf 1135024766928781398) (lf 12147925125) (lf 12147925125)) (node (lf 33538661785629) (lf 9298077846437966217268) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282196226605860044840) (lf 108861583835156) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408193) (lf 118754235842640) (lf 3408193) (lf 3408193))) (node (node (lf 1319055) (lf 1116971880478834704) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385855918146) (lf 1117005965339295822) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727597867093) (lf 11409391658) (lf 68727597867093) (lf 68727597867093)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 107214866432040) (lf 13221568645) (lf 13221568645)) (node (lf 16107552912) (lf 119852807585832) (lf 16107552912) (lf 16107552912)) (node (lf 48933972254741) (lf 122610312101962) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329366077) (lf 891803991053746214) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1171471) (lf 1116992774085738550) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 100059853537324) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 9395896332) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 7969885260326791331908) (lf 3293449) (lf 3293449))) (node (node (lf 10134659209) (lf 79167790317584) (lf 10134659209) (lf 10134659209)) (node (lf 1564847) (lf 1116992771199598646) (lf 1564847) (lf 1564847)) (node (lf 68726792233005) (lf 828743702276407316) (lf 68726792233005) (lf 68726792233005)) (lf 3293511)) (node (node (lf 4362346513) (lf 117653515862044) (lf 4362346513) (lf 4362346513)) (node (lf 59928820162635) (lf 1004400582565707784) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135043461982863588) (lf 12348686392) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3375481))) (node (node (node (lf 13355901063) (lf 100066497314860) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 100059853537320) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 6936606350433440595976) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056879) (lf 7969840217733447778360) (lf 1056879) (lf 1056879))) (node (node (lf 44531361898509) (lf 113262784528448) (lf 44531361898509) (lf 44531361898509)) (node (lf 94905178124558541550600218) (lf 927853678659469356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 9002839847275296391180) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 945863680867319876) (lf 3522845) (lf 3522845))) (node (node (lf 828750302433935496) (lf 1134986279256424464) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11953940565911115702338) (lf 9298276008120105762874) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16175194319) (lf 9002920916466635718676) (lf 16175194319) (lf 16175194319)) (lf 3293523)) (node (node (lf 127005875364007) (lf 138546786959388) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027404) (lf 1004393986301149204) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712130743) (lf 108864805060676) (lf 16712130743) (lf 16712130743)) (lf 3506559)))) (node (node (node (node (lf 155655) (lf 981891930814890000) (lf 155655) (lf 155655)) (node (lf 129204361715851) (lf 131948912050204) (lf 129204361715851) (lf 129204361715851)) (node (lf 7583965201) (lf 1826896) (lf 7583965201) (lf 7583965201)) (node (lf 141303956283577) (lf 134153975529546) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403029131) (lf 918829992434565166) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573461) (lf 927853678659469352) (lf 134702322573461) (lf 134702322573461)) (node (lf 1558312547387064394) (lf 9127690248) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 8658067569) (lf 101162318364728) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013723795) (lf 1080977171206242382) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504365) (lf 8855274923874838855732) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040911015) (lf 990910674673270796) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 111057922818122) (lf 3277107) (lf 3277107))) (node (node (lf 10478020867438799962132) (lf 7600977371862391160848) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14564253893) (lf 9150512914241415659596) (lf 14564253893) (lf 14564253893)) (node (lf 16443662547) (lf 11140956198) (lf 16443662547) (lf 16443662547)) (lf 3514795))) (node (node (node (lf 1335443) (lf 119859854393372) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 1117010363385823260) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 122608700489796) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599027) (lf 1802348) (lf 16980599027) (lf 16980599027))) (node (node (lf 81000833945388945089052676) (lf 107214463991860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669479) (lf 1117024657037197352) (lf 135802102669479) (lf 135802102669479)) (node (lf 16913244378) (lf 9002956938666584981512) (lf 16913244378) (lf 16913244378)) (node (lf 3227907) (lf 945859283089244220) (lf 3227907) (lf 3227907))) (node (node (lf 5838659603) (lf 1117024662070427760) (lf 5838659603) (lf 5838659603)) (node (lf 139100906021045) (lf 963869282075836468) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315742763) (lf 118757188632596) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 134155183489104) (lf 3522881) (lf 3522881))) (node (node (lf 1269903) (lf 8855419019271705673744) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 9150666037728258162766) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727329169461) (lf 107764085456946) (lf 68727329169461) (lf 68727329169461)) (lf 3244397))) (node (node (node (lf 1105927) (lf 5637472291) (lf 1105927) (lf 1105927)) (node (lf 32439284441139) (lf 918829986595848232) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544182333624451366932) (lf 14967078992) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 139105067245789) (lf 9002983976757023670310) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956875) (lf 918841538850160698) (lf 9731956875) (lf 9731956875)) (node (lf 66524279119913) (lf 927843783054671916) (lf 66524279119913) (lf 66524279119913)) (node (lf 942187) (lf 9396092940) (lf 942187) (lf 942187)) (node (lf 3195149) (lf 7748542345840383574084) (lf 3195149) (lf 3195149))) (node (node (lf 14563860617) (lf 927820693310341136) (lf 14563860617) (lf 14563860617)) (node (lf 11806492703664705601568) (lf 7896134305132256542774) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 110016824881924623630434348) (lf 7969840197942238478356) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3244363)) (node (node (lf 319523) (lf 138546786926620) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 122610311561224) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135041812513980596) (lf 12348915768) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3187075))) (node (node (node (lf 22541129293831) (lf 112161125400620) (lf 22541129293831) (lf 22541129293831)) (node (lf 1482805) (lf 1135007169977434152) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 7748299118475156291592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093889000144529899582) (lf 882806687403638840) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10035389081661512728588) (lf 138549404860480) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 103916399583387) (lf 113255335444524) (lf 103916399583387) (lf 103916399583387)) (node (lf 8929278100447367282850) (lf 882782498147827724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 972885278900027460) (lf 3522847) (lf 3522847))) (node (node (lf 972878685320429704) (lf 7527082309176361648144) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 97926681115943859833552900) (lf 1117004865827602496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911055) (lf 990907376675209236) (lf 16040911055) (lf 16040911055)) (lf 3408215)) (node (node (lf 1035923583015338118) (lf 98961684070428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028197556295) (lf 122605479264276) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781943) (lf 118760409858116) (lf 16577781943) (lf 16577781943)) (lf 13086916643)))) (node (node (node (node (lf 1106053) (lf 10939072540) (lf 1106053) (lf 1106053)) (node (lf 1053937981793255562) (lf 112155823800348) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63227757764691) (lf 1826920) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153058410315284664) (lf 852048) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13624270987) (lf 107214061338670) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460757) (lf 1117004865827602472) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510733439179) (lf 828737103596027912) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034753) (lf 7969876248729490063420) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161436819) (lf 1135020368882270286) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860077) (lf 98961684168756) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108016365720617126) (lf 120955675181068) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424567) (lf 972888577434910794) (lf 3424567) (lf 3424567))) (node (node (lf 270363) (lf 9150503874056812068880) (lf 270363) (lf 270363)) (node (lf 14497136836) (lf 1117004865827668044) (lf 14497136836) (lf 14497136836)) (node (lf 16846315731) (lf 107763548586026) (lf 16846315731) (lf 16846315731)) (lf 3228003))) (node (node (node (lf 872488965) (lf 138551552344092) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 98959536521256) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 1099000917779185732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 16375513196) (lf 16846315739) (lf 16846315739))) (node (node (lf 112709673787531) (lf 100066497396790) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651925142) (lf 819754091852234796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 9002677717688710758412) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 9002983988851651575868) (lf 3293443) (lf 3293443))) (node (node (lf 1237127) (lf 79167790219280) (lf 1237127) (lf 1237127)) (node (lf 138551150198964) (lf 8855401024664405458996) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040943787) (lf 134150351650836) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 1098999269451268178) (lf 3227973) (lf 3227973))) (node (node (lf 1564823) (lf 2953117724) (lf 1564823) (lf 1564823)) (node (lf 120410282221707) (lf 1117024657037197396) (lf 120410282221707) (lf 120410282221707)) (node (lf 112434676543674628493180980) (lf 118759201898546) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3457393))) (node (node (node (lf 4765048839) (lf 119859854393384) (lf 4765048839) (lf 4765048839)) (node (lf 102816619602099) (lf 918833285130780712) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 122609640243282) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224719037) (lf 9002893906963499352106) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745222795) (lf 107214866645050) (lf 11745222795) (lf 11745222795)) (node (lf 136901614297269) (lf 112155286831148) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925349) (lf 6936723446222775697420) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 9002920942854914785348) (lf 3375377) (lf 3375377))) (node (node (lf 14563942549) (lf 1134986279256391696) (lf 14563942549) (lf 14563942549)) (node (lf 581699) (lf 927843783054721082) (lf 581699) (lf 581699)) (node (lf 7584211023) (lf 9002857866071852417044) (lf 7584211023) (lf 7584211023)) (lf 3457359)) (node (node (lf 1400995) (lf 4295327772) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 1004411577950584844) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147447) (lf 111063291478076) (lf 8121147447) (lf 8121147447)) (lf 3416479))) (node (node (node (lf 1188972292932182022) (lf 117658683621420) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 33538661834773) (lf 102260219002920) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973401685) (lf 93467615510536) (lf 5973401685) (lf 5973401685)) (node (lf 2105567) (lf 882806689282687032) (lf 2105567) (lf 2105567))) (node (node (lf 9731940489) (lf 963882483530252364) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109979) (lf 117653516222508) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 882782500026875916) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 945864778902536262) (lf 3309863) (lf 3309863))) (node (node (lf 6107144219) (lf 819734301314039824) (lf 6107144219) (lf 6107144219)) (node (lf 1026932878448541828) (lf 1135020364117164096) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856946281) (lf 1098999265290518548) (lf 62129856946281) (lf 62129856946281)) (lf 3342681)) (node (node (lf 57728185999399) (lf 100059853537308) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998051014) (lf 122605479493652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528440295481) (lf 134153572876356) (lf 66528440295481) (lf 66528440295481)) (lf 107212047712272)))) (node (node (node (node (lf 1597573) (lf 100066497314844) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 1135019264605519900) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026216531) (lf 1004410480452206634) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153058410180837560) (lf 14765670482) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7453250302387237781643) (lf 981891932828155950) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675319574676) (lf 1117005965339246632) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138003407855771) (lf 846751502105542664) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050873) (lf 9002893916859104002108) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182981046450943836164) (lf 136352529055828) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311925) (lf 7600977391653600460852) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642281) (lf 97866467393556) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 111057923014730) (lf 3506491) (lf 3506491))) (node (node (lf 221199) (lf 8855364976076177129488) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 8855419052257054507084) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 115460130095146) (lf 2007157) (lf 2007157)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 95668450738216) (lf 4630618117) (lf 4630618117)) (node (lf 16174669969) (lf 112155286667304) (lf 16174669969) (lf 16174669969)) (node (lf 64327135158341) (lf 1099000917913403462) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846119099) (lf 846767996659007526) (lf 16846119099) (lf 16846119099))) (node (node (lf 918813498284261508) (lf 107214598209590) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737953558581) (lf 98961684070444) (lf 35737953558581) (lf 35737953558581)) (node (lf 193519952724000) (lf 101164465455116) (lf 193519952724000) (lf 193519952724000)) (node (lf 3383707) (lf 1098981670956892220) (lf 3383707) (lf 3383707))) (node (node (lf 14429642899) (lf 918813493921284112) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 9298276004821570879540) (lf 516151) (lf 516151)) (node (lf 68726792478797) (lf 9002758786880050085908) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162439) (lf 134148204101736) (lf 3162439) (lf 3162439))) (node (node (lf 8191210140627507527822) (lf 4295295004) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058123378647646346) (lf 1826879) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104933028069) (lf 103366441533496) (lf 139104933028069) (lf 139104933028069)) (lf 3195253))) (node (node (node (lf 13355786375) (lf 138551552344104) (lf 13355786375) (lf 13355786375)) (node (lf 133603213615283) (lf 1080962874132037672) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104419557713788950) (lf 14967079020) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153060609606975676) (lf 846774593460338738) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 13892968591) (lf 1135009371618508858) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 119852807749676) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 7969822179145682452492) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 107759387934788) (lf 3293461) (lf 3293461))) (node (node (lf 12416458889) (lf 927820693310373904) (lf 12416458889) (lf 12416458889)) (node (lf 1630403) (lf 1135009369000771642) (lf 1630403) (lf 1630403)) (node (lf 7449927727) (lf 9002893894868871446548) (lf 7449927727) (lf 7449927727)) (lf 3244369)) (node (node (lf 56628540137479) (lf 117653515894812) (lf 56628540137479) (lf 56628540137479)) (node (lf 121509793800333) (lf 1004421473555382284) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986667575) (lf 14765490236) (lf 7986667575) (lf 7986667575)) (lf 3359103))) (node (node (node (lf 1122437) (lf 131954482479148) (lf 1122437) (lf 1122437)) (node (lf 64325524332597) (lf 112155286831144) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549304248486510676) (lf 107761266884616) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056415) (lf 120958627741752) (lf 2056415) (lf 2056415))) (node (node (lf 1543675923) (lf 1135019269370642508) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 1117010363385823276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547845) (lf 990902978091761676) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 990907380030652486) (lf 3326251) (lf 3326251))) (node (node (lf 14698111123) (lf 7527109330774125920272) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 1080983764853276736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323209296) (lf 103365233573926) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3490139)) (node (node (lf 32438747504683) (lf 918836583665713180) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 14966734898) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66527500640313) (lf 13288407110) (lf 66527500640313) (lf 66527500640313)) (lf 878301992559493136))))) (node (node (node (node (node (lf 286725) (lf 89619862028304) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 112155286831132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434513) (lf 14966898758) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905775554745) (lf 14765604938) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5033517067) (lf 878301994572759086) (lf 5033517067) (lf 5033517067)) (node (lf 134702591025331) (lf 131948912050216) (lf 134702591025331) (lf 134702591025331)) (node (lf 1794139) (lf 118756383326216) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 120958627938360) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10403094675) (lf 981897979403911246) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026797) (lf 819754092523339828) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274535) (lf 76973062357004) (lf 7047274535) (lf 7047274535)) (node (lf 3522863) (lf 972888576092667978) (lf 3522863) (lf 3522863))) (node (node (lf 15944730714125) (lf 1080943082922835984) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503909063) (lf 7896134317226884448332) (lf 15503909063) (lf 15503909063)) (node (lf 7718199347) (lf 118758396592166) (lf 7718199347) (lf 7718199347)) (lf 3440993))) (node (node (node (lf 1204363) (lf 113262784528412) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 136347495596060) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361377491) (lf 1099000916571226162) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332411) (lf 14496399448) (lf 8255332411) (lf 8255332411))) (node (node (lf 42334217707533) (lf 819754099167117364) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957927) (lf 138546787287080) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766861) (lf 74774039101448) (lf 139103053766861) (lf 139103053766861)) (node (lf 3187075) (lf 7969939299124273365052) (lf 3187075) (lf 3187075))) (node (node (lf 98966046916740) (lf 1080983768276009050) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570810925) (lf 927840484922605620) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196226605860028456) (lf 111060607123476) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440961) (lf 118754504278096) (lf 3440961) (lf 3440961))) (node (node (lf 1564833) (lf 1134986279256752144) (lf 1564833) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 8855401038958056620110) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727597867061) (lf 134151828045866) (lf 68727597867061) (lf 68727597867061)) (lf 3342697))) (node (node (node (lf 10000375941) (lf 10939269160) (lf 10000375941) (lf 10000375941)) (node (lf 16107552912) (lf 131948911886376) (lf 16107552912) (lf 16107552912)) (node (lf 64327403610133) (lf 1099000918181838922) (lf 64327403610133) (lf 64327403610133)) (node (lf 14020102025499227619388) (lf 9002902911963730853926) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3154255887) (lf 1135007172595253302) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136297) (lf 1116992771199516716) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 115458116829196) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 990900782826569796) (lf 3326217) (lf 3326217))) (node (node (lf 12416376981) (lf 819734300642836496) (lf 12416376981) (lf 12416376981)) (node (lf 11806208975238779568160) (lf 7600977392753112088630) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 110016824881924623630630988) (lf 9002839851673342902292) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342663)) (node (node (lf 270353) (lf 119852807553052) (lf 270353) (lf 270353)) (node (lf 44535388921869) (lf 1004413776705437704) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298276040563618513076) (lf 118759604551736) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 102265520603180) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 918834384642424872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 630578719991365640) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007735) (lf 990895284463042616) (lf 1007735) (lf 1007735))) (node (node (lf 18143082815497) (lf 10939433024) (lf 18143082815497) (lf 18143082815497)) (node (lf 103916399648939) (lf 112155823800364) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 990895281510252556) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 945863681135755332) (lf 3359007) (lf 3359007))) (node (node (lf 972865490509791368) (lf 7527055287578597376016) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11953868503918561476612) (lf 927853678659469376) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175194287) (lf 945837291111841812) (lf 16175194287) (lf 16175194287)) (lf 3342675)) (node (node (lf 127005338427527) (lf 837768490630152220) (lf 127005338427527) (lf 127005338427527)) (node (lf 120960037978252) (lf 1004410478975811604) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577880279) (lf 111063828348996) (lf 16577880279) (lf 16577880279)) (lf 3539327)))) (node (node (node (node (lf 286727) (lf 1116982327450206224) (lf 286727) (lf 286727)) (node (lf 129205167022219) (lf 136347495432220) (lf 129205167022219) (lf 129205167022219)) (node (lf 12396716465226540220432) (lf 14966997074) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 136905641107641) (lf 14093533264) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11476770955) (lf 918841538044854318) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 112155823800360) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558295504352788506) (lf 134149546344456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1056893) (lf 1098979471933636664) (lf 1056893) (lf 1056893))) (node (node (lf 14161207443) (lf 1080977173353726030) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 9150422829054728552500) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 972854492306014220) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 1098989367538090058) (lf 3309875) (lf 3309875))) (node (node (lf 10478020867438799962124) (lf 918813494458548240) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13356277897) (lf 9298086866831360507980) (lf 13356277897) (lf 13356277897)) (node (lf 16443662515) (lf 134151559610406) (lf 16443662515) (lf 16443662515)) (lf 3539297))) (node (node (node (lf 1597587) (lf 131952334995484) (lf 1597587) (lf 1597587)) (node (lf 11745452175) (lf 1135039055815114780) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 1004418178778546244) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599019) (lf 16376365172) (lf 16980599019) (lf 16980599019))) (node (node (lf 81000834017446539126980612) (lf 981883680853491747) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617327796375) (lf 1135043453861691432) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944780) (lf 81373255860236) (lf 138553297944780) (lf 138553297944780)) (node (lf 3252619) (lf 9002956967253887303740) (lf 3252619) (lf 3252619))) (node (node (lf 5838659591) (lf 1135039060579942512) (lf 5838659591) (lf 5838659591)) (node (lf 12685099188) (lf 1116991671688134708) (lf 12685099188) (lf 12685099188)) (node (lf 8255266891) (lf 14765162516) (lf 8255266891) (lf 8255266891)) (node (lf 3547567) (lf 7248609360) (lf 3547567) (lf 3547567))) (node (node (lf 1564827) (lf 9150566924451595370512) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 1080981565829988436) (lf 129206509478091) (lf 129206509478091)) (node (lf 112434676557187077582389332) (lf 108863597101106) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3309933))) (node (node (node (lf 1543577607) (lf 10939433000) (lf 1543577607) (lf 1543577607)) (node (lf 92487031301390908245950482) (lf 819754091852234792) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308436063486623764) (lf 14966161488) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139105067245757) (lf 990895283523518506) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9731956871) (lf 927843788759089210) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023593) (lf 102260219002924) (lf 66524816023593) (lf 66524816023593)) (node (lf 942115) (lf 9396125708) (lf 942115) (lf 942115)) (node (lf 3244301) (lf 990902981849858116) (lf 3244301) (lf 3244301))) (node (node (lf 14564139159) (lf 79170474672144) (lf 14564139159) (lf 14564139159)) (node (lf 11806492703664705568800) (lf 9150512902146787754038) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 110016824868412175078228012) (lf 990895282047123476) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3293515)) (node (node (lf 352291) (lf 98959536521244) (lf 352291) (lf 352291)) (node (lf 59928820162629) (lf 122604674187272) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135043461982748852) (lf 134152767569976) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3219847))) (node (node (node (lf 1188959098322862084) (lf 113260637044780) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538930286643) (lf 102258876825640) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061472918) (lf 666607518889443336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105595) (lf 7748515317645549535288) (lf 2105595) (lf 2105595))) (node (node (lf 10035389081661512728584) (lf 927853684363739212) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 138001394393259) (lf 1080977167783411756) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 7748515293456293724172) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 9002983993249698086980) (lf 3162407) (lf 3162407))) (node (node (lf 972878685320413320) (lf 7600869285471334072336) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 15369609413) (lf 1135019264605519936) (lf 15369609413) (lf 15369609413)) (node (lf 16040911023) (lf 945837292588253204) (lf 16040911023) (lf 16040911023)) (lf 3424599)) (node (node (lf 1035927981061849222) (lf 1080962874132037660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920481182758551566) (lf 1004418175557320724) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577650871) (lf 14765555780) (lf 16577650871) (lf 16577650871)) (lf 119859854393379)))) (node (node (node (node (lf 1138821) (lf 13086556188) (lf 1138821) (lf 1138821)) (node (lf 1053944578863022218) (lf 963882476215304220) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 47834460741651) (lf 1564780) (lf 47834460741651) (lf 47834460741651)) (node (lf 9445854497302812229816) (lf 884816) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11476885643) (lf 963865988708352046) (lf 11476885643) (lf 11476885643)) (node (lf 846777897163571348) (lf 1135019264605519912) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 138003542139091) (lf 990893082218528776) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056881) (lf 990899682778054716) (lf 1056881) (lf 1056881))) (node (node (lf 7748434236364146507923) (lf 117660831105108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 1080962874132135988) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642343) (lf 1098955282677825548) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178809) (lf 9002983996548232970314) (lf 3178809) (lf 3178809))) (node (node (lf 270359) (lf 9298077826646756917264) (lf 270359) (lf 270359)) (node (lf 13289160840) (lf 1135019264605585484) (lf 13289160840) (lf 13289160840)) (node (lf 16846315699) (lf 108863060230186) (lf 16846315699) (lf 16846315699)) (lf 3260771))) (node (node (node (lf 1409359877) (lf 2953117731) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 100059182366760) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 122608834707526) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315707) (lf 828753596270444582) (lf 16846315707) (lf 16846315707))) (node (node (lf 112709673787525) (lf 918841538581725238) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653869361651826838) (lf 837768490630152236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 91268860657676) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 120958896406588) (lf 3318163) (lf 3318163))) (node (node (lf 1499287) (lf 810727101253779472) (lf 1499287) (lf 1499287)) (node (lf 16912982196) (lf 9150548929844295155764) (lf 16912982196) (lf 16912982196)) (node (lf 16846250155) (lf 7231871355800711905300) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 120960775422040) (lf 3260741) (lf 3260741))) (node (node (lf 1826967) (lf 98959536488476) (lf 1826967) (lf 1826967)) (node (lf 8634058124478226456770) (lf 1135039055815114836) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104933028083) (lf 11946229810) (lf 139104933028083) (lf 139104933028083)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 131952334995496) (lf 9597689991) (lf 9597689991)) (node (lf 100617462112403) (lf 927840484519739432) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426781003847) (lf 1099000918718709842) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304224522429) (lf 972870983906623530) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 13892706443) (lf 981886984287633466) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 113254932676652) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 7231952416195958210572) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 945863679390908484) (lf 3457297) (lf 3457297))) (node (node (lf 12416360585) (lf 810727101253910544) (lf 12416360585) (lf 12416360585)) (node (lf 614467) (lf 102260219052090) (lf 614467) (lf 614467)) (node (lf 7584210991) (lf 7748515297854340235284) (lf 7584210991) (lf 7584210991)) (lf 3539279)) (node (node (lf 1466531) (lf 112155286667292) (lf 1466531) (lf 1466531)) (node (lf 121509793849541) (lf 1004413776973873164) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986896983) (lf 12617121852) (lf 7986896983) (lf 7986896983)) (lf 3441021))) (node (node (node (lf 1188972292932182020) (lf 119857706909740) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 64325524299827) (lf 1080966172666970152) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426882133) (lf 97865662087176) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105535) (lf 9002893914660080746552) (lf 2105535) (lf 2105535))) (node (node (lf 10805715085) (lf 981896882039767116) (lf 10805715085) (lf 10805715085)) (node (lf 138001260044443) (lf 131948912214060) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 9002893890470824935436) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 120959567265862) (lf 3162411) (lf 3162411))) (node (node (lf 6107127827) (lf 7527091316375616405520) (lf 6107127827) (lf 6107127827)) (node (lf 1630279) (lf 131948912214080) (lf 1630279) (lf 1630279)) (node (lf 62129856913489) (lf 93469628776486) (lf 62129856913489) (lf 62129856913489)) (lf 3359067)) (node (node (lf 57727112241161) (lf 918834384642424860) (lf 57727112241161) (lf 57727112241161)) (node (lf 999912930287337614) (lf 1099000914557960212) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306077785) (lf 111063962566726) (lf 66528306077785) (lf 66528306077785)) (lf 89619861700624)))) (node (node (node (node (lf 1138823) (lf 102265520603164) (lf 1138823) (lf 1138823)) (node (lf 59927477723149) (lf 113255335444508) (lf 59927477723149) (lf 59927477723149)) (node (lf 63227757748243) (lf 860290894866645042) (lf 63227757748243) (lf 63227757748243)) (node (lf 2056315) (lf 14093746258) (lf 2056315) (lf 2056315))) (node (node (lf 1155085) (lf 1080959579020197934) (lf 1155085) (lf 1155085)) (node (lf 1098981675520925844) (lf 1135020364117164072) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9224371956933029675210) (lf 846751503984590856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050865) (lf 7969885255928744820796) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182981059645083369476) (lf 138551552344148) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738221912093) (lf 918833285667848244) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282196226605860044900) (lf 101165002326036) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522875) (lf 972892974139195472) (lf 3522875) (lf 3522875))) (node (node (lf 10551816850932691550222) (lf 9150512881256066826256) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 50033081294923) (lf 9298276018015710412876) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867123) (lf 118758665027626) (lf 68727597867123) (lf 68727597867123)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 100066497314856) (lf 4630683653) (lf 4630683653)) (node (lf 1425552) (lf 113254932512808) (lf 1425552) (lf 1425552)) (node (lf 46734814781461) (lf 122609103142986) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 7748515307749944885286) (lf 2072701) (lf 2072701))) (node (node (lf 112159850864778) (lf 981884785264377910) (lf 112159850864778) (lf 112159850864778)) (node (lf 31339772813353) (lf 963869282075574316) (lf 31339772813353) (lf 31339772813353)) (node (lf 193522637144096) (lf 103363488743436) (lf 193522637144096) (lf 193522637144096)) (node (lf 3178761) (lf 1098981670956924988) (lf 3178761) (lf 3178761))) (node (node (lf 12282159239) (lf 79170474573840) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 918834384642506806) (lf 516143) (lf 516143)) (node (lf 68726792478765) (lf 7231952420594004721684) (lf 68726792478765) (lf 68726792478765)) (lf 3211591)) (node (node (lf 2214830097) (lf 112155286634524) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 1004379691844468744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028021) (lf 107764488110136) (lf 139104933028021) (lf 139104933028021)) (lf 3277173))) (node (node (node (lf 11208351879) (lf 95668450738220) (lf 11208351879) (lf 11208351879)) (node (lf 102816619585683) (lf 1116991671687872552) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104419557713690646) (lf 134155384815724) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1153060609606779068) (lf 846774593728774194) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7600842263877932630150) (lf 1135014320964337722) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 131948912050220) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 990893082486964236) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 1098986069003206724) (lf 3326229) (lf 3326229))) (node (node (lf 14563942537) (lf 79170474704912) (lf 14563942537) (lf 14563942537)) (node (lf 1663171) (lf 9298086856935755857978) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 7748524305053594992660) (lf 7449731119) (lf 7449731119)) (lf 3342673)) (node (node (lf 88859811084653856798556166) (lf 119852807585820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960038027460) (lf 122604942622732) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130803) (lf 12617318460) (lf 16712130803) (lf 16712130803)) (lf 3383707))) (node (node (node (lf 1187977) (lf 136350381572140) (lf 1187977) (lf 1187977)) (node (lf 64325255864341) (lf 113254932676648) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711885015) (lf 108860778528776) (lf 16711885015) (lf 16711885015)) (node (lf 2023663) (lf 101162049732664) (lf 2023663) (lf 2023663))) (node (node (lf 3422724115) (lf 113260637093966) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 1117012562409111596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16376438980) (lf 909804097791148044) (lf 16376438980) (lf 16376438980)) (node (lf 3391789) (lf 9002956972751445442630) (lf 3391789) (lf 3391789))) (node (node (lf 12550627467) (lf 9297996761853464100880) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 1117024657037197376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17181843694) (lf 107763280150566) (lf 17181843694) (lf 17181843694)) (lf 3539291)) (node (node (lf 58827831894059) (lf 102260219002908) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465229) (lf 14966784056) (lf 5436465229) (lf 5436465229)) (node (lf 113643749955258445950943320) (lf 13288439878) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 878304191582781456))))) (node (node (node (node (node (lf 548869) (lf 107212048072720) (lf 548869) (lf 548869)) (node (lf 102816082649227) (lf 113254932676636) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965261) (lf 14966931530) (lf 7583965261) (lf 7583965261)) (node (lf 136905775325369) (lf 13556842570) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 80396297311661228071944203) (lf 837765199141748782) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 103915996995733) (lf 136347495432232) (lf 103915996995733) (lf 103915996995733)) (node (lf 67626072694859) (lf 14765064200) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 120958627971128) (lf 2105473) (lf 2105473))) (node (node (lf 12013707411) (lf 981897981551394894) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026781) (lf 9150404814656219037748) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 990907376138338316) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 120959835701322) (lf 3162419) (lf 3162419))) (node (node (lf 33537050976269) (lf 1116971880478670864) (lf 33537050976269) (lf 33537050976269)) (node (lf 14430036103) (lf 8043708269816829296716) (lf 14430036103) (lf 14430036103)) (node (lf 16577896691) (lf 14765309990) (lf 16577896691) (lf 16577896691)) (lf 3473761))) (node (node (node (lf 1335435) (lf 13086916636) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 138546787287068) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953375891) (lf 1004411581708681284) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255266875) (lf 134154915053656) (lf 8255266875) (lf 8255266875))) (node (node (lf 42334217805837) (lf 98966985769012) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957911) (lf 1117010363385823272) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297944780) (lf 1098953083654373384) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195139) (lf 990907379359563836) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1080983770423492698) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 8855364995867386429492) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925227) (lf 9932767252) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 1098997064119550032) (lf 3473729) (lf 3473729))) (node (node (lf 1826977) (lf 8855401004873196158992) (lf 1826977) (lf 1826977)) (node (lf 99740291233316286277107722) (lf 9150548944137946316878) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528306045013) (lf 101167015591986) (lf 66528306045013) (lf 66528306045013)) (lf 3178861))) (node (node (node (lf 13221601413) (lf 113260637044776) (lf 13221601413) (lf 13221601413)) (node (lf 1966224) (lf 136347495268392) (lf 1966224) (lf 1966224)) (node (lf 64327135043605) (lf 122609640030288) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025499227553852) (lf 120957419782182) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5301739535) (lf 1135014320695902262) (lf 5301739535) (lf 5301739535)) (node (lf 35737953542185) (lf 102258876825644) (lf 35737953542185) (lf 35737953542185)) (node (lf 876647) (lf 118756651761676) (lf 876647) (lf 876647)) (node (lf 3457291) (lf 9002902928456405270596) (lf 3457291) (lf 3457291))) (node (node (lf 14563860629) (lf 79169132494864) (lf 14563860629) (lf 14563860629)) (node (lf 11806492703664705601592) (lf 918834385179476022) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 110016824881924623630630956) (lf 7231970434992514236436) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162443)) (node (node (lf 532513) (lf 131948911853596) (lf 532513) (lf 532513)) (node (lf 59928551710789) (lf 122604673957896) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135043461982863540) (lf 14765457464) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 107214866432044) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061900174174208146) (lf 100061195714600) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571270) (lf 81372987424776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007727) (lf 846777891995222072) (lf 1007727) (lf 1007727))) (node (node (lf 44531361882121) (lf 119857706909760) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399648923) (lf 1080976068271767596) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 846753703007846412) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 9002956971651933814852) (lf 3473695) (lf 3473695))) (node (node (lf 972878685320429716) (lf 7600842263873569800208) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11953940561512599404548) (lf 112155823800384) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943823) (lf 1098959680724140052) (lf 16040943823) (lf 16040943823)) (lf 3375445)) (node (node (lf 819750800901554310) (lf 98960341893148) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 13153992772) (lf 16577880247) (lf 16577880247)) (lf 13086556195)))) (node (node (node (node (lf 155659) (lf 1134996725959720976) (lf 155659) (lf 155659)) (node (lf 837765199679471754) (lf 138546787123228) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 14967046232) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 14496235600) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13624254603) (lf 927837191689322542) (lf 13624254603) (lf 13624254603)) (node (lf 134702859493557) (lf 963882476215304232) (lf 134702859493557) (lf 134702859493557)) (node (lf 1558312547387064346) (lf 6789149491433807593480) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 8658067521) (lf 882808886426894396) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013756563) (lf 1117005968225271886) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 9297996781644673400884) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 972854492574449676) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 990907380299087946) (lf 3326259) (lf 3326259))) (node (node (lf 10478020865789331144716) (lf 7896125277042280857616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14564253833) (lf 963882476215369804) (lf 14564253833) (lf 14564253833)) (node (lf 16577880275) (lf 101166478721066) (lf 16577880275) (lf 16577880275)) (lf 3162467))) (node (node (node (lf 7158066364012550996100) (lf 136352529055772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 1135043453861691420) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 1004421477313478724) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599003) (lf 884840) (lf 16980599003) (lf 16980599003))) (node (node (lf 81000834017453136196747268) (lf 1135014320561684532) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7010591510958326464662) (lf 95661806960684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944780) (lf 7231790286609372577804) (lf 138553297944780) (lf 138553297944780)) (node (lf 3260675) (lf 990910677894496316) (lf 3260675) (lf 3260675))) (node (node (lf 5838921751) (lf 1135043458626453624) (lf 5838921751) (lf 5838921751)) (node (lf 138551150198964) (lf 1135006070466052148) (lf 138551150198964) (lf 138551150198964)) (node (lf 7181262891) (lf 9932963860) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 134148204068944) (lf 3178821) (lf 3178821))) (node (node (lf 1826971) (lf 9150666003643397701648) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 1117010363385823316) (lf 113813212455051) (lf 113813212455051)) (node (lf 112434676557187077582389300) (lf 111062620389426) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3342701))) (node (node (node (lf 2617319431) (lf 13086916648) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319405306755432466) (lf 837768490630152232) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308436063486509076) (lf 134155384815696) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 139105067049149) (lf 846770195682263082) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11745239183) (lf 927848738104918074) (lf 11745239183) (lf 11745239183)) (node (lf 11511308765289750364200) (lf 1116994970222805036) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 106994141370981130044981282) (lf 134149814779916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 909834883848290372) (lf 3293453) (lf 3293453))) (node (node (lf 10805747849) (lf 1080943082922639376) (lf 10805747849) (lf 10805747849)) (node (lf 1597507) (lf 1116992771199762486) (lf 1597507) (lf 1597507)) (node (lf 110016824881924623227781164) (lf 846758100785922068) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3342667)) (node (node (lf 417827) (lf 100059182366748) (lf 417827) (lf 417827)) (node (lf 44535388872717) (lf 14966423564) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 107764756545596) (lf 2023543) (lf 2023543)) (lf 3375485))) (node (node (node (lf 9740061023700435124228) (lf 10939433004) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339638579221) (lf 918836583665713192) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 9002677715489687502856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105591) (lf 990899682509619256) (lf 2105591) (lf 2105591))) (node (node (lf 9731956877) (lf 927853686511222860) (lf 9731956877) (lf 9731956877)) (node (lf 102816351084699) (lf 1117005965339246636) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 7969876222341210996748) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 120959433277508) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 810727103401459728) (lf 1269787) (lf 1269787)) (node (lf 13758931077) (lf 113255335444544) (lf 13758931077) (lf 13758931077)) (node (lf 16040714415) (lf 9002956945263654748180) (lf 16040714415) (lf 16040714415)) (lf 3178841)) (node (node (lf 8486322024707295297670) (lf 1116991671687872540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920481182758518798) (lf 1004421474092253204) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9150697582724241866934) (lf 13154189380) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107212047613968)))) (node (node (node (node (lf 1204357) (lf 10939105308) (lf 1204357) (lf 1204357)) (node (lf 33538124898317) (lf 1080976068271767580) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026200147) (lf 1826924) (lf 63228026200147) (lf 63228026200147)) (node (lf 1121531563521802424) (lf 16375513168) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13624369291) (lf 963877534318641198) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675520925874) (lf 113255335444520) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 121510733373595) (lf 828737105206640648) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657969217) (lf 882808888037507132) (lf 8657969217) (lf 8657969217))) (node (node (lf 1220629) (lf 119859854393428) (lf 1220629) (lf 1220629)) (node (lf 35738221977645) (lf 1116991671687970868) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129454243881) (lf 91269397528596) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359035) (lf 120959835930698) (lf 3359035) (lf 3359035))) (node (node (lf 270351) (lf 927820693713305616) (lf 270351) (lf 270351)) (node (lf 14497136776) (lf 8855401037858544992332) (lf 14497136776) (lf 14497136776)) (node (lf 16309182643) (lf 111062083518506) (lf 16309182643) (lf 16309182643)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 10939105320) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 102258474057768) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610195) (lf 1004418178912763974) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846250203) (lf 990893084231794726) (lf 16846250203) (lf 16846250203))) (node (node (lf 79174300680324) (lf 927841589735833654) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653868811560468630) (lf 98960341893164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 93467883945996) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 1098999267974873148) (lf 3326211) (lf 3326211))) (node (node (lf 1761431) (lf 837748699420655632) (lf 1761431) (lf 1761431)) (node (lf 532543) (lf 9150566944242804670516) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 7748380189865518874644) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 1098999269853921368) (lf 3293509) (lf 3293509))) (node (node (lf 1564815) (lf 100059182333980) (lf 1564815) (lf 1564815)) (node (lf 8043708269824413548682) (lf 1135043453861691476) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905641320629) (lf 11946262578) (lf 136905641320629) (lf 136905641320629)) (lf 3506545))) (node (node (node (lf 10134560903) (lf 136350381572136) (lf 10134560903) (lf 10134560903)) (node (lf 133602945179827) (lf 98961684070440) (lf 133602945179827) (lf 133602945179827)) (node (lf 47834326425623) (lf 122610312216664) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664395965) (lf 6936804531906789441586) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11745222791) (lf 1080966176089964602) (lf 11745222791) (lf 11745222791)) (node (lf 16711622837) (lf 5637668908) (lf 16711622837) (lf 16711622837)) (node (lf 1876163) (lf 7453313345080875483148) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 972885277557784644) (lf 3490065) (lf 3490065))) (node (node (lf 14563844233) (lf 79169132527632) (lf 14563844233) (lf 14563844233)) (node (lf 680003) (lf 1080966172667019322) (lf 680003) (lf 680003)) (node (lf 7449960527) (lf 7969876226739257507860) (lf 7449960527) (lf 7449960527)) (lf 3178833)) (node (node (lf 1368103) (lf 113254932512796) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 122604942393356) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896951) (lf 115461338054716) (lf 7986896951) (lf 7986896951)) (lf 3506557))) (node (node (node (lf 9731907719) (lf 119859854393388) (lf 9731907719) (lf 9731907719)) (node (lf 64324987412501) (lf 1116994970222805032) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901719) (lf 101164197019656) (lf 8120901719) (lf 8120901719)) (node (lf 2056439) (lf 909828287046959160) (lf 2056439) (lf 2056439))) (node (node (lf 720655664502898824) (lf 1080976071694614604) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7010609527555859234970) (lf 136347495596076) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 909804095912099852) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 1098987168514834502) (lf 3244331) (lf 3244331))) (node (node (lf 6107389979) (lf 9150404794865009737744) (lf 6107389979) (lf 6107389979)) (node (lf 56630687948871) (lf 136347495596096) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722695761) (lf 97867675353126) (lf 62129722695761) (lf 62129722695761)) (lf 3391835)) (node (node (lf 57728185999369) (lf 1116992771199516700) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998050958) (lf 14966636582) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306077753) (lf 13288210502) (lf 66528306077753) (lf 66528306077753)) (lf 783715955024183312)))) (node (node (node (node (lf 1204359) (lf 10939269148) (lf 1204359) (lf 1204359)) (node (lf 1351112876580225036) (lf 963883575726948380) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 63228026183699) (lf 1004410480989077554) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615707) (lf 134154512400466) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944059559947) (lf 1116988376039227438) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499191) (lf 117653516222504) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 7748515291257270468616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 7969903270327254335548) (lf 17249018097) (lf 17249018097))) (node (node (lf 83418980840616371454885892) (lf 981902379597906006) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311917) (lf 8855355988668131672116) (lf 68723839311917) (lf 68723839311917)) (node (lf 13282160193960349040680) (lf 103364025614356) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 120960372588624) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 963849490866536464) (lf 1319067) (lf 1319067)) (node (lf 58829979639883) (lf 963883575726997582) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528306159701) (lf 14765342762) (lf 66528306159701) (lf 66528306159701)) (lf 3228009))) (node (node (node (lf 9463472261) (lf 107214597963816) (lf 9463472261) (lf 9463472261)) (node (lf 1966254) (lf 5637505064) (lf 1966254) (lf 1966254)) (node (lf 64327135158293) (lf 1004418179181199434) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732019261) (lf 7969876236634862157862) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 112159649513604) (lf 981891933365026870) (lf 112159649513604) (lf 112159649513604)) (node (lf 66524279136309) (lf 1116991671687872556) (lf 66524279136309) (lf 66524279136309)) (node (lf 193522637078560) (lf 108861046964236) (lf 193522637078560) (lf 193522637078560)) (node (lf 3211529) (lf 7453376426261984362564) (lf 3211529) (lf 3211529))) (node (node (lf 14429642887) (lf 1116971880478375952) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 927841584031465526) (lf 1564859) (lf 1564859)) (node (lf 68727060930605) (lf 828743700665794580) (lf 68727060930605) (lf 68727060930605)) (lf 3227975)) (node (node (lf 4362346525) (lf 113254932480028) (lf 4362346525) (lf 4362346525)) (node (lf 1679437) (lf 1004384089891045384) (lf 1679437) (lf 1679437)) (node (lf 136905641205941) (lf 108863999754296) (lf 136905641205941) (lf 136905641205941)) (lf 3309941))) (node (node (node (lf 13355835527) (lf 98966985670700) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 1135006070465789992) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748167) (lf 76974940848136) (lf 119311441748167) (lf 119311441748167)) (node (lf 1139548161054572732) (lf 945853783786258482) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1187857) (lf 112163272884288) (lf 1187857) (lf 1187857)) (node (lf 67623924949035) (lf 136347495432236) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 828739304229896204) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 7969939303522319876164) (lf 3391773) (lf 3391773))) (node (node (lf 14564139169) (lf 1080943082922672144) (lf 14564139169) (lf 14564139169)) (node (lf 1728707) (lf 1135009369000935482) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 9002902902068126203924) (lf 16175194347) (lf 16175194347)) (lf 3162451)) (node (node (lf 88859811120682653817520134) (lf 131948911886364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990904631520952460) (lf 1099000914021089292) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 12617351228) (lf 16712130791) (lf 16712130791)) (lf 3408255))) (node (node (node (lf 1138699) (lf 136352529055788) (lf 1138699) (lf 1138699)) (node (lf 64325524299797) (lf 5637668904) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777879) (lf 111059801817096) (lf 1777879) (lf 1777879)) (node (lf 2023647) (lf 1098979471933440056) (lf 2023647) (lf 2023647))) (node (node (lf 5570207763) (lf 113262784577614) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 1135043453861691436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 9002920912068589207564) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 9002983994349209714758) (lf 3359023) (lf 3359023))) (node (node (lf 14698111115) (lf 918813493921579024) (lf 14698111115) (lf 14698111115)) (node (lf 14430101703) (lf 1135039055815114816) (lf 14430101703) (lf 14430101703)) (node (lf 1990771) (lf 108862791794726) (lf 1990771) (lf 1990771)) (lf 3318163)) (node (node (lf 90068884532267570048622626) (lf 1080966172666970140) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535523155985) (lf 12819333180) (lf 44535523155985) (lf 44535523155985)) (node (lf 113643749955258445950812216) (lf 134153707094086) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 89619861864464))))))
set_option maxRecDepth 524288 in
private def p26081 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101c7dd4d55a04a15f269ccd39086e11142208d549aaf0c1c8014d399a7210fc21d8d569a7335a42238ede885f0d7c2174d359a6a38fc2238d389a6b11142208d349a6f410469b84471c79410621f843b1a6940fe18e9002a07b04dc80e503b82e2062a81cc43f1dc140de223843f1dc540d60bf80cb037540ce348902f08221dd43bb87dd0fa61e043b585d7032a116a818c69108f23bb40e0878d03161b8e39686e2a007071c801502f82ee18a4816c411091d40ae03e90298392058a813c63105f13fee10482f89bdb3fec6f650258ac2157c2755023868204d415750218f0a1f163e387c49ddb070425e4d5b9ab63bb421c8ee6a03f35cc778843d1e651bbe1a8803d023a1bbc1b4442f8b2e10ba567cacf141a280418289e0a03b12d42f4838508d9406e25a86e5201217a42364e499a76392421e8e40a033354c756843d1d3510be089842ea02f1a747d1900509d5400e34c84bd1f560d2a567d00315be0c1c5675015808a3dda7bfc0471efd0bee19f82faa027067c0d481628df71c7c37d437387aa0dca808c1090861403e21c843d181e0e44601500d84d200bc103817d05f9402e338865ca01301640f65007896612d421550058a1e142c342424d839e0932801c311063a2d62800c35f021210ba7fecffd087a3a9a7ffc63105f53ff674a8ea7072210e47574ffb9a5a10f470d4fa38d3a3e8a7fcc35f085d3fde3d186c38efe1b0a7fac1c902d53fce09a82b49d8f3b1c76983e91db93fc6062822885fb0cfc17e4fef867e18c417e4fed8a6e026410a4feb89e614827f4c56d0ad213aa7f3c45308f50d961a883649fcb13cc1b447ab8a56073404087ab04061d843644fe38cee19b430c4fe1826e11aa7efc19f035205927eec1cd010a080a7edc4f706d51cde3bf87369a0b067c0d4816a8dff1dfc36d46f78cae171a377c7390dbb1c7c36e46e58a22341236ac1190315175e23c84bc8253102c0e286950aaa0cf406282db0f021e1c3ee87b50dca1bfc3ed86d50f663f6411480eb01da15e42bd81f90a0a013c04080330a5613bc10186f90dee1dfc3e086b30f261bbc00884cf03be04a42eb819d0cd605bc30e82fc9fb3155419e80c5044d0d2634783489faf1a5420584be9fab0d441e684f706cd1eae04087aa9fa71c1c36c4fd186b612dc25a83889f9f021410047078f961c1a7e6c1c91f97034407b416d9be213d46f9416982d206840b64fc9822610ca7e3c03706ce01b47e2c6bf0e613e9e19b8fa69f8700dc1b34fc186b6017c06d838883d70744032823303d53efe1528d049daf3b5c1e98d009f7b023c1db4fbb881610044c54fb98e423ede3ee86fe836f06940db80f69f6b12fc0c48fb38f063ec63e986de9e9304dc0b540c18c5a18ac27540bd817a00540604f0b83a207aa76dc08f077134160e88f4899ef33dc76d8ceb1d9133de67b83c9078e341267bcf0b07a633da794c173092133ae1e583c719d53b662aa857a87ef12dc06d83f69a07340c79483d31db13ebe0e38fa71f5b12fc7d5c7290f131e2c3c44fa986760b047d3c1c706993e960228103005d3e8e2af86849f43165c08982649f3f161c27585df0b913e562678f950a993e76283805306f93e6e0e480f68d7f1f3435f461b81be090230bc61b0cde185a7ccc62f0cb11eae01983d101ce02b2356c7330aee1ab43d585489f2f1a943974f958f4e1f2c3c74f938a5215227c8c03f01e602ea7c7c52b043615227c6c2eb03753e2e3998f878f821eaa37acf870de93e262f6814105653e1e3e5872e9f0b053c0a181ba9f0713e401e844706d53e0627384d51eff0f6c1b94f7d8bda05042354f7b8382067425e86e50fba1e027bcc3570b0203fc21147478e8e1f2c3644f77811a02da7b4c1d318e5153e1e180028a970d747b444c58a9e13142a54f7582a205140dd4f698a6e02641dc4f63811a08ac1094103820a040c0dd446588ca17ba7a3c7070f961ee2376cf690dd90fde2b783f69b2f08646cf46619b2e08646e9465f8cbe19b4330400783aa0a2c7a34003800e000c7b14f73826a0b440b14f71896e0fda002c21900091d0e3bf87429edf08ac1204f5d9eba1bd27b6c7cb0e8d1cee1ac83728d4b1a9439d4f6b8e763da63e5879a9ecf385c7adc3591eb53d9629585291b2d1d863e586f48e2b1cf43a44005800a000c2958200859f1c5416746b18d621d823cec0070002140c1bd46a98d521e72385c6b10e151cf6354873c9ec714a41d24f618d6a1be27afc54d0e8e3d763e587a69eb713ec1b9474d820e049235ac6b50e993d663e586ec8e131c243e086f69eaf14142904f558f0e3d4e3da86d49ea304ec09f802e827304f409c802e9e9f04cc098802e9e9301940f64b4389660eac1fb46bb8e2e1f743e7434b866e0d2a35cc555080e1a5406281c5097e1e043c386bb0d721dd436a87b3092203ac1e585788b9b0a0c083826481d3028407445c78b9a13542e34a6996860b2415d82c714d12d0e7a48b43057a2a1a7a4c2bf0596298a4cfc9a308ee267a7a3c1070b1a09926d3cda71e923d1a7a6cdc31baa09b46d84f499e9237826d3cda704f609b46dc4f4b882223ca7a4c2711b513d1e6dd8da79b9a09d46d34f458cea19cc7a1c05d00c206ea79ec0471e793d0602281249e7f10d46b54cad9e7e3d040198cac9e83319c79fc0350072317a79ec3d706e5) (q (ReplayFast.packedGroup 6 0x422606180d1044e1574594508780b23c2a842c1b102cd420e2b2857ca0ff1a3c1a5507da0fe1eac59c86a10caa0c044f78b17038241a418089ef162e41cc39486e1081610044b8907d165142060d580f6a0ff2ce41808b21080e41b283ec9ef162e06fc196863120fa05bc0b98b370756128283ec301031a027483dc07d1f9941e61d583f6a0ef060431d84a0a0eb0dfc1fc867d08d941ce0df9066a0db2c5c835c1c720d1419e34b834a9f97161c2e44fb380fa03da69dc6d70e512c1e34c834a8f5727bc0e083010f5641aa52ecfb303191eae4f787ab12e2297459081c10602100c2058b2916722c5c34c834b0e521b8455f823d0142036c0c68b431a7529760e08301081241aa3d5c9ef20da0cd44f781c120ce01f40e4830120e22c5c19686990696411c16d87290e421b847db907504762c043d58b2901a23f2c5a1809d20e51eae52e855d019208a411381d9160e04d40b28117032238ac3d58c86a0eb070459c823f0802033c59480f707ee02741d590739a760632838c07d039207042528b37165a05cc58b86990696400c823872908e61b8459a818b026e41be08b8164a0cf27bc833906d83820c04835cb1720d31a647d6834aa0cf2c841fe840716523f6c59c50659ea603b2831c1710319418604780bea0bf1edc260502d82e6187c816505d897e1ede3c487b6a0b71d4436950598aba08a282bc61f091d41563de8796a09b06c40b550358f7a1e0a819cfd71eaa03b280dc7370dcd405e37d86e8a01b0f941f083ab09553fc67f88b349ff71e4c3c0405780aa015c0dd4ff38d661b9a7f8c47316593f962b183f8899f1ec42674fdb8ac615f27e7c37f08d93ca630f8f289f8f031c0764fc38d1a12f27dac1130b2e099a7d7c013003e04927d4c64509ea191a094c33f02513e8e1a1904c9ec7074480b4d5b83aa4032675c045016d1f962e890328fc70d047f947e183823ed23efc3511f8d1f760e8901a8fb734e46ad45d78d22175a3e9c3371f5d03a60de80e88fa312cc81a47cd86863fea3d5c21b0f551f2e01b8fe48c5b18b47d1437386ba0dca3e3c33d1fe10d2619b83488f830d447ed47b586a23f0a3c5c52f1f9d1dfe34c8fa88ef70f0c675472d83a63d8a1a6c3370699089e19e822683ff07340ff4203839a080a102c1cd040908060e6820087530d541d4437986a60de21bec35306f90a8e19d82a283bf072c0ef41dd83960772114c33d04510e961aa83a484a3073c128424f839e093a1a3c337068d0d1619b834486cf0d441b3436386a20d8a1b5c35106d510861ab842086f70d4c1bd46b78e5a1ada395c72d0e551c76396871c8e0b1cb4382419d8f160672370c78b0dc11c7e3c5877a8daf1e2c36b40118e3e0042368c71f0da11b1638f86c48e1f1c7c38746b38efe1aca367c77f0d9d1d8e3bf8762810f1ed404347b38f6a1eca3a9c7b50ea51c0e3da87028ed31f1c3b4476d8f8e1db23dec7d30fa11dde3e987768dfb1f4c37e47938fba1e4a3bac7dd0ee91d463ee87508e2f1f7438b47118fba1c423d8c7b10f791dc63d887708eb71f043ad474b8f821d2a366c7c10d991d663e687588dd71f2c37546a38f961a8a3afc7cb0ebd19ae3f0866a8f331f9433547978fbe19aa3cac7e30cd51e4e3ed866a899f1e5426747918f26133a3c7c791099d1bae3c784ce8dd31e6426746e78f2e133a0cec6e903391b1e373819c8d6f1bac0ce40878d8e021a008c6b700211ace35980108d5f1abc00846ab8d560042353c6a700211a8e35180108dbf070425f87830fa61b7c0b8818b0fa2188432287810fba1c5c13b82e0a0a7012439d42e186720b82171c33905c50e9e1aa83a687470d541d1442386ae108a79fc4431e7d410e0e990429c7b071c71e5027867e409a828c679201540260e890089eff0d647bf4fe1896a3f827ffc33f1ffd40461af90109f7f14447df4fd7838a3f5a827c6991f4d3f762978fdc9f7b0d747de4fc98b2e3f227c1c3511f053b6e1ae8eda9f3b0d4c7ce4f81808e3e0211cc34304710fee25b83fa841f074c107421383a6084a108c1d304213cf61ae8f3c893b12cc24e43bd86ba0ef21dbc35d076d0ed61ae83b48b9b07542e643f5896e0fd21f9c4b707e50fe625b83f885630d0415842b586820ad215bc341056d10ae1af842a85ff0cfc17f42f9867e0be217bc33f05ed07b60e881ec83d307440f441ef83a207ba10ac1d3042909860ea826084cb0754132443386be10ca216c35f0859079e0e881e688df12d4237446d896a11b2235c4b508d50abe1a082ae85670d04159426983aa09a2131c1d504c5099e0ea826687130d6c1c443b986ba0ee21ddc35d077510c61af843088cf12d42334469896a11a25a1c5631685128e25984a2893f12cc24f44a1896612827ddc35b1f7538fe16a8e3ea07b11fc81e500786be401a7f6c1d31fd93df625a8f7c9f4307547d04f8986823e22725c0491eb539066de84471b9907ae28881ea9a7705cc59b4d359a6a34ec72584431c81413608481031fc23f02825c03d06d11b6e3bf86db02391c4e3e38712a09301740dd4f479e8e0932823c471200541160aa815907311efe39b87be9c9303f43774d379a6e3922821c22d0122084a820c6ff0f7d3eee03285110711035e06b80d3005d0da61a883688047137c0118f0a9c7f0d042f18135056538f634c84bc9ad3) (ReplayFast.packedGroup 6 0x3f42c18277023a3f4c127516f93de147a8b6c5fb03e614828b5c10d1ff142060cf9080a1f313c487c516980a607728b3c4e1042945961f48996a2c71a7c30891618cfa15f28afc62f093945762fa851ca2b7084c8acc4db1e15455e29b83baa2ab0f442bb854881630f4407380b0a2a7020c1e580aca2a3057c0a681baa28f020c2949146a29f140c028837aa253140c894514d854a07b28a5c505206945262818520a28f0f2c1d2512d854a09923b2d12d0ec9451633b866f2287170432d5141812e026417e508f8bda423a89fc38900b60e627afc0830a520f2c7af83a49eab0a2c7aa513d804a02fa89dc28f0b8d43060df90c0a27304042c28422a26f003c12751358c1a171a3e4c72b0f911ba6127870f0dd144ce349834c95a30c8456851318e721b7408d46db89a613842e146c781fa00f436d4087810e1b1a5aac31516a944be39c912d8dba0472895c52b0a913e2e00b802501710dae1b58f8b0a9144a6028871483671a0c33a81b2a24f140c892c5770a3d448e03791219fee147a3cec6a506f51c561f4837a8a9f0fa42a787150f39447e281851ea23b1c541d2511b8b163fe288cc0ff0239445e2c584eaa22b1d0c373511383ee00dc888c7390d8a01c2880c2112202083a887c1010d452d3e1608b4e9c93111c724510d89c21712885c0510d7a01c255fcabf0a41442629586eaa20f14bc1d2510389e209dc881510588421ac63588740a207160c87c510189b600740f750ff803a02e285fd0bf031543f6042852f074d43ee04180ae96bf0c1c1908b5ea1f317d422285b0a1ef13ec7bf50df862a2b1a0d9c34321bd06960d981a502c543d62c585c2a1e7044c2cb8268a1e3011c39d50ef867e0d0c87250418b0603f436d82c3023a41042d84b0f860e2c3a876d0b1015d43ae04080aea1d3279c4f2830913e1439e2fa8494a1cb023410750e38a0601441be470d8b0a040421046db849a1b6c38650e188e2059286fc57d047d40462c59010a1bb01640f350db867218843c950d9885211ba2c8c5950b21435e3108646a1ab1b6408e50d3826e0592749c1c5018e3a4c26050d1809e00dc03883659f8a0d92867c1810c76127a59bc68d166d433606580cd005d34ee69d834c85c305c431082e0a17b17ac15b4f07873a0ff478350bb838a100c85e42a38bb604bc15150a1865207ec8504fa5811a074c7d250a9838205cc52eca5d0979429e12a9092a11f0504237508d8ba217fa086c111021a06ea844d093026a0a1c0b3499d88120ff44ce4bab9746100c4d14b358426159c59a49afa11226bc2018baaa113102c200899ca0e315bc06d83f88f7f13e41b387bf0b5941b67dc8226960f071c5834f558b1a172236ac1730da903ae7aa80eaa0b700fc05b5035809e077a7f8c53504293fbe30f86469d270fb4673c7530f0d09860838260967705042364b39826e11b259bc4bd206a1912596c3b302fe128258bc3ab162d2c8682d80ec962f19b43388b0d894206ac7b84b01826e3f3a55fc6a90f1d27be354873092e33acc6a584471d251eae81a84bc892b125458b89ef0f56429c6ed4495962e27bc853897116422c0404e8b170d322afc59c849513de06fc3d590c119ce05bc0b88fef16192ca618e90c0960325c45968b2092e32c5c4f790a7092a25c483889ee957f41b455f840716412afe58b8697092a27bc0df906d094a2cdc200817316522afc04e90a721812afe83d8970892b27bc58b81bf0f562cec190868f20fe1ca4370849516422c0459c8abf013a4304854816f02e62c3459b863b05fa339e046897120da0ff4594823b01de158c1098b358a6e3dc255fc9ef162e0c8455f4b2d92e241b41fe907b16512afe3d58abf0a86339a580c4951642101c836449593de2c5c0df8b3b20fe1c847db87290dc21c7c1908971200611c47f88b39165a12ac03e8473166a072409b8f4902ca045c0c8809d12e21eac11d8b01157e03dc16c81ab21123df40fc81fb092a42ea7f8d06d08022ca4068908d1fe20fd24b8d08f12e241b42058b390d3a4332847cb3b12e227bc58b81bf20fe1ca438f878920da102c20184091c7a423c59c4ce7814e339a866d06d08063f6c59450cb8dca0e5a836c9ef157e41b418e8b16a193134c27085c8a18f1a7432e50c581d63d4c3c390a2a1871ddc3c1448b8822122a860c34b031a42fe3708728a17b031c07550bb85fa2c32171c171062a0b8a85cc58b200142de27d85c8a16b0dd41f750ad8aaa03143c087871f6e3d4c3d98fd9215a03aa35cc1770c521ae2859c66f0cee1972858c6d10f5d16462c88684a15f157411350ad843615e2855c63905f942a60b88307031941fe190907ea14f0c7455f455b862a156a852c67d0471428e34684be9db31e1c3d98f530f023edc06285551db21f1c0fa80eca0d30c8483450a182e20b8e31082e2a13f1a3c84ec34b0c8e1ef4391505fa0be15e284dc6a90f5142660d88162a12f18a41ce8490a12b04e415a5069837e41a22ecc63b0945156e310817106721a340e087810f061c5c7d887bd05c60b840c5818d0c8e19147d480810a56160c07e80a30a921e9c3b087070dd6080412685d90ab61e4a834c40b20d1424e09a82b2a123011405c507d8dc61f623d5d07d066a1a743d5508f96422ca42b1908d07e63fc61bf8ff0a11b0e6c1d58f29166d422e0d181b102c9))) (q (q (ReplayFast.packedGroup 6 0x47c4c586810ce612dc4d08051177a403c01a88ad09de15f460591270aee1e8c5d086c3080601ba456cbbd134213ec1c8811f189a403c4c581b9034e2f1407b8bc707d222b41da8c5a915b22b45ea4bc7896e265c0738bce978b3dfc62d4bbd982e0f244d0811f181613bc4c591270f361a948a783e9179e35bc60349a189f60e444d083c9177a3dfc5e549a18722262c8078bc7179a46342bb8bc70372069c25b8ba107d2100c5e289a11ade03da5f4ca9708022a82456c0e71299047e006811f178626bc4564bc397d22f82456c00d201e22b460190f7182122b60d381b9180630045e78391030e2f0407b91971815047e0fb8bf1180500364d788ad2376003459884f3201e00f407f83690e721b746008bcf04f2047a598c3c9179d26be2599195182122b65fe860d115a0a3c37b8c10915b2ff40ac8be1007a13cc80783690e721b748dd860d001a2fdc45680ff007a2f3c6008457023f061c08f400d801a46ea20bcbe123023032006c00d182d021e34890a8801b00340ac8be10c1a02740438416915b0a148d9445797f609cc6004087931626ac01e84f3201e0da439786a500a20df422b914f0e721b1436e875f01fe2fdc1a986ef023601b413581bd018e2eec8d98bfb039e161489c86a30dd630dc1cf8173010d105e0b08bc0801b13cc3408673096e00345fe81f7178203cc24181570afa302c5f089af201e03fc16586ee88272e8420189a0801b262c279800d08262f8401e83690e621aa48938c0a88270d841ba8fbc801b262c8078be108260034135804517fa30445c88c01024a09b40838bfa882700dc0ab8bc0801b13cc1a989ab09663ecc8de86a508261bac00681cf06fa2fec208828b1159104e4d584b50966104c20b858506fa2cc4028828b02ae2f0a8dec4b30e5e0d9c60883bf09513ece29385291f66301a8dcc571048d3d1e07e85831e8e440a807d00f2372300c2238c18a37346e48ddd17f181946e6807843d1805403e80784d509f6401c60c843f1819403e8dc8391201e303c606844522fe30628dcc98b0372069c25b8c111efe0ed48c680f717822f3c6038c17236a302a8dbc65b095546d607383e90aee266a4c5c4b5096e262a8d9c2a505b1438608b81a7036a43828d8c4b700fa2eaa8d7c0ff087204728c9c73322133e1c2a2509b9eb21af24d5c4b5096e26aa7f5c08d04253f4636287449f7b055c1ca4fb3896612dc04783bc9adf12cc25b83d71f791ab63568366986f0734277910897e704042c286e88a9b100c57843c9982e0f246098c1123362fe41da8c0307a600ec27783670a56086c1e9854c93df27bc7f54bf187222f025f7c3e923491536259854c97db0e34602454d8e663e1c8c9854c83bb141402781f503b92ea6279836687930f2460b4b91896646521e4cc070792302a20dc5d30f250f261e5852917220f248c0809d18261a040dc8673034e12dc2bb857d08362ea41f08b8908063ecc4c84ba9982615dc27784b5096612dc6028fbb071a12ac5fb8bc10c7a14140fa85452136147a20dc5770a520d5427784b5096612dc28183e9228e2e944848ba90d6a1b9c20d8c0c97d305645fe4be782aa2ff25dfc28d066926ae282850313172fdc7dd8c04883f071c34c834d1f5638f21e4cc1317d2107c4c58be509e600ec1e483670e5e3db45f583e9228e2fca4c5c355182646bc3408673096a12cc25b8beb078a0fa44c58bf30afa13bc2948577228e24245d48ba50e923db435a836d0d521e9c3738ba10a3a15142bf841b0b3e17c431e90070b8635ba4c5cbeb096a12dc5c2898b177e0e445f784731705262e04e81b9034e12dc03480e701ee262a20fcbe918262f9c4d58bf117ca107c5f94be38716059220fc4b7096a3eec5f1838d177e013c0fa80331fa22fb40e5808306aa46bc2778529083e1e6c8928bea883f1a8c20f86ea97e32fa460984f300760f241b38bf3186e18f45f84c378e663e1c1e484f30a5215142bb8bea97e32e441b0809d09660f8425649ab97ce2fc45f2838d177e02746098681037219cc0d384b317d603dc5f9857d01ce15dc4d54bf19826020c279803b07920d9c3978f6d186e0e9a5c8cb9117e146be25a84b70a0a140c5f18fbb17cd30de2948bf297932f241c68c36a30b3eec1ca4b9ba30230b25cbc4b5096646125c8cc43235e46046288c130d0219cc25a84b318b60f2c625857d0aee2e6c5cb8411172146be04e83e2a35b120c2e351ab8b1a041c1458266a35312cc25451a787b23ef28d2c0530a0e0dea7e8c4b5096610b4803801f09ba3f428d1c74b228d016e02d8fd0a3431cbc1b1519f89660f6c254519d89c210ca8cdc4b3096e466604c853707790ed61ea83b4a32f039c49e51958cae12aa8c9c63d0955464600e80b6876b12cc25b83b7076a0054269873aa31f1ec42d6518b896a12cc7e4518785ca0cb2857c65d051e1962836c0c9215d269e25a84b7230e2e948c58403134d3e9e34c8fa701921574836518d8d0219cc2be518b8372069c7d951898d2a102c7eb87b78f6e15ea8c3c1b9096a069c25b840108163ecc4cc5185821210ca8c1c7b10f41460625a84b322f945fe2c59006a2fb04242164fc986be3f22324c68d0c9145ee03e8246a2f318ec0c082fca13b1a3c30f909c86d714a427b836aa2ef168c2eb9175a04217fa8b9c32b1ffd45c634f86189fa7) (ReplayFast.packedGroup 6 0xc8449b47c98f924232791ce7d0bea39fa73cce791e4e17dc791526f838e13024c2d28d13094126341868124de41240f74b0188fe2c02946c40712fd4a2e0898430a51312ac1ee528784b60a525b4c40b08122da2942c68d07dd4a0e2d285a913494a061c18066a1ff004c87f527f85de0a5a8fbc6830d0219f415b81bb23ee486634186810216486293ec50907112d5e2c68264941703441fa49ed93da2c545ab830d141549ee0668066a4df01849374b7f96fe282c18a8b56a477490c91d4b0b86060c6418d8a0293db49ec4f68307161549ee18c830313fd49be34186790d0219c493745318a620ee293cc6830d02252e045808903751eae3d5927912953e3602380b684231a0c340821124663e3293cc3fd129149de2998212a4eb0e541cc847f071149ce04a81baa4e311fc59c526fa00a07ba92ecf4f24ba00ba936c477244947e60e091f8a4d7004c00e80bea4d317dc79b5267824e0ada8f3d1e71dd949961af90cf1251498e0e291f8842314cc10852618cf219c432d46d586321b5289fd13f0725497e0b181210246433292ec12102c5095e1688256a4b7071420184c0869306fc19083490f92492a92cc32d0cb92ad692c89cd060e2ad2928c6830cf21a0433e90251ec6074c0ea9250a4b30c6418189d0827b0acc158813d1e15495e0be8212a4ab19e433e825f24a3494415b52539f660f825f9c1cf17e549460d482fea49f07440ea82b0a49b14cc7f550dba1b6188418a87cf0c89159e2b58566a4971a242d185fea493006c01480bea48f0c9c4e947c383020cc2388c7110f854916146865aa4870d7c1ad8466a48307541af859709d545d62d4917490ff21f443f84eaa47f04d416a8ff484af095c849523d84fe389a91dcf5108d948e62c585c8a46f168c3225235838224e2911c46d2446119a919c091042541f67fc84a2973b2e742d48b22a0ab191483e818a8b5716ac24a4fefa0aa3fba4b3c3fd12cd2c0e2018409160548c634884c0a45f188459b522d84a63e228dfc141056d1eae20491be8c931eac324522b825e116a914ce171a4e09dc6d84fd180a2438c7e8806ea44f09a414c51698e8645a2912c32123d5488e09d8430a443094c8b9521f83520ada353c6bf0d4d418e0e0831120c53eb634c8fad239948761918a0a9fef01447fb911ea4370bbc0dd5219821e06ea90bc18102f210c28b4c50722d1485608791f6a137426c0ee5213837e0c841a452118eee1c8a0c9c3fd152106461728298831f063c0c98190a28719e43389142a41f046481846df8d1a1b7a906c2e506611c4638882a28d8f160c363520b929e10044a54b7b9416021c5bd520980c207b2903c3db017d481604580b6a4073ed415b5201894a19628ffc18105fd47f60328f0a9f8b3f1403a51f380c247ca376c6ed0a3d266e4cd83fd132147ee3e48600a3f3174c67351f785ce099a8fac11902e640c28c8c01323210afe15f8ac505762b7a3a1c6f30e863e728f9c2a903d947c604580bea3df0bac10a42bf857e0b2456151ed820e09928f5ce3d1f5647327fbcff700dd47a60b88f7aa3cf18a47fd51e5804a02da8f1c10d0865478601b91e0a037406c7c151e180de3f143da5021a04213028efc3d91db547762008ad4a3b71cdc8e251d9806e013c0ee909b00dd475e01f80baa2df45bc1b351d595120ca44dd51d3949226cc1908a38a3a3007410947e182321f825f9c35717e545ae8bf916aa08309f482051978bca465a3e3c1c30f8d4496277912499cf1a2467340b1806602c28aac4ef22a90dae1e3836a9d27100c749508985a242223f2c4770fc91b7e18786dea37b11048de40eb838a03aa8e7c0f320b5412e279904a9e8f09dc7a3512789de449a84bc177212d080610d8200a29707d48a550d98bca4362170c31505c141fe0df907ea147070485147cd8c721f323e5c3510f951e2e0e6878aa39b1a641a351cb81a23f92721c5030a0a390a8e4d1c92396236c1838830a3970c24190881ca39323244758315103d471e0e88d8d1a2e111c6be51c589e61ed28e1c04723830f5c83051bf88062a2a100c0810a5608028dec4f906d146ee24983baa32f13a42738f51005e0e1c23651778206049259dc5ed16753ee62c682850b91339e23c917687df12fc67383ee9f6714c41de4db380be06ea6b7cd2b04e636ca3e3c3451f721f1a5e3c477178d316e5058401140d159e2b384ea81d7031420580eb1fad2ca60e0869916511f4e34c87d298af031c202855307dd31462c685c29897023410a4c438d361842514c63104a60cac17d81a9055d268621c8445088626846194a1f943e10045144bcd82e62f3225dc473205e430c25d4bf18382062a5e6c1c103192f1e348908c977b1e34395904e934f160c12648ad84ee2fea006c98b001a22b45de89a717b60f248078c570d0219cc25b83b5188231642be8bc71891269e5de88ad22fe262c3408673096e269c5ec8c5107920ed48078c3f18a615f46238bc787d215dc5d049a793162ef42298bc7022e0f248c689a717ad2f1e4c58453096a12dc5f0900f173e46345d6840118152ef6456917f177a262c87b8bc6979713ec8784bc79ade1a0433984b5096e15f46258c511886316c5e2c57707d2114c5d24bbd915a43dc0068c56953f11dc54f49a1a2fe30b2456c00d13160dd41c9411f8b1a1712006c00d1806)) (q (ReplayFast.packedGroup 6 0x1ca966c50d0d094b2e0e88238a14b429415b52c983860d2a963c13502c54b162c5842aa11b16a484652c1843237728fdd1fb06994a7e33c92798cda15f2901c14116763df486c9202801b0034609441986ae0e943a786b500221064373525f861226e2503ca0716a60c545b951fd93762a2418a8a6c945b0c2451651bd806e46f212bc5e704ad436628891fc969304ec86c46e9839e1ba259ec56f0ac608fa532ca6516922cf45b54b4985820b345a44b3d858a2cf21b5c03d06d533de71181f31b09335e1e883c319ad33ce67b877b8ef633ca922c6910979489e67e8ddea3d300fc8304e8b9d163852830c3d920c13b46571840115cd33f691391e895932b4c56489d499e733cc1e283cf1da133ce67983c119f9489e10e8219196d47a69528cbca3b305240dd446180fa1182694c37f167533b602c8e7499d333a4522484d887e33b23d7c7af258234ca3d7c43b088e34a20c9c193080e4762230c7af08c24a4c4268ff498df489c7124a81a4f2372a426c46125261ebc42681c902c9213633c8671052249123d7cc6f0aca158c2b084610392120c07b929f019a39d493a83590f5e213492f47af98de11840e480f7019a159473a855f2086030c94f847f090611c415c82d1258a107c5408d411ce62b7c5638ac30f5e2b62540ca63150e29b454087af86761a448f446d18da21ebc26252c5a58a3504739841f13a54b1620f89ba94cf0b0c53352c3830e34ba8f4c12f23d13a067408c86a0bb142c0f450178a5e405c3c545798d2a41742bc52b584a6409a4e3c9c7150949e66c7821b19753a2e661821b1b3139ce9039279255938e651c8a47058628d2532ca9314f60b0c5324c99993238e47398ca11d154a9610d821d1b2149e610d8f80a40f481c62f52279b3a086c663419383262a62903c21b18e533a62008a3c8ef71dec1e883cd19d147662008a8a99f30f441e18cf8a25344a47044d419a82322a8a1d2931fe944f60e381c11375441e0429106a1e310e479950af888a10dc6b54acd95ae27641838acc98df1184637823e9fe7014c7f94f81999607d465a4e819c5207d46c34e1f9c3634b421f8e2c95eb2bd42008aea98df033c7cd4a759e9e40a2230c4610cf219c407780f514ea0d646378e1f0b7a43dc7b1865d215e0cac426cd891099387e02385630d0619e434086710cb6196419583db23e249ac89e81bb1c3e4a8c09a927d072e49e47c092269c3f19c433c865907b649ac2b18137029a49f41cb4d459c0e07d46c04d419b1607d47174c6f808e0d642b286790ce2074473a8f63003a481c32c4a758ac615841ca835b18de29d47b14c6f8cf20e542b085630ce2196c32c832b18dd34f669e8d450876350269cc2cd19570b14561446381fe10f437744618cf219c4230846316c7196c87b865c88c711841ac8463065632ac2dc85bd05120a3c5b18d89109a3a02655c46108c619e43388f7f0cb1118623083988fb71f6c69c8e1f086a389a230c4630cf219c42388cab08c20d641ed865d0cb242bc19582890b722d8c6c492b51d0136266c48c8918e207cc63b4d89a1e207dc0f88d8896c719f40e8850b1fd204f40f4446188c2450c32b823f072a14241ad856f14ea2d8a8a1c46124c208fc1ca8509065615bc06780f518dd118623186790ce2197432c90af052616e41ca80f5047e404c23050f19af207d46e44cab88c643c4655446186b61a0c340856f019e3fa40dd802108c249f2810c4f709e638ba740cfe9047d39d62858f0a9cdb38541e38e00995749ac1ca850924ea15bc11f4a75804249d2231c5c109a61a0c33c86810ce2196407780f5047e15bc8ef92a506da011c93591f1037629d41cb84a924fa118c2514a758d061a048a1804706da47c40dd832b0b82135493c8a75029a4082637cc6f24e932860fa91d8993f327c223843d1d01327e73a843f1cd931be3418681003a007c031926b037612940c14c69993e31a4635843b18dd327e64f8447087a32aa64fcca1087e327a960c43d1c3d44f600b913ca57f37bc6be81f518f54af663c8ddd03ea35ea95dcd3703ea40de71890371a5d37a66f48d21087e37ca95bc18122e529d693c82d1026a40a24e3ca75060e271a7b1c5c1256d008e34186790d0219f40118f62a57319e4338865b22864ade2dc90249cef0c1c73b484d909a215c23c92b5908a204c6ab88408c2b0b5c30a52b3a00628e2958cc8103e2360a649ce7d1c6a07d464952afa556320293cc159028e49e2956cda103ea35d2955ce1303ea360a954cf4f02d53f163da80371f894a2e2cb928aa54f0b0c3e94b638cf219c432d914316c54a962e084fca043408414c50af8cf219c485752a388fe3d2292fc1c901ee4a4c92f529f8cf203dc84080cb24ee4a7a950c479142539de0b890c099c333841e28e76a53f0cac17e45418d2a1502564c307063a2b225a8c31116a14a76086842ca0bf006401380be8a83101c2a0905ea53735ac21d8d58a5331a5c1a652978d2a417a94ac1c70d3213047d58b06a4af409c92b8ffea52706840d880f6a4f3058c93c8123017d408690c826896c716e47f44a0196c60c241908a0096c728bc1838b62978f1a4423b9021178d4a4649b8988a51f06a40d8809b1e9d4a362d18479166d25e602981de926f24dc49c831512f1407680e84ea9e4f16e414d430f861a0c3c50749378612) (ReplayFast.packedGroup 6 0x423c45f4d599e7e356421c8ee0a6b70c8479d53598bb212aa384c5850e114d5e0d48166a5bf3f9c22981010b0a4b7c21053558aa20fca9a9cfb10e462c1a9a8c3fb11254d3e2389346a17f42fc964534d8d1e0d1a9a5c61f0d1e19129a4c0a1218141060d786849fbb0a4c19a4ed98bc60ac2587c03920811c2608082dd049e1c247ee4b0b961e2c2a094c12908163b629a3c35906b60e4a52ec68d14b90f1e29483c70a9136160fa8d84911b15542a9888d07f623ba7cbcf9706d125e62838978a68b231c84789228dbf129436f52f386b60d7450550c386ba0d7c97944a7890a129a816c1c10d1a11cc81690c3097949261ac835d249233ca46fc35b06ba4c6205dc0bb06b20d6c1ca835906ba03cc1f08cf311bd4d0e15581eca1af14fc86b47fb8ff6423c40450a38d2212e423b934110111ede3db84b892571a4434a892a8dbf0d741af915e8ab7428c36f855a81774d0c46f802906b2006c1ae80bb19e54d0e014835900360d7405b83e0a6830d6c1af933f826e11fc234533d862a435a99dc35906b60e521fdc56f06b60d7406d83faa6730d641af8ee99e623ba421d8f369b2f365c71553198ac60fca48ac253263122ee45d908f12294cde23e92e48323064414e4b0f86421de2585c77916162c3a6dcc3092519346e6dc8d3304ea346a6dcc27304fe36e22c4c58908194cd64de92251529445e1ad8385222e4c8a498d22512614cce06383eea663162c2e5521b863a2502156c2ad24352ed64c984791319288e5118b75244a2ed25bfc69b0c312d8624984aa945b0fdc91149ff96fe28b44ff832116c128b61838a2ca65f4cb46f883c11c114cb61e683c31bc94436269910c9533100c54c532ba37e044c7be502182764c8a74dc67d0ce218626a9d0211be213bc6f74d478b6a16ec275497192e23a6c6a384411aa53a6e22184451d354ca61a180d3012e06ea993c32716b52a9e23c8473154d4c961e7803b06cd3b3e1e683c31d9d4c8e2f0846a9b6b09cc6da532198a20a5298fc03d06cd10a61ad8385027610a24b3cb0312cd4c762c1824e885311ac21484eaa63700ec89bc4f30a0a45ba4a2c94705862512101c2dd226e080a97cc56324f9034606892f0890304dc2f0848108d52c161628b04a46307149185273826a4822126c58304e209328dfc5ed237d27be4f791c4a4870dfc977441d80a20d5c35286a3083a438a911d31b1f751056028850306ae00cc27781cd010214ac3c786e70e7a1acc20a90e2a3a3026429b8212a2b3163c218512f892e12a2888c6a5229d43a62498430a0e7178c9114e5788ea18026d3c30720e5244626984e10b951de68748b0b061e27e20edc7070396160c07e86eb0d46076c4d34491807a44ba1f6c24b1cad0e766d38494832f0e743148177212e12443bc81970ea60fb2471c2311e1521264718849059a2442856c04122211cb611591590e593cee347817321813cb61ce84909643070c0638b2118ad124625f90c3092122b65f088ad18313c6e0f481e709b64742107c20f012249ca69ec2cd209d327e2aa869525a2102c3db4b9d8d2a4b4420590ac963b327c69e45ab963a16ac5ce4f13879a4be277cc21d19753b5e921846b037604248664ec389ee13cc27c8f3a99df3b5c1e883cd19dd340679683c51e3533e67618cf91e0a0f2c6804ec39e4a343c1e28f129d3f3be47614e9d9d3a3a841f48e9ea597074c965531b9efa1b9298cc5e305654c5e1508a4c815f00e40c380aea62b141428f52f986c2340c1e78d128a4316f497c424d8a0a0a840f985210f363d6438381df00160932989c1cd01021a8a7f9c1cb1fe53bfe3d291248c931a343244ef99dfe10ec77c4b3783822cda7d5d2d11f564a623b5c7770ed54c461a1856d0d094c3e149828f02cd4c360e08a5ca5fb11fc7f0417f82fe4bf2970c03f25c14c2e2f0927086930b0c1a45305830217642179304a6131cec679530783024c1631d82faa6071f64980c72b06953f3e2f0847d1f9d4bae1c992eb072d4bfe26c84e90b8534ee338866f1a754bf60bd802ea5f70b5c0b452f98d36185297ac3b125e915ae1c0856b07f14bde1f983f50cfa06c423752f5894a0f72979c62f094517660c085d88c6718cc31b84eaa5e3158c7b852ef81a20fe2976c22b21b14bae021873a8eb71d6c39f47598eb21d22974c56325cf1a7c2be52e58d3e178430852e38d8601ca970c08f005d4b7e3af876ea5bb1dc43a051578112023c7b8511380de1b143ae5111821200ba80ec35906da407280bc03722220d9a03bc0771fe90e9e29483a69fe300cc0374fad809e444a2a3c64309ea151a7a1c1cd202d2e560e38fac925f0d042f18684923702648ab41ef9e8607ba2f4c5e908d90bb61768ff0915f246c48e892f0b5222ba48dc5ab1236169445545ab8b4616aa2c7c5930b1e1a1258ecb95163a16945c946bb8d12188417186bb0c8916263ad87328b0f16242c386848f93070c34987c906994b6e0de83290142063296cc63105fd41660e18305069510ae17d81150c7618d421540c98192416296bcfb10e460d1296ac5df0bba13aa621c1c31885488e16a87e29a770dfc7e781b107f11d1e8a98747228d310e69d80ec8c5718bc315867708fa310c2dd9223070a0302968c69525a14b4e1bf9070a5a3071420584c0a59f16d462140758bc211b2039c0750002)))) (q (q (ReplayFast.packedGroup 6 0x237c2a0c7fd0816236228cc0c509be0d741af85a326b2237228ac4e709ae170c06284df06b20d741af85191da6168c46e93590a29146628c84e709ae170c25585148a33139c26b85c3018a137c9a7835906b60d741af85d911ba168c7888f15087a3ef46b1451586b20d741af8ecd1e1e10ec78c44b98d2212e225ec35906ba0d7c764843b1e0512ee1ae8f0c88df174c16185fe86730d641ad822980fa0e520fec0c509be0c04907886706562182076c32910e1031606284df01da209c05d81db8c42071c6dc4177a69e0fec97988df1126201c48c92d10aaa3fea076c0c501da20ca062c0bb09be03b406281c1269e1a4425e878d0e560c1c8e682cd10b5031618a84df0d121884076934f08de089c06288af115619143ea87c50bfe0b2405d40c584d60704062846f11fe089c18a84df0d1205dc0ed8893017607f42a985570ab24c04237891901761fac18a84df0d1218840bb83bf02e20d3c3ec86451f524cf42ce879104763e1c40393490a9107f618a86890c4205c419c879921b61b8c395871d0b42063479f9213161e0b820edc3150c4205c419c835906ba15743cc86e31ac20632062c46f044e0c5426f86890c4205c419c834f07f64bcc46f8893100e24640de80c50aaa12ec3cc90db0dc61c1438e85a1031a3cfc7ec822905c2020401c80fb03fa076c86a44bba69e3dea237c4e709ae03b42e184df062a168c16d835906be11bc80c832f0d120c5431085a30c8a1f6439584bb0572484c05d44bb862a168c34486210c8a1f3c38b82e104920a62237c4e709ae03b42e181710c42137c34483150b461aec32287cf0e2e0b843eb86e10faa1da49a7811720aa113c226818f037a04049a7846f02ae389a237c03b010207341a7835b191a37fc02886a700d90f4e97b891282ef03b40bb8621207623ea0bbc0ed09be40ec47d88f10d120c542d186450fb21cac83f80ba81db05dc07690c30dbe00a400d807d017e42020bbc4df269e05dc3f78691038a12f43c6872b07a5106e353807087a702ec69e8814844f137c1ad835f083503b626f80ed044e21dc348934f06b20d741e988f507c20274415817106224c321e9c691269e0f4c4058409038a13043c680bb0e5641621e9c35b2396241c05d83fd06970c14835422781da089c05d934f1c7a1e043ba83d3212e237c1a544159a7a213a1e9c4df269e0d6c1af88f10fca23cc84783d311690d2e26f934f11fe1f9420a422789be4d3c1ac835d044e209c9ae87831f620f8404e906310e1089e26f87e502ee4d044144177a69e355a076c4df06b60d7c0768919124e1f94490908f118202ec9a782c323d60c1443d40ed81da0efc495863d0672137c9a7834f02ee1fb445f8227120e0fec979889b101615540e2840b25a22e7464f8781252e145428c87930c4a189c7ca4227917e0ce42a982270f26189431384010aa61fb41df863d01764d3c937878d0e561e1c3d981c7069e0d2c94b857b060a145428c8f94844f4d3c3c08eed1055065e208922a82ef24ac26f934f02ee065c97982270aa623fc3f280bb082b22e41e9c2c3083d089e4958177032e137c1ad835f044e10041e98415083717442e988ba882b18a419c934f0f261e0493780ba87a724ac0bb8197044e1004314833909be4d3c3f284b90f021e4c2e983d30a3620fa1e9d34f0f6d089e979833909be4d3c47f87e51172174c8f38824832f18a419c84df06b60d741af88070fca20243fd85d3032e1e4c3c090a308024bdc40141978aa6155440183fb0ff105de0bb86290672137c9a781c508164b443c081970ba212ec1134197832e137a113c7930aa615549a888fe832f4d3c9688781032e089c2e987930aa6155448183fb112d089e9a792d10f0207141e98793231217cc7d580ba832f4d3c968878d0f0207141ad835f032e0f4c3c985cf08de049c35b80c5018e089a1e9c5530aaa089e45c83fb1109065e9a781c501760b0c7d540ed92560ce426f835b06be150407688f111f2223447a88010fca18a47eb841b11e503b626f835b06ba0d7c0cb88ef01da246449387e525ee2482076c19711de0fec49580ed0c520fec495833909be4d3c1ad835d080e12e43c4822726aa1e52113c5d10ba6221435c87fa81db0ce426f934f06b20d6c1ae835f122e226c45f880b080e12e40628c9f0aaa071407587810f0e15e47db87931ea60f2c1e982270c4a03b475f84151d95065e05d892b269e24340cb892710160ff425c81c71d261e1c2bc8f5310fd355e6ab80ba917f0d6c1af85d10ba622fa2a0c92b0672137c1ad835f0176150447888f9111a23d43f281c70c5223cc2eb841ba11e1e0420d88b48a8302ec97988ef12564d3c4868197124e071c2a08876832f0ff40cb490d8cce154c49381c707fa05dc79648ef89be23fc486890711de1f9420388b9254e02ea43fc3cb217520be7b5914889c713bc7ca44df905e02ec27384d709c6137c9af831d10fd4d7e9a790029ac302741f04d5d86b60d741af8d611aca0fa46ae4bbd977a49ba9aec6911dd9021e3488eed0f063ec40e08173010e09e40c4491f86b60d7c2e8891e973b07145ce53459a7a02ea924c2cd244940ee1df92489e7f0c5481d48b986b60d7c45c908f12051fee1ad835f0ff505d60ba9056923f174c9a2488586b60d7c442908f112d20fe1ad835f10a2423c41f48bf923e) (q (ReplayFast.packedGroup 6 0x227c9728894805700ac34e844b0892009c32b83e3112211e4239889f112a16f42be81371f9e0cb40958fb2805722842248819066204ac42e888906ee22640b9844d09d200ac0e98891086241fc20a909d0e521c8c10d86e10f7a366c0c5843f2695112e1bb888926a6206404e837708962172226c1c71111112e5e688990256418c443444986ee074c42e92270032009c05b809d1032105445081d509ca495c44380f318f222240df81d11af620ec0f883450e521b84831441586ee22243478f3b113204ac73b888686ef21744448305063e0c5c44388a106ee220a1fdc09d1ced0f7e203906a873f1a2c86b412b830204aa1bbc1d503a60cac813435f87562c321aed07b111d0d6e3498c4286b3097417f434f80361a7c6aa433b845608fa19cc6030c121a1219bc08f2121089e263919283fb11e454f41998816101c4ac41978bbe144a0cac03d01fe44c41b441898636286a0bbc5071fe504be22084371dc104b618a8b18825707540e9863b05fd03b669d8fda81d703ac18d8319144d03ae597832113d503164e08a7f244a2a9205dcdbf1b820fa46e140b9a57631a2057c69f0c21027e34c8bbc810f176c0cb401b8036120c9a3402da40e322a014c4110899006e19c84df003600a49a786910bae3bb40e287ee8053137c9a7935d104d006e26f878d0e56006c20a80ba803700b400d8411005100b601684de80371e3439580c509be006c05d8d3d1085006e26f801b005b1e343959341017634f4428401b803600a607580290dbe137c3c6872b268a214a00dc09f010e1e149a7876d09be174422d81990f021dd424680b9088e169c348812d025e065409384590f063ec43e2835906b600b400d8e571f7a02ba00dc4df0bee006a016d34f06be386200dc35f0036055c6b6401b857240ec26f802d00360d7c076812501760b340959017194504ae26f80bb059a0fa43f980eb06b60d74205884911be0fd446081ab244103b61ad835d06be35946ae8c6b02c61f7c0d180e707ea062441240b989be4d3c3b4835906be3b7c22581171dc602be2cd835906b60d7c2fb839502c22c72043c7810eea4d3c3c2876d09be174422d8199091e188c246852d08b21f141ac835f100e209c0438ed50816100c48c88df11fd021e3f584df0d221744075863d20764d3c1a784f906c61cbc39a8f6d0dd61ec428183770b6618041d28083010d027e3c08775269e1e143b684df0ba2116c0cc848f0c461234296869108b21f1481d834f0bfa140c04f87eb104e02bc2798514815f03ac31e903b069e0d641af8ee71dc2195c7488ee501760c74271409fa69e137c2e887850f8a1a443b684590bfa140c3c0877508b606642478623091a14b43c6872b0ed240ec1a7844d089200f427983670e5e1bac05d8d3d0fcd00a6075903b018a137c9a78029069e0d6400d835d06be232c47887e90bb24d0447980ed0ba205dc40081c50bae1e143b6876908b6208425480b9033204ac0968ee11a0e00ec050809f0d561a8c0fe86cd0e5e3a9c1b380af09f211320bbd03b00fa037c26f934111e61744076869106be0d7406288cb0bb24d3c1ac835b104212a49ae8efb1dc232a43c280510fbe1f1427c84f30bf903b681d88f11e96089a075c35b06be03b40bb80eb09ce135c2e18359268e3b747908395087a055c6b340eb89be1a44075817701da03149a7835906b60d741af85a30b52169c2cf88af11ba247c2ec892909721e143c4876d097a0e7c19b88c706760f7c21d84871d820fac3ca43df86be0d7406288dd0bb203b42558f1e866f0d7c1ae88dd0bb224a49a7834f06b6423c129892308223bcc22d8e5f06ee04ac3744227a07603141ae835f1196176447a40eb81da139c26b85c3018a0d741af80eb1e56089c9ac88ce844f0d6c1ae835f07ea0fcc0d58679094612aa075c17701da137c9a7835b06ba168c2d384bd12260fec97988df07e6228c408892d0aa22e7407581c51ebe15e20bbc0c509be0d741af822711a624742ec8689122e187c19b83df02ee23fa1efc35d01da0d641ef8ec907be03b49a784df123a0d7c1ae80c511a6176448b84b90f02187c3448227066e1e4c2ac85570fd640ec1a7851901da139c26b85c309750f7e9a784df01da24741af835d018a234c2ec891709721a243c0861f044e0cdc3c985590aae139c26b85c306b60fac1ef8ef709be40ec3f5834f0a3316842ce85158dd646821efc35906b63b021e9c5a10b3a406a19bc337017503b681d80c509be4d3c1ac835d06be0f4c47888d3123a17643448917104e12ac1ef809d01da42a21e9c3d30a8210f42ae85190a2a139c26b85c3018a4d3c1ac835b06ba0d7c25585d90aaa233c1f48e9f1f7a357a2a0c55d0a32145427384d70b8603141ad835d06be3bf41f484ab0bb2233c46f8a0b0a81157626f85a306be0d7406288dd0bb212ac28cc3d30a2a139c26b85c32076137c014835906b60d741af851907d215742d1843b088e23ec4898d6b07be282c675455d89ce135c2e1835906be407c9a7933902ae4cea28cc35b06be146421d8efa8a330d6c78043d38a2a139c26b85c309be0d641ad835d06be14642ae857b0b4649947708ec508220fa41e989228af70d64778455d89ce135c2e180c509be0d6446e85a31de1146627384d70b8603141ac835b06ba0d7c28c8ec7095617644678555a5e6) (ReplayFast.packedGroup 6 0x63c0e881d309ce076426c44e785a20b5c15c8171060200ac0fd88c311661a4c1a387211f6e41b483d88b683e300ac0f881d909ce07442a080f31b1107c60ea81d1204615040c781d303f635d403e81f083f705c4180802b03f622c42aa812b103622f428588b289cf07440e984d8831f00ac110823d03aa07440c7902302e20c0401581d309ce01f42ac81fb0aae22c4459833525b2411c6824557805607440ec82bd1af1139e0ea81d1031e408c45284e7114d136665a85571b1506be27b87de831f006c0e981d502e200ac110823d047e0cb419a92d9035e06ac0d4869d067e072427484d90032063c079857d24a20b64241917702c9063e0b8802b044208f419a832d03a607540c792d88ab307440e981f11ae9155e10d8d748aab05c4458832b118914fe07e85830dd107c60e98d8f03e23da228ad2ad18e5144e23084ba8a1706fc9ad821b2139139e01581d103b20b046bc44df8bc211f48b844599996368410d8e2e889706b48204415838229721fdc68f08290e7e2028b2086b305e41ac42d385a624521bbc69924dd01de099807686bb1774967433d86564ad206bc01b044200ac06b40238aca008a108c53304210c3e2c5916a8607111487842e186060c3a16fc50b2091089606c9280844706fc36a419d89ee15120c7c07d210105c61ae817103aa074c0c7902708b221a20b8c35d102e07040ea81d3031e409c432817105c207540e9818f204e21946d482df005607446bd8223044a0ddc431886900560cf40ea81d10d322c1c3948721033a144c3c943778a2a00aa1aec2e106ba07540e9818f204e00ac0fd881d06ee027482f839f160e23221cfcdd503aa074c0c790270e521b845e688d50c5e129432e869d162e235c20088cc86bb07540e9818f204e00ac0fd881d063a2322170c2e103aa074c0c7902706ba21a2170c1d503a6063c81382e111920d7622c844a85c30b84188844a85c3112c182881e831f0fec2aa82e10056063c1ae881c831f0fec2aa84e705c200ac0e9818f119207ec0b890a11c9a1c6c38c87170dc21c0c3e792db073e1ffc474855709bd063e1fd855509ce0b8401581d320fe1ca439086e11f6e1c5c850853f0ab2086c67e818f20be376c1ed88d11b9e110c80145598aaa377a2abc55505c2074c00c80d120c2489a29fc3fb0aaa00ac0e98e4d20da233472783fb09ce0b8401381d3003214fc67e88d7016e418406844dfa0da23821fdc55509ce0b840e9812b09be155c1fd88bd103606fc79d92a521390fee0ea81d305ee156404e802b0aae139c347816f0aaa074486083fb10251566170855709ce1a3c0ea81d305f218742aa8cfd213e191c0df87d910261cac160934c8aaf137c459855503a235ec01581d91089155627382e1063e0ca440f44e785c223ac273831d1061139e170802b10b2139c0ec88c509be0d7446d43ed86060aec1f645418056088411e42e185c2205a296c135056d144e2e7926685c3144c8e4888103aa21a4432868f20fe18840b887290e421c8c37087170f7a2fc41708645022e09dc2cd829b10bd144e4408513102d1466382877c8a27144c19088688a2700ac28984e70a2b076441b451389be218a273c1d11af513960fd8d7489c7086495644df83aa07440e982f905ee19dc90f435d83a60d72225c1d31b210fee0ec8d7a86ef074c913435d83f636421a5ccf71b89030e16881d503a2408a015c02b01860d2c1ae837708061fc21aec35d0476211c20088548697030c0158837108a0fec1a5884087f7112c180906a86ef0d7442340c389be0fec0e881d300560ddc2b282390186071427186990fa612fc958878700d24192271c02b06ee08ec0e983fb004e006443480b71d15137e1fd802b06ee159411d84df0976203a26fc23b0ffe1fd418f906a87f700ac1bb856507f64b9c11d85650976203c11d87ff038e2034166904f0e521e2440284d788f23f0a1fdc1d103a600ac1bb8565047206c41ae83fa897b4b6419643fb88060fea25dc69d0af90fee47081d503a20fec8df82af056e240415c85e3121e11dc3e482d1115216a447e43fb91c2071445b877f0e521e24973890f0bae23f21bbc3fb06ee00ac1ae84bb11da100447b44bb80560d7420383fd12150dde01584e506ba009c1fd83b909b2074400c8247255e03cc98483768973031c621448d8a36384a243cdb11b8609bc69343fb87f6091a22dc40320d50fee01584870256123422d84b911d21a6446b887903a60cc441683fb244d12e6015845b02560d7425c8331097621b4434840120d512ee0e881d319fa03cc95e44b98972116c6ef44b982560cc2246c487094a00ac06792cb08c204ac33c867124b1121e0e88487013a03cc740802b08b6033c96584ab08c2123425c882d124a05cc5948878897300ac1ae8b0720d61ca420086e110462f34482448d80560d7447088e9103e239c47288a7080205cc34a87e0890f00ac067917b1f35116e180844b08b221a440f83111191116622c8817060e219222cc305063a2072226c1c32531112e0ea81d305ee0be40d58679259511267c08c5e882b0c24964437783a63a2c435435d81b615bc96542438ed640ba015c44b048600ac82f802b111610241fe835d0fed090e42e81d31d1500ae40c885d111240fc015844b113a21740e98e8b048610041ae402b88e200ac448847908e6))) (q (q (ReplayFast.packedGroup 6 0x1fb45f080ff183210fc3f3879906ae22b412484b3096e01c41c887bf1826300c6058bf713561e1c01e904b0396014c39786a30dd61a9403f852717de0ef4603407197822f8413087ed183210fc3f38799115a05ac13591b317ee01c40e5803500a203fc1ab8c11096612dc35e86c50d4a1d7c3518739234a108c03f83a1180e0edc60b83bf07aa1f0460140718f322f845e0803500a201c43ec8c128f3309843f68357049230643f38c0513162f841c7843f18262f043c387990e5e1f2c1c58c028f3326ac0e587b2849306d40d3879902ca045c1358249020e3d04598479982d605543cc8be08f7f05ac13591b28f3319cc130867f0c22304c60c8c0f0bea09843cc8c0d183210fc02d830116ee46c483543698aee305a124c24917f509864d7805b82d609843df8161181e09245fd83650f3230340068c1300b6300460886810ce612d425b90f717da2f3c2298c0b0afa061c50f405b982e13bc6068161181e10e44d58c030fe200f41b4805b0e6213443548fb9181617c42bb851c8fe330346028c1718061fbc27b803d1f2d1efe5e087bf1826098400681f50f2a1e640b5824917f630341b28c0f006a18347dc84fb00e2300c362843d0e721f2a3dfc26102d643841b24261983230043df858102d609fc5f087f1180613e421d8c1304c205542fa8bc1237a305c39a8643231d1fc613f8c11233e2cc23dfc7991819115e024812482d705ac5fe424982d6092413a827318322ff41b2cc1122fe12cc6098be1079200346068159179e303c87b8c03095210d40aa83bf17821f64868424984920d943df84568fd310e435847bf86ca045c1248c110966465445647b38dd61fac60b436598020d945f0470d81ce45921b2c16b17fa30445c88c130f0e26ac8c081cf181a30641ab858504c217d421b87f10c7a16b460b87b90fd61baa130c7b302d705ac1308c1303e60032136cc0d08a6262a130c26d0e1a041c0b582cb04d6304425984ab0952049431e83bf006201248c08c0d1832300c3f4843b0f7d05ae1358c11096609843fc826d23021c340838c0d1832262c0b58157095204945e083bf006201240288c0300e210ec1b2416b8ff209b43868107057209ac0da81a702d51c363868bfa8ff30034130c26105721fe46088b9104db306413e8be084c30ae433f81b503ae0ad4339826d0c260ae433f81b503ae0ad4136870d04d630645fd827b020e09846008f4105ca2f3c5fc8c1704360afa3fec04102491fee96e8fe682d70494020816a84db30440038b9117f609b4600427784ee3922126c5f704991fe65fe8be104f230023fbcc0d22322f82386c27118311ac622987ef0d621c323fac9ab22b91fce8ce83bc8fe32efc5f047ef88a63e723f6c4b3096a22b47e48c0c8fcf16042c187e718191fae294852b180e466c5fc47e98afe16045cb8c0c8fcf462c5fd449189223e0a3f2c2cd169d1f86510847714491f660fa8bc08faf304c0068fad23891f562018b6e8f9f12d425980f901fe10b462a47c980f200ba3dbc57f0b02160c8038c228f672f0c6074799896a12cc8c0918b258a22b23cac04f00a2262a3c8c59902551e1e2788c188f0b16042c18c2d2316307a3b5c4791dd91d1e15a82b705a2099a3a1c5bd0d363e6238fc09502b647622dfc43d087e3a6487b8ebc8b6f16fc2db812a8e3b3d5483980068e37438c0fb882e8e3309a4132828122f1189e313813b08d11c4e0c0863b22f20bec8e88fa10bb11c1605090c48e07102483546fd8c5e4802371c21b1c651b7e06188368dab07c40b246cd80c636ca35dc1810c76433c21782fa8d73120c8b846ab9bc209dc6d446a781b200ba323c31d20d518ce0e2928c8c5705cc82b9211242518a620581c52065189e2338b3b0bca0992312c3d71db6134c79e461d8002002c08e4601a22a0dea211c0ff084517f606188448bbb18bc32d45dba19e477c2ec45d78cfa19c43094525816603da291c74312f1130e29284c30a45090e28492cc810f090c043401b8036351a2e7c01b215916ce00d92e08b4f006c319417f803605fa2d0c01b0c55167e00d92d48b3b006c84a457b80364aa22bcc01b14e9159e00d8f628abb006c95c455980364a3a2abc01b24b9155600d856689d7006c86644e580363e921a2c01b1fd10a8e00d9024843f006c6ad41fb80363e7a060c01b018104e600d813883e3006c7a7418b80363d42017c01b005d04ae00d84ea81871504061818f02560b04434412b831e07c40fd80df0256030c0b88301005621a4272881708c206fc1a287250e421c4c7db82a3019221cc921886c825705c4180802b065604ac40b888110ea21a40df907f26b642740b987290e421b8438f8fb703163ca406480390e8d07ee061818f02e20c0442f82bd10d20cb440b812b037e21d41a281fb0e51030e0c781d503a2218c061821e8a17120c273ce9b25cd1396198817083e307c427240c3831e030a272c02b03b2063c0ea81d110c6087e811818f10be05c418082b905aa21a443e8693065a205c1a3812b0e5221d40fdc6e1044621ba0f8c18f00560764061c0c310c5063e0b883010056063c2a081f105720b5c146828f05a2139c04e80f309ca07640fd88c311661a4c1a387230dfa087a272c027003202fc01581d103a613940ea81d11aee345c6c68c71006a3f4c8e383db1b0d139e01581f10a82) (ReplayFast.packedGroup 6 0x1e6666684ef19951e560d581b10229097612e820d005d0afe15f8ab3156e0b0c24a4787866a483414c478582fe127a3afc5a709391c5638a90f28e6b09f470b449b89363fb238fc09701260ed224dd0cf2331112e24d844a8e133c747308e551d421c2478241a78b4e069a38ad0771f911c3622980ff0b0244143f746e79582273455b92491465026e0bf83b301351b3665f8dfd0436365235acd9f1992086c71546ab82fa1a2e0bc802e8c53050c0a786288d13068c84c4685868204d40dd4681a2f24a2a33fc1210246035a33dc1c9019e06ea339c6ab1a3d18b60c08fec8c531014848462181ae08e230ac22b23a10186030805d037518060898597225916c62788f568b2342e42c5847d0b9101d623680751f95163e94d8d728b0f036c7f24575812a06ea27ac621062a2cda272c5ed0282480c995802f09d605f40dd44cf94d2293424a82c314a1003600686cc8487003412144cb801a1c7a19cc00d067112de0069328896b00348ac42ad801a0ab2259c00d22a1083e006820e8847003476b4419801a4c4220bc00d25391016006894a87a700342c341ef801a07ba1e4c00d125d0f060069176876b00347c243a1801a16421b4c00d09c90436006810c80af003402b4365801a3e8a1b1c00d0c590d46006900484db00347ba4103801a040a111c00d0d0906ee00681ba837f2a9c55141b98d1248da0dac1bf06324b5c11141a7801a163c8f14071859a11e420f405b87ee2cd201ec3e900a2444c206400d807a0f240064053898e0e92006c053007a2f840d38157007a003420b8435181d014e5e7800d0aea101401e8c0b001a069c6098be1135646040298c0706c61cbc352805b13160fa41bc826d02ae303a02dc00d1816304c01e805306c61cc4354872f0d4a101460389ab17c2069c5f78c05071e303c8b68be68013132c26483a500120dea01ec00d007a304c0298ba90e663e1c02d919b080a00342798c0b17f22f3c60b85771f1d016e603800d007a304c0298ba90e663e1c39886a90e721b7427989ab022e0d841a881a700b606d428e80711316072c60b8c050fd615141c783d3181e30644d0917f0fed06d66058369182501c6605800d007a304c0298ba90e721b7439786a51356016c5f7900f07d218741bd4053981600341e68c16802326745c58403132500360dc8c0f0022014c21b8365037200340d386730cfe304c30885f52361014e008836500e2304425983d5034e0e3400686810ce612d425b8c3b18ba311422983e9182615f42bb8ba480230d940388c1109660f541ed81a7071a00341d08c3b18ba2f7c6228c5506a60fa404191812316451c0da8bf5184a1f3c3a78039039e304c0088053201d0e861b281b9001a069c339867f181a46046098be10c2217d422291b086cb01c460884b307aa06e40068c4f189a30f462484f50a520e841b28c46837306e403843a1801a01c462781a7071a30d42298437182611c40068c4f0ce612d433f85f50c222eba1b2c1a7071a30d41a9805b2302462c1c88beb0f6e308462481cf182626ac26790f883730e440d34071834e06e4617838f184e30ac1b28c2900e200346198785186213d41e1852907d21a0433984b7182615f44d5857712121b9c30086b500120e921b2cc2b034e06e4617838f00e2003461987852336101460d8c3117a2086c2958c13135630dc3d39154837300341d0847118661e140d3806900b619cc25a867f096e304c30884f10bea16c45d187bb00fa1aa44cf87f5018e18a20dac471034e016c33984b50cfe12dc5928b9f08ee18548d8400d980630448bf81a7096e0e441c6804321ee13ec8d48373077e304c006918d1356072c0da83c900720d940dc8c3918b2310462480530a5213bc2bb808307d210645d04365834e01a45e48c3f188e314c5f783e923461cfa0dcc1a7071a30140d38c1122fe0e441c690f7008613ec1b98c13231a06d41e48039001a016c3f787450dba46ba0dac4b5096e2f6c5ee8bd517ae2f645e28bd2834f304c0dc82b9036a069c0b18bc1037207dc4d58c11022e0f245e7919f0966300c1df89ef0fae17dc60c41b998221a040dc8673034e12dc1b283c117822f3c2118c0307160ed46098c05180e305c60580f70afa46d2211c36517fa108c609457589ee305a211c15917c20d8421144f9a3d62ada1e0c3c1181512ce8d48c108847016c60184f308c630348bf918b183209845fd43c18782301c202cc11096612dc8d343c19822467c60989ab1782300c01b8423078213cc1b3872f0e621a9435484f9080a0fa428f87d9131513e65e089ab229e262c3ec9125182d108e27989ab078247143ca872f23c21a943ec871513150d961b28c0e849f1614127436597fa0d942118c110cf606d433981a7096605941468291236d108e02d849508f2016c25a842188ee2caa1d0c9a1074230cc5fa8435230231521d0c9a1088210dc5cd8be486cb06d433981a70cfe1844837836484ef11dc24a426189f209da124c40314f905ae1668a0080ff13742e4407186a20d4c613405b82d609240ac824904c2016c18087ed0f3230645f0807118261e1c2f8843f182206e40d384b700fe300c8cf8391076a2f3c5e08c0b01ee1c34603407f935603fc21f8bbb0fce412c39787350e621d7c3d886a9084610842d6851d08aa302c345861f0aea15dc7f7407184c2)) (q (ReplayFast.packedGroup 6 0x2340e982ad1b120e5402380cd02ee36fc8728feb09b60ab46c491d101be155c6e18dc111b637222abcc7f19020f0c2c442ad83d20ab409e4177899e155c0f8927a819b074c09e82ad0b3900f634e866d047615c403e9081007a03340bb8ccd11ae21f46ef475b89e2209471941779bfa474406f8e2f199a38546458e090a0601441e283e90eb60dea066c03d00fa420411d866d0d3a1a7c2b880cd10fa33f2066d0810cea037c0668cbf1bf631f427780330f8205dc6bf47c183ea1f020bbc1770a0f072432a40cda3a24204949867501be03342838cc118be330c66587f587861fd2283d1d10cde037c28388ce91bb21cc45a8033119122d670988cd1c0d21ce63f88cd1901141e90682b702ef07243428f450122456a066d1d12102037c16c81c90caa033445992af023e22d445f8cb4823f351463f40cd81be03343cc8cb518be332c2838890819b09ac8e880df119e4834146828f195a05dc1e888b518fe360470384ef0f8100f603e9293045208ec337869d0d3e15c406f80cd1b9600f471786cd005a22bc43982b3199a235c0198ddf1fee13b42788e330512047a439c02d115e4204949869f0cea01b443984cf205620440b888d58242234602484ea807b037c6e591d11c2a37f47048e2f199a322c1e2803303ee00f2066c07d045208ec33786750d3a1a7c2b880df019a1b340168a81115e086c3cc8ccb0a06224210dc21b00663684464c4ef1fed21ce540802d115e4204949869f0d3a19b4267902b0a9f0a1c43940cda1024a4c06f81d323a223442a7920d0566072481580f70caa012404880cd1b12155c267454f91aa1e646618cbf1982317c665854f1191236e2a783c30079235646788d491a3370c66b8cbb11a236fa46cd227199a235e10b8da291ab08746e848d38d560cc20bbc3531c2638046938db11c2e13bc2818529010600e42c180fd0a7e05dc16d8d83041e0aa488048d1916a3702467c21d1baa374c466c3d11169232e1e681ae919307dc7fb48c789a213742e143bd812e05fc1de4889911215ea2c4c0df190231f463f88bf11810e961e685891fa9003e0c084a880130fa414f8c15081a1d5c35287071eda0dec0049107098e368c1d290e5055a003c16d82511b6d1d661f4840d0eb2441a462cd9904323752001c1af00050e8e20687590745230e1e188be918303cc63848bd816a22f245fcbef07d21d6a45ec0b303e122ee19a8331050221da44ccd75043235ea44bc1f1005e040c0b3475d912e22644fc8313141d01b694981c91fea03dc0b282d9019603340908123051a05c401740039bca378c1f4840d0eae1d747b686c5000601b245cc5831c2d22de53d8a8b1f4e292a459c8b31c2a33341e28e08916722cc1e183d1198114d629a8222916b0fa48a38759081922ce70a8cc307963802458ccd719c122be0fb8458915b332c10d8da091574a5453d48a99d7a3a646a882611cb9229e71181f7190922962678495059a2c12451ca6b15120b0c55648a1a57a350410e8448913f49548fb489d83922214814489b83c200ba44cc305063e280a44bc31d06520c445ad48958d3a196a449c3d307420a6a192c31706460c945074891a24201ca447c7d316cd22362028cea911702548f74491888e124229cc539025521f619a887d066110a68cb8429169122260228168910f02d405985788c730bfc31a8638910b048c2ab4883808a47c20d3c1a704450b9617283309103455c05f48798cee21e240ec81d041d21fe2cf861090fb0a0417f487b8bee394243cc539105921de31d91fe90eb101405f4851816600bc198817910a121ce17f8330875f0ebc7b8487183aa00ba437cd0d0bee3442436c3d30b9213442f741bf83fa06fa32ac06103cd0d262e983488c9f193c32a42e98cee0ba4159486b80ba07b2434c33108c20cb2433c47f02c9218e431839490cb13747fc4863873211f493e48618d360f2242fcb7b16f90926124894690bb0b44849485b86a207b242cc2ab044521562238d2e8c4f3e8431348538b1e111c80f485184b20bfa427c93d130648944d248498812211e2018b64908b0714319866519cd210e5129225176d18e631c812a908310044cb483f887a111c684483b821a3fe221dccaf196610ec65846558caa088a419ccdb0bea337a418c2eb066120be2588b6107c120b62f585e702550d0e110802b0686081c17581f1037520ae2d384a182fe1282414c21509c209a2413cd690812266a412c28f0669208e7ad861685cb088401582e5041216dc14c460b8c0a182c11148218bde088a40fc2eb0659207617581ba9037181c307822290330d0c0f8867a902b024406e480f901e205475d85f91d6120562fb85fb1d650006000837c902744243cf4811828e054c0dd480f9cd2399c2fa8e62901b152c67948038a1e4d0a3ffc8030ffd202e01b87d8901316f434d865a900f13dc1e685890f69201621384aa9003200418f831d144d200e18f921a8993132428f480196f20ca450447ff92720ca44c447358e6a349a3fcc08d0a6e3fb42ed83bc8fef475418e831f13951fd61f487f1a29e1d6e3ad840c8fdb140c3ec47eb8dca0e523f3cdd307d237423ecc4f322dd1f5e0ad814908091f3e0ad814903751f2e9358f0a8f83013c28291228297052c0ae81ba8f7f09f46f047bb820e00ba3dbc0f501de06ea3d9c4fb2661) (ReplayFast.packedGroup 6 0x108a102c66f22c1047e84081b7023e03da042c23b000643642b880df010a01f41028e73240e22b415685f109864b8c3d142ada1024a4c2b185610d0619f411d800321b2072407b800d019649f493a847f1fc205940368109009221c48df420f89f6445a102c07d047602142af92331f35021611d800321b215c406f857d0cda19d434e807d21020214739920719fa22b42778fcd0392224400684ff071221f4951408580fa4204949857d0d3e19d4337823b000643640e991d101a202141c5820504520adc0e4868502ca0034107904300920972114d29305b207240b288d501ed081611d80030afa19bc33a869f00fa474406880850716450a042d1d103f2420494990d907320f846798085039212cc23f811f801a410c26d8388810b362415a8a65116d00f619883350047094c17f4003807a37f401180f3007a000c2be823b249a03d42af8683239615c406f8229008e047c6d18c8b1c5e140c70a8e0907d21d648a783bf1c561a948f890f70f3638cc278851f1a82018473a403d800615f411d8023249a03d40798683239615c406f803d18fa37ec15681d71cea004c025801d00c205bc6ca82191ba247c443482db05ce06046d68fb3081a37d40428355077e14ac0e68df709de378c01b8807238a1cbc39987611eda1a8c7c3820521fa04042a280c90a32415a156c023007a37ec27780f318fa15c406f8d7f04371414156403d804603cc001857d0476493407a85610abe1a0c33c867d239615c406f803d20ba39d4009801d003e018410d83a90452198408f91f110d20efc1ed82e7030204f427687f51c0913b628183531b3236c42768f6509de1e9c2a2863d0fe113b63528c3721c615fc2c28451086638321d4c0df107a320443481811f661f2a10dc5710476472c001857d0abe008c079803d0d0603d473a8061003a49346448e1301be17f410d8fb3030221a201ec0df007a13bc2818395023e155c1568d830fea3602156c1f5112100f692680df1912384c01e811f04371d5c703411f87ae3b6a01ecc8900a2384c06f88cb1bdd008e08f8dfd00fa047c84080030afa19e411d857101be00f482e8e75003a49dc0168e2f199a00cc46b922710d20bfc152825304be372c19a8023115e13b47fb403d86a63504717803d005a01446668d8b1b4600cc7f887c11fa21af427884511eb24c4c719914b01f2446c14f8e1d020203fc6db80071a6100f68e88e15199a38241e2803c823f01f4001857d047615c406f811f0d9a49dc00e8e751bf632fc2778c7d055a35fa08fc23b000615f403e90810d06047c73a81c900c1047e1a98571047601f406f811f23a200b474588ad1ce6140c4649127043632d4656879b196e1a947ac8c3721c6452c2bf8451053e400466285810b0a333c0038cb8823f047c65a8cc31186330208fc8dd116a21cc95787f5023d0ab601987c0815706fc637403d9b1622fc70440098d9202aa001d1cb047615c433686750d3a00f407980031bfa037c0048c8b072a0ab47178e151b4614fc3128ddf1c1214bc1f48759010a453c1df873f1b2e1d2c25383a88a7f037c6d1804710ae38243ac8527077e47c43db42ad9c5e140c70a8dcb1b4607dc156851f0f3618943529128855b011c2768f3d0e7638241df8758801303d407780df03a602348e88feb21ca136c6458051072a011c0f887b702f202fc01783bf24f607a470a80091c11000e01e80f30d3e1a7433a866d0cde08ec2b882ad000505de01b87c08007000c06f8c7d072a011c6ca8dfb039a08642778dd102ee2efc42b8d231bea00d41aa80850f8235fc0e882a90f6e03348f88335066236b4428826b051e0b6c07e804b1bfe1abc385931c82ef37ec277804701ea037c6df818f03ee14fc20287b7019a0acc0bb81e909fe224229fc59d072d0ab62b8823b239619bc33686750d3a1a7c01e80f30006037c1a982ad0f3a19845df8857119e3d943f887571c0e349427785030a4e1edc0668335066236bc135828f05b614fc70547f1977e149c3db80cd066a0cc4135828f05b61fc2467cc810f9731cc3e58c7e90af011c1eb91f10a4e1eda330c625107a19843ab88c4907b31cc10c8c788fe30d4c70984ef0a063d946938e170a7e36c23e5c3c30eb11e7601e80f3072917f69608da08a4f06a443e42a983520aa428342ad8006037c1568395008e149c2fe87b70eae47c48e183db1c091d5e1e1875907d21fc46d045fd81be149c02383970b3a37248e080bb1b820f0c3f8459d81ea063c09a8589835219546c48147110e228c2a18a648a4f384c6e184ef0a0607dc44842ad81ea037c1ca804718e631dc640818f055a1edc8f891c3077e1d6463f418f8bfa063c42b924f058620f2156c135035219542ab808f03e103361738330800703d407780df03a602347f584db019a000c6fd8c7d09de0ab440e8dd10fee07d41ca8d7f0f9610361ed8df8855b47cc0f88d7f00621f02001d0e505b63fac270852723a202340e980f501de037c1568051081a000c02381f10f6e207443a82ef077e0f6c71484ef0a061fc41f487e71b5e0c945f992171c05000e8e880df265a000a206d0e505b63fac2708527011a074c07a80ef1c2613bc2818395008e07c43db881d05de37546d8832517e6485c70642ad81be322463f8c810aae140c1e183e90e5a1034025879d0ead03367f584db21ca))))) (q (q (q (ReplayFast.packedGroup 6 0x11c432b84f905d21bf40dac1b523d62b5c4e991f515b50ba6108833f09520ba40c087d124aa0ee429f435183660d42206c48301e3047c00186df049a0d3c16c80f10819192623c853d88ee2bca0dacadf13c22bdc0da8afc88eb2af424a8475157503c609a80030dbe0cb431881c90d3a08ec2be8fdb04220d6407881650a7a3d0407b88d107c914f62528f41024a00540249252881b000c36f811f049a0d3c16c832d067e1a7411d857d1fb6158420640f181e233b444f440d826a072403e8399072e059420682e90092139493e434f8a26047a126c35d22c616ec1a7411f8572000c08f807d049a11c410285190a4f107c5618adf15c22b5c8fc89d2849b072411d847d253e0e5c29e81b12526093429341b7872e06dc0b2411f8d3e15f410284830d3e047c19a463b9b2237546e887591ba5167619289e7063e27c22c4c31113cd155e182831d13f5153e12982f687530ea4408454585e6043c1344543860a0c744f2453f8c7641f229ec1c91fea2efc0b2452f80fa120c1cc451f83b2032228cc335066213fe129885c89db107c53d8a7d1e0e2a0a271c6931ced1036009840d0019108e1ca824324e90ba67858013081a0182011c33506620ba4011440da3e242021d4c88321010d8e4218b76843739ec1e78cdc835f159467640f5a66a29ea036c33f0375018e53488a4800701b411d80630d3e15f492680f3000643642b880df01ea06bc03680030476436407980630d3e15f42b080f50cf2157c1b181710036196a07ac0630d3e15f42b08fdb08fa01b407a80ef01e6081400181b7090605940c7811f8c220a3c74d406380da03cc11d800321b2018c08f817704360d8e6a087f71bbd086e031806d01e608ec00190d90ae2037c1d481af913220f42fe84ef043505de34e857d0cf22d8a08fcd5300c601b4079823b000643642b880df023e05dc1b18d410fee327475c81af1c750d8e6a9806300da03cc11d800321b215c406f83a9113220f41b184e325790d8e2fe81af8a0a22420bbcd5300c611f403680f501de03cc102823b000643642b880df0c7a1a741b18fdb0afa3fac33c856108c219740db82d923be0a7c15b92191e8205dc6a08e2f1b1614144488c8a82ef226441e804f02ee4abc99681ae82ef01cc35e86c11eb23e1c81a914b098e384c7678544823f354c031806d01ea03bc07982050476000c86c857101be1f8c6c4840d023e1fdc6ef883d02ee01cc45186c50a861ce43da8dce881b11f407a80ef01e61a747ed857d0ac211840db9029031f01141e0406380c61034036818f177e08ec00180ef01ea11f412680f309da147c1c58fde831f08ec0018063081a01b407780f508fa093407992a30716063c03b816925f249e428c440d80da011c11d800301de03d423e824d01e61a747ed857d0ac211840db8423078240a2031c00300da03bc031823b01ea11f4126840d09fe22ec2558e2a8a3f11f4006887d25f249e227fc40d0476000c03690d901e6018c6a08301040a1f8c6e588a3073211c489e90030c922a1c2d18a7e899f27244db82c31375103611d800300da03bc07a847d049a436407980631a82081434e8fdb0afa158423081b708461f8c2678dca849b02347f5881d166a033626d81b680c711f403680f501e6000c1d480630f6e0334126818f177e2f8a0c7c06d01e6063c001424d80da11f43db80f30006108c0c7c38b1a090336036847d00c61edc07a84ff075203bc079823b000643640c780cd066221dc12682b9177e059423884ab082e37b474080c4835f06bc69080351afa1f046f7424d80da11f403187b7031e0cc416d833504d60ea40668877040a08ec00190d9056e354c27f80f501de03cc2b880df1b1240a40bb888305260efc20b840d1f8a35f46f98dab049a37ba0c7c06d00c60ea407982050476000c86c857101be1a74211857d0fc636240bb8461099d018e27f83a908fa01b407982050476000c86c85710352018c97c857d0cda1a740c7838b0a32149c0b445198a9e0cd20c7c135031e05341cc418f81ea037c0bb818f0b120e620bbcd5318ee35e46de81771b9113fe1d4806d01ea03cc09b92a3084613b609b8bbf10cd11f633a86830af9108e03680f501de08ec00190d90976144c434889f05b110366c48c771182322428288a30a7a31d45f98c82875301b407a80ef01e6081411d800321b243bc0468feb21ca2cd426d84d309c20d8c08f81b7103a1edc1778181056e0b6410783870b8612ac14d81591d021fdc156c1bf1bb1083e0db836910ce0e220dbc063026e0e2208fcfeb09c2134c26d808d166a439487781d31112047c95183890b86004c006857924fe0f0208fc81d00c60e2c93a408583ea1414376914a80db01f4036869f0afa3f6c2f880850476000c86c857101be4a4c08f8d411c5e00b426187a30d8606dc0278d8a836f3fc4666411f8abe074c93b801d24fa11f4431820f266d01b608f81c9010a081411d800321b215c406f8e2f00fa4a4c0db90811a8200b47e680f7001a01cc06586c50f4a0ab4036838925f213fc2be851f0d3a1e643ad88d7244d01b611d800321b201f47e681c9210206dc006820525260e1423f927502ca01b402482b703aa108a156c1c90fc62a04814818f110a133a08fc1c9040a000c11d81d323a2034403e81b721024a4c08f800d070a11fc93a81650092) (q (ReplayFast.packedGroup 6 0x29542008a5a8ed70ff459346118c9a18423b4c3c910b51d6e194831d16311d5e1e883c319f519de33b91d08dbf41c436f474b84a64ada3a3cd0b030e35c239fca6f14f60c2454a45eb8bd6421a33bd0710a95184633b866d0c2106660cc8ae68e7320bc1f2473594fe2a9419089c08e5f10bc14a471393fa289c1848a088c6b482c54c840b2415175e2aa83f88b2b2a44205894885630ac42f385c28a871e2c7b090fc8a4b25742018aea84bb074c12e450d826a1d1a0cac43d03290c962928ab484770c9411d44658a1a1192292c3170a85032e06585248a8b18d42eb44d38d221daa19bc3d9066d124e2ca85448863124c1ea84d30776009426a8430899b06f485f441d899a1072215c17908551c461aa8f428abb05c42ae47018f8600f237ec3f721b11bb6423897e8dcf08a456f46df877e20321e7ccef1dd6343c1e78f248d9b2e0c201898c876f000c2a083b68d871f945a082c516ed132e04884ca8d830b443f146af8e6a370a33dcea31d1e111c6a446759cd634fc2238e7e82730acc9278138859719d416582c9095e2a4a165ca7b05962daa33aca53095e2c42256c4ad0cc30d040624649871e488a309cb79064e28222ffcaa314ce29fa2eec10f0375175e12d82f88b1f454c8588f928a5f1a7c3094513941a0b144f9431b94a60c6c54a44f98a2613e2293ca6d14c20b0c53b421b843639ba289d1fd06420c1c53c44f99396497c4dd44eb84b20bda25ecd6f1bb112d632f85dd095104b60968b0885c30b84993418b831611aa1dbc2a30a710d0680f88532072163a174c10d09690b4e5608661156d003e34e832b0c62225432e8285001e45ca11dc5270681076693981c900c219ec78541b58aca417208fc299065609a2078c2cb095e2b7a068c097076d00a63218ca68007000c11d80f10602034451c811f039206d409a8a4913660c1c18c8a37146618c41299221097a0b4c16890230302136c52384f9245a0ba48438a43112a29043808f730b361da408b8029147d047e068800301e228e40da8a49146a0c044d98307063228dc51986311012291c1618699209e1ca43c4811e836b0c844d940d18a5e000c0688649036a2b7c0ec8ab70596274c0e08691000611fc56c8ad7248a17448ba4341a48e2b820ecc00301a207642898ae083b3000c06881b50c9203c411d852f155e1b7c56f8691039201f423f8ad915ae168c0ec8341026a0b4496381230242274c2758315205a06ec563818115b5076656f85d104222b0c2ff81d90e2114be324823b00fa175a0dac00301a206d455b84830ce906d600186df05ae01f429784830c2e4bec0da8e4a8c93000c068864915be11e456b464988e2000c0688649156e19d600180f10dbe274c193824d15c1192616b8ad708e6137c56c44bd84a6495a068c4bd0c920344257841e8baf0e5c86c853c81a3144c06844bd8c92034423881c900061b7c11d807d07320e5c86c8d890a260b6409a816500920494109801f0979034632480d1000603c411482cd083d12be16382cd0929034632480f10006149c0688674845327841908afe81a311c4078830100061b7c11d807d07320e5c86c92af1b120b447408229008e0f6c8e180bf095e034404685d722f21a0e1838ad08c93192400186df0906093233acac10cc30c844e6464981e20c0411d807d09060e5c91f90d91b120b5c58587130c7712ac74046258b6a16ec151857c8a7f1a7429f45d793ae0ff44ea453fa53e197229ecc851b0a388a293c31b0632278a08fc76b147d03c608f800301e2291c51c8693160e1ca43c4852681e3142c08f82b9000628e40788a4704be1ca43c486930a4f28fc3b589b28a0f11e451f40f185ae047c00181c900fa03c429784831bb2141c520848121a6115e08484568a0f000c08f8473147d047e03e80f1023e11be6dd83479bba07dc63c42a99b7635ec0f98ddc84bf1a4c1a34213842619242398afa842714f457b41e982460484017411f80fa11bc078823b0ae2097c238811f23960e5495e8bff055207240ac81e91ee60a9410987b709ca376a109c0f10476000c84080611cea3c2c26884dd0b9212ec33986e7092907a65ff92bd01be141c0f381e92102022c00984d109b6189439d8213077e18ea272c04707b647c208fc23b01e201f408f44bd86821392237c48300fa03c411d825f872e047e86c92bc81e303c412f8003097a291c27c8a39023e28cc1648693068e1c847db82e908de28d410287e288df000c51c82c90d260d1c39287c508de16a451f44f98392000c2388477148201f47a444bd8006097c07884e708e24aca174c00304760ba4518425f823e03c411d81c900fa06cc6c484bd066a12ec33e8e7521260184434825f242912f611d905d08bb12ec19a440d897a0cd21a7ce750af90ba60eb90d90192472c51e42119a722b7c1608ac4823f047c2898127840a146208fc513023e049c23880032566149c1089003195508468018ade824f047c078823b000601f41cb837521b2362451c8a47146a2c1c2e987250eda07249518ff51482049c23b845c836b01dc0e48ff502d24a4c0598884823f000c36f80f10d3e15f42af85610b6e175a078c0f108fe03c408f8003081a0d3c16c832d029a05840e484710d3a0ae411d857d1fb6157c2b0821105d20d640da84f886b3433c217887685d30cb4318821106b2) (ReplayFast.packedGroup 6 0x1f8c10d8003073211c425583ab099e2384451821101421fdc12482c28437069400185711b121c14258821b11ed1c1603b8471034a000c2b883bf11de23e20d2c003034a01146759205011211f603b8423836620420d2c1a5082b1a7448142c3899e23840e08705033610520d2c1690d12000c8c880bd121606942b8820507ba219c11e87e30d0e19c411c8d8908e20efc04e847f05861fdc211907911a2133c854903f1505108e3fc886524e906960d2847d008a000c9028ceb00ee022440841a5834a1a2480981690006242c05e919107b24a7c978847f084649d434e84dd20fa12aa164ca39148e0b24519465b8182196a2bac331050e21da0b5c16b11e9024604885749217005c8f244e3954629cc2718a7e9213051c44649079eba3e3a482c69f1207000c43346258d3e000c2a086249203027c54448ff813e2b8247ec09f147123ee499840313ad20f641e8c8a91f3251c49889528a6b43bc29a8c4a91e3027c4ab48ef91e223ba18dc31b14f523de47788f1129123d62018a0691e323d447880e719224c6c64748f198c2335401b88f119a123d664b80e719bd23ce2018a3c91e3141466f87d919a923467378e85192a234471b46f58dea4c92477cc931cfa39ac71a931b19b123ae571840312b10c4e189831f16a5234601b913691734a5451c422786ce089c3ec4889883e29fa389cdcb11a236ea08fc11f053911be237899e848b1c4c23c82448ddb2294376455b88de1086201842108f211cc5d3446f88f211cc4d444219756100c23b8b9e87db125423c8420848b28041224211842238e21efc2930ded0ede1db80a7014a24f21dbca1301422632084c0490781032e51c8a3514660fb451b40ab9172371203bc0771d3602ac91f8109076e432c46a40ab8212091a03bc55b060204242378247047a0724110802b00ee291451c83df019628ea03bc23d044200ac08482471fea04dc0e4807708de0edc0558889011e0fdc47543b7847a088401583b68af70d0c19640cb82d2032c2bd839891db0f4c121486d90da088a2adc10911ca156c4768247167a3fd446a81350dca0fe2476c55b0212091c03b8ff5026e23ae1cb8fbb114f211c46a455b82e20ede08488e5076e156a2bdc0490af5156e7cd8246876f05a480a808d03922222084c55b25d204242ad8563076e239423781691a0a3f947ed8205253e1a7411e82390dca229c849887105fa291c8d584f9101d239e19683350412006a084c55b1fb61a7c084455b89ce08f42b288e5021208e41db846f1a0a156c453c003253e219c1cb869d007a1b922adc00310e2250c51e89b30806000c4a18839106a15c494f886705fa1a7451b855b1491042600188670d3a08f411582050fc60edc2a088e508de05a41cc83970092042416188e7066a0cc409081bf114e383a161ca47147226cc51a8a4114920b0c936410980923f841c38109005e049410390f306620a5c27d90f491d3158c001915719d517a609b8b3b0bd207b21dbc00302d2239480a823d0aca08e40b48003202a0e5c28883b70dc9239e0df888491cb068c82648e1928a2542461c0631b89229e18085410686081c0d0802f044a0926801824880cf0e1c033427784ee2962237c46f1b12139c123923f219512be725839888df36240d98d0508de0764288839688df362411e822b048e12bc0f183b7005a229c6828867040a4a7c34e851908de0bf4567847915990ede0b48ceb011e02f41cc8397040a4a7c3f8836d2126165c1db44afa1963622078c4af01e22ada105c20b0471108621084948de7230c4b04635a0e218d20eec1dd19421bcc05291da91bf15bc46f48a7914e3712457c8af1c49237e06d823891bb023411c48db845608f2016c02d150123661158f1a8487088c12185ee80c300740c1806091af12c444f48d5847a091c06782388dc7333c3718da491a308646c748cf9a8639c474682611cb123264648dca84d3042c13448cb85de060a464cef91b751bf637e8fba9187100c57748339066338a117c22f24ed22be6ce82191bb100b6457802c91830c5c80144679efa1b9423384690a1e482245fc69f048d22e66ec827b1c4d099e0858266916f15541f94853999a061c698468b88162542309c2f905f6081c345424590a62d6418a8b8081d703ac3098b12847f41c4122423d847e08f245acbc715b122b67f683f68e2722b43898b5516f11c6638c928a910b38944428cc68a47114c291489f9a063c4c44f48ad96be1c4a452c40907fa260244fceef07a233c2298c57d1fb614c23d7c7af1bd1226658189648fab1f544c1489586c6288c28d80c491230f1478b4885843a3762441ce15198608746ea48798fa62b5a439c8b91b6121c667e88d890d34be42be4867847a420c123418983122c444f48321164508fe001823e90c70a9c17381ba8ce7346c339418983122db41938a0483130c640c4480190022be456b832113b1215e423823890a72804506485192360fda423cb3d24f9210e1c083ad025520362018ad4900f0fdc7dd47f58b4e127a3f8ca2d21b11f9633e88788bbb0ff4576410b82161772225c09f14a10ba68dd84e121d1098e22582e8821f2d5c2c6806d821e042c03682628fa3109c99147cb87aa3d6a3dbc41f16251ed66b4899108062e223d2c409080e253a3d1cdb51bb91e7658d8401163d09d613a8db08edb))) (q (q (ReplayFast.packedGroup 6 0x3ae15c80ef0392000c06f823d01d605f44bc87b7034e162421a87ae834f0b4c33d81a72366217c45441a791be14543b6417d85b213f46a981710ce6219415282390ce215b432d84b104760efc6ef92bd02fa167a075c2d9047a13f40d981710572197c07586a10a72429433988a904660aac0f188cb034e17f41a088948a730ae4152842f257a198224ec14d0392033c0d9840501de12cc05a817102b211fc8e1838b008e1394225836d0b3a0b4414d823d085e042c249802f093a49ec0f280610466151429c442b8ce605c493d802f08563a0441f8dda8b3b197c2ccc23b1bb512a66ed8e111c5238ac2bb89ec82fb1b142fe40b5829a056424180cf01de027423881c900060c042cc8f730d0a08f40be832d016a0604254859d1c21166623f8483019e03bc0e481b3047a0b6411088d1051e0a040158695072a13f47dd823908c219f433c83451176166234ac0cf01de06cc259814d0392470c1c5804709ca112c1df8758810f2604043869526191d667088e2b01be38a42bb8d9f1bf21d647024981a0062a124b1c46124f6234a2cece291c5615dc2ce495fa386257a39ac73506931fdc1a446c5907a35ec0398fc50a0a1b1477f8e988e872dbc2008b7485ef103417b4095812a0bac40f81830e860cc22ffc5ff111124b610e8c7891b316cc6e342c7a06228fa15ec2c7057a2b0a230c00308c2235203fc4d100fd18e6144863880db4b1c809806d08190afe963827b057d232e11d9003156d05f6110802b02f920a681b875b98d202e43ad8d3685df025408582ef1051033e0e480ce90b308cc42c4267812a0bbc8b3826685a7400c58a423b84760b4a42fc5770bf91676801885e85a71674169489b925a1f8a3f9cb8716ca18ac5c647e5892e034224ccac7061a274a0bec17d05b10b9e09692bc8223353c74b8ebb1cb63aa40808490812f044404b417d865a0bac0bc817d05ce226c852430b8616162204bc09709321fca2d6c7e510b90c7e2fd9268845308a418f831d145d15ee11e857b081913c627885ac8f3b13c42778e328ed71e74203876a889706cc43a427784ee112a31bc095119503de8678fed042a18dc24e40cf81ee033c11e48a190e2236445048a780060e5c37288a68eb7426c03945ad8bea16b223ac47512f1177676884070bb909ce6d882731ba904560d881150d4d130634684c08a2b350428a8219257915362a689628c4f2cec313459d8eb616724bec41f14a125e620f8ab692d3107c4b4496f964a100c4b7497588062a724b9c0a118c607d4669496595ae27649248af8869328e451a89b314920d2452345a5811203722cfc5a51465106623b898e8037006c2cf841892bf0e2c1fa45a7918e43d42d3495d87fa10244cb4937926224dc24a481588062c6a11ac235102924d67598ea5087e352a426c1a3036219fc0b34841880611dc5c247d1a6420a723ddc1f31c251e56204892483ef370c64081f71c2516ce4268c868a6708e43ca862087030e042eb420ba1fe16ca069c0d3041504ee09d87d0846f14cc11b41d583aa1eea094c69502510ea60ab83a8885313542144743894a1d0a15fc2bf1269184e939816284b7096c30945a5949226cc2d28a468827104c2058840929f0ebc1c1c383104d252e1d783889227391c8b48ef486170c8c192830b13f116962d28912928b487456e45578aae2b224a0c0a312b92486490839490a3214446f419983321024203895e92732da44c249358fa62ada2c4c3251612162455b47bf81422ae213fc0a5126908de11b9232842f330c6cc82171ba904f626e85e7027909ee13f827b0f7e347a13dc27b04f234ca13fcdbb1b9a09fc68e47c980f61f2249bcdc31c2e09ec6ea49319cf23c8c2fc85fb1e5d24be0e29234925b19f4310492b9d123a0c2fa8e8492530b341628972924f376491e8d2a924b4a4449b897d060e2502491cdd5255e13e2490c6e5255d03661fb90d901b115562aa8f70923f10e42228eac923b349c01c8cc2923735c479b843f1e6124662f28fe08f4b1e9416c416d9d8605b248bc1ab07f20ef2413c6a707f10ebe01786a7075d16ce2a08f8b0b650d661ac832e900f201c1ca47b5972611dc5c747a5905a14b206cc3f507e6036473a4779904e1ed2075c0eb025a10d41a042e19bba37642fa8de084e709cc693412d825a1de458582e0825b2c2c09687788b2b1e942ca46918d221a3434a8bb88d4f0354353452d8a5a0b6213ac2751ba9166620b8598922b12142a14913864e3782179c1bb05e6099a2c9ccbd01ce375221ad1792516164a097cee9025e3bc421a8f328b270be417b8593242d243e53f8aa1151a101c04f45cd813e29fa132c5cd04ca04c40b2490d991a38c40fa8d8c810f26dc4e189c5010e26e247bcdd3220e3642477c03b198509d613a8e1680db01b413248d1a0e21b9446f46818d0243ca432cdd51c2e09fc69342c98dca0e4a078c0f105910c265788ad506122b2a426c1f71c5120fe52789b5060e2942382c323137506960d286c3890601da2dfcd510b7e3aaa2d3c5a70945144e06b823c887710ec41f884d19e9133e28984ce8bff1b0c2ff45578aae2d4450241a5882a0692289c513059a0b044fb42c394f62a544de8321200509262fc85fb1a29086e5a2840312e90696124821b034a12c4102889f0fc62992124c1a507ca06946c483e1040a) (ReplayFast.packedGroup 6 0x3340a2829102420a34202887502e20f6c017865f044a0e1c74081bf01660d2475740cd80b60e6402383970392434c0b2908b1fbe04cc423823d114e4b2c0468818817f033c05f817100b60e648e18047072e072411e80ef07ee0f0486981b70daa1bf428488dc817f016c1cc80cf008e072411e80ef078205947ef8135017d03166e983c31bbd030630b8b7f0b9502fe110802b05b20cb419a80bf0c220d7434d837104ca0d1417b860b041221fa05fc3350af60d7413240959cda379a043c4cf0fa5016e03e805a80db2a0422c81f309b1018645688d080b711fc0e480cf01de0184877805b031e204408183a902b2023411788db00da079483982ef012a0a5a036c05b028e033c03090ef01de07241b4818f11b649ec40883a90206056423882250716236c6c4816f011a08bc877809d0006021c05f8181042a4bd427c806d124502fe31b9199055e0a5c1ee84ab0b720442043c08d05d6222c41892f50305018e27785771026449a02dc47f019e018404681d300c615e4023805a80c7018c02dc05b0729018e0678061011a08bc07790ef096603ac0b7814d0572016c97781d3013a11c40e480032386011c27280bf06da021c11e833b044249ec060817f005e3dcc08581790536166c7408063159e271c0628ce9080229c418889be818b44f45e389128183074c0e4826702fa1e9421590b31221021e0b782b9011a08bc97790ef03a603bc04e81c900060c0440e82eb103e222c1158f7309b649ec4158e8100c7021c059405b88fe0e2c0678061011a08bc87781d301de11c40e4800300b64b1c0b19013110e04cc0c98483044208ac6c480c1018a018c9438191052a119441d82f104461a843288ded0bfd018e0e4800301be018c48780cd1ffe4c1c2e3841709590336087842f105103167f682151ee20332060cd890392058c09892c7045e000c17680c1018a06443c3821509c2047a062c0c50d4223b2062c6530b72090a060c30103924b1c00180df066a018c8c3890f1302030446786750aee3262060c65310d9016e0678061011a08bc07790ef096603ac976814d05720e2c0e98471039207640628f73047a0bbc0d380c100b6134426d84dd07020a6c62585c30a9606040888e8109d9069e187829a818307247b9800321de0a6c0d386a1118e224c2f780c10485069e14d90ef03a63c9c2e0811107ba210c3fc41118c96194412140c5839203bc046822f03b24bb415c90ef04ce0b6415b90bd047a179c110883b00b60efc0d3823b0b8e0314339811080b70234935927500b618b442841a78006037c1df8d5321660f647b883890096069c107827705564afc3ef8c67087a320a155c97d19d223041694277a55e09dc47e831705a5083e05987b7255e2bd44608742834f354c00180df257a02cc0d389811bba15dc2df41d9a1de0234175881f111620c47f68f7309b613847b89275107617bc00f81d883cb43bc301860901820ce20ecc2eb0c9e3fb48af8182832743bc0468feb166a136c107417d84ce14b2075d0ef0c0e183c40d80c185ea14d205ac7651ef102ce5f485cc80db1a44801930d18b5018606780b500c206cc1ca847f090603bc23881c9000601b40228147080a21d40c78103077e01cc46a84611b1208f433e86790ad215b44238b3d1136012c01080b30e6a0aaa059c293050e15d427e84170f2101ce0e88065005d01b61ca81c9258e058c099823d0dca215a030c1b3019e011c1c591c3016a11fc24180ef039208f4110802b00c20c3c87b84fb0e7602cc44388bd1032063c09082930516227493d81e501d5018611e8221005606cc06780ef12be011c1c580b508fe120c0e4800300c201b414e8297028e04841d48811080a00bc1ed927b03ca197c11981e10d420e84249882080db072400183c1258e221c13d80630ed61c4c15f4061847a088401581b3019e03bc4af80470716470c05a8483013a11c40e48003060201b40a3818f02420ea44088287080a258c01783bf06da0f6c0b785ad03ca01846e3869102f9018618081c901be0cac06080610cb21214343817d00e607dc6e48dcb01763d946e08577074505f698684ce80db011c0e48003258e058c809888702621cec26884d503b201b408f8d890962064c70840eb8ebe060c81385450b8501ce63b80730d7a3db46c790fd1b81031600180df0eb6225205ac14d0392033c0d980ef096602d40ac847f090611c4062830f0d2a0e540d982b901de0724001823d02fa0bcc1b1834101d63dcc328864b08ea216428a897c86c70e542e382d1050a1b9446882390cf20be456784f90eba27fc2468401061103ae11e81b303920d047b980eb204e16221a0c2d90dca1182179c23d072a03bc1798341257a201c1ec912e868307246ea83411ee6400c5284341847a000c37288d10472064c42383bf00960aaa179cd5305720bcc95e8d1f0dca0a946d480fd1b9e37b437742f39a9a3a9c74a843d111105f611e81b3057203bc0e4800304d6171c03f82d902fa1944325885911be49d4025926b077e0aac20f894505a614548ee92ae85a71c1451c42ab9aa6000c06f92bd034e33a441e86c523c23a5a0d3ce8f1f8a326a0bec26b05b2171c0759027095103ae152858d04720bcc80540c5819e02d40a68159057211fc2418471093a0e5407582d105361b9421784610f5e03141b1851512c9)) (q (ReplayFast.packedGroup 6 0x446442811089b31de470844bf80b612fa265c565047913062c682890b9112fe329886686a30d4478540179eb6005c88d44b5844200ac1a242bd8c4a05e2111c6530c9a088a15dc0431eb507560ea813881e303c425a83a9057a28e415d8a34896b28cc55b80f105820ea455944b38d3a0cd21e2d1571f21082e079820a80a7020c1e28052895b347c48f89348483070c12044a98296069224ec42b0b9d126601784270f09124e49e8403143912462928878891b20344ab448b87921722179c91b05e642bc699435f8ac60d7a23ac4651b8511062208cba88cb1eec6c144618112022c0a5445f9c5e07cc6c54441999607cc65a443599964b0c6ee41b383661f3a132c1b304c910c60d987d6885706cc38f419183660642048c1b3012108a60d98228821f06cc08744298366218a133c1b304cd04260d98108884306cc42c410b8366042a20bc1b3103910160d98896829706cc0a544018366216a1fec1b30ca900360d9800c87f706cc26543f7836612ca1f4c1b3082d0f4e0d98404879306cc1e941ef836607ba1e0c1b307810ed60d983b4821b06cc08640578366015a136c1b304d9040e0d98102844706cc11141bb836606ea1e3c23319d90c4e0b98b28860b0c4c5ae830516e50ede145874c84bb097485543ad80821d321d4c5e305aa1ae40bc40cf8eba035434180ce87471b0453243a180b625fa1cdc9a308162eca1c1c8430aa90e0622084431a650dee31c833086f341c411e4237a0e2474411b41a789ee069a0a6c3b7029a0352174c5f71a650a8e1ea82e8827b07441518565027a06d21bbc45f2235086669882191a310ce619c8df086e31a9c1fa4369898e14721b1d26109750d262bb80e70b1d02c62bb86d101610d060fa9136816b03fc05a433f80b63dda19dc7610e0e160c10143399b2608646e740359a4e00d4640432d98be24b4645425789ba095c0f6432ba3061472192c3db01790ba6218873b002a005c17442ab8bba000c155409b81360f0c70941ad82260a942cb871881373c241e18e06804f06b404d401d804e0072187c4e1061d090e013824285df0d5c177418f8366063a0cbc1b3032d0c2e27b83c6804300841854311836618a202ec05d11c508d602e823481a715a406941c7838e016c4974129838a04a2113c4ef044d096e0b8825a84c715d419a40df81be108204dc19f04c5007600e809a861f13a4214430b80260e0a181c20516010bde02d894285eb1a7c43442f38606246a178c5030e7a1aa41bc84770a39014e7b686a500a20fa4029837a836306c4159886a85df073c88742ed848e08f42b2823885a74c1c09642bf8c4e10ba157ce9b25ce05e2155c8eb08120ff44ad42a7845a08f213ec48322c509ee7c9808321d908de1f9823707e909de13d849484d3000c522426583da1374134424ba28a20b2121c12b068a034a120c693059a47ea117c5bd0d3612d2114cfe31d361da2112c05b0179083e34f908283f7004437682cd0f5507960d1908483bf009400a82070c41076631a8240839309f424841b785a240220d3c6f50401065e0a981968337016c485419780b624220c9c05b0481047e073811e832300fc9028ceb01120ed20c7c151028a22320c6c66f0a59060686485c903f6162c0c540e38336038c0c6414d92822b92088c14d01ab276402d89330222035420589de8223016c49981c5022211c423c847313c2276c2f0930b026e3f3c1ba89d7018e06044f1868d250a12fc33385530f06277c3de933722e2166c16b823b0c89060624085e10302205c34d85a10a420f2411189cd1f42273c19f89d313a20c94196824b183904464e98111139e016c49981c50322278c260878d0e561dfc4d9411180b624cc0e2819113c613043c6872b032627842f1818f0221064e4e9805b126607140c889e309821e343958d3d136506464e9819313660ddc04f8781059a1dd40c889e0832726cc4e789d30582027a0c8ce3f03022184318862f13b227444ee928b205e12044ed418f93a6016c49989e304760fec27f89d081ab000c0c080d511f5060633e805b031e06444ef88fb0302278435c82b90fa6274a0c8c5710302277c4f086710cfa016c24189330c320ae44e9840b0fa5063e2b1856f0c3606420c0c9d913a601c44d940d5831e060406a89df0816064602d8932830306044ea83ab13ba0eb440b836f07aa27644a7801f03220e2c1fc92ef20e2245c91989330816277c97384bb13c2278c30f89d30c66076c180823b09d627420c8c9d900b624cc20589df25ce278423c8e20831f0fdc11e40d5800623ec0c0818f0906278423f89db0ba227642388563000624cc0e289d5248a1e043ba84bb13c6339c15c81911ee24c640d181b101aa0e3c0b18ceb07c106461cd83ab13ba187c245418f8ac60e4c1bf89b3031e4b9c4f0418f93b6000c49981c508ee49143c6872b1a7a274a0c1c7b922050606203840913be000c499417d850e1d320bcc05b048d015602a80dc822b06ac08a416591b614f20a6c7471d5d04ce1148b8106522832098c6652495047e2bb87c082234a544e9410f854e099c0dd40ef813e2b7a075c325061612642c440cfa1be2b82066cb9515a501f628281de80b706cc03e805a817f0884015819701a616da059c2af0bd6424a02dc05b00ee0ae402d81c900060e641cb80cf008e02fc16b82d10dca) (ReplayFast.packedGroup 6 0x1a2c189434b8a8a3412181c00312a22724523830315261024189c647150d0c0e00189511392291c050830315520c4c5434303800625444e48a4701420c0c54d90bb1ea61c9c34e862f094a19741808b07150d0c0e00189511392291c0508a87047a0c4c83c8aa882e7000c4a8840315360c0c0df40c582e61a640018951038a0c840629003099a1114551431b8006254418d8aad064241ac80184031536158c1d583f306fe06fa18dc00312a2129431790c706be0c0422d8a9a847f2aac5568a87139241a402d8950818f08fc18d81f7047e031c1a88391040a2ce427b8e0e86370d2c11f835115262a3423c857d0cde1a7453d88ab06361cfc04f84ff14c90d2e1a5823f018e0d4497584fb12622a4c23a81af03ed0d2e2b28563047e000c1a88471044a0e440fb8a931292292c54592310f023edc83681f91d1628ea11fc0c706f208fc1a88391044a000c3d581fb1b1208f41158a8105550b2e04c92f0847f031c11f42c387460b2a11fc00301db0e5c1a8823f152616543d580ed1fb62a3c34e8477058508fe1c68351047e081493884f706a2010c1c682050a8237141a583c703f6299416590a7104d08fe3bc838d047d0d461a883910086208a1a8c4830c2e392c0b44311871a01da046c08d1f190bc64628e1485c303cc05e42af9b8a110c68e42ad8c9a194c200842106a10a7634d864d003716ec00d429591de379a060c4d109ba177c060426584760cd403a425b8eae1424689423792ba1b32057c483015d0456573800312b103163479303269502ae152826480eb016c062836d022a0c441c88075018a13ec30b880f06da0e3402d80ab10e2220c11b8010815701d405541d98cee21c2062c1d9197a045479e8ddf1bba096c1c6805b202a13bc6e88dd50fce03142bb82f083b3375404e8ddd04b601d41c6839100b602ac43888c9046e17ec0ec820522e20a5454d840312a10a5646d82a883b307647b782a884df10dc96f425b8722376208acd1f00ea0e341c8805b008605c4156827709f63d6c1578dd504b612941b98115053a375c137858d0b92376421c84130aba12ea137c38d0086096c1c8807504ee13ec1b98f7f055a3d6c15784a5053a375c0b881151a3e375402d829504de25bc21c888501550a7627d923925160a5212dc391071a01d413b82ad09f60abc14e905104b5045645b83f50b16163408a429d808601d4156839104ee0b841c68d1f1baa13ec15790b30aaa13ec1578f5b02e248e414a928b085e18bc596923a84ef0a7413b42e189f614fc157c7d10b8d0ab603a8391055d096e0f283f880eb01d4482817880eb01e415680750086055414d84fb02f2096c0db83c70976231a12dc23d02aa0a6c2b284bb21ea170c36d8533253e096c1fd8214855b0e446ec8dd5071a010c02d807505a201e4156933f08de08f483880de857f01e40b886ab04b2144c0d9426580f2056c0f382310366151413242ad82e21a0408983fb005d01d60aa8d1f02920e341c882ad09f648e42e380751f720afc25e87a3037e37446d48dd708724b7c22986b10a362eb46bd81af09750afe15684fb071a0e440a4807507da3762156c155071a0e4402d82e1092a19cc49388650c4e0afc23784ad07362eac2049319172604f61ea8dda81570e741c6839122f6081435c8b39015613ec2e485c70b1a12ec09e82ac8157203c24a821301550e761c8839d1d364b9c8bd439d87220e3402d839d1baa0aa40ec82ad8552081459c82ac873b010c1c8838d073a13ec03c83c704ae170c25d917a8aab016c7fe8412873b01e40b8880f0c2e0a740f981e908560dc45778a471d3a0aa42f4821284ef203c30b827683e70484083839c80fb1c1c7ac82a103e6269c005807c84df347c6dd826f1b5112fe144858d097e172a20dc0330835154e43d8e528a8b01e403d86aa814b05641cb40a38146029406a4539842613dc052846e84ff01c413f80d48a6b48a414c84948a430e348388192823f00cc277811e8a3b1114386451592ce2262284c7571121031606287e711ed139635b877c89731eac98c8594826704cc37344af8fee474a1cfc8e112520e7a1f7c90b1eee18821cfc951130e0b044bb435b87c233cc038434da23a453a063c38d018d0bc61788748868b139425841c38c0a088c2da85bb0689031e1c5807680e301c450281c3083d01c603880c71429070e50283ef02f2070c50892e91431070e001893b0806281450c89bd090601c450a81c3018e027a0e1c2b9058245c42f189f4818f11cc5094071940a016c49d847f018e01a403889bd13ea2cec2f68d2906ea28441ad839f05720b3450b91711431031e23f8a05038628640639337095e0d320e1ca0507de17c423f81c3072d01c602d893b026e01a44de82c106b628447e78a1900e2284a1a6c47f02d2422c15c8a050fa611fc02d893b026e100c83a8a1083872864349805b1276070c1a687290f120dfc50892a124b50fbe16689bc818f285c985837500b624ec09b80c71f9e2842063c40b03861a5c063855307dd0d6e0e180c7080612e47e3835b0cc61b4c50c8751216a4c2a27ec19f26ad13de3da847908e62e62276c471073110ce02483b6821b0434219431b863622aa275cd2b088e389a1d7c0030a820eba274c93f136218ac4d643cd879a3842272cb43095513864648713011a416a121c2430479)))) (q (q (q (ReplayFast.packedGroup 6 0x37dc2818d271baa035c6e185fb01f2383407dc45308723f9c3b787730d4a1b7430e837c81f31cbc7078e1306260f2c3d9869b0451035e02c838d00860e442f48e131bee140c1a980ab02b606cc70a8db102fe13bc29580fd05ba1ba45f9857f021a3832035cde7047a005c002838d1bee349c23a8d8302c2383c03580d71b621fa470680f905ae0a6c27d858b21ea12d425d817881f311d4709838d1bee05847078d831b621fa470683cb041e05e206bc1611c1e0e340028df71a4e035c1c68df702c2383c693862701f217c416a8fa11c1a1fbc21c87fa81f3384c1f683cb092a13ec2c68e0d0a3612d42e2845309762cca06bc04305a20a1470b851d1c1a0afc879406b9bce0e346fb8d270086056c0358db10502035a035cde71c260e346fb8e1509de140c69387e91c1a0ebc0bc8571041e0b641478e170bea0cac8814005871a37dc6938043044200ac13580fb08ea360c0b08e0f000a056c06b8db124521fa40358e0c81af03e470681131f6a3e8406b842881f314743f784530872385c3a084fb09821dc42f8847a800b03ec6938043071a219413984fb0b1a12d46fb8d8304d6056c00280d716ae043c31040059baa385411080f90226042c706822d0fde10e46cc82f10e8a14ac36e86fb000a07fc186811a81f7349c110802b01f6375413982790156370a07dc221005603ec35780ab245103ee27d80a9097e121a056c431239d02a6110802b078e08c402c81b310061514199401783ee08f46f38c81006a08849578e13045608cc07d804b002d01ae3d981c304ad012e11283db1c21005e6cc81cd1c2a349c6618e8b015a080404086f90ec61b3c00b8e0d06ae03fc359804b00d601440548df70232061c7088fbf1baa36c491482ad094e44e200bc26b0c0248a413980170f66095c2f0822281f74abc1158d99039a320470a8d27006a088402d83f107ae330c10080810df203ec706818506aa03f40d68db086ab1b3c1fc86b2830b0d540c243f9998601ac8a981859c220a8c70040fb8dfe32041ab80ff0d66014430e8df708720e2c70740ad998608043b087a70df21b3c04081cd09de30241df8f8f015a43ac28b80e500d603840c28e1107aa38041aa85430e221acc31180fb01fe139424743d79b32385470984ef017a0efc1eb8e010f161d843d391b91f250fce2228f6687e308cc11582f11d16011c1239205253e12ec43e40b3816611d21f6ce1710ca439a1e5c49504ae17d470b43af9bce0a7c16a82d11e8e095c70b421585f606e20efc1610725074e0e9904303be08521d5c09d1d16220c6408179054e000c0d982eb10ce1a7419843a988c2416a1d1ccdd07a23a1a1c0c3811a4211146f943079c0a38ac1e58cc883730cbc1834131826206e2160d11f1fee1e6c1ff9110852f42e4217829681d72d341608b7081bf037c20180ea8037006c3f0439d8f2a155a1c1c8b515bd086610c8d1e867b174c2e88b4a81d703ac5b742b198a20ac2199c28f04460cba187c15102110c1e096807485cb073c6d8429d8d560bf20efc545036505365b3814d00b6077c1728237053a107a172c14d03be223a14ec4f705074b4c11e414d80b60a745468283209e1ca436b805b131a2e0c0a690ba853b4ba4123428385820ea45a3427f850a44d2134c2890ded003600683f10711077e54682cd172503ae54b82cd1745037e4d18983059a2532069c2830e99032e218905a817f016c06f846e803711e42398a2a800f120c03b807b090601dc1d488bf00f208a42a08fe31d36185c1e48621047200940d5884d03ca416c8f682ff0036244405f8007048d02fe2418fe300ee45ec07590c7055221c4094401b8752006c1998871019603ac154400780f2120c03d83a909be1ae42b282290bbe4ba41c480bf000e068c0a7823911ce16f4172400783e210140b3930f035608b4003840c817f02fc06981df053a0cca059c0b321b902de28285031c8901060a781430082016c1e980b6849b185c062422f98ce111c64641c1819e153c11d417386de0c3c80e417188fe10ba053c3830bad028e13f80a3014d04a6094817102e628ec2528a49147e05cc51d80d50382016c4a1840b11e629141d5931906fe29042398fc30f1a1cac83f8a3882e710242038269128505c609480d5147241ac3e98307060212bc0788a37094a1d2c117821082530bdc25580d5106a20e40b98a451fae1e34395824d060228e42268da701e228dc3188129101228c410884ff04a61f340b8424d8382419c51c4173947e12ac41b8a39067a41ac801847108f209340b9433d947203541808319060e28cc51b86311012031423c841f0572084411e8a2904560cf21cdc20525f90d7e023808d240a0bfa0c7c05b031d0d0649880c4862f0c6418b80d480371a6c00d407d84e201f2194c3db044904fe2b183ae80cf04fc0334037806e0d02013c1ab004d007600a801c861f1794187425789f648e2010c1ab04ad007e00f80208637016c2a042d386020b4a189c617126d0c2627986ac860b1024420424ba5fe169a0b8c17104950c0e22f8dca81c706f407140b3826a02ca133c3050611095e0cf8266847f171c12b85c2814f1efc4b540a384fe028c0538954816b10fc05a40c593920c0c5568a4706522a1c11f80c500062a4c3818950818b0c0c55689c9018a0c6c5544303948e0c0c55589c900b6) (ReplayFast.packedGroup 6 0x1740db805910060f1c3ed81b3004e1a74259823b12e100960eb8029009a058401281f5009e2154486404f8052058401281f51bdd01367208d1c80530e042758dea804b08bc63d40178b520532006c5f7018900067088e151bce0014003800d0652330c014804909f60dcc70080010066384c2778069072e0ca4014804909f60dcc72583bf1106375421980511b62009402680e5002d013604185290a9209ec3d38327062a1c1c7b6804d074e38342429010804b020c01991530d921b2c7b686bf074e01bc242804f20221fc46c140179b62020c0198e4b077e009487d86c91eda005c1d384850912404470640259b62190431f8e4b077e0c9c18a8321004a1d3c387804d1c1a40449838ac6809b040412740258ae63024041852909de0e9c8a3848518ae40443a98e0d0cd614045f9401781c2302404180331eda0e9c8a3848518ae40443aa8e0d0d6e013417740018002005c01280748003384c31e804909f6392c87b843306e60efc0358df7072e01d4441807d0102380417280011b61020627d90b9261643d203ec1551e99000666185290a060d4c2778e0f1c1a114c2c28bf30dd61e3c18a86c90e7a000487d406b871a3202028c37500d20e5a006ce131bce0e2c6fb8de7072232046f3804900d613ec1b98e011bce01ac87b8cc31bce001470a85290a060d4c277806b1c960efc02484fb06e610cc1c5863d01060d34604805105ca02ec148800c80a300140358de70866001c70a84ef0a5201f472583bf1baa11c408b805080fb140c1a985f322921c6c3cd845108aa175485c8e5f039e1baa028c52901060d341f580330c8218fc32187930f2e1d9c3bb844f00fa212c294850306a613bc02886ea80fb00cc885405180a20d4c7b686a3083a05d41d3406b800e3854014cdd5004b190c70b400d89f6171c2e585f10afe2afa003cde7000e00340aa8159072e1444014400d801a065c0028de7000e00341c580250242051c0a9848300b60744180804900d601f430a8e8b0122384404083d5104e44bc16f409181aa045c118842302de0b1c06240819c220f541b987e509a207ba03ec1d106e201f4745822b046a105a03ec1291c2101ae012814700b60a1c1598205048d0096024874d02a604941e0802500d604e4287805c80d7054c02483c11f5e08c40f3400d9bce0014003800d1c1d019602c8065072d003600685f108e201ac03e8293216e115c48c407da07a0124238807d024a0414498805d04d901f6238828d126101ae0fe800d88e20124006806b051a115c0a881251f5e042406283970a2240847e08f0a80d70034062847100d613ec1498e4b08ae0e5c0e888e509023eec053835d1fb901ae2388616801b01640aa8471001a031430b8229029e13ec25f866f021203040d8400d82aa0a4c1264007800a379c0038d83001a11c403e828d00d501f6709800d0f3a14140e5845700fa17d47068e1506ae10dc2c085b1157e1e8429487b11c0213c4708853b07aa053203fc3ab18c901f60068e1680d7185c1a0400d88e201ac006839680d70a4c27d871d08ae01ac0aa8dc2801b012414984fb0e3a115c03584711b86016c0a88541001901ae23882b91b0636c470682a10a460c446fb402b89de3852006c1251f5e04240128105001a120417a8246801b44ec03f85c90302194c00683c8800f379c00280071b06383c01583910716370c70b8e13190213ec14985910e3a14147068db10b0a040415090350de21c2c12882db1bee0d4c02781cb00d6330c20d8081010636647f68e0080d7066c7a04007800e00ae0ac8e0e800f379c024817d000a001c6d88dc31c2609c42fb84951db2360c1389316800f00141358dc31c26360c6d885f700fa0a8416740059bce001c0024029851a012402e81510781001e0148155000d00a600392af005243640524029800e4abc11880291baa0a341874029800e4abc0148fbf014900a600392af060200ac061804900520a44725815908ae0e5c23390d903d601942888fc112960544081402b831e220a014ce131c2e0c0413a92af0f3a38546d888730c86236c6cc852b06761e9c3dc85470a3616ba003c0c3009207dc23a838d00b2016c0ab814f0bd200ac03a802900d60edc0598f4d046208ac1da8405011610ac10b800704261c22035c059029e050c0ab805b078e075c0348617126207cc413802f01220f4c10b8aef01aa25840de8fc70da63edc0648ab104620ed41a58ace805707dc23a814f02ae00ac0d5805d04620ff428780b321120eb2015c1f7009211d402c814f071a030c1da810302fe1ff40fb847502ae01642f4814f05260a1c49883e91c1e38346fb8db104de385a014c29708ad005e65280291935001611e82210056379c00b838d1a4e37dc70983530a060014035822b046236641c88e0f01ae03e405580a91c2a36c44398e17186e060a07cc2210456366402c838d00860e442f48e0f00b6384c6fb85031a4e370c2fd80fb1c1a03e41f984451c220efc70b832505464b1474589151c0103e6693838d1bee384c28180590722383c6e185fb01f638342f480f90db21d8407e8617085e14d207ec059071a0e442f4822b1b32088488d8e15004a08048e78cc281f301641c88e0f1c26370c2fd805b071a17a46938df70a0603ec706842f1b6203f408e891d064a384206bc059071a0e442f48e0f1c26)) (q (ReplayFast.packedGroup 6 0x894725803100120cb463c805318d90026018800880a7061c06a4031802a089472583d1006210d4038403187a2005400c863d0aee00c4073809d006612ec10e83a101ae02c418c80a480630f4400a83911c9631e4038818718cd005600c8657044a33241c880150012322a00ac0190cae0e4400a80e7190d00561e880190ca6195c7ad8015071638a46fc8577119a02742988e048013072c1c58dfd01ce3d6c0188bcb1c9600cc0e48853012a382404180530011072e00c86571c5507261c58e4b0066076442980d4812b02545e588b2812b4cbc04a41c586361f2202dc05b06bd00d602d80348387016c10d402b80b600aa006c05b001906f602d86f2800b016c00241b780b61532013c05b004d06c602d839c81bf016c06f41ad80b612420b9c31b02e503b602d80ec811b016c04641ab80b614e20cec05b0919066618d85448147016c051419180b612e20c5c05b07dd061618d849c8307016c274418180b613820bfc05b0b4905de18d849882eb016c5d5416f80b6124a0b3c31b06f5058e02d81fa82870c6c355413d80b60bb209cc31b03d1015602d80548257016c11b412980b625a2092c05b0831047e02d8524823b0c6c250411b86361e1208cc05b12b9045e02d8938822b0c6c353411380b623e2087c05b073d043602d855a82170c6c1de410980b61452008c05b0021040e02d87aa8203016c8c840ff80b6249207ec05b0fa903ee02d88a481f30c6c0c540f580b61652079c31b11a503c602d884e81df016c3ff40eb863616da072c05b1769038618d901c81bb0c6c0bf40d78636159a065c31b0ab1030e02d92828183016c06e402f863600ba05ec05b128d02ee18d812a8167016c4cc40ab80b626a2054c05b08dd029e02d896c814b016c4b5409f80b6254a04ec05b1321024602d8986810f016c4bd408180b6265203fc05b135901f618d81f080d70a3c886404d88920f446a0401989623d6c00c801509f60e441c58e4b009a01ac87a86db118e01f4063805b0d12404c3fa83bb07ea136203ec04d00d613ec7ad8013072211c415c80f5047e3a02035c60d06a101362418f5b0032005411284fb0722392c87a85c70db6231c026828f060e0eec80987f4809b384446386db09f643d47ad8019002a08941c8838b060e07641dd83b90fea06ac8408fe50331012e0b3839102c500f607983a88067377c01e8075072e37740258cbd00ea31e46ea811f1af60f442bb85931bb600cc277804d0692374c1ea8114809b4bb4952403d807a32f4025c22507b6376a01ecddf007a012c09e8dd2809737746ea807518f215dc04e8593119a0e2c6e8403d871601d404e8c790b2637546ee8dd11bbe0f442bb88cd1ba6076408a40378232053201ac541007e3ddc14e402b96e6100c4c4400d891a1bcc292854d22661ca43c484d6801703ac16282cd167d000e1df80030ac601347f2838d079d001e6ac814c8003000470940058a8246442504001800a00040058d2700060642000c00b1a4e00040038361032e0e62000c00b1a4e063c0fb800d00020efc03e8e4b1bcd00060058d27031e07dc0068c811c2a00ac0018571006a00dc000901505e1000626285490002131c40540378ae21eb43d487370d5247142618de70be205dc2e34035801a37540058d271c2a00ac2b8826b051636c401a8d9905e214ac89587a70f521d8438386a90992080a01ac003202900360058d27031e370c1028e170a5e0032005ce15005615c4708800b0652379c01a83bf07b24c7c70087330a523e1c0ce863d007a320401b8e170c8609846ea8db105020cd201ec0030195002e708800b0652379a005c00b007e370c7088e1500564a7c001857106c200d41df83d9263e380439887330d523e1c294807f0616067402c863d0e5a0bc48e79205011200f40a582c8806b000c05e400b8096379c0fb8dc30006002c1df80bc80170d846408571022e00d40158e1500064c7c3f68227202e1cc46fb863d00161aa40e484c30732385c2f885c704d6118c0358e0c806f38540158571006e360c26584bb047a08ac6cc912b104a0bc203fcd8308ca4c5203ec3611c2a000c04a8337079901be15c85fb22e20312035c90b06ed0016002823c80bb241c1004005841e01ac15c8cc300ba01a41d580051bce05540b08d271c1e110c43c406b9b86159425d8205041e01ac078821109fe14640678dd480d701741078e8b1c2601ac11580c50bf6383c2b8838f07221b7c7218de7052a1f6202ec565097601bc0fb807d1d1608ac0d2820f0aca12ec03781f700fa220c1b0800700b901f603b8471095e22e2037c5650976083c11082b900de08ac95780c500fa00144418e1300fe17d489d8e1680ff220c06282b91202173489d85a31c2d01f695782b91986379c1cc847111fa384c03f81dd1b0501be15c90830d0e159425d929f041e000c745800507320e54238837501de23fc47888fd12424abc0f081e3229a01bc43c88450b4607141808ce707060be4334837f2666099a037c2b9073211c404f400586c20014062850711f9017674588db0f0e017427d82b080bb0c040018cc300ba028404389ba80d7330c74588db08ea4aac1d5405da0d6251a028c4470d8d008606d88df00421a12027cc6901ce10ea026d15723ad00a603b85110a324022013ca9708062532012c02502c234d40ef81790a22) (ReplayFast.packedGroup 6 0x40c03681af25ce058a002c005007e105400180190d3e083c2be82050ac2157c03c80af0d7205fc07584310366056c0a481c5033205ec085844b03724a2200cc00500c2006400184150002081494f91cf0112022c0a58041011e00fc19f807900d20cd4198813d0a320bfc01485e905920a241b0832900621c5417980de8033001401e8019000a01e420a929f006a0b848e780cf011e01d41ee4019800a01040028061007e0cfc0008003082a027c00c8181115e0ce410c844301bd006620a800500c24a7c04f839323d201e401a82050002000c03787e30dfa06f4071819d059a0062037c2c90002018400184150ae201bc00984f91b7a34746e08303055e0daa037c205038e10546ee82770552166c6dd88a30a4e01bc9174061815a001202dc175004e05bc07e80f1048217449248bb0808f3a04071402b8006040c0004005800a011c168841500064a7c030802b011a0a04198805b0202066c1cc9275072a136c26e847f0a223fe42ed863a811b4af401987ea805701840008005008e0b4416b82b9082a0c040e380031002010c099800d01de02c4201847f067a339c20f802a80c3000c0008027000a011c16882d7057210540308085818a02f423c900280c310542574047882a08ec20a8005066a038416c829f253e011c0ac808d0ae2347c63c8ddd0f3a02140308d7b018a0cd40ac88db23660be4339809480c34af48d98de100c209846d440e18906011a04fc3db0961011e112809f1fbe105494f839906da011c7bf833f066a0bf40968dda813f063c002408d882a24142e340058d8602340028077082a000404f800301b10236080808d0e5a069206cc47101aa06dc0ce81bd24260c8439287230f8a1ef4098811e813f105403b80050e26049c02c83950652371a02cc38b0dca0692002c0050006069403b805907290016000823d0aca066c080822500ee065c20a804723860ca40c5813f253e00141b6847f01be08fc2168e1e813b031471685a312ea027a049c0930181026e17583f681071b8c2fa8c6e80c7026c6808cca80b311fc7dd4043826611e440040319b7a31dc6e583911b8603e4018804307b6371a021c03104160e3407683c31b8100c60218059013a018c063803107a21f2c0414063871a17c402c809d040a2ce46e283d500f20db40fe80d900a608fc031409d80b20e346e28107026e2cec3ee80f5026e0e34234846d0bca19f459d87dd00f203840c2853703ca0272083c5f10a4202fa07ac0f501da0f4422040599b8a01640bc838d0be2081459c81fd01b302a400d84410142084a02cc0d900b20e342f485f1017d03e663b8179000608148b8838d1b8a05d459c810c80a30e8407c8050820b024c0d940f99092000c08b40f3a30a0692074c1670669038e47982f681b7050c12e40bd818a298c05e92631511035e15c812b004a040a058c165115d027611c8192810720cc124886e80c724ac18f8f390bf23cd2030c0331b9d00be1c380f9100a00ba028c00102f1008e1748d1c8043009c23c80c4803f000c00081030e724bf200cc20524e24a7c10284df0dca3e240a0847f08d6371494592ed0e0245e41228dba8007006414180028033158c25d400380324ba42b1801f0002018c0018205253e00840b486891fca4bc42b5838b034a185430981a1068a05a4809823d03da0884011909305fa07040b88ddd1a3e399475a8e951d4e39341a384ef034e10f427181948043018c0018083047a161c06d83f700420b44372806111a20bac1a28e81095e376a010c083047a161c1c5815f0ac615f400c92e9235a0b6411d829f00420a9419a8d1f0ce637846d480511b9d02565278a5f14ae076c528402180420632041c063000600641cc839721164bc48e182050002025415c85190dca00ea024d14104b20712001c019010608f42c3838f1b8a036c001838d040a158c02492e9013a00a480682c2813b08f406d8095868a0442041c07b0ac6007c0b0823d01b606cc0cc80f3019e3762031c3790ac6018c0248083071a4032041c06325d2158c1e2808311ae13da041c38d06f1018e238801921164bc497484ed2386018c0d583451991018e238801921164bc427691c325d202a410983d500360284664403b8a7a331c01d81128093455c8e7404581c603a201dc0e7190900c61d180c68033158c00f8fdb0d3a0114258803b25d20064018866d0002414c26a8ddb0362050c17d82fd020e1d34129821f23a204547b8404580764ba47ed869d003200c43368563003e04fc0828121020e0bec096803280773f6c34e803b11d2403201dd2e91fb61a7400c80310ac612c444092e91fb61a7400c80310cda158c00f8001113e00ec6ed818903620a2c0a182fa8077158c00f8fdb0d3a227c03892e9003200c43378b0107ce000401d8189036204840a186bb029a0454211917d025d00ee44f80010ae2339474a8eb71d6a3b0c01d8367074a41146ee87310142399418486a90bee0da2018c0450092048c80684b10b8e227c2d581891d6d00667ed869d0cda158c00f83350662048409c8123050e050c08a82cb05fd00560dd87c30955004e07f816b09f1002611280091996392c112838b072200540048ccd1eb6004c656801918be1e6431e8031089205e4029c69d21060d3a018ccbf0aee449c160879f00c63e1c29484c503b23302004c0150722))) (q (q (ReplayFast.packedGroup 6 0x67c87a85d9002600cc89d83df0095005648280090956005400b9179006609140094017802a0064003800909564c1c1ea85d9260a0db41b78205207a49c423f9241070e036c00b4019802a00640198013920a0004001801301fe107c47a4019800e241400484ab07aa00649828245006500662388007001212ac1b6836f040a00647be8b3b084a109c01792ed070a02ec106850c803311c400bc007001212ac1b6836f040a40f41cd9271084a00bc3728242802b2414003800909560dbc0028015002e11c411e83311176082410388db03a601f40b980a9037e006c10980a10891005e00484ab047a0ae40008005066222ec104820711b6005c0e9803a802b002400c8335053200740a98147047a19fc00a401d800e002419a84ab06de098c11e833100ee19fc0a783428033001c00484ab07aa0dbc94f8205000a05f419a82810f0e032c025819f0346128c00e842f02e200bc9384009801208f2007c0c5099e228c293847909e900260048007000a0f8c1b68003041e43d424d80070012083c2e388c706da006489d829301d20cc40cc90128013003c0048007000a0f8c11e8019066a048433f80210a6e026444581c508f90086004800700320cc41b7817d001e09f494f80010006001417f81990d6a236404e811e803300040018005003221c40db80d5033a0c846ed4019800e00141f1836d000646647f68537013203dc98386bb207a4902005c0010006043c201800a801f08f4003836f0012034c0aa827d02a205641cb8145000a0f8c1028001000612dc5df800f008e00140ac8885028a0554102852d056e04e433f88a100ce06fa007c51106ca01ca004c905253e0814000800300120ae406f800f07220e3427e82f3167210bc14c83350429003e00480010006037c04e85b30013081400c802b006200a4007803510ba00640108031005611c4014800f006a0024169803311b60d62004c005000238b46648c8701ce03c409480c3001100d615288d8801f04d410286c1056e18ec0078171219d00c600c802b0042000c1cb8fbb253e081400081351fbe0adc21782f3093e18ec013402b86c201a401882d104c9008600c802107220e3459d402188fe01dc00c82d1066a166200cc0190056001c1b7929f040a0004002847f24e21b941c3803b00422cb40bb40218002000c31d8020805708141c8838d167100661b0801900d20e4401882d9005600d41c8800500ea010c0884035800a001c1f1800323321ad401a82f3035900d60019199253e025c43e402b80f2001c1b7929f00062cb406e811b002206cc217822d11760a6a00cc01905b2236401440198052006446c40298002000c04e80268033001c1358019000a32b41f180031a5a3a0401480970056121471680b51c3500ae003800507c6000400191990d6a0362014c15f07ee08c41fe4019800200141cb86e500763a040df4017854e026a008c0550365003e19782e6801302ac048807f0822060a003c02b006a005c16880050052014400380110012228401980710aae0c840078ae8801300d400b800705a2002423890cb006a005c004802905ae039400380710602000c01582b9000a112405082ab0199004600384ed0011001e01a8029002e0b5c0048007071a081493884f6800f01a420a8035002e0b4400180290002070c16b8011253e01e403d815b02aa014401580090572006400281c700e244cc39487210dc21b5c7db87170962001c08e840f0fe6147c08482ab063a1ad40228ddb03f208b41a1803c8053000c01a801705ae00a40088000805300ac01a801705a200242388001006e0e5c3728028806f001400c8cf300020aec0204017847a00dc00b8334806f00dc00b823b0065005e2b28017006e13ec34e82bd091500de00c800519e608f401a800300a20ae401b87d300e2159400282ab009a12ec1918335197900de2b2805101460c5c25d83350962376a00bc019000a005c6798001006e000c0814037840a00d401f800908e200dc16c801700520194029823b0a3200ca01bc00908e2458a00bc001007e000c038804d002e00dc0048471073200d48b182d908ae3df427b4037806e34ca00bc04d001211c48b180170021013640a80a4807f00d4004847102aa0524001803f071a0004102916308da00440208305024901060048019000a018c2fa8e3307a20f0c67f403f800600d406b800080130064002804119e6010400c800519f20134000800906c600fc020404d800201ac026838b006a0584180804100324c64081811901f600a423f81d708ba00d415c80610022097c3908fb70e4a1f1434985510aca04243e380c901664234053406b809a0e2c01a816100820064168800100d606d4014819080d712ec01fc019096200fa030c483009b0064020800519f1010601a80510572107a01fc00504b500f604082e3010d00d60e38005003200d4063835b00a2000c000850b02c6004489987290f12134c09540358006000400c80050ef622c40b1800109ce0814004852e8033000c00c4029800a013200cc019005100b608281c480530aac00040198052000c00c8001000a00d40168102806b001443889030d3a22ec002887112061a7494f80d110f900a6001854a80330014001854b10e2000422c801902b608f40a481611206083c25b869d00220ee403580828033000c00080051502) (ReplayFast.packedGroup 4 0x241f2882f040a4bf41f084ab092e0ecc007929f00060e641c9913f00f2192426884dd05ea170c0058013002206cc8228025045a21f443881ac8027000400180bf1b89002e10282b90fc6002a007c00f04fa001c002800907ca0f841028001000620bc255802700260ecc00a83990fb601ec03c9045027207544614015800e001400483e5105e0814007827d25fa0f8425584970006000401380c502da0efc2b88015002e055c0ae838f00ae052c81b843b163a008c04985f70072088411682311c6602dc02e87d90aa5005e00180f2802b003c13e80090026000c0038001004e00141f2882f057205840ac804f0225004e0028205003e06fa007c007000a00241f283e1000612ac24b800f25ce158424184e7073244fc09d802c801f000c0038001004e001400483e5095620bc2cd8205118e4bf489f8015002604d400740158b8e231c003800500120f841f284ab0766000c00080270b36081489f8013001e217416882b504aa3eec0e283948027171c003800507ca0f8494f820509fe004c134827f009201641ca4013800e00141f283e1092e0ec498388772276236c82184a8801f13e400780848013001c1b68905001212ac1ea8015049606a40cf90f50bb2171c0098471048a4c3c0194013800e0db4482800909560f5400a824b0352)) (q (ReplayFast.packedGroup 2 0x60088483000e001400483e5105e081497e83e10956125c1d981c70002000c0098017029601541168a810019004e008848308e2001c002800907ca20bc10292fd07c212ac24b83b3001e4a7c000800302c20fdc0ac839500be03041188389045a231c43e80b902de016c07881ad100225ca008c007000a) (ReplayFast.packedGroup 1 0x5e420a8007000a00241f283e10956125c1d9882f001e081400192fd0022120c00082b90016005c0a5823100a9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26081 : (runProg 6 (evenMask 217) (s26081,get4 s26081 0) p26081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h46 h48 h76 h78 h82 h84 h86 h88 h96 h100 h104 h106 h116 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4016,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1046,(R Z5136 u78 78),Z1046,Z1046⟩,⟨(R u48 Z2038 48),(R (R Z6192 u18 18) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3096,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z200 1),(R Z4310 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1315,(R (R Z5262 u84 84) u96 96),Z1315,Z1315⟩,⟨(R u76 Z2278 76),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3260 127),Z7677,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4626,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1500,Z5429,Z1500,Z1500⟩,⟨(R u49 Z2596 49),(R Z7017 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3539,(R Z7793 u46 46),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z660 79),(R Z4851 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1797 100),(R Z5752 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2920 49),(R (R Z7180 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4156 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R (R Z5172 u78 78) u106 106),Z1129,Z1129⟩,⟨Z2107,(R Z6424 u104 104),Z2107,Z2107⟩,⟨(R u63 Z3128 63),(R (R (R Z7283 u18 18) u46 46) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z261,Z4366,Z261,Z261⟩,⟨Z1343,(R (R Z5295 u84 84) u106 106),Z1343,Z1343⟩,⟨Z2345,Z6847,Z2345,Z2345⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7713 u104 104),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u76 Z488 76),Z4684,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1516,Z5557,Z1516,Z1516⟩,⟨(R Z2671 u36 36),(R (R Z7043 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3614,(R Z7822 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z743 79),(R Z4886 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1886,(R Z5820 u106 106),Z1886,Z1886⟩,⟨Z2976,(R (R (R Z7199 u18 18) u82 82) u116 116),Z2976,Z2976⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4206 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5202 u84 84) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2150,Z6612,Z2150,Z2150⟩,⟨Z3192,Z7361,Z3192,Z3192⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4460,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1399,(R Z5339 u86 86),Z1399,Z1399⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R Z6909 u18 18) u82 82),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3353,(R Z7734 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z557 79),(R Z4767 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5601 u96 96) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2769,Z7112,Z2769,Z2769⟩,Z3647⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R (R Z5066 u78 78) u84 84) u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1925,(R (R Z5964 u18 18) u82 82),Z1925,Z1925⟩,⟨Z3009,(R (R Z7230 u18 18) u82 82),Z3009,Z3009⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4260 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1282,(R Z5235 u84 84),Z1282,Z1282⟩,⟨Z2224,Z6719,Z2224,Z2224⟩,⟨(R Z3229 u118 118),(R Z7613 u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z354,(R Z4522 u96 96),Z354,Z354⟩,⟨Z1470,(R (R Z5372 u86 86) u96 96),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z6980 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R Z7755 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z611 76),(R Z4797 u86 86),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1712,Z5706,Z1712,Z1712⟩,⟨(R u127 Z2837 127),Z7146,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3703⟩,⟨⟨Z960,(R (R Z5086 u78 78) u86 86),Z960,Z960⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6104 u18 18) u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z3050 127),(R (R Z7247 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4028,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1064,(R (R (R Z5141 u78 78) u96 96) u106 106),Z1064,Z1064⟩,⟨(R u48 Z2045 48),(R (R (R Z6205 u18 18) u82 82) u104 104),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3109,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z221 65),(R Z4326 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,(R (R Z5267 u84 84) u96 96),Z1321,Z1321⟩,⟨Z2313,(R (R (R Z6761 u18 18) u82 82) u116 116),Z2313,Z2313⟩,⟨(R u63 Z3265 63),(R Z7684 u46 46),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4637,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1504,(R Z5521 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2632 113),Z7026,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3557,(R (R Z7800 u104 104) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R Z693 u46 46),(R Z4858 u96 96),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1817,Z5793,Z1817,Z1817⟩,⟨(R u113 Z2943 113),(R (R (R Z7185 u18 18) u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4168 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1154 u24 24),(R Z5180 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2125,Z6540,Z2125,Z2125⟩,⟨(R u63 Z3140 63),(R (R (R (R Z7287 u18 18) u46 46) u82 82) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z268,Z4390,Z268,Z268⟩,⟨Z1375,(R Z5305 u84 84),Z1375,Z1375⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6870 u46 46),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3320,(R Z7720 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z524 15),Z4708,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1520,Z5564,Z1520,Z1520⟩,⟨(R u49 Z2706 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,(R (R (R Z7828 u46 46) u104 104) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z747 79),Z4892,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,Z5829,Z1897,Z1897⟩,⟨Z2981,(R (R Z7216 u18 18) u82 82),Z2981,Z2981⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4224 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R (R Z5207 u84 84) u86 86),Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R Z6636 u104 104),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3203 u46 46),Z7387,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4470 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1407,(R Z5354 u86 86),Z1407,Z1407⟩,⟨(R u49 Z2515 49),(R (R (R Z6913 u18 18) u46 46) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R Z7741 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z599 76),(R Z4775 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1629,Z5623,Z1629,Z1629⟩,⟨Z2776,(R Z7121 u104 104),Z2776,Z2776⟩,Z3663⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5071 u78 78) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1931,Z6008,Z1931,Z1931⟩,⟨(R Z3015 u106 106),(R (R (R Z7235 u18 18) u82 82) u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3864⟩⟩,⟨⟨⟨Z141,(R (R Z4270 u86 86) u96 96),Z141,Z141⟩,⟨Z1287,(R Z5245 u84 84),Z1287,Z1287⟩,⟨Z2237,Z6738,Z2237,Z2237⟩,⟨(R u63 Z3241 63),Z7642,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4542 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1480,(R Z5389 u86 86),Z1480,Z1480⟩,⟨(R u113 Z2538 113),Z6993,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R Z7759 u46 46),Z3465,Z3465⟩⟩,⟨⟨(R u76 Z615 76),(R Z4815 u96 96),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1736 u36 36),(R Z5722 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2847 127),Z7158,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3710⟩,⟨⟨(R Z965 u84 84),(R Z5106 u78 78),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1978,Z6140,Z1978,Z1978⟩,⟨(R u127 Z3061 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4048,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1071 u86 86),(R Z5157 u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2084,(R (R (R Z6220 u18 18) u46 46) u82 82),Z2084,Z2084⟩,⟨(R Z3118 u116 116),(R (R (R (R Z7274 u18 18) u46 46) u82 82) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4342 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,(R Z5282 u84 84),Z1330,Z1330⟩,⟨(R (R Z2319 u46 46) u47 47),Z6819,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7691,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4644,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1508,(R Z5533 u96 96),Z1508,Z1508⟩,⟨(R u113 Z2636 113),Z7030,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,Z7807,Z3572,Z3572⟩⟩,⟨⟨(R Z697 u46 46),Z4873,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u100 Z1859 100),(R Z5799 u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2953 113),(R (R Z7191 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3767⟩⟩,⟨⟨⟨Z35,(R Z4186 u78 78),Z35,Z35⟩,⟨(R u88 Z1161 88),(R (R Z5193 u84 84) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),(R Z6564 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z273,Z4422,Z273,Z273⟩,⟨Z1389,(R Z5325 u86 86),Z1389,Z1389⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6895,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3324,(R Z7724 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4751 u78 78) u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5572,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2738 113),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R Z7833 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z751 79),Z4903,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,(R Z5842 u106 106),Z1905,Z1905⟩,⟨Z2989,(R (R (R Z7220 u18 18) u82 82) u104 104),Z2989,Z2989⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4232 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1261,(R (R Z5224 u84 84) u96 96),Z1261,Z1261⟩,⟨Z2189,(R Z6660 u46 46),Z2189,Z2189⟩,⟨Z3215,(R Z7450 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z335 79),(R Z4486 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u76 Z1423 76),(R Z5362 u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2525 113),Z6920,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z7746 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z603 76),(R Z4782 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5654 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,(R Z7126 u118 118),Z2806,Z2806⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5076 u78 78) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1940,Z6064,Z1940,Z1940⟩,⟨(R u63 Z3024 63),(R (R Z7239 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4288 u86 86) u106 106),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1292,(R Z5250 u84 84),Z1292,Z1292⟩,⟨Z2242,(R (R Z6748 u18 18) u82 82),Z2242,Z2242⟩,⟨(R u127 Z3250 127),(R Z7649 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4596 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1491,(R Z5396 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2543 49),(R Z6997 u46 46),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3503,(R Z7765 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z621 15),Z4824,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1754 100),(R Z5730 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2859,(R Z7163 u46 46),Z2859,Z2859⟩,Z3729⟩,⟨⟨Z978,(R Z5114 u78 78),Z978,Z978⟩,⟨Z2022,(R Z6156 u46 46),Z2022,Z2022⟩,⟨Z3071,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3071,Z3071⟩,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4130 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1085,(R Z5163 u78 78),Z1085,Z1085⟩,⟨Z2093,(R (R Z6232 u18 18) u82 82),Z2093,Z2093⟩,⟨(R Z3122 u116 116),(R (R Z7278 u18 18) u82 82),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4350,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1338 u82 82),(R Z5289 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2339,(R Z6827 u118 118),Z2339,Z2339⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7695 u118 118),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z478,(R Z4664 u106 106),Z478,Z478⟩,⟨Z1512,(R Z5541 u96 96),Z1512,Z1512⟩,⟨Z2658,(R (R Z7038 u18 18) u82 82),Z2658,Z2658⟩,⟨Z3594,(R Z7814 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z731 15),Z4877,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5805,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2961,(R (R (R Z7195 u18 18) u82 82) u104 104),Z2961,Z2961⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4191 u84 84) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1181,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1181,Z1181⟩,⟨Z2140,Z6584,Z2140,Z2140⟩,⟨(R u127 Z3165 127),(R Z7341 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z295 u78 78),Z4440,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1394,(R Z5331 u86 86),Z1394,Z1394⟩,⟨(R u48 (R (R Z2475 u46 46) u47 47) 48),(R (R Z6904 u18 18) u82 82),(R u48 (R (R Z2475 u46 46) u47 47) 48),(R u48 (R (R Z2475 u46 46) u47 47) 48)⟩,⟨Z3335,(R (R Z7730 u116 116) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4757 u78 78) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5584,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2750 u118 118),Z7063,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3641,(R (R Z7850 u46 46) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5061 u78 78) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1920,Z5872,Z1920,Z1920⟩,⟨Z2998,(R (R Z7226 u18 18) u82 82),Z2998,Z2998⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4250 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1267,(R Z5229 u84 84),Z1267,Z1267⟩,⟨(R Z2210 u47 47),(R Z6684 u118 118),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3224 u118 118),(R Z7575 u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4504,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5367 u86 86) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2529 113),(R Z6975 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,(R (R Z7750 u46 46) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z607 76),(R Z4790 u86 86),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5661 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2823 63),(R Z7133 u46 46),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3690⟩,⟨⟨Z922,(R (R (R Z5081 u78 78) u86 86) u106 106),Z922,Z922⟩,⟨Z1959,Z6080,Z1959,Z1959⟩,⟨(R u63 Z3036 63),(R (R Z7243 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4302 u86 86),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1300,(R Z5257 u84 84),Z1300,Z1300⟩,⟨(R u48 Z2254 48),(R (R Z6753 u18 18) u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3254 127),(R Z7668 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z406,Z4612,Z406,Z406⟩,⟨Z1495,(R (R Z5402 u86 86) u106 106),Z1495,Z1495⟩,⟨(R u49 Z2549 49),Z7011,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,Z7782,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z656 79),(R Z4838 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1786 u36 36),(R (R Z5737 u96 96) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2883 u24 24),(R (R Z7176 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3738⟩,⟨⟨Z1023,(R (R Z5127 u78 78) u96 96),Z1023,Z1023⟩,⟨(R Z2028 u104 104),(R (R Z6176 u18 18) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3087,(R (R (R Z7261 u18 18) u46 46) u82 82),Z3087,Z3087⟩,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4020,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1048,(R Z5137 u78 78),Z1048,Z1048⟩,⟨(R u48 Z2039 48),(R (R Z6196 u18 18) u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3100,(R (R Z7266 u18 18) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z201 1),Z4314,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1317,(R (R Z5263 u84 84) u96 96),Z1317,Z1317⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z6758 u18 18) u82 82),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u127 Z3261 127),(R Z7678 u46 46),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4628,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1501,Z5473,Z1501,Z1501⟩,⟨(R u49 Z2597 49),(R (R Z7018 u46 46) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,(R Z7797 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4852 u96 96) u106 106),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u100 Z1798 100),(R Z5789 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2921 49),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4158 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1141,(R (R Z5175 u78 78) u106 106),Z1141,Z1141⟩,⟨Z2108,Z6428,Z2108,Z2108⟩,⟨(R u63 Z3136 63),(R (R (R Z7284 u18 18) u82 82) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z262,Z4368,Z262,Z262⟩,⟨Z1366,(R (R Z5296 u84 84) u106 106),Z1366,Z1366⟩,⟨Z2347,(R Z6863 u104 104),Z2347,Z2347⟩,⟨Z3317,(R Z7717 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z499 76),Z4692,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1517,Z5558,Z1517,Z1517⟩,⟨(R Z2672 u36 36),(R (R Z7044 u18 18) u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3615,(R (R Z7824 u104 104) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z744 79),(R Z4887 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1892,(R Z5821 u106 106),Z1892,Z1892⟩,⟨Z2977,(R (R (R Z7200 u18 18) u82 82) u118 118),Z2977,Z2977⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4208 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5203 u84 84) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2151,(R Z6616 u46 46),Z2151,Z2151⟩,⟨Z3195,(R Z7363 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z300,Z4462,Z300,Z300⟩,⟨Z1401,(R (R Z5341 u86 86) u96 96),Z1401,Z1401⟩,⟨(R u49 Z2509 49),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,Z7736,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4768 u84 84) u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5606 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2773,(R Z7115 u116 116),Z2773,Z2773⟩,Z3649⟩,⟨⟨(R u15 Z766 15),(R (R Z5067 u78 78) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1927,Z5980,Z1927,Z1927⟩,⟨(R Z3012 u106 106),(R (R (R Z7231 u18 18) u82 82) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4262 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1283,(R (R Z5236 u84 84) u96 96),Z1283,Z1283⟩,⟨Z2230,Z6720,Z2230,Z2230⟩,⟨(R u63 Z3234 63),Z7638,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z357,(R Z4524 u96 96),Z357,Z357⟩,⟨Z1471,(R Z5382 u86 86),Z1471,Z1471⟩,⟨(R u113 Z2535 113),Z6981,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,(R Z7756 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z612 76),(R Z4798 u86 86),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1733 u36 36),Z5707,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u127 Z2840 127),Z7151,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3704⟩,⟨⟨Z961,(R (R Z5087 u78 78) u86 86),Z961,Z961⟩,⟨(R (R Z1974 u104 104) u118 118),Z6108,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z3051 127),(R (R Z7248 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4032,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1065,(R (R Z5145 u78 78) u96 96),Z1065,Z1065⟩,⟨(R u48 Z2050 48),(R (R (R Z6208 u18 18) u82 82) u104 104),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3110,(R (R Z7271 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z225 65),Z4334,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1324,(R Z5277 u84 84),Z1324,Z1324⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R (R Z6762 u18 18) u82 82) u118 118),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u63 Z3266 63),(R (R Z7685 u116 116) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4638,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1505,Z5529,Z1505,Z1505⟩,⟨(R u113 Z2633 113),(R Z7027 u46 46),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,(R (R Z7801 u104 104) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R Z694 u46 46),Z4868,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u100 Z1846 100),Z5794,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2946 113),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4172 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1156 88),(R Z5181 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),(R Z6544 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3151 127),(R (R (R (R Z7288 u18 18) u46 46) u82 82) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z269,(R Z4396 u106 106),Z269,Z269⟩,⟨Z1376,(R Z5310 u84 84),Z1376,Z1376⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6873,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3321,(R Z7721 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z525 15),Z4724,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1533,(R Z5566 u106 106),Z1533,Z1533⟩,⟨(R u49 Z2707 49),(R (R Z7048 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,(R (R Z7829 u46 46) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z748 79),Z4895,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,Z5835,Z1899,Z1899⟩,⟨Z2984,(R (R Z7217 u18 18) u82 82),Z2984,Z2984⟩,Z3813⟩⟩,⟨⟨⟨Z88,(R (R Z4225 u84 84) u106 106),Z88,Z88⟩,⟨Z1236,(R Z5213 u84 84),Z1236,Z1236⟩,⟨(R Z2158 u46 46),(R (R Z6640 u46 46) u104 104),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3209,Z7391,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z328 79),Z4480,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1409,(R Z5355 u86 86),Z1409,Z1409⟩,⟨(R u49 Z2518 49),(R (R (R Z6914 u18 18) u82 82) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3373,Z7742,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z600 76),(R Z4776 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1630 u24 24),Z5626,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2777,Z7123,Z2777,Z2777⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5072 u78 78) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,(R Z6016 u46 46),Z1934,Z1934⟩,⟨(R Z3016 u106 106),(R (R (R Z7236 u18 18) u82 82) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3866⟩⟩,⟨⟨⟨Z147,(R Z4278 u86 86),Z147,Z147⟩,⟨Z1288,(R Z5246 u84 84),Z1288,Z1288⟩,⟨Z2238,Z6742,Z2238,Z2238⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7645 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4550 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1481,(R (R Z5390 u86 86) u106 106),Z1481,Z1481⟩,⟨(R u113 Z2540 113),(R Z6994 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3467,(R Z7761 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u76 Z616 76),Z4817,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1737,(R Z5723 u96 96),Z1737,Z1737⟩,⟨(R u127 Z2849 127),(R Z7159 u46 46),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3718⟩,⟨⟨(R Z966 u84 84),(R (R Z5108 u78 78) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1989,(R Z6144 u104 104),Z1989,Z1989⟩,⟨(R u127 Z3062 127),(R (R Z7252 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3946 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4122 u78 78) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u86 86),(R (R Z5158 u78 78) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2086,(R (R (R Z6224 u18 18) u82 82) u116 116),Z2086,Z2086⟩,⟨(R Z3119 u116 116),(R (R (R (R Z7275 u18 18) u82 82) u104 104) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4344 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1333,(R Z5283 u84 84),Z1333,Z1333⟩,⟨Z2326,(R Z6822 u104 104),Z2326,Z2326⟩,⟨(R u63 Z3271 63),Z7692,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4648,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1509,(R (R Z5535 u96 96) u106 106),Z1509,Z1509⟩,⟨(R Z2645 u116 116),(R (R Z7032 u46 46) u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3575,(R Z7810 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z726 15),Z4874,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5800 u106 106),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u113 Z2955 113),(R (R Z7192 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4188 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),(R (R Z5194 u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,Z6568,Z2135,Z2135⟩,⟨(R u127 Z3162 127),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z277,(R Z4426 u96 96),Z277,Z277⟩,⟨Z1390,(R Z5327 u86 86),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6900,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z7726,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4752 u78 78) u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5574,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u113 Z2739 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,(R Z7839 u46 46),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5057 u78 78) u84 84) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1906,(R Z5850 u106 106),Z1906,Z1906⟩,⟨Z2990,(R (R Z7222 u18 18) u82 82),Z2990,Z2990⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4236 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1262,(R Z5226 u84 84),Z1262,Z1262⟩,⟨Z2191,(R Z6668 u118 118),Z2191,Z2191⟩,⟨Z3216,Z7452,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z340 79),(R Z4488 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1424,(R (R Z5364 u86 86) u96 96),Z1424,Z1424⟩,⟨(R u113 Z2526 113),Z6921,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,Z7747,Z3392,Z3392⟩⟩,⟨⟨(R u76 Z604 76),(R Z4783 u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5655 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2814 63),Z7127,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5077 u78 78) u86 86) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1943,Z6068,Z1943,Z1943⟩,⟨(R u63 Z3025 63),(R (R Z7240 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4290 u86 86),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1294,(R (R Z5251 u84 84) u106 106),Z1294,Z1294⟩,⟨(R u48 Z2243 48),(R (R Z6749 u18 18) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3251 127),(R Z7650 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4600,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1492,(R (R Z5397 u86 86) u106 106),Z1492,Z1492⟩,⟨(R u49 Z2544 49),(R Z6999 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R Z7776 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z622 15),(R Z4827 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1763 u106 106),(R Z5731 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2860,(R Z7169 u46 46),Z2860,Z2860⟩,Z3732⟩,⟨⟨Z979,(R (R Z5116 u78 78) u96 96),Z979,Z979⟩,⟨(R Z2024 u104 104),(R Z6164 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3080,(R (R Z7256 u18 18) u82 82),Z3080,Z3080⟩,(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4138 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1086,(R Z5164 u78 78),Z1086,Z1086⟩,⟨Z2095,Z6312,Z2095,Z2095⟩,⟨(R Z3123 u116 116),(R (R (R Z7279 u18 18) u46 46) u82 82),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z244,Z4352,Z244,Z244⟩,⟨(R Z1339 u82 82),(R Z5290 u84 84),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2340,(R Z6832 u104 104),Z2340,Z2340⟩,⟨(R u127 Z3291 127),Z7696,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4668 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1513,Z5551,Z1513,Z1513⟩,⟨Z2665,(R (R Z7040 u18 18) u82 82),Z2665,Z2665⟩,⟨Z3595,(R (R Z7815 u116 116) u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z732 15),Z4880,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z5808,Z1871,Z1871⟩,⟨Z2965,(R (R Z7196 u18 18) u82 82),Z2965,Z2965⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4194 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1218 88),(R (R Z5199 u84 84) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2144,Z6600,Z2144,Z2144⟩,⟨(R u127 Z3166 127),(R Z7351 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4444 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1395,(R (R Z5333 u86 86) u106 106),Z1395,Z1395⟩,⟨(R u48 (R (R Z2476 u46 46) u47 47) 48),(R (R Z6905 u18 18) u82 82),(R u48 (R (R Z2476 u46 46) u47 47) 48),(R u48 (R (R Z2476 u46 46) u47 47) 48)⟩,⟨Z3341,(R Z7731 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z551 79),(R Z4759 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5586,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2761,Z7067,Z2761,Z2761⟩,⟨Z3642,(R (R Z7852 u116 116) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5062 u78 78) u84 84) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1922,(R (R Z5886 u18 18) u82 82),Z1922,Z1922⟩,⟨Z3002,(R (R Z7227 u18 18) u82 82),Z3002,Z3002⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4252 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1268,(R Z5232 u84 84),Z1268,Z1268⟩,⟨(R Z2212 u47 47),(R (R Z6696 u46 46) u118 118),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3225 u118 118),(R Z7585 u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4510,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,(R (R Z5368 u86 86) u96 96),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6977,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,(R (R Z7752 u104 104) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u76 Z608 76),(R Z4791 u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5662 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2824 63),Z7136,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3691⟩,⟨⟨Z937,(R (R Z5082 u78 78) u86 86),Z937,Z937⟩,⟨Z1968,Z6084,Z1968,Z1968⟩,⟨(R u63 Z3037 63),(R (R (R Z7244 u18 18) u46 46) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4304 u86 86),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1301,(R (R Z5259 u84 84) u96 96),Z1301,Z1301⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z6754 u18 18) u82 82),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3255 127),(R (R Z7669 u46 46) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4620,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1496,(R Z5406 u86 86),Z1496,Z1496⟩,⟨(R u113 Z2575 113),(R Z7012 u46 46),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R Z7783 u46 46),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z657 79),Z4840,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1788 u36 36),(R Z5744 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2884 u24 24),(R (R Z7177 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3739⟩,⟨⟨Z1025,(R Z5129 u78 78),Z1025,Z1025⟩,⟨Z2029,(R (R Z6184 u18 18) u82 82),Z2029,Z2029⟩,⟨Z3091,(R (R (R Z7262 u18 18) u82 82) u116 116),Z3091,Z3091⟩,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4022 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,(R (R Z5139 u78 78) u96 96),Z1049,Z1049⟩,⟨Z2040,(R (R Z6200 u18 18) u82 82),Z2040,Z2040⟩,⟨Z3101,(R (R (R Z7268 u18 18) u46 46) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z213 1),Z4320,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1318,(R (R Z5265 u84 84) u96 96),Z1318,Z1318⟩,⟨Z2295,(R (R Z6759 u18 18) u82 82),Z2295,Z2295⟩,⟨(R u127 Z3263 127),(R (R Z7682 u46 46) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4630,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1502,(R Z5510 u96 96),Z1502,Z1502⟩,⟨(R u49 Z2598 49),(R (R Z7020 u104 104) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3543,(R Z7798 u104 104),Z3543,Z3543⟩⟩,⟨⟨Z676,(R Z4856 u96 96),Z676,Z676⟩,⟨(R u100 Z1799 100),Z5790,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2932 49),(R (R Z7183 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4160 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,(R (R Z5176 u78 78) u106 106),Z1142,Z1142⟩,⟨Z2121,Z6448,Z2121,Z2121⟩,⟨(R u63 Z3137 63),(R (R (R Z7285 u18 18) u82 82) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z263,Z4370,Z263,Z263⟩,⟨Z1369,(R (R Z5297 u84 84) u106 106),Z1369,Z1369⟩,⟨Z2382,(R (R Z6867 u104 104) u118 118),Z2382,Z2382⟩,⟨Z3318,Z7718,Z3318,Z3318⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4698,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1518,(R Z5559 u106 106),Z1518,Z1518⟩,⟨(R Z2673 u36 36),(R (R Z7045 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3616,(R (R Z7825 u104 104) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z745 79),(R Z4888 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1894,Z5825,Z1894,Z1894⟩,⟨Z2978,(R (R Z7201 u18 18) u82 82),Z2978,Z2978⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4210 u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5205 u84 84) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2152,Z6628,Z2152,Z2152⟩,⟨(R Z3200 u46 46),Z7369,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z308 15),Z4466,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1403,(R Z5350 u86 86),Z1403,Z1403⟩,⟨(R u49 Z2510 49),(R (R Z6911 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R Z7737 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z594 76),(R Z4771 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1627 u24 24),Z5617,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2774,Z7117,Z2774,Z2774⟩,Z3651⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z5068 u78 78) u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1928,Z6000,Z1928,Z1928⟩,⟨Z3013,(R (R Z7233 u18 18) u82 82),Z3013,Z3013⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4266 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1285,(R Z5238 u84 84),Z1285,Z1285⟩,⟨Z2235,(R Z6724 u104 104),Z2235,Z2235⟩,⟨(R u63 Z3237 63),(R Z7639 u46 46),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z364,(R (R Z4526 u96 96) u106 106),Z364,Z364⟩,⟨Z1478,(R (R Z5383 u86 86) u106 106),Z1478,Z1478⟩,⟨(R u113 Z2536 113),(R Z6988 u46 46),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,(R Z7757 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u76 Z613 76),Z4804,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1734 u36 36),(R Z5717 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u127 Z2841 127),(R Z7152 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3706⟩,⟨⟨Z962,(R Z5103 u78 78),Z962,Z962⟩,⟨(R (R Z1976 u104 104) u118 118),Z6132,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z3056 127),(R (R Z7249 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4042,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1069,(R (R Z5146 u78 78) u96 96),Z1069,Z1069⟩,⟨(R Z2053 u36 36),(R (R Z6212 u18 18) u82 82),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3113,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z226 65),Z4336,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1326,(R (R Z5278 u84 84) u106 106),Z1326,Z1326⟩,⟨(R (R Z2317 u46 46) u47 47),(R (R Z6763 u18 18) u82 82),(R (R Z2317 u46 46) u47 47),(R (R Z2317 u46 46) u47 47)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7686 u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4640,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1506,Z5530,Z1506,Z1506⟩,⟨(R u113 Z2634 113),(R Z7028 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,(R Z7802 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R Z695 u46 46),(R Z4869 u106 106),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u100 Z1848 100),Z5795,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2947 113),(R (R Z7187 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4178 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1158 88),(R Z5191 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),Z6548,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3152 127),(R (R (R Z7289 u18 18) u46 46) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z270,Z4401,Z270,Z270⟩,⟨Z1381,(R Z5312 u84 84),Z1381,Z1381⟩,⟨(R (R Z2398 u78 78) u112 112),(R (R Z6884 u18 18) u82 82),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3322,Z7722,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z530 15),Z4728,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5570 u106 106),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u49 Z2717 49),(R (R (R Z7049 u18 18) u46 46) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3620,(R (R (R Z7830 u104 104) u116 116) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z749 79),Z4896,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,(R Z5840 u106 106),Z1900,Z1900⟩,⟨Z2986,(R (R Z7218 u18 18) u82 82),Z2986,Z2986⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4226 u84 84) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1259,(R Z5222 u84 84),Z1259,Z1259⟩,⟨(R Z2159 u46 46),(R (R Z6648 u104 104) u118 118),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3210,(R Z7440 u46 46),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z331 79),Z4482,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1412,(R (R Z5356 u86 86) u106 106),Z1412,Z1412⟩,⟨(R u49 Z2522 49),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3375,(R Z7744 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4777 u84 84) u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1631 u24 24),Z5630,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2778,(R Z7124 u46 46),Z2778,Z2778⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5074 u78 78) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1936,(R Z6024 u118 118),Z1936,Z1936⟩,⟨(R Z3017 u106 106),(R (R Z7237 u18 18) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4282 u86 86),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1289,(R (R Z5247 u84 84) u96 96),Z1289,Z1289⟩,⟨Z2240,(R Z6746 u118 118),Z2240,Z2240⟩,⟨(R u127 Z3248 127),Z7646,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4590,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1482,(R Z5394 u86 86),Z1482,Z1482⟩,⟨Z2541,Z6995,Z2541,Z2541⟩,⟨Z3498,Z7762,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z617 76),Z4818,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u100 Z1750 100),(R Z5724 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u127 Z2850 127),(R Z7160 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3719⟩,⟨⟨(R Z967 u84 84),(R Z5112 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2001 u47 47),Z6148,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3063 127),(R (R (R Z7253 u18 18) u46 46) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4124 u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1074 u86 86),(R Z5159 u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2087,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2087,Z2087⟩,⟨Z3120,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z237 65),Z4346,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1335 u82 82),(R Z5284 u84 84),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2327,(R Z6825 u46 46),Z2327,Z2327⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7693 u46 46),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z455,(R Z4652 u106 106),Z455,Z455⟩,⟨Z1510,(R Z5539 u96 96),Z1510,Z1510⟩,⟨Z2652,(R Z7035 u116 116),Z2652,Z2652⟩,⟨Z3581,Z7811,Z3581,Z3581⟩⟩,⟨⟨(R u15 Z727 15),Z4875,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5801 u106 106),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2956 113),(R (R Z7193 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4189 u84 84) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R (R Z5195 u84 84) u86 86),Z1167,Z1167⟩,⟨Z2138,(R Z6576 u104 104),Z2138,Z2138⟩,⟨(R u127 Z3163 127),(R Z7336 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z286,Z4436,Z286,Z286⟩,⟨Z1392,(R Z5328 u86 86),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6901 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R (R Z7728 u46 46) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4754 u78 78),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5575,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2744 113),Z7058,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,(R (R Z7843 u46 46) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5059 u78 78) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1918,(R Z5851 u106 106),Z1918,Z1918⟩,⟨Z2992,(R (R (R Z7224 u18 18) u82 82) u116 116),Z2992,Z2992⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4242 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1264,(R Z5227 u84 84),Z1264,Z1264⟩,⟨Z2203,Z6672,Z2203,Z2203⟩,⟨Z3219,(R Z7469 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z341 79),Z4494,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1430 76),(R (R Z5365 u86 86) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2527 113),Z6972,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z7748 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u76 Z605 76),(R Z4785 u86 86),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5656 u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2815 63),Z7131,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5079 u78 78) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1955,Z6072,Z1955,Z1955⟩,⟨(R u63 Z3030 63),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4294 u86 86),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1295,(R Z5255 u84 84),Z1295,Z1295⟩,⟨Z2245,(R (R Z6751 u18 18) u82 82),Z2245,Z2245⟩,⟨(R u127 Z3252 127),Z7651,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4604,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1493,(R (R Z5400 u86 86) u106 106),Z1493,Z1493⟩,⟨(R u49 Z2546 49),Z7000,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R (R Z7778 u46 46) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z631 15),Z4829,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1765,(R (R Z5735 u96 96) u106 106),Z1765,Z1765⟩,⟨Z2865,(R (R Z7173 u18 18) u82 82),Z2865,Z2865⟩,Z3733⟩,⟨⟨Z980,(R Z5118 u78 78),Z980,Z980⟩,⟨(R Z2025 u104 104),Z6168,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3085,(R (R Z7257 u18 18) u82 82),Z3085,Z3085⟩,(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4142 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R (R Z5165 u78 78) u106 106),Z1096,Z1096⟩,⟨Z2099,Z6406,Z2099,Z2099⟩,⟨Z3124,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z247,Z4358,Z247,Z247⟩,⟨(R Z1340 u82 82),(R Z5291 u84 84),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2342,(R Z6837 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3292 127),Z7700,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4672 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1514,(R Z5552 u106 106),Z1514,Z1514⟩,⟨(R Z2668 u36 36),(R (R Z7041 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3596,(R Z7818 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4881,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1873,Z5816,Z1873,Z1873⟩,⟨Z2966,(R (R Z7197 u18 18) u82 82),Z2966,Z2966⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4202 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5200 u84 84) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2145,(R Z6604 u104 104),Z2145,Z2145⟩,⟨Z3177,Z7356,Z3177,Z3177⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4450,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1396,(R Z5334 u86 86),Z1396,Z1396⟩,⟨(R u48 (R (R Z2477 u46 46) u47 47) 48),(R (R Z6906 u18 18) u82 82),(R u48 (R (R Z2477 u46 46) u47 47) 48),(R u48 (R (R Z2477 u46 46) u47 47) 48)⟩,⟨Z3351,(R Z7732 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4761 u78 78) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5599 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2762,Z7108,Z2762,Z2762⟩,Z3644⟩,⟨⟨(R u15 Z760 15),(R (R Z5064 u78 78) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z5956,Z1923,Z1923⟩,⟨Z3004,(R (R Z7228 u18 18) u82 82),Z3004,Z3004⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4254 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1273,(R Z5233 u84 84),Z1273,Z1273⟩,⟨(R Z2214 u47 47),(R Z6712 u118 118),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3227 u118 118),(R Z7586 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z349,Z4512,Z349,Z349⟩,⟨Z1452,(R (R Z5370 u86 86) u96 96),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R Z6978 u46 46),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z7753 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4792 u86 86) u106 106),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5686,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),Z7139,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3696⟩,⟨⟨Z940,(R (R Z5083 u78 78) u86 86),Z940,Z940⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6096 u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z3045 127),(R (R (R Z7245 u18 18) u82 82) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4306 u86 86),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1304,(R (R Z5260 u84 84) u96 96),Z1304,Z1304⟩,⟨(R u100 Z2276 100),(R (R Z6755 u18 18) u82 82),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3257 127),(R (R Z7670 u104 104) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4622 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1497,(R Z5410 u86 86),Z1497,Z1497⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z7014 u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3528,Z7786,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z658 79),Z4848,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),(R Z5750 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z7178 u18 18) u82 82),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3741⟩,⟨⟨Z1038,(R (R Z5131 u78 78) u106 106),Z1038,Z1038⟩,⟨(R u48 Z2032 48),(R (R Z6188 u18 18) u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3092,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3092,Z3092⟩,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4024 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1063,(R (R Z5140 u78 78) u96 96),Z1063,Z1063⟩,⟨(R u48 Z2044 48),(R (R Z6204 u18 18) u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3107,(R (R (R Z7269 u18 18) u82 82) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z218,Z4322,Z218,Z218⟩,⟨Z1320,(R (R Z5266 u84 84) u96 96),Z1320,Z1320⟩,⟨Z2312,(R (R (R Z6760 u18 18) u46 46) u82 82),Z2312,Z2312⟩,⟨Z3264,(R (R Z7683 u46 46) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z440 65),Z4632,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,Z5519,Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R Z7023 u46 46),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R (R Z7799 u46 46) u104 104),Z3553,Z3553⟩⟩,⟨⟨Z688,(R Z4857 u96 96),Z688,Z688⟩,⟨(R u100 Z1800 100),Z5791,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2940 113),(R (R (R Z7184 u18 18) u46 46) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4164 u78 78) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),(R (R Z5177 u78 78) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2122,Z6536,Z2122,Z2122⟩,⟨(R u63 Z3139 63),(R (R Z7286 u18 18) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z267,(R Z4378 u96 96),Z267,Z267⟩,⟨Z1370,(R Z5301 u84 84),Z1370,Z1370⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6868 u104 104),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3319,(R Z7719 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z512,Z4700,Z512,Z512⟩,⟨Z1519,Z5563,Z1519,Z1519⟩,⟨Z2700,(R (R (R Z7046 u18 18) u82 82) u104 104),Z2700,Z2700⟩,⟨Z3617,(R Z7826 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z746 79),Z4891,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1896,Z5826,Z1896,Z1896⟩,⟨Z2979,(R (R Z7215 u18 18) u82 82),Z2979,Z2979⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4222 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5206 u84 84) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2156,(R Z6632 u104 104),Z2156,Z2156⟩,⟨(R Z3201 u46 46),(R (R Z7379 u46 46) u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z309 15),Z4468,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1405,(R (R Z5352 u86 86) u96 96),Z1405,Z1405⟩,⟨(R u49 Z2514 49),(R (R Z6912 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3366,Z7740,Z3366,Z3366⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4773 u84 84) u96 96),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1628 u24 24),(R Z5618 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2775,Z7118,Z2775,Z2775⟩,Z3661⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5070 u78 78) u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1930,(R Z6004 u104 104),Z1930,Z1930⟩,⟨(R Z3014 u106 106),(R (R (R Z7234 u18 18) u46 46) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3861⟩⟩,⟨⟨⟨Z139,(R Z4268 u86 86),Z139,Z139⟩,⟨Z1286,(R (R Z5240 u84 84) u106 106),Z1286,Z1286⟩,⟨Z2236,(R (R Z6731 u18 18) u82 82),Z2236,Z2236⟩,⟨(R u63 Z3238 63),(R Z7640 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z366,(R Z4534 u96 96),Z366,Z366⟩,⟨Z1479,(R Z5387 u86 86),Z1479,Z1479⟩,⟨(R u113 Z2537 113),(R Z6990 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,Z7758,Z3464,Z3464⟩⟩,⟨⟨(R u76 Z614 76),Z4805,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1735 u36 36),(R (R Z5718 u96 96) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2846 127),(R Z7157 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3707⟩,⟨⟨(R Z964 u84 84),(R (R Z5104 u78 78) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R u127 Z3057 127),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4046,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1070 u86 86),(R (R Z5147 u78 78) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,(R (R Z6216 u18 18) u82 82),Z2083,Z2083⟩,⟨Z3116,(R (R (R Z7273 u18 18) u82 82) u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z227 65),Z4338,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,(R Z5279 u84 84),Z1327,Z1327⟩,⟨(R (R Z2318 u46 46) u47 47),Z6767,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u63 Z3268 63),(R Z7690 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4642,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1507,Z5531,Z1507,Z1507⟩,⟨(R u113 Z2635 113),(R Z7029 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,(R Z7804 u46 46),Z3561,Z3561⟩⟩,⟨⟨(R Z696 u46 46),Z4870,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u100 Z1853 100),(R Z5796 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2952 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4184 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),(R Z5192 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),Z6552,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3153 127),(R (R (R (R Z7290 u18 18) u82 82) u116 116) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z272,Z4420,Z272,Z272⟩,⟨Z1388,(R (R Z5316 u86 86) u96 96),Z1388,Z1388⟩,⟨(R (R Z2399 u78 78) u106 106),Z6891,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3323,(R Z7723 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z531 15),Z4732,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5571 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u49 Z2719 49),(R (R (R Z7050 u18 18) u82 82) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R (R Z7831 u104 104) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z750 79),Z4901,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,(R Z5841 u106 106),Z1901,Z1901⟩,⟨Z2987,(R (R Z7219 u18 18) u82 82),Z2987,Z2987⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4228 u84 84) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1260,(R Z5223 u84 84),Z1260,Z1260⟩,⟨(R Z2162 u46 46),(R Z6652 u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3213,(R Z7442 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z334 79),Z4484,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1418 u12 12),(R Z5361 u86 86),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2524 49),(R (R Z6916 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R Z7745 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z602 76),(R Z4781 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1659,(R Z5636 u106 106),Z1659,Z1659⟩,⟨Z2779,(R Z7125 u116 116),Z2779,Z2779⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5075 u78 78) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1937,(R (R Z6036 u18 18) u82 82),Z1937,Z1937⟩,⟨Z3018,(R (R Z7238 u18 18) u82 82),Z3018,Z3018⟩,Z3873⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4286 u86 86) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1291,(R Z5249 u84 84),Z1291,Z1291⟩,⟨Z2241,Z6747,Z2241,Z2241⟩,⟨(R u127 Z3249 127),(R Z7648 u46 46),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4592,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1490,(R Z5395 u86 86),Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6996,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3501,(R (R Z7764 u46 46) u118 118),Z3501,Z3501⟩⟩,⟨⟨Z618,(R Z4819 u106 106),Z618,Z618⟩,⟨(R u100 Z1751 100),(R (R Z5725 u96 96) u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u127 Z2852 127),Z7162,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3725⟩,⟨⟨Z969,(R Z5113 u78 78),Z969,Z969⟩,⟨(R Z2002 u47 47),Z6152,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3068,(R (R (R Z7254 u18 18) u82 82) u116 116),Z3068,Z3068⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4126 u78 78) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1084,(R Z5162 u78 78),Z1084,Z1084⟩,⟨Z2089,(R (R (R Z6228 u18 18) u82 82) u118 118),Z2089,Z2089⟩,⟨(R Z3121 u116 116),(R (R (R Z7277 u18 18) u82 82) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z4348,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1336 u82 82),(R (R Z5285 u84 84) u106 106),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2330,(R Z6826 u116 116),Z2330,Z2330⟩,⟨(R u63 Z3273 63),(R Z7694 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z459,(R Z4656 u106 106),Z459,Z459⟩,⟨Z1511,(R Z5540 u96 96),Z1511,Z1511⟩,⟨Z2654,(R (R Z7037 u18 18) u82 82),Z2654,Z2654⟩,⟨Z3589,(R (R Z7813 u46 46) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z728 15),(R Z4876 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5804,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u113 Z2958 113),(R (R Z7194 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4190 u84 84) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1171,(R (R Z5196 u84 84) u86 86),Z1171,Z1171⟩,⟨Z2139,Z6580,Z2139,Z2139⟩,⟨(R u127 Z3164 127),(R Z7339 u46 46),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4438,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1393,(R (R Z5329 u86 86) u96 96),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6902 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,(R Z7729 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4756 u78 78),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5579,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z7062,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,(R Z7845 u46 46),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5060 u78 78) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1919,(R Z5852 u106 106),Z1919,Z1919⟩,⟨Z2995,(R (R (R Z7225 u18 18) u82 82) u118 118),Z2995,Z2995⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4246 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1265,(R (R Z5228 u84 84) u106 106),Z1265,Z1265⟩,⟨Z2204,(R Z6676 u46 46),Z2204,Z2204⟩,⟨Z3222,Z7567,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z343 79),Z4502,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1436 76),(R (R (R Z5366 u86 86) u96 96) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2528 113),Z6974,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z7749 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4788 u86 86) u96 96),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5660 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2820 63),Z7132,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3689⟩,⟨⟨Z917,(R (R Z5080 u78 78) u86 86),Z917,Z917⟩,⟨Z1957,(R Z6076 u104 104),Z1957,Z1957⟩,⟨(R u63 Z3031 63),(R (R Z7242 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4296 u86 86),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1298,(R Z5256 u84 84),Z1298,Z1298⟩,⟨(R u48 Z2248 48),(R (R Z6752 u18 18) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3253 127),(R Z7665 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4610,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1494,(R (R Z5401 u86 86) u106 106),Z1494,Z1494⟩,⟨(R u49 Z2547 49),(R Z7009 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,(R Z7781 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z634 15),Z4836,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1782,(R (R Z5736 u96 96) u106 106),Z1782,Z1782⟩,⟨Z2871,(R (R Z7175 u18 18) u82 82),Z2871,Z2871⟩,Z3735⟩,⟨⟨Z990,(R Z5125 u78 78),Z990,Z990⟩,⟨(R Z2027 u104 104),(R (R Z6172 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3086,(R (R (R Z7258 u18 18) u82 82) u104 104),Z3086,Z3086⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4146 u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5166 u78 78),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2102,Z6412,Z2102,Z2102⟩,⟨(R u63 Z3127 63),(R (R Z7282 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z249,Z4362,Z249,Z249⟩,⟨Z1341,(R (R Z5292 u84 84) u106 106),Z1341,Z1341⟩,⟨Z2344,Z6842,Z2344,Z2344⟩,⟨(R u127 Z3295 127),Z7707,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z484,Z4676,Z484,Z484⟩,⟨Z1515,Z5556,Z1515,Z1515⟩,⟨(R Z2670 u36 36),(R (R Z7042 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3613,(R (R Z7819 u46 46) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z742 79),(R Z4883 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1885,(R Z5817 u106 106),Z1885,Z1885⟩,⟨Z2968,(R (R (R Z7198 u18 18) u46 46) u82 82),Z2968,Z2968⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4204 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R (R Z5201 u84 84) u86 86) u106 106),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2146,Z6608,Z2146,Z2146⟩,⟨Z3186,Z7357,Z3186,Z3186⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4452,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1398,(R Z5338 u86 86),Z1398,Z1398⟩,⟨(R u48 (R (R Z2478 u46 46) u47 47) 48),(R (R Z6908 u18 18) u82 82),(R u48 (R (R Z2478 u46 46) u47 47) 48),(R u48 (R (R Z2478 u46 46) u47 47) 48)⟩,⟨Z3352,Z7733,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z556 79),(R Z4766 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5600 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2768,(R Z7111 u104 104),Z2768,Z2768⟩,Z3645⟩,⟨⟨(R u15 Z761 15),(R (R Z5065 u78 78) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1924,Z5960,Z1924,Z1924⟩,⟨Z3006,(R (R Z7229 u18 18) u82 82),Z3006,Z3006⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4258 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,(R Z5234 u84 84),Z1274,Z1274⟩,⟨Z2217,(R (R Z6714 u18 18) u82 82),Z2217,Z2217⟩,⟨(R Z3228 u118 118),(R Z7612 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z353,(R Z4520 u96 96),Z353,Z353⟩,⟨Z1465,(R (R Z5371 u86 86) u96 96),Z1465,Z1465⟩,⟨(R u113 Z2532 113),(R Z6979 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,Z7754,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z610 76),(R Z4796 u86 86),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5692 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2834 127),Z7144,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3697⟩,⟨⟨Z941,(R (R Z5085 u78 78) u86 86),Z941,Z941⟩,⟨(R Z1972 u104 104),Z6100,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3049 127),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3882⟩⟩,⟨⟨⟨Z194,(R Z4308 u86 86),Z194,Z194⟩,⟨Z1307,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1307,Z1307⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z6756 u18 18) u82 82),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u127 Z3258 127),(R Z7672 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4624 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1499,(R Z5417 u86 86),Z1499,Z1499⟩,⟨Z2594,Z7015,Z2594,Z2594⟩,⟨Z3536,Z7790,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z659 79),(R Z4850 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1796 100),(R Z5751 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2912,(R (R Z7179 u18 18) u82 82),Z2912,Z2912⟩,Z3756⟩,⟨⟨Z1045,(R Z5135 u78 78),Z1045,Z1045⟩,⟨Z2034,(R (R Z6190 u18 18) u82 82),Z2034,Z2034⟩,⟨Z3094,(R (R Z7264 u18 18) u82 82),Z3094,Z3094⟩,(R Z4006 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26081 ok26081)
